module

public import OAI.NumberTheory.BSD.C13.Casting.Base
public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Studio
public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Frame

/-!
# Width grid at a casting gate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13.Layout

variable {X : Case} {d : ℕ} (L : Layout X d) (a c : Fin d → ℚ)

theorem wt_update_v (i : Fin d) (q : ℚ) :
    L.wt (Function.update a i q) c = L.wt a c + (q - a i) • (y X i).sq := by
  rw [wt_eq_diag, wt_eq_diag, Pairs.coef_update_y, Split.diag_update _ (L.pairs.y_mem i),
    Pairs.coef_y]
  rfl

theorem wt_update_h (i : Fin d) (q : ℚ) :
    L.wt a (Function.update c i q) = L.wt a c + (q - c i) • (L.z i).sq := by
  rw [wt_eq_diag, wt_eq_diag, Pairs.coef_update_z, Split.diag_update _ (L.pairs.z_mem i),
    Pairs.coef_z]
  rfl

end OAI.NumberTheory.BSD.C13.Layout

namespace OAI.NumberTheory.BSD.C13.Casting

variable {X : Case} {d : ℕ} {B : Box}

namespace Gate.Above

variable {g : Gate B} {a c : Fin d → ℚ} (h : g.Above a c)
include h

theorem update_v (i : Fin d) {q : ℚ} (hq : g.α < q) :
    g.Above (Function.update a i q) c := by
  refine ⟨fun j => ?_, h.h⟩
  rw [Function.update_apply]
  split
  · exact hq
  · exact h.v j

theorem update_h (i : Fin d) {q : ℚ} (hq : g.γ < q) :
    g.Above a (Function.update c i q) := by
  refine ⟨h.v, fun j => ?_⟩
  rw [Function.update_apply]
  split
  · exact hq
  · exact h.h j

end Gate.Above

/-- A diagonal above the gate. -/
structure Shoot (g : Gate B) (d : ℕ) where
  a : Fin d → ℚ
  c : Fin d → ℚ
  above : g.Above a c

variable (g : Gate B) (L : Layout X d)

instance : Nonempty (Shoot g d) :=
  ⟨⟨fun _ => g.α + 1, fun _ => g.γ + 1,
    fun _ => lt_add_one _, fun _ => lt_add_one _⟩⟩

theorem shoot_grid :
    IsGrid L.markers (Set.range fun p : Shoot g d => L.wt p.a p.c) where
  nonempty := Set.range_nonempty _
  valid _ hw := by
    obtain ⟨p, rfl⟩ := hw
    exact L.wt_markers ..
  step _ _ hw hi := by
    obtain ⟨⟨a, c, h⟩, rfl⟩ := hw
    rcases L.pairs.cover _ hi with ⟨i, rfl⟩|⟨i, rfl⟩
    · let h' := h.update_v i (q := a i + 2) ((h.v i).trans
        (lt_add_of_pos_right _ (by norm_num)))
      refine ⟨⟨_, _, h'⟩, ?_⟩
      simp only [L.wt_update_v, add_sub_cancel_left, two_smul]
      rfl
    · let h' := h.update_h i (q := c i + 2) ((h.h i).trans
        (lt_add_of_pos_right _ (by norm_num)))
      refine ⟨⟨_, _, h'⟩, ?_⟩
      simp only [L.wt_update_h, add_sub_cancel_left, two_smul]
      rfl

def reel : Reel L.markers where
  ι := Shoot g d
  Y := yScope X d
  Z := L.zScope
  parts := L.parts_markers
  v p := diagW (p.a ∘ yEquiv X d)
  h p := diagW (p.c ∘ L.zEquiv)
  left _ := .diagW (y_uniform X d).2
  right _ := .diagW L.z_uniform.2
  grid := shoot_grid g L

end OAI.NumberTheory.BSD.C13.Casting
