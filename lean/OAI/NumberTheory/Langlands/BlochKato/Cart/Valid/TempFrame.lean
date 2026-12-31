module

public import OAI.NumberTheory.Langlands.BlochKato.Cart
public import OAI.NumberTheory.Langlands.BlochKato.Gesture.Flat.GestureFlat
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Finite frames for trimmed heat
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cart


open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit}
  [StabilizeAPI] {C : Cart F}

lemma Valid.temp_frame (h : C.Valid)
    (p : Place A) {t : Tone A} (ht : t.Good) {y} (hy : Trim (C.temp p t) y) :
    ∃ (ι : Type) (_ : Fintype ι) (R : CellFrame C.Ext ι), ∃ g, R.point g = y := by
  obtain ⟨ι, _, L, q, s, rfl⟩ := ht
  let H := C.heat.ambient
  let f (x) := (H.eval p (Tone.flat _ q x)).val
  have tf : (C.temp p (Tone.ofParts q s)) = f s := by
    rw [temp, Tone.state_ofParts]; rfl
  rw [tf] at hy
  have ha : H.StabSpec := h.stabHeat
  have flat : Gesture.Flat (fun i => rate H.stab (L i)) f := by
    constructor
    · change (H.eval p (Tone.flat _ q (fun _ => 0))).val = _
      simp [Tone.flat_const, ha.zero]
    · intro x y
      change dist (H.eval p _) (H.eval p _) ^ 2 = _
      rw [ha.dist_eval, Tone.flat_dist_sq]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨κ,I,R,r⟩ := flat.exists_frame (x := fun _ : Unit => s) (y := fun _ => y)
    (fun _ => hy)
  exact ⟨κ,I,R,r ()⟩

end OAI.NumberTheory.Langlands.BlochKato.Cart
