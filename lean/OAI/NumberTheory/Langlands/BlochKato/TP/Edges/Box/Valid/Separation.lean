module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Regular
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Volumes
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Passive separation from length additivity
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [Division] [TorsionData]
variable {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ}

namespace Valid
variable (h : b.Valid) {A B : I → Γ}
include h

private theorem fork_zero (f : b.Fork A B) :
    b.W A ⊓ b.W B = ⊥ := by
  rw [← h.meet]
  symm
  apply h.stone.eq_of_length_le
  · exact E.compact_zero
  · rw [E.length_bot]
    exact ENNReal.zero_ne_top
  · exact bot_le
  rw [E.length_bot, (h.w_length _).2, Box.volume, f.meet, max_self, mul_zero,
    ENNReal.ofReal_zero]

variable [IsOrderedAddMonoid Γ]

private theorem fork_length (t : b.Track S) (f : b.Fork A B)
    (a : b.Wide S A) (c : b.Wide S B) :
    E.length (S.Z (A ⊔ B)) = E.length (S.Z A) + E.length (S.Z B) := by
  have e : b.z (A ⊔ B) = b.z A + b.z B := by
    rw [← zero_add (b.z _), ← f.meet]
    unfold z
    rw [← map_add, ← map_add, Pi.sup_apply, Pi.inf_apply, inf_add_sup]
  have x : b.x A = b.x B := congrArg b.width f.left
  have y : b.y A = b.y B := congrArg b.width f.right
  have xx : b.x (A ⊔ B) = b.x B := by unfold Box.x; rw [Pi.sup_apply,f.left,sup_idem]
  have yy : b.y (A ⊔ B) = b.y B := by unfold Box.y; rw [Pi.sup_apply,f.right,sup_idem]
  have d := h.wide a (le_sup_left (b := B))
  have v :
      b.volume (A ⊔ B) - b.slotVolume S (A ⊔ B) =
        (b.volume A - b.slotVolume S A) + (b.volume B - b.slotVolume S B) := by
    unfold slotVolume fee
    rw [vol_wide (t.wider d),vol_wide (t.wider a),vol_wide (t.wider c),e,xx,yy,x,y]
    ring
  rcases t with rfl | s
  · have zz : ∀ C, E.length ((rect : Slot E R Γ).Z C) = 0 :=
      fun _ => E.length_bot (X := R)
    rw [zz,zz,zz,add_zero]
  · apply (h.z_length s d).eq
    rw [v]
    exact (h.z_length s a).add (h.z_length s c)

private theorem fork_z (t : b.Track S) (f : b.Fork A B)
    (a : b.Wide S A) (c : b.Wide S B) :
    S.Z (A ⊔ B) = S.Z A ⊔ S.Z B := by
  have z : S.Z A ⊓ S.Z B = ⊥ :=
    le_bot_iff.mp ((inf_le_inf (t.le _) (t.le _)).trans_eq (h.fork_zero f))
  have l : S.Z A ⊔ S.Z B ≤ S.Z (A ⊔ B) :=
    sup_le (t.mono le_sup_left) (t.mono le_sup_right)
  symm
  apply h.stone.eq_of_length_le _ (ne_top_of_le_ne_top (h.z_finite t _) (E.length_mono l)) l
  · rw [h.fork_length t f a c, ← E.length_sup_add_length_inf, z, E.length_bot, add_zero]
  · exact h.stone.sup ((t.supports h).compact A) ((t.supports h).compact B)

theorem separates (t : b.Track S) : b.Separates S := by
  intro A B f a c r hr s hs e
  rw [h.fork_z t f a c] at e
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp e
  have z : r - u ∈ b.W A ⊓ b.W B := by
    refine ⟨(b.W A).sub_mem hr (t.le _ hu), ?_⟩
    have : r-u = v+s := by rw [← sub_add_cancel r s, ← eq]; abel
    rw [this]
    exact (b.W B).add_mem (t.le _ hv) hs
  rw [h.fork_zero f, Submodule.mem_bot, sub_eq_zero] at z
  exact z.symm ▸ hu

end Valid

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
