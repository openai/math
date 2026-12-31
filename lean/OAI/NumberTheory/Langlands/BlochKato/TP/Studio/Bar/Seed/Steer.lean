module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Dye

/-!
# Lift charged row operators

If the row operator respects a seed at high twists (shifting by a
nonnegative pole), the same holds after saturation, hence the induced
Lens map has the corresponding `Carries` property.
Part of P9 TP IPC.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Seed
open Lens DC

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {t : Bar P S B} {X : Twist P S → Submodule R M} {Y : Twist P S → Submodule R N}

theorem sat_carries (hy : t.Seed Y)
    {c : Twist P S} (high : ∀ d, t.High d → t.High (d + c)) (f : M →ₗ[R] N)
    (h : ∀ d, t.High d → X d ≤ (Y (d + c)).comap f) :
    ∀ d, t.sat X d ≤ (t.sat Y (d + c)).comap f := by
  let A d := t.sat X d ≤ (t.sat Y (d + c)).comap f
  have step {d a b : Twist P S} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (eq : t.sat Y (d + c) = t.sat Y (d + c + a) ⊓ t.sat Y (d + c + b)) :
      A (d + a) → A (d + b) → A d := by
    unfold A
    rw [eq, add_right_comm d c a, add_right_comm d c b, Submodule.comap_inf]
    exact fun x y => le_inf
      ((sat_mono (le_add_of_nonneg_right ha)).trans x)
      ((sat_mono (le_add_of_nonneg_right hb)).trans y)
  refine hy.ok.induct A ?_ ?_ ?_
  · intro d hd
    unfold A
    rw [hy.sat_eq (high d hd)]
    exact (sat_le le_rfl hd).trans (h d hd)
  · exact fun d i _ _ ha hb hab => step (mark_nonneg.mpr ha) (mark_nonneg.mpr hb)
      (hy.sat_mark i ha hb hab _)
  · exact fun d r _ _ _ _ pq hu up hv vq => step (stitch_nonneg.mpr hu) (stitch_nonneg.mpr hv)
      (hy.sat_stitch r pq hu up hv vq _)

theorem carries (hy : t.Seed Y) (s : Score (Twist P S))
    {c} (high : ∀ d, t.High d → t.High (d + c)) (f : M →ₗ[R] N)
    (h : ∀ d, t.High d → X d ≤ (Y (d + c)).comap f) :
    (t.paint X s).Carries (t.paint Y s) (Lens.map f) c := by
  intro d
  refine s.maps_lift (p := fun u => t.sat X (d + u)) (q := fun u => t.sat Y (d + c + u)) f ?_
  intro u _
  rw [add_right_comm]
  exact hy.sat_carries high f h _

theorem carries_mark (hy : t.Seed Y) (s : Score (Twist P S)) (i : ℕ)
    {a} (ha : 0 ≤ a) (f : M →ₗ[R] N)
    (h : ∀ d, t.High d → X d ≤ (Y (d + mark i a)).comap f) :
    (t.paint X s).Carries (t.paint Y s) (Lens.map f) (mark i a) :=
  hy.carries s (fun _ hd => hd.mark hy.ok ha) f h

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Seed
