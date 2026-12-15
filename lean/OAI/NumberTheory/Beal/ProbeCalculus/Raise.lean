module

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Shift

public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)} {t : ℝ}

theorem raise_bot (ht : 0 ≤ t) :
    (⊥ : Read L A).raise t = tap (up t) (fun _ => id) := by
  refine Read.ext fun W x ha => ?_
  rw [World.sees_raise ht, World.sees_bot, World.assigns_shift_iff ha,
    neg_neg, World.sees_tap, and_iff_right ha]
  rfl

theorem raise_mono {R S : Read L A} (ht : 0 ≤ t) (h : R ≤ S) :
    R.raise t ≤ S.raise t := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_raise ht, World.sees_raise ht]
  exact fun hx => hx.mono h

theorem raise_sup (R S : Read L A) (ht : 0 ≤ t) :
    (R ⊔ S).raise t = R.raise t ⊔ S.raise t := by
  refine Read.ext fun W x _ => ?_
  rw [World.sees_raise ht, World.sees_sup, World.sees_sup, World.sees_raise ht, World.sees_raise ht]

theorem raise_finset_sup {κ : Type*} (s : Finset κ) (R : κ → Read L A) (ht : 0 ≤ t) :
    (s.sup R).raise t = raise ⊥ t ⊔ s.sup (fun i => (R i).raise t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, raise_sup _ _ ht, ih, Finset.sup_insert, sup_left_comm]

theorem raise_tap {Y : ι → Type} (a : Plane) (f : ∀ i, X i → Y i) (ht : 0 ≤ t) :
    (tap a f : Read L A).raise t = raise ⊥ t ⊔ tap (a+up t) f := by
  refine Read.ext fun W x ha => ?_
  rw [World.sees_raise ht, World.sees_tap, World.shift_at, World.sees_sup, World.sees_raise ht,
    World.sees_bot, World.sees_tap, sub_neg_eq_add, and_iff_right ha]

end OAI.NumberTheory.Beal.ProbeCalculus.Read
