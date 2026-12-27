module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Oculus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pt.PtBump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SashDisplay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# Detection through the oculus

Apply η at clearance k and pay the denominator zⁿ.
This is still jointly injective up to shrinking the oculus:
shrink by n + k(i) + l(i), for l a clearance for the backup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {x : Wrd I} {ps : List (Cut (STw p I))}
variable {i : I} {k l : I → ℕ}

open scoped SharedCat.Cut

private lemma bump_of_η (hx : (S.basis x).Clears k)
    (hl : (S.basis x)⁻¹.Clears l)
    {v w : Pt (S.slot x ps)}
    (e : v.deg = w.deg)
    (h : ∀ j, (S.η x ps k hx j).pt v = (S.η x ps k hx j).pt w) :
    v.bump (S.net.cost (k+l)) = w.bump (S.net.cost (k+l)) := by
  rw [Patch.Net.cost_add]
  have h₁ := le_shift_of_η hx hl e.le (fun j => (h j).le)
  have h₂ := w.le_relax ((S.net.cost k)+(S.net.cost l)).2
  exact (Pt.eq_of_common (v.le_bump _) h₁ (congrArg (· + _) e)).trans
    (Pt.eq_of_common h₂ (w.le_bump _) rfl)

lemma blink (hx : (S.basis x).Clears k)
    (hl : (S.basis x)⁻¹.Clears l)
    {d D n : ℕ} (wide : d + (n + (k+l) i) = D)
    (r : S.Restr (S.oculus i D) (S.oculus i d))
    {v w : Pt (S.slot x (S.oculus i D))}
    (e : v.deg = w.deg)
    (h : ∀ j, ((S.η x _ k hx j).pt v).ap (lam (S.moored_oculus i D) 1 (S.per.z^n)) =
      ((S.η x _ k hx j).pt w).ap (lam (S.moored_oculus i D) 1 (S.per.z^n))) :
    v.ap (S.res x r) = w.ap (S.res x r) := by
  have bump : (v.bump (n • S.net.c i)).bump (S.net.cost (k+l)) =
      (w.bump (n • S.net.c i)).bump (S.net.cost (k+l)) := by
    refine bump_of_η hx hl (congrArg (· + _) e) fun j => ?_
    rw [← Pt.bump_pt, ← Pt.bump_pt]
    exact Pt.bump_of_trailing (h j) (lam_trailing _ _ _)
  have eq : d • S.net.c i + (n+(k+l) i) • S.net.c i = D • S.net.c i := by
    rw [← add_nsmul, wide]
  refine Pt.res_of_bump eq (((S.sky x).reg i).nsmul _) (r x)
    (Pt.reg_bump (S.reg_off_oculus i D x (k+l)) ?_)
  rw [add_nsmul, Pt.bump_add, Pt.bump_add w, ← Pt.bump_add (v.bump _),
    ← Pt.bump_add (w.bump _), S.net.one_add_off]
  exact bump

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
