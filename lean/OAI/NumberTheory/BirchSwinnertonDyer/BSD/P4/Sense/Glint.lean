module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Tints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.PrePost

/-!
# A glint is the ordinary image of a white matrix

On a moored slot, we can compare ordinary coordinates across an
operation after a clearance for both η's and a denominator for
the matrix. Here basic algebra with these certificates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {x y z : Wrd I} {ps : List (Cut (STw p I))}
variable {f g : S.slot x ps ⟶ S.slot y ps}
variable {i : I} {k l : I → ℕ}
variable {hx : (S.basis x).Clears k}
variable {hy : (S.basis y).Clears k}
variable {hz : (S.basis z).Clears k}
variable {m : S.Moored ps i}
variable {A B : Matrix y.ι x.ι S.per.A} {a b : S.per.A}

/-- The axis action, as additive family. -/
abbrev lam (m : S.Moored ps i) (x : Wrd I) :
    S.per.A →+ (S.slot x ps ⟶ S.slot x ps) :=
  (lampAct m x).toAddMonoidHom

lemma lam_one (m : S.Moored ps i) (x : Wrd I) : lam m x 1 = 𝟙 _ :=
  map_one (lampAct m x)

variable (m hx hy f a A) in
/-- Ordinary matrix A with denominator a, on one slot
at a fixed common clearance. -/
def Glint : Prop :=
  ∀ j, ((S.η y ps k hy j).prepend f).append (lam m 1 a) =
    ∑ h, (S.η x ps k hx h).append (lam m 1 (A j h))

lemma lam_mul (m : S.Moored ps i) (x : Wrd I) (a b) :
    lam m x (a*b) = lam m x b ≫ lam m x a :=
  map_mul (lampAct m x) a b

lemma lam_mul' (m : S.Moored ps i) (x : Wrd I) (a b) :
    lam m x (a*b) = lam m x a ≫ lam m x b := by
  rw [mul_comm, lam_mul]

namespace Glint

lemma grow (hf : Glint f hx hy m A a) (h : k ≤ l) :
    Glint f (hx.mono h) (hy.mono h) m A a := by
  intro j
  simp only [← S.relax_η x ps k l hx _ h, ← S.relax_η y ps k l hy _ h,
    Sat.relax_prepend, Sat.relax_append, hf j, Sat.relax_sum]

lemma scale (hf : Glint f hx hy m A a) (b : S.per.A) :
    Glint f hx hy m (b • A) (b*a) := by
  intro j
  rw [lam_mul, ← Sat.append_append, hf j, Sat.sum_append]
  simp -index only [Matrix.smul_apply, smul_eq_mul, lam_mul, Sat.append_append]

lemma zero : Glint 0 hx hy m 0 a := by
  intro j
  simp [Sat.prepend_zero, Sat.zero_append, Sat.append_zero]

lemma add (hf : Glint f hx hy m A a) (hg : Glint g hx hy m B a) :
    Glint (f+g) hx hy m (A+B) a := by
  intro j
  rw [Sat.prepend_add, Sat.add_append, hf j, hg j, ← Finset.sum_add_distrib]
  simp only [Matrix.add_apply, map_add, Sat.append_add]

lemma neg (hf : Glint f hx hy m A a) :
    Glint (-f) hx hy m (-A) a := by
  intro j
  rw [Sat.prepend_neg, Sat.neg_append, hf j]
  simp only [Matrix.neg_apply, map_neg, Sat.append_neg, Finset.sum_neg_distrib]

lemma id : Glint (𝟙 _) hx hx m 1 1 := by
  intro j
  rw [Sat.prepend_id, Finset.sum_eq_single j, Matrix.one_apply_eq]
  · intro h _ ne
    rw [Matrix.one_apply_ne (Ne.symm ne), map_zero, Sat.append_zero]
  · simp

lemma comp {g : S.slot y ps ⟶ S.slot z ps} {C}
    (hf : Glint f hx hy m A a) (hg : Glint g hy hz m C b) :
    Glint (f ≫ g) hx hz m (C*A) (a*b) := by
  intro j
  rw [lam_mul, ← Sat.append_append, ← Sat.prepend_prepend,
    Sat.prepend_append _ f, hg j, Sat.sum_prepend, Sat.sum_append]
  simp only [Matrix.mul_apply, map_sum, Sat.append_sum]
  refine (Finset.sum_congr rfl (fun h _ => ?_)).trans Finset.sum_comm
  rw [← Sat.prepend_append, Sat.append_append, ← lam_mul,
    lam_mul', ← Sat.append_append, hf h, Sat.sum_append]
  exact Finset.sum_congr rfl (fun i _ => by rw [Sat.append_append, ← lam_mul])

end Glint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
