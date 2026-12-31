module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Lower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldSteps

/-!
Taxed offers with degree at most one in fresh variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Filter
open MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable {J : Type} [Finite L] [∀ n, Finite (Ls n)] [Fintype J]
variable {D : Stage p N κ} {w v : World D} {f : Loom J}

namespace Cloth

variable (C : Cloth w f)

/-- Degree at most one in pad variables. -/
def Mild (y : Raw p Ls) : Prop :=
  ∀ᶠ n in D.U, ∀ l, ∀ d ∈ (y n l).support, (C.pad n).deg d ≤ 1

open MvPolynomial

lemma mild_x (j) : C.Mild (C.x j) := by
  refine .of_forall fun n l d hd => ?_
  rw [x,support_X, Finset.mem_singleton] at hd
  rw [hd,Pad.deg]
  simp [Finsupp.single_apply]
  split <;> simp

lemma mild_of_open {y} (h : w.Open y) : C.Mild y := by
  filter_upwards [w.good,h,C.pad_fresh] with n hk hy hf l d hd
  suffices (C.pad n).deg d = 0 by simp [this]
  exact Finset.sum_eq_zero fun o ho => of_not_not fun h =>
    Finset.disjoint_left.mp hf ((hy.dom hk l).support hd (Finsupp.mem_support_iff.mpr h)) ho

variable {C} {y z : Raw p Ls}

lemma Mild.sub (h : C.Mild y) (k : C.Mild z) : C.Mild (y-z) := by
  filter_upwards [h,k] with n hy hz l d hd
  exact (Finset.mem_union.mp (support_sub _ (y n l) (z n l) hd)).elim (hy l d) (hz l d)

private lemma mild_pow (P : Pad J) {Y : Poly p Var} (h : ∀ d ∈ Y.support, P.deg d ≤ 1) (k : ℕ) :
    ∀ d ∈ (Y ^ k).support, P.deg d ≤ k := by
  induction k with
  | zero => simp [support_one, Pad.deg]
  | succ k ih =>
    rw [pow_succ]
    intro d hd
    obtain ⟨a,ha,e,he,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
    rw [show P.deg (a+e) = P.deg a + P.deg e by simp [Pad.deg,Finset.sum_add_distrib]]
    exact add_le_add (ih a ha) (h e he)

/-- Outer eventual offer-wise tax comparison. -/
def Taxes (C : Cloth w f) (b : ℝ) (S S' : D.Basket) : Prop :=
  ∀ᶠ n in D.U, (C.pad n).Taxes (D.c n) b (S n) (S' n)

variable {b : ℝ} {S S' R R' : D.Basket}

lemma Mild.taxes (h : C.Mild y) (hb : b ≤ 0) (x d m) :
    C.Taxes b (D.varStep x y d m) (D.varStep x y (d+b) m) := by
  filter_upwards [h] with n hy
  rintro _ rfl
  let q := fine (m n)
  refine ⟨q*d,rfl,?_⟩
  filter_upwards [(D.c n).frame.cast_len q] with i hi l e he
  change ((q:ℝ)*(d+b)-q*d) * _ ≤ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (mild_pow (C.pad n) (hy l) ((D.c n).frame.len q i) e he)) hb)
  rw [hi]
  ring

lemma Taxes.sup (h : C.Taxes b S S') (k : C.Taxes b R R') :
    C.Taxes b (S ⊔ R) (S' ⊔ R') := by
  filter_upwards [h,k] with n hs hr a ha
  rcases ha with ha|ha
  · exact (hs a ha).imp fun _ g => ⟨.inl g.1,g.2⟩
  · exact (hr a ha).imp fun _ g => ⟨.inr g.1,g.2⟩

lemma taxes_iSup {ι : Type*} [Finite ι] {T T' : ι → D.Basket}
    (h : ∀ i, C.Taxes b (T i) (T' i)) :
    C.Taxes b (⨆ i, T i) (⨆ i, T' i) := by
  unfold Taxes at h
  filter_upwards [eventually_all.mpr h] with n ht
  rw [iSup_apply,iSup_apply]
  intro a ha
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  exact (ht i a hi).imp fun _ g => ⟨Set.mem_iUnion.mpr ⟨i,g.1⟩,g.2⟩

end Cloth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
