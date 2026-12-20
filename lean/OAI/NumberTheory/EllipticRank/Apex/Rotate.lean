module
public import OAI.NumberTheory.EllipticRank.Apex.Lead
public import OAI.NumberTheory.EllipticRank.Apex.Pivot
public import OAI.NumberTheory.EllipticRank.Apex.Twist

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Finset

variable {I σ : Type} [Fintype I] [Fintype σ] {D : σ → ℕ}

namespace Reg

/-- Gives separating additive ordering weight with pure monomial first.
Build lex order one coordinate at a time. -/
private lemma sep (D : σ → ℕ) (o : I) (u : Finset (I × σ)) :
    ∃ w : Weight (I × σ),
      (∀ m : Reg I D, w (pure D o).expo ≤ w m.expo) ∧
      ∀ m n : Reg I D, w m.expo = w n.expo →
        ∀ k ∈ u, m.expo k = n.expo k := by
  have : Nonempty I := ⟨o⟩
  induction u using Finset.cons_induction with
  | empty => exact ⟨0, fun _ => le_rfl, by simp⟩
  | cons k u _ ih =>
    obtain ⟨w, low, inj⟩ := ih
    rcases k with ⟨i,s⟩
    let d : Weight (I × σ) :=
      { toFun := fun a => if o = i then -(a (i,s) : ℤ) else a (i,s)
        map_zero' := by simp
        map_add' := by intros; split <;> simp [add_comm] }
    have dl (m : Reg I D) : d (pure D o).expo ≤ d m.expo := by
      by_cases e : o = i
      · subst i
        have h : m s o ≤ D s := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ o)).trans_eq
          (m s).total
        simpa [d, pure, Parts.whole_self]
      · simp [d, e, pure, Parts.whole_ne e]
    let L := w (pure D o).expo
    let H := univ.sup' univ_nonempty fun m : Reg I D => w m.expo
    let B := H - L + 1
    have hi (m : Reg I D) : w m.expo ≤ H := le_sup' (fun n => w n.expo) (mem_univ m)
    have blo (m n : Reg I D) : w m.expo < B + w n.expo := by
      have h : L ≤ w n.expo := low n
      have := hi m; omega
    have b : 0 ≤ B := by have := blo (pure D o) (pure D o); omega
    let f : Weight (I × σ) :=
      { toFun := fun a => w a + B * d a
        map_zero' := by simp
        map_add' := by intros; rw [map_add, map_add]; ring }
    have strict (m n : Reg I D) (lt : d m.expo < d n.expo) : f m.expo < f n.expo := by
      have := mul_le_mul_of_nonneg_left (show d m.expo + 1 ≤ d n.expo by omega) b
      rw [mul_add, mul_one] at this
      change w m.expo + B * d m.expo < w n.expo + B * d n.expo
      have := blo m n; omega
    refine ⟨f, fun m => add_le_add (low m) (mul_le_mul_of_nonneg_left (dl m) b), ?_⟩
    intro m n h j hj
    have e : d m.expo = d n.expo :=
      le_antisymm (le_of_not_gt fun lt => (strict _ _ lt).ne h.symm)
        (le_of_not_gt fun lt => (strict _ _ lt).ne h)
    rcases mem_cons.mp hj with rfl | mem
    · simp only [d, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e
      split at e <;> omega
    exact inj m n (by simpa [f, e] using h) _ mem

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

/-- Tilt with a separating weight gives pivot data. -/
private def rotor (t : Tilt I) (w : Weight (I × σ))
    (inj : Function.Injective fun m : Reg I D => w m.expo) :
    Pivot.Spin (ι := Reg I D) v ℤ where
  A := Matrix.of t.entry
  B := Matrix.of t.entry
  inv := by ext m n; rw [Matrix.one_apply]; exact t.square m n
  low _ _ := (t.coeff_guard _ _).2 v hv
  blow _ _ := (t.coeff_guard _ _).2 v hv
  wt m := w m.expo
  inj := inj

/-- Lead position among register elements gives actual lead monomial
as combination only uses the given multidegree. -/
private lemma rotor_lead (t : Tilt I) (w : Weight (I × σ))
    (inj : Function.Injective fun m : Reg I D => w m.expo)
    (i : Reg I D) (x : Reg I D → K)
    (h : Pivot.Leads (rotor v hv t w inj) i x) :
    Lead w (∑ j, x j • t.act (j.mon (K := K))) i.expo := by
  let s := rotor v hv t w inj
  have coeff (k : Reg I D) :
      (∑ j, x j • t.act (j.mon (K := K))).coeff k.expo = s.A.mulVec x k := by
    rw [MvPolynomial.coeff_sum]
    exact sum_congr rfl fun j _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]; rfl
  refine ⟨(coeff i).trans h.1, ?_⟩
  intro a ne le
  by_cases ha : grade a = D
  · obtain ⟨k, rfl⟩ := range_expo ha
    exact (coeff k).trans (h.2 k (le.lt_of_ne (inj.ne (ne_of_apply_ne _ ne))))
  rw [MvPolynomial.coeff_sum]
  exact sum_eq_zero fun j _ => by
    rw [MvPolynomial.coeff_smul, Reg.mon, (t.coeff_guard _ _).1 (by simpa using Ne.symm ha),
      smul_zero]

include hv in
/-- A closed convex set of scores, stable under three operations in
combination (tilting, weighted-bounded combinations, and extracting
leading terms), supplies scores at least the average, up to a loss from multinomial
coefficients. -/
theorem rotate [Nonempty I] (u : Set (Reg I D → ℝ)) (cl : IsClosed u)
    (mid : ∀ p ∈ u, ∀ q ∈ u, (fun i => (p i + q i) / 2) ∈ u)
    (rotate_step : ∀ p ∈ u, ∀ q (t : Tilt I) (x : Reg I D → Reg I D → K)
      (w : Weight (I × σ)),
      (∀ i j, v (x i j) ≤ Real.exp (p j - q i)) →
      (∀ i, Lead w (∑ j, x i j • t.act (j.mon (K := K))) i.expo) →
      q ∈ u)
    {p} (hp : p ∈ u) {e : ℝ} (loss : ∀ m : Reg I D, Real.exp (-e) ≤ v (m.mult : K)) :
    ∃ q ∈ u, ∀ i, (∑ j, p j) / Fintype.card (Reg I D) - e ≤ q i := by
  have stable t w inj : Pivot.Stable u (rotor v hv t w inj) := by
    intro p q C step h
    exact rotate_step _ h _ t C.col w step.bound
      (fun i => rotor_lead v hv t w inj _ _ (step.leads i))
  let o : I := Classical.ofNonempty
  obtain ⟨w, lo, h⟩ := sep D o univ
  have inj : Function.Injective fun m : Reg I D => w m.expo :=
    fun _ _ e => expo_inj (Finsupp.ext fun j => h _ _ e j (mem_univ _))
  exact Pivot.two hv cl mid hp _
    (stable ⟨o,false⟩ w inj)
    (stable ⟨o,true⟩ (-w) (fun _ _ e => inj (neg_inj.mp e))) (pure D o) lo
    (Tilt.ones ⟨o,false⟩ rfl) (fun j => neg_le_neg (lo j)) e
    (fun j => (loss j).trans_eq (congrArg v (Tilt.expands ⟨o,true⟩ rfl j).symm))

end Reg
end OAI.NumberTheory.EllipticRank.Apex
