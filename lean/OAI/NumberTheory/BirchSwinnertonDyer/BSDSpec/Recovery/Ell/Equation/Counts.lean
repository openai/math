module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Taylor
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Counts

/-!
# Computing coefficients by counts

Affine nonsingular points by residue tests; the whole initial coefficient
list by a bounded recurrence check using all candidate primes through
the requested index.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation

open BSD FP Common Cubic WeierstrassCurve
open scoped Classical

open Finset

private def point (w : Coefficients) (p x y : ℤ) : Prop :=
  let W := model w
  p ∣ y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) ∧
  (¬ p ∣ W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄) ∨
   ¬ p ∣ y - (-y - W.a₁*x - W.a₃))

private def count (w : Coefficients) (p : ℕ) : ℕ :=
  (∑ x ∈ range p, ∑ y ∈ range p, if point w p x y then 1 else 0) + 1

private lemma count_R : R (fun z : Coefficients × ℕ => count z.1 z.2) := by
  dsimp only [count, point, model]
  apply F.r
  fun_prop

variable (w : Coefficients)

open scoped Fin.CommRing in
private lemma count_p (p : Nat.Primes) :
    count w p = Taylor.Page.count (model w) p := by
  let W := (model w).baseChange (ZMod p)
  have eq (x y : ℕ) : point w p x y ↔ W.toAffine.Nonsingular x y := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    simp [point, ← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero, W, baseChange]
  have sum (f : ZMod p → ℕ) :
      ∑ x ∈ range p.val, f x = ∑ x, f x := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ (fun i => congrArg f ?_)
    change (_:ZMod p) = ZMod.finEquiv p i
    rw [← map_natCast (ZMod.finEquiv p), Fin.cast_val_eq_self]
  change count w p = Nat.card W.toAffine.Point
  rw [Nat.card_congr W.toAffine.nonsingularPointEquiv]
  change count w p = Nat.card (Option _)
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]
  unfold count
  simp_rw [eq]
  congr 1
  rw [← sum (fun x => ∑ y, if W.toAffine.Nonsingular x y then 1 else 0)]
  exact sum_congr rfl fun x _ =>
    sum (fun y => if W.toAffine.Nonsingular x y then 1 else 0)

public lemma count_total :
    ∃ c : Coefficients × ℕ → ℕ, FP.R c ∧
      ∀ w (p : Nat.Primes), c (w,p) = Taylor.Page.count (model w) p :=
  ⟨_,count_R,count_p⟩

/-- Common elliptic curve of a valid input. -/
@[expose] public def Valid.ec {w} (h : Valid w) :=
  @Cubic.ec ℚ _ (curve w) h.1

private def disc (w : Coefficients) := (model w).Δ

public def ap (w : Coefficients) (p : ℕ) : ℤ :=
  (p : ℤ) + (if (p : ℤ) ∣ disc w then 0 else 1) - count w p

private def dt (w : Coefficients) (p : ℕ) : ℤ :=
  if (p : ℤ) ∣ disc w then 0 else p

open Polynomial in
public lemma support (h : Valid w) (p : Nat.Primes) :
    h.ec.degree p = 2 ↔ ¬ (p:ℤ) ∣ (model w).Δ := by
  let := h.1
  change (ec (curve w)).degree p = _ ↔ _
  rw [← Taylor.degree_pointPolynomial _ h.2 (model w) rfl]
  dsimp only [Elliptic.pointPolynomial]
  rw [baseChange, map_Δ, eq_intCast]
  by_cases d : (p:ℤ) ∣ (model w).Δ
  · rw [_root_.ite_eq_right (not_not.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr d))]
    simp only [d,not_true_eq_false,iff_false]
    apply ne_of_lt
    compute_degree!
  · rw [_root_.ite_eq_left (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp d)]
    refine iff_of_true (natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree!) ?_) d
    simp [coeff_one, p.prop.ne_zero]

public lemma ap_p (h : Valid w) (p : Nat.Primes) : ap w p = h.ec.ap p := by
  let := h.1
  have d : p.val ∣ h.ec.conductor ↔ (p:ℤ) ∣ disc w :=
    not_iff_not.mp ((h.ec.degree_two p).symm.trans (support w h p))
  refine Eq.trans ?_ (congrFun (Taylor.trace_poly _ h.2 (model w) rfl) p)
  change _ = h.ec.page.traceFromCount _ _
  rw [Taylor.Page.traceFromCount, EC.page_N, ap, count_p]
  simp only [d]

private lemma dt_p (h : Valid w) (p : Nat.Primes) : dt w p = h.ec.detCoeff p := by
  simp [dt, EC.detCoeff, support, disc]

private lemma disc_R : R disc := delta_R

attribute [local fun_prop] disc_R valid_R count_R

public lemma ap_R : R (fun z : Coefficients × ℕ => ap z.1 z.2) := by
  unfold ap
  fun_prop

private lemma dt_R : R (fun z : Coefficients × ℕ => dt z.1 z.2) := by
  unfold dt; fun_prop

attribute [local fun_prop] ap_R dt_R

@[expose] public def an (w : Coefficients) (n : ℕ) :=
  if h : Valid w then h.ec.an n else (0 : ℤ)

private def val (L : List ℤ) (i : ℕ) : ℤ := L[i]?.getD 0

private def ok (w : Coefficients) (n : ℕ) (L : List ℤ) :=
  val L 0 = 0 ∧ val L 1 = 1 ∧
  AllLt (n+1) fun p => AllLt (n+1) fun k => Imp (p.Prime ∧ p*k ≤ n)
    (val L (p*k) = ap w p * val L k -
      (if p ∣ k then dt w p * val L (k/p) else 0))

private lemma list (h : Valid w) (n : ℕ) (y : ℤ) :
    (∃ L, ok w n L ∧ val L n = y) ↔ h.ec.an n = y := by
  constructor
  · rintro ⟨L,⟨h0,h1,test⟩,rfl⟩
    suffices ∀ i ≤ n, h.ec.an i = val L i from this n le_rfl
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases zi : i = 0
      · simp [zi,h0]
      by_cases oi : i = 1
      · simp [oi,h1]
      obtain ⟨q,hq,k,rfl⟩ := Nat.exists_prime_and_dvd oi
      let p : Nat.Primes := ⟨q,hq⟩
      have ks : k < q*k := lt_mul_of_one_lt_left (by contrapose! zi; simp [show k = 0 by omega])
        hq.one_lt
      have ps : q ≤ q*k := Nat.le_of_dvd (by omega) (dvd_mul_right _ _)
      change h.ec.an (p.val*k) = val L (p.val*k)
      rw [h.ec.an_mul p, test p (Nat.lt_succ_iff.mpr (ps.trans hi)) k (by omega) ⟨hq, hi⟩,
        ap_p _ h p, dt_p _ h p, ih k ks (by omega)]
      have : k/p.val ≤ k := Nat.div_le_self ..
      rw [ih (k/p.val) (by omega) (by omega)]
  · rintro rfl
    let L := (List.range (n+2)).map h.ec.an
    have e (i) (hi : i < n+2) : val L i = h.ec.an i := by simp [val,L,hi]
    refine ⟨L,⟨by simp [e],by simp [e],?_⟩,e _ (by omega)⟩
    intro q _ k hk hyp
    obtain ⟨hq,hi⟩ := hyp
    rw [e _ (by omega), e _ (by omega), e _ ((Nat.div_le_self k q).trans_lt (by omega))]
    let p : Nat.Primes := ⟨q,hq⟩
    rw [show q = p.val from rfl, h.ec.an_mul p, ap_p _ h p, dt_p _ h p]

public lemma an_R : R (fun z : Coefficients × ℕ => an z.1 z.2) := by
  apply R.of_graph (p := fun z y => (¬Valid z.1 ∧ y = 0) ∨
      (Valid z.1 ∧ ∃ L, ok z.1 z.2 L ∧ val L z.2 = y))
  · apply RE.or (R.re (by fun_prop))
    apply RE.and (R.re (by fun_prop))
    apply RE.ex; apply R.re
    unfold ok val
    fun_prop
  · rintro ⟨w,n⟩ y
    by_cases h : Valid w
    · simp [an,h,list _ h]
    · simp [an,h,eq_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation
