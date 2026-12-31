module

public import OAI.NumberTheory.Langlands.AG.Sturdy
public import OAI.NumberTheory.Langlands.AG.Eval
import OAI.NumberTheory.Langlands.AG.RealCoeff.RealCoeffCone
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Row detection criterion

Raw criterion: finitely many valued points detecting extension of framed
integral lines. This suffices for real and support-order detection as well as
finite dimensionality. In applications the points will come from the
components of the special fiber on a normal model.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space
variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}

def ValEnv.center (A : ValEnv k) (x : X A.R) : X.Pt :=
  point x ⟨IsLocalRing.maximalIdeal _, inferInstance⟩

lemma VDiv.Effective.center (ht : t.Regular)
    (A : ValEnv k) (x : X A.R) (hx : t.val x ≠ 0)
    {a : VDiv t} (ha : a.Effective) :
    A.center x ∈ a.supp ↔ 0 < eval A x hx a := by
  have h := ha.eval_nonneg A hx
  obtain ⟨L,rfl,s,hs⟩ := ha
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.line.val x
  rw [lt_iff_le_and_ne, and_iff_right h,hs.supp ht,QC.Sec.zeroSet_eq,Set.mem_compl_iff,
    ValEnv.center,QC.Sec.point_mem_nonvanishing_frame (L := L.line.val) s e,not_not]
  change ¬ IsUnit (e.coeff (s.eval x)) ↔ 0 ≠ L.height A x hx
  rw [hs.height A hx e, Ne,eq_comm, A.val_eq_zero_iff (hs.coeff_ne A hx e)]

lemma VDivR.Eff.center (ht : t.Regular)
    (A : ValEnv k) (x : X A.R) (hx : t.val x ≠ 0)
    {d : VDivR t} (hd : Eff d) :
    A.center x ∈ supp d ↔ 0 < eval A x hx d := by
  obtain ⟨n,hn,a,ha,e⟩ := hd
  rw [supp_eq ht ha hn e,ha.center ht A x hx, ←eval_of, ← e, map_nsmul,nsmul_eq_mul,
    mul_pos_iff_of_pos_left (by positivity)]

namespace Parameter

/-- Normalized contact -/
structure Touch (t : Parameter G) where
  A : ValEnv k
  x : X A.R
  hx : t.val x ≠ 0
  norm : A.val (A.ι (t.val x)) = 1

namespace Touch
variable (a : Touch t)

def val : VDiv t →+ ℝ := VDiv.eval a.A a.x a.hx
def eval : VDivR t →ₗ[ℝ] ℝ := VDivR.eval a.A a.x a.hx
def center : X.Pt := a.A.center a.x

@[simp] lemma eval_of (d) : a.eval (RealCoeff.of d) = a.val d := VDivR.eval_of ..
@[simp] lemma eval_scalar : a.eval (VDivR.scalar t) = 1 :=
  (VDivR.eval_scalar ..).trans a.norm

lemma val_nonneg {d : VDiv t} (hd : d.Effective) : 0 ≤ a.val d :=
  hd.eval_nonneg ..

lemma eval_nonneg {d : VDivR t} (hd : VDivR.Effective d) : 0 ≤ a.eval d :=
  hd.eval_nonneg ..

lemma center_mem (ht : t.Regular) {d : VDivR t} (hd : VDivR.Eff d) :
    a.center ∈ VDivR.supp d ↔ 0 < a.eval d :=
  hd.center ht ..

end Touch

/-- Finite row criterion -/
structure Rows (t : Parameter G) where
  ι : Type
  [fin : Finite ι]
  row : ι → Touch t
  rational (i) (d) : ∃ q : ℚ, (q : ℝ) = (row i).val d
  detect (d : VDiv t) : (∀ i, 0 ≤ (row i).val d) → d.Effective

attribute [instance] Rows.fin

namespace Rows

variable (R : Rows t) {d e : VDivR t}

def val (i : R.ι) : VDivR t →ₗ[ℝ] ℝ := (R.row i).eval

@[simp] lemma val_scalar (i) : R.val i (VDivR.scalar t) = 1 := (R.row i).eval_scalar

lemma rational_val (i) (hd : RealCoeff.Rational d) : ∃ q : ℚ, (q : ℝ) = R.val i d := by
  obtain ⟨n,hn,a,e⟩ := hd
  obtain ⟨q,hq⟩ := R.rational i a
  refine ⟨q/n,?_⟩
  rw [Rat.cast_div,hq,Rat.cast_natCast, div_eq_iff (by positivity), mul_comm,
    ← Touch.eval_of, ← e,map_nsmul,nsmul_eq_mul]
  rfl

lemma nonneg (hd : VDivR.Effective d) (i) : 0 ≤ R.val i d := (R.row i).eval_nonneg hd

lemma eff (hd : RealCoeff.Rational d) (h : ∀ i, 0 ≤ R.val i d) : VDivR.Eff d := by
  obtain ⟨n,hn,a,e⟩ := hd
  exact ⟨n,hn,a,R.detect _ (fun i => by
    rw [← Touch.eval_of, ← e,map_nsmul]
    exact nsmul_nonneg (h i) _),e⟩

private lemma multiple {ι : Type} [Finite ι] (x y : ι → ℝ) (hy : 0 ≤ y)
    (h : ∀ i, 0 < x i → 0 < y i) :
    ∃ n : ℕ, ∀ i, x i ≤ n • y i := by
  have g (i) : ∃ n : ℕ, x i ≤ n • y i := by
    rcases le_or_gt (x i) 0 with a|a
    · exact ⟨0,by simpa using a⟩
    obtain ⟨n,b⟩ := exists_nat_ge (x i / y i)
    exact ⟨n,by rwa [nsmul_eq_mul, ← div_le_iff₀ (h i a)]⟩
  choose n hn using g
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
  exact ⟨m,fun i => (hn i).trans (nsmul_le_nsmul_left (hy i) (hm ⟨i,rfl⟩))⟩

include R

lemma dom (ht : t.Regular) (hd : VDivR.Eff d) (he : VDivR.Eff e) :
    VDivR.supp d ⊆ VDivR.supp e ↔ ∃ n : ℕ, VDivR.Eff (n • e - d) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := multiple (R.val · d) (R.val · e) (R.nonneg he.effective)
      (fun i hi => ((R.row i).center_mem ht he).mp (h (((R.row i).center_mem ht hd).mpr hi)))
    refine ⟨n,R.eff ((RealCoeff.rationalSubmodule.smul_of_tower_mem n he.rational).sub
      hd.rational) ?_⟩
    intro i
    rw [map_sub,map_nsmul,sub_nonneg]
    exact hn i
  · rintro ⟨n,h⟩
    have u := h.supp_add hd ht
    rw [sub_add_cancel] at u
    refine Set.Subset.trans (u ▸ Set.subset_union_right : VDivR.supp d ⊆ VDivR.supp (n • e)) ?_
    rcases n.eq_zero_or_pos with rfl|i
    · rw [zero_smul,VDivR.supp_zero ht]
      exact Set.empty_subset _
    rw [he.supp_nsmul ht i]

lemma bounded (hd : RealCoeff.Rational d) :
    ∃ n : ℕ, VDivR.Eff (n • VDivR.scalar t - d) := by
  have hs := VDivR.eff_scalar t
  obtain ⟨n,hn⟩ := multiple (R.val · d) (R.val · (VDivR.scalar t))
    (R.nonneg hs.effective) (fun i _ => by rw [R.val_scalar]; exact one_pos)
  refine ⟨n,R.eff ((RealCoeff.rationalSubmodule.smul_of_tower_mem n hs.rational).sub hd) ?_⟩
  intro i
  rw [map_sub,map_nsmul,sub_nonneg]
  exact hn i

lemma rat_zero (ht : t.Good) (hd : RealCoeff.Rational d)
    (h : ∀ i, R.val i d = 0) : d = 0 := by
  have a := R.eff hd (fun i => (h i).ge)
  have b := R.eff hd.neg (fun i => by simp [h])
  apply a.of_empty ht
  have u := a.supp_add b ht.toRegular
  rw [add_neg_cancel, VDivR.supp_zero ht.toRegular] at u
  exact Set.subset_empty_iff.mp (by rw [u]; exact Set.subset_union_left)

open Classical in
lemma basis (ht : t.Good) :
    ∃ s : Finset R.ι, ∃ b : s → VDivR t,
      (∀ j, RealCoeff.Rational (b j)) ∧
      (∀ i j : s, R.val i (b j) = if i = j then 1 else 0) ∧
      ∀ x, ∑ i : s, R.val i x • b i = x := by
  let := Fintype.ofFinite R.ι
  let P (s : Finset R.ι) :=
    ∀ x, RealCoeff.Rational x → (∀ i ∈ s, R.val i x = 0) → x = 0
  obtain ⟨s,hp,min⟩ := (measure (Finset.card (α := R.ι))).wf.has_min
    {s | P s} ⟨Finset.univ,fun _ h g => R.rat_zero ht h fun i => g i (by simp)⟩
  change P s at hp
  have cell (j : s) : ∃ y, RealCoeff.Rational y ∧
      ∀ i : s, R.val i y = if i = j then 1 else 0 := by
    have e : ¬ P (s.erase j.val) :=
      fun h => min _ h (Finset.card_erase_lt_of_mem j.property)
    unfold P at e
    push Not at e
    obtain ⟨x,hx,g,ne⟩ := e
    obtain ⟨q,hq⟩ := R.rational_val j hx
    refine ⟨_,hx.smul q⁻¹,fun i => ?_⟩
    by_cases he : i = j
    · have hz : R.val j x ≠ 0 := by
        intro z
        apply ne
        refine hp x hx fun k hk => ?_
        rcases eq_or_ne k j.val with rfl|u
        · exact z
        exact g k (by simp [u,hk])
      rw [ite_eq_left he,he, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv,hq,map_smul]
      exact inv_mul_cancel₀ hz
    · rw [ite_eq_right he,(R.val i).map_smul_of_tower,g i,smul_zero]
      exact Finset.mem_erase.mpr ⟨Subtype.coe_injective.ne he,i.property⟩
  choose b hb hv using cell
  refine ⟨s,b,hb,fun i j => hv j i,?_⟩
  intro x
  induction x using RealCoeff.inductionOn
  case add x y h g => simp only [map_add,add_smul,Finset.sum_add_distrib,h,g]
  case smul r x h => simp only [map_smul,smul_eq_mul,mul_smul,← Finset.smul_sum,h]
  case of' x =>
    rw [← sub_eq_zero]
    refine hp _ (RealCoeff.Rational.sub ?_ (RealCoeff.rational_of _)) ?_
    · apply RealCoeff.rationalSubmodule.sum_mem
      intro i _
      obtain ⟨q,hq⟩ := R.rational_val i (RealCoeff.rational_of x)
      rw [← hq,Rat.cast_smul_eq_qsmul]
      exact (hb i).smul q
    · intro j hj
      obtain ⟨i,rfl⟩ : ∃ i : s, i.val = j := ⟨⟨_,hj⟩,rfl⟩
      simp [map_sum,hv]

lemma effective (h : ∀ i, 0 ≤ R.val i d) : VDivR.Effective d :=
  RealCoeff.generated_nn R.val (fun i _ => R.rational_val i) _
    (fun _ g hd => (R.eff hd g).effective) (fun _ _ => .add) (fun _ _ r u => u.smul r) h

lemma ext (ht : t.Good) (h : ∀ i, R.val i d = R.val i e) : d = e := by
  obtain ⟨s,b,_,_,k⟩ := R.basis ht
  rw [← k d]
  simpa only [h] using k e

lemma salient (ht : t.Good) (hd : VDivR.Effective d) (hn : VDivR.Effective (-d)) :
    d = 0 :=
  R.ext ht (fun i => by
    have := R.nonneg hn i
    rw [map_neg,neg_nonneg] at this
    rw [map_zero]
    exact this.antisymm (R.nonneg hd i))

end Rows
end Parameter
end OAI.NumberTheory.Langlands.AG
