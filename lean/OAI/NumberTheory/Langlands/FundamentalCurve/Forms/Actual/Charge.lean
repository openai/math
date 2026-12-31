module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Cost
public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price
public import Mathlib.LinearAlgebra.Quotient.Basic
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Unit

/-!
# Picard charges

Class modulo principals of a generated-line term. We use as an additive relation;
no extension to non-generated classes needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open CategoryTheory AG Space

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}
  {X : Space k} {L : QC.Line X} {x : X R}

open Trop

abbrev Classes (R : CommAlgCat.{0} k) := Trop k R ⧸ principals k R

abbrev cl {R : CommAlgCat.{0} k} : Trop k R →ₗ[ℚ] Classes R := (principals k R).mkQ

lemma cl_prin (u : Rˣ) : cl (prin k u) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (prin_mem_principals k u)

def priceL (a : Price k R) : Classes R →ₗ[ℚ] ℝ :=
  (principals k R).liftQ a.toLinearMap (fun _ h => LinearMap.mem_ker.mpr (a.eq_zero h))

@[simp] lemma priceL_cl (a : Price k R) (D : Trop k R) : priceL a (cl D) = a D := rfl

lemma cost_price_nonneg (h : ManyUnits k R) (a : Price k R) (e : L.Frame x)
    {ι : Type*} [Finite ι] {s : ι → L.sheaf.Sec} (hs : QC.Generates s) :
    0 ≤ a (cost e hs) := by
  cases nonempty_fintype ι
  let r := (Fintype.equivFin ι).symm
  obtain ⟨c, hc⟩ := (h _ (vec e s ∘ r)
    (by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact span_vec e hs)).nonempty
  change IsUnit (∑ i, c ^ i.val • vec e s (r i)) at hc
  rw [← a.prin_eq hc.unit]
  apply a.mono
  apply le_of_exp
  intro v
  rw [exp_eval_prin, hc.unit_spec]
  apply v.val.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul]
  exact (mul_le_mul' (v.val_algebraMap_le _) (cost_coord_le ..)).trans (one_mul _).le

/-- A charge for a generated Picard class. The frame is at a fixed point over R. -/
inductive Charge (x : X R) : Pic X → Classes R → Prop
  | pay {L : QC.Line X} {ι : Type} [Finite ι] (e : L.Frame x) {s : ι → L.sheaf.Sec}
      (hs : QC.Generates s) : Charge x L.cls (cl (cost e hs))

namespace Charge

variable {c d : Pic X} {D E : Classes R}

lemma unique [ProperTest k] (hp : Proper (toPt X)) (h : Charge x c D) (i : Charge x d E)
    (he : c = d) : D = E := by
  cases h with | pay e hs =>
  cases i with | pay e' ht =>
  obtain ⟨f⟩ := (QC.Line.cls_eq_iff ..).mp he
  rw [← cost_transport e hs f, cost_eq hp _ _ ht,
    ← e'.scale_ratio (e.transport f), cost_scale, map_add, cl_prin, zero_add]

lemma price_nonneg (h : Charge x c D) (hR : ManyUnits k R) (a : Price k R) : 0 ≤ priceL a D := by
  cases h
  exact cost_price_nonneg hR a ..

lemma zero (x : X R) : Charge x 0 0 := by
  simpa only [QC.Line.cls_one, cost_one, map_zero] using pay (.one x) (oneGen X)

lemma add (h : Charge x c D) (i : Charge x d E) : Charge x (c + d) (D + E) := by
  cases h with | pay e hs =>
  cases i with | pay e' ht =>
  rw [← QC.Line.cls_mul, ← map_add, ← cost_mul]
  exact pay ..

lemma nsmul (h : Charge x c D) (n : ℕ) : Charge x (n • c) (n • D) := by
  induction n with
  | zero => simp only [zero_smul]; exact zero _
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact add ih h

lemma pull {Y : Space k} (f : Y ⟶ X) (y : Y R) (h : Charge (f.app y) c D) :
    Charge y (Pic.pull f c) D := by
  cases h with | pay e hs =>
  rw [Pic.pull_cls, ← cost_pull f]
  exact pay ..

open Filter

/-- Comparison: a generated-line price is dominated by a multiple of an ample-line
price. Uniform over points, rings with many units and prices. -/
lemma ample_bound [ProperTest k] [AmpleAPI] (hp : Proper (toPt X))
    (ha : Ample L) (M : QC.Line X) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : CommAlgCat.{0} k}, ManyUnits k R → ∀ (a : Price k R)
      {x : X R} {D E}, Charge x L.cls D → Charge x M.cls E →
      priceL a E ≤ C * priceL a D := by
  have fin (N : QC.Line X) : N.sheaf.IsFinite := fun {_} y => (N.isLine y).finite
  obtain ⟨n, hg, hn⟩ :=
    ((ha.eventually_generated (fin M.dual)).and (eventually_gt_atTop 0)).exists
  lift n to ℕ using hn.le
  let N := M.dual.mul (L.pow n)
  change N.sheaf.Generated at hg
  have := ha.isScheme
  have := ha.compact
  obtain ⟨m, s, hs⟩ := hg.finite (fin N)
  refine ⟨n, by exact_mod_cast hn, ?_⟩
  intro R hR a x D E hD hE
  obtain ⟨e⟩ := nonempty_frame (L := N) (x := x) hR.isFlatRing
  have he : M.cls + N.cls = n • L.cls := by simp [N]
  have eq := (hE.add (pay e hs)).unique hp (hD.nsmul n) he
  have eq' := congrArg (priceL a) eq
  rw [map_add, map_nsmul, nsmul_eq_mul] at eq'
  rw [← eq']
  exact le_add_of_nonneg_right ((pay e hs).price_nonneg hR a)

end Charge

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
