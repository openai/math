module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PricingAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab
import OAI.NumberTheory.Langlands.Tensor.Support
import OAI.NumberTheory.Langlands.Tensor.Gaussian

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window

/-!
# Sharp shell ratio (8822–27)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements


open MeasureTheory Tensor
open scoped RealInnerProductSpace

namespace Sharp

open ProbabilityTheory

variable (v : Plane)

private lemma support (q : Plane) : suppFun {0,v} q = max 0 ⟪v,q⟫ := by
  rw [suppFun_insert (by simp), suppFun_singleton, inner_zero_right, real_inner_comm v]


lemma width_pos (h : v ≠ 0) : 0 < meanWidth {0,v} := by
  rw [meanWidth_eq,funext (support v)]
  refine mul_pos (by positivity) ?_
  let g := stdGaussian Plane
  let f := innerSL ℝ v
  have hf : Integrable f g := IsGaussian.integrable_dual g f
  refine lt_of_le_of_ne (integral_nonneg (fun _ => le_max_left ..)) fun e => ?_
  have eq : (f : Plane → ℝ) =ᵐ[g] 0 := by
    have nonpos : ∀ᵐ q ∂g, f q ≤ 0 := by
      have w := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_left ..)
        ((integrable_const (0:ℝ)).sup hf)).mp e.symm
      filter_upwards [w] with q hq
      exact (le_max_right _ _).trans hq.le
    have z := (integral_eq_zero_iff_of_nonneg_ae (nonpos.mono fun _ => neg_nonneg.mpr) hf.neg).mp
      (by simp [g,integral_neg,integral_strongDual_stdGaussian])
    filter_upwards [z] with q hq
    exact neg_eq_zero.mp hq
  have : ‖f‖^2 = 0 := by
    rw [← variance_dual_stdGaussian,variance_congr eq]
    simp
  simp [f,h] at this

section
variable {p : ℕ} [Fact p.Prime] {X N : Type} [Finite X] [Nontrivial X] [Nontrivial N]
variable [VerticalSystem] [Pricing]
variable (c : LocalScene p N) (ap : Apt N)
variable (y : X → unitBall (Cp p)) (v u : Plane) (a r : ℝ)

def depth := (slab u a (r*a)).indicator (fun q => max 0 ⟪v,q⟫)

/-- Record at zero and physical test only on open shell of ratio r. -/
def before :=
  c.D.record (0,0) (id : X → X) ⊔ c.test ap 0 (.physical y) (depth v u a r)

/-- Add destination record. -/
def after :=
  before c ap y v u a r ⊔ c.D.record (ap.site v) id

variable {r u a}

/-- Remaining cost is exactly `log(card X / r) × width`,
so strictly positive for a smaller shell and nonzero coordinate.
Both prices are finite. -/
theorem ratio_cost
    (hy : ∀ i j, i ≠ j → ‖(y i : Cp p) - y j‖ = 1)
    (hu : u ≠ 0) (ha : 0 < a) (hr : 1 ≤ r) (le : r ≤ Nat.card X) :
    (before c ap y v u a r).val.price = ↑(Real.log r * meanWidth {0,v}) ∧
    (after c ap y v u a r).val.price = (before c ap y v u a r).val.price +
      ↑(Real.log (Nat.card X / r) * meanWidth {0,v}) := by
  let G : Game p X Unit := ⟨u,a,Nat.card X,fun _ => (),.physical y⟩
  let eq : X ≃ (Unit × Unit) × X := ⟨fun x => (((),()),x),Prod.snd,fun _ => rfl,fun _ => rfl⟩
  have vld : G.Valid :=
    ⟨hu,ha,by change (1:ℝ) < Nat.card X; exact_mod_cast Finite.one_lt_card (α := X),
     .active eq (fun _ => rfl) rfl y (fun i j _ => hy i j) rfl⟩
  have sub : slab u a (r*a) ⊆ G.shell := fun q h =>
    ⟨h.1,h.2.trans_le (mul_le_mul_of_nonneg_right le ha.le)⟩
  let F := depth v u a r
  let J := suppFun ({0,v} : Finset Plane)
  have j (q) : J q = max 0 ⟪v,q⟫ := support v q
  have form : F = (slab u a (r*a)).indicator J := by rw [funext j]; rfl
  have pos q : 0 ≤ F q :=
    Set.indicator_nonneg (fun _ _ => le_max_left ..) _
  have pre : G.Play c ap (before c ap y v u a r) 0 F 0 := by
    have d : IsDepth F := IsDepth.indicator (.of_continuous (by fun_prop)) isOpen_slab
    have i : Integrable (fun q => (F q)⁺) G.μ := by
      simp_rw [posPart_of_nonneg (pos _),form]
      exact (integrableOn_supp_slab hu ha _).integrable.indicator measurableSet_slab
    have off q (h : q ∉ G.shell) : F q = 0 := by
      rw [form,Set.indicator_of_notMem (show q ∉ slab u a (r*a) from fun e => h (sub e))]
    apply ((G.center c ap 0).test 0 le_rfl (fun _ => le_rfl) d i
      (.of_forall fun q h => by rw [off q h,zero_add])).congr
    · simp
    · simp [pos]
    · simp
  have post : G.Play c ap (after c ap y v u a r) J J J := by
    apply (pre.record v).congr
    · simp [j]
    · intro q
      rw [form]
      by_cases h : q ∈ slab u a (r*a)
      · simp [h,j]
      · simp [h,j]
    · simp [j]
  have calcBill (g k d) : G.bill g k d = ∫ q, k q ∂G.μ := by
    have w : G.dwt = 0 := by simp [Game.dwt]
    have n : G.r.weight = 1 := rfl
    have y : G.wt = 0 := by
      rw [Game.wt,w,n,show (Nat.card X : ℝ) = G.M by rfl,div_self (Real.log_pos vld.hM).ne']
      simp
    simp [Game.bill,w,n,y]
  have pay (b : ℝ) (hb : 1 ≤ b) :
      (∫ q in slab u a (b*a), J q ∂Λ Plane) = Real.log b * meanWidth {0,v} := by
    unfold J
    rw [integral_slab_supp hu ha (by nlinarith),mul_div_cancel_right₀ _ ha.ne']
  rw [pre.price vld,post.price vld,calcBill,calcBill]
  rw [form,integral_indicator measurableSet_slab,Game.μ,
    Measure.restrict_restrict measurableSet_slab,Set.inter_eq_self_of_subset_left sub,pay r hr]
  erw [pay (Nat.card X) (hr.trans le)]
  refine ⟨rfl,?_⟩
  rw [Real.log_div (by linarith) (by linarith),← EReal.coe_add,sub_mul,add_sub_cancel]


theorem price_rises
    (hy : ∀ i j, i ≠ j → ‖(y i : Cp p) - y j‖ = 1)
    (hu : u ≠ 0) (ha : 0 < a) (hr : 1 ≤ r) (lt : r < Nat.card X) (hv : v ≠ 0) :
    (before c ap y v u a r).val.price < (after c ap y v u a r).val.price := by
  obtain ⟨h,k⟩ := ratio_cost c ap y v hy hu ha hr lt.le
  rw [k,h,← EReal.coe_add,EReal.coe_lt_coe_iff,lt_add_iff_pos_right]
  exact mul_pos (Real.log_pos ((one_lt_div (by linarith)).mpr lt)) (width_pos v hv)
end

variable (p : ℕ) [Fact p.Prime]
open Polynomial

private lemma fresh {I : Type} [Fintype I] (y : I → unitBall (Cp p)) :
    ∃ z : unitBall (Cp p), ∀ i, ‖(z : Cp p) - y i‖ = 1 := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨0,fun i => (h.false i).elim⟩
  | inr h =>
    let f := (∏ i, (X - C (y i : Cp p))) - C 1
    have hd : 0 < f.natDegree := by
      unfold f
      rw [natDegree_sub_C,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp [Fintype.card_pos_iff,h]
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f (natDegree_pos_iff_degree_pos.mp hd).ne'
    unfold f at hz
    rw [IsRoot.def,eval_sub,eval_C,eval_prod,sub_eq_zero] at hz
    simp only [eval_sub,eval_C,eval_X] at hz
    have hp : ∏ i, ‖z - y i‖ = ∏ _ : I, (1 : ℝ) := by
      rw [← norm_prod,hz,norm_one,Finset.prod_const_one]
    have small : z ∈ unitBall (Cp p) := by
      by_contra hh
      have k i : 1 < ‖z - y i‖ := lt_of_not_ge fun le =>
        hh (by rw [← sub_add_cancel z (y i)]; exact (unitBall (Cp p)).add_mem le (y i).property)
      exact hp.symm.not_lt (Finset.prod_lt_prod₀ (fun _ _ => zero_lt_one) (fun i _ => (k i).le)
        ⟨_,Finset.mem_univ _,k h.some⟩)
    have le i : ‖z - y i‖ ≤ 1 := (unitBall (Cp p)).sub_mem small (y i).property
    have pos i : 0 < ‖z - y i‖ := by
      rw [norm_pos_iff]
      exact Finset.prod_ne_zero_iff.mp (by rw [hz]; simp) i (Finset.mem_univ _)
    refine ⟨⟨z,small⟩,fun i => (le i).eq_or_lt.resolve_right fun hi => ?_⟩
    exact hp.not_lt (Finset.prod_lt_prod₀ (fun j _ => pos j) (fun j _ => le j)
      ⟨_,Finset.mem_univ _,hi⟩)

lemma many (I : Type) [Finite I] :
    ∃ y : I → unitBall (Cp p), ∀ i j, i ≠ j → ‖(y i : Cp p) - y j‖ = 1 := by
  induction I using Finite.induction_empty_option with
  | of_equiv e h =>
    obtain ⟨y,w⟩ := h
    exact ⟨y ∘ e.symm, fun _ _ k => w _ _ (e.symm.injective.ne k)⟩
  | h_empty => exact ⟨0,fun i => nomatch i⟩
  | h_option h =>
    obtain ⟨y,w⟩ := h
    obtain ⟨z,k⟩ := fresh p y
    refine ⟨fun i => i.elim z y,?_⟩
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact k _
    · rw [norm_sub_rev]
      exact k _
    · exact w i j (ne_of_apply_ne some h)

end Sharp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
