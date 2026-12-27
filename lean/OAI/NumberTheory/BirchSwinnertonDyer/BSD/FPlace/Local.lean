module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Radix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Digits at the coefficient place

Given a finite place v (ideal λ), choose π generating λ^h for fixed h>0.
We construct

* digit reduction on local integers;
* elements of E integral outside λ with any prescribed valuation at v;
* an extension across completion of an embedding of E into an extension
  of a p-adic field (for some v).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology NumberField
open Function Set

namespace BSD.FPlace

open P7

variable {E : Type} [Field E] [NumberField E] [Places E] (v : FPlace E)

lemma existsBase :
    ∃ b : 𝓞 E, ∃ h : ℕ, 0 < h ∧ Ideal.span {b} = v.asIdeal ^ h := by
  let I : nonZeroDivisors (Ideal (𝓞 E)) :=
    ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.toPrime.ne_bot⟩
  let h := orderOf (ClassGroup.mk0 I)
  have : Submodule.IsPrincipal (v.asIdeal ^ h) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ h).property).mp
    change ClassGroup.mk0 (I^h) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  exact ⟨_, h, orderOf_pos _, Ideal.span_singleton_generator _⟩

/-- A digit base at v; the word alphabet size is a fixed power of
the residue cardinality. -/
@[instance_reducible]
def rad : Radix where
  E := E
  π := v.existsBase.choose
  ne := by
    obtain ⟨h,_,e⟩ := v.existsBase.choose_spec
    rw [Ne, ← Ideal.span_singleton_eq_bot,e]
    exact pow_ne_zero h v.toPrime.ne_bot
  pp := by
    obtain ⟨h,hp,e⟩ := v.existsBase.choose_spec
    rw [e, map_pow, ← v.q_eq, ← v.card_localRes]
    let := Fintype.ofFinite (LocalRes v.Completion)
    rw [Nat.card_eq_fintype_card]
    exact (FiniteField.isPrimePow_card _).pow hp.ne'

lemma base_span :
    ∃ h : ℕ, 0 < h ∧ Ideal.span {(v.rad.π : 𝓞 E)} = v.asIdeal ^ h :=
  v.existsBase.choose_spec

/-- Image of the digit base in the local integers. -/
def base := v.intMap v.rad.π

lemma base_ne : v.base ≠ 0 := fun h => v.rad.ne (v.intMap_injective (h.trans (map_zero _).symm))

open IsLocalRing

private lemma span_base_local {k : ℕ} (e : Ideal.span {(v.rad.π : 𝓞 E)} = v.asIdeal ^ k) :
    Ideal.span {v.base} = maximalIdeal (LocalInt v.Completion) ^ k := by
  rw [← v.map_asIdeal, ← Ideal.map_pow, ← e, Ideal.map_span, image_singleton]
  rfl

lemma norm_base : ‖v.base‖ < 1 := by
  obtain ⟨k,p,e⟩ := v.base_span
  rw [← LocalInt.mem_maximalIdeal_iff]
  refine Ideal.pow_le_self p.ne' ?_
  rw [← v.span_base_local e]
  exact Ideal.mem_span_singleton_self _

lemma root_decay : Tendsto (fun m : ℕ => ‖v.base ^ m‖) atTop (𝓝 0) := by
  simp only [norm_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) v.norm_base

lemma base_dvd (m : ℕ) (x : 𝓞 E) :
    v.base ^ m ∣ v.intMap x ↔ v.rad.π ^ m ∣ x := by
  obtain ⟨k,_,e⟩ := v.base_span
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow,
    v.span_base_local e, e, ← pow_mul, ← pow_mul, v.intMap_mem_pow]

lemma exists_digit_reduction (m : ℕ) :
    ∃ d : LocalInt v.Completion →+* v.rad.W m,
      (∀ x : 𝓞 E, d (v.intMap x) = v.rad.wd _ x) ∧
      (∀ y, d y = 0 ↔ v.base ^ m ∣ y) := by
  let I := Ideal.span {v.base ^ m}
  let f := Ideal.Quotient.mk I
  let g := f.comp v.intMap
  have hg : Surjective g := v.intMap_quotient_surjective (by
    exact mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero m v.base_ne))
  have h (x : 𝓞 E) : g x = 0 ↔ v.rad.wd m x = 0 := by
    rw [show g x = Ideal.Quotient.mk I (v.intMap x) from rfl,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, base_dvd, v.rad.wd_eq_zero]
  let d := g.liftOfRightInverse _ hg.hasRightInverse.choose_spec ⟨v.rad.wd m,
    fun x hx => (h x).mp hx⟩
  have eq (x) : d (g x) = v.rad.wd m x := by
    exact RingHom.liftOfRightInverse_comp_apply ..
  refine ⟨d.comp f, eq, fun y => ?_⟩
  obtain ⟨x,hx⟩ := hg (f y)
  rw [RingHom.comp_apply, ← hx, eq, ← h, hx]
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

/-- Digit reduction at the completion. -/
def locWord (m : ℕ) := (v.exists_digit_reduction m).choose

lemma locWord_int (m : ℕ) (x : 𝓞 E) : v.locWord m (v.intMap x) = v.rad.wd _ x :=
  (v.exists_digit_reduction m).choose_spec.1 _

lemma locWord_base (m : ℕ) : v.locWord m v.base = v.rad.t m :=
  v.locWord_int _ _

lemma locWord_zero {m : ℕ} {x} : v.locWord m x = 0 ↔ v.base ^ m ∣ x :=
  (v.exists_digit_reduction m).choose_spec.2 _

lemma locWord_eq {m : ℕ} {x y} :
    v.locWord m x = v.locWord m y ↔ v.base ^ m ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, locWord_zero]

lemma locally_locWord (m : ℕ) : IsLocallyConstant (v.locWord m) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have : 0 < ‖v.base ^ m‖ := norm_pos_iff.mpr (pow_ne_zero m v.base_ne)
  refine ⟨Metric.ball x ‖v.base ^ m‖, Metric.isOpen_ball, Metric.mem_ball_self this, ?_⟩
  intro y hy
  rw [locWord_eq, LocalInt.dvd_iff, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le

lemma red_locWord {m s : ℕ} (h : s ≤ m) (x) :
    v.rad.red h (v.locWord m x) = v.locWord s x := by
  let : TopologicalSpace (v.rad.W s) := ⊥
  have : DiscreteTopology (v.rad.W s) := ⟨rfl⟩
  refine v.denseRange_intMap.induction_on x
    (isClosed_eq ((v.locally_locWord m).comp _).continuous (v.locally_locWord s).continuous) ?_
  intro x
  rw [locWord_int, v.rad.red_wd, locWord_int]

lemma eventually_locWord_two :
    ∀ᶠ m : ℕ in atTop, (-1 : v.rad.W m) ≠ 1 := by
  have : (-1 : LocalInt v.Completion) - 1 ≠ 0 := by norm_num
  filter_upwards [v.root_decay.eventually (gt_mem_nhds (norm_pos_iff.mpr this))] with m hm
  have : v.locWord m (-1) ≠ v.locWord m 1 := by
    rw [Ne, locWord_eq, LocalInt.dvd_iff]
    exact hm.not_ge
  rwa [map_neg, map_one] at this

/-- Choose an element of E integral outside v, of given valuation.
Integrality outside v used here via a product condition. -/
lemma exists_scale (z : v.Completion) (hz : z ≠ 0) :
    ∃ t : E, ‖algebraMap E v.Completion t‖ = ‖z‖ ∧
      ∀ x : 𝓞 E, ‖algebraMap E v.Completion (t * x)‖ ≤ 1 →
        ∃ y : 𝓞 E, (y:E) = t * x := by
  obtain ⟨m,hm⟩ := ((v.root_decay.mul tendsto_const_nhds).eventually
    (gt_mem_nhds (by simp : (0:ℝ) * ‖z‖ < 1))).exists
  let u : 𝓞 E := v.rad.π ^ m
  have eu : v.intMap u = v.base ^ m := map_pow ..
  let i := algebraMap E v.Completion
  have hu : (u:E) ≠ 0 := by exact_mod_cast pow_ne_zero m v.rad.ne
  have hp : 0 < ‖i u‖ := norm_pos_iff.mpr ((map_ne_zero _).mpr hu)
  let target : LocalInt v.Completion :=
    ⟨i u * z, show ‖i u * z‖ ≤ 1 by rw [norm_mul]; rw [← eu] at hm; exact hm.le⟩
  have ht : 0 < ‖i u * z‖ := by rw [norm_mul]; exact mul_pos hp (norm_pos_iff.mpr hz)
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp v.denseRange_intMap target ‖i u * z‖ ht
  rw [dist_comm] at ha
  refine ⟨a / u, ?_, ?_⟩
  · have e : ‖i a‖ = ‖i u * z‖ := LocalFld.norm_eq_of_close _ ha
    change ‖i _‖ = _
    rw [map_div₀, norm_div, e, norm_mul, mul_div_cancel_left₀ _ hp.ne']
  · intro x
    rw [div_mul_eq_mul_div, show (a:E)*x = ((a*x:𝓞 E):E) by rfl]
    generalize a*x = b
    rw [map_div₀, norm_div, div_le_one hp]
    intro h
    have d : u ∣ b := (v.base_dvd m _).mp <| by
      rw [← eu, LocalInt.dvd_iff]
      exact h
    obtain ⟨y,rfl⟩ := d
    exact ⟨y,(mul_div_cancel_left₀ _ hu).symm⟩

private lemma factor_product {I F : Type} [Finite I] [Field F] [Algebra F ℂ]
    {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra F (K i)]
    (f : (∀ i, K i) →ₐ[F] ℂ) :
    ∃ i : I, ∃ g : K i →ₐ[F] ℂ, ∀ x, f x = g (x i) := by
  classical
  let := Fintype.ofFinite I
  have h : ∑ i : I, f (Pi.single i ((1 : ∀ i, K i) i)) ≠ 0 := by
    rw [← map_sum, Finset.univ_sum_single (1 : ∀ i, K i), map_one]
    exact one_ne_zero
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  let g (x : K i) := f (Pi.single i x)
  have fg (x) : g (x i) = f x := by
    apply mul_left_cancel₀ hi
    rw [show g _ = _ from rfl, ← map_mul, ← map_mul]
    congr 1
    ext j
    by_cases e : j=i
    · subst j; simp
    · simp [e]
  let u := Pi.evalAlgHom F K i
  have fg' (x) : g (u x) = f x := fg x
  have hu : Surjective u := fun x => ⟨Pi.single i x, by simp [u]⟩
  refine ⟨i, {
    toFun := g
    map_zero' := by rw [← map_zero u, fg', map_zero]
    map_one' := by rw [← map_one u, fg', map_one]
    map_add' := ?_
    map_mul' := ?_
    commutes' := fun x => by rw [← u.commutes, fg', f.commutes]
  }, fun x => (fg x).symm⟩ <;> rintro x y <;> obtain ⟨x,rfl⟩ := hu x <;> obtain ⟨y,rfl⟩ := hu y
  · rw [← map_mul, fg', fg', fg', map_mul]
  · rw [← map_add, fg', fg', fg', map_add]

open scoped TensorProduct

lemma factors_completion (p : FPlace ℚ) [Algebra p.Completion ℂ] (i : E →+* ℂ) :
    ∃ (v : FPlace E) (_ : NormedAlgebra p.Completion v.Completion)
      (j : v.Completion →ₐ[p.Completion] ℂ),
      FiniteDimensional p.Completion v.Completion ∧
      (∀ x, j (algebraMap E _ x) = i x) := by
  let I := {v : FPlace E // v.below ℚ = p}
  let w (a : I) := a.val
  let (a : I) := (w a).completionAlg a.property
  have t (a : I) : p.IsCompletionTower (w a) := isCompletionTower _ _
  let e := tensorEquiv w t Subtype.val_injective (fun v h => ⟨⟨v,h⟩,rfl⟩)
  let f := Algebra.TensorProduct.lift (Algebra.ofId p.Completion ℂ) i.toRatAlgHom
    (fun _ _ => Commute.all ..)
  obtain ⟨a,g,h⟩ := factor_product (f.comp e.symm.toAlgHom)
  refine ⟨w a, inferInstance, g, (t a).finiteDimensional, fun x => ?_⟩
  specialize h (e (1 ⊗ₜ[ℚ] x))
  change f (e.symm (e _)) = _ at h
  rw [e.symm_apply_apply] at h
  unfold f e at h
  rw [Algebra.TensorProduct.lift_tmul, tensorEquiv_tmul, map_one, one_mul, map_one, one_mul] at h
  exact h.symm

end BSD.FPlace

end OAI.NumberTheory.BirchSwinnertonDyer
