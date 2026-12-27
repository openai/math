module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeType.TimeHaar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Inert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mass

/-!
# Width and finite projection costs

Average a profile by right-translates along an upper ramification group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory
open scoped ENNReal

namespace BSD.P3.Timepiece.Escapement
open P2
variable {p : Nat.Primes}

open TimeType (haarProb)
open Common

instance : SecondCountableTopology (inert p) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance (u : ℝ) : SecondCountableTopology (inert.upper p u) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

private lemma ok {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Prof.int (f : Prof p) : Integrable f (haarProb _) := ok f.continuous

/-- Haar mass of a profile. -/
def wd : Prof p →ₗ[ℝ] ℝ where
  toFun f := ∫ σ, f σ ∂haarProb _
  map_add' f g := integral_add f.int g.int
  map_smul' c f := integral_const_mul c f

lemma wd_apply (f : Prof p) : wd f = ∫ σ, f σ ∂haarProb _ := rfl

lemma wd_nonneg {f : Prof p} (h : 0 ≤ f) : 0 ≤ wd f :=
  integral_nonneg h

lemma wd_mono {f g : Prof p} (h : f ≤ g) : wd f ≤ wd g := by
  rw [← sub_nonneg, ← map_sub]
  exact wd_nonneg <| sub_nonneg.mpr h

@[simp] lemma wd_const (a : ℝ) : wd (LocallyConstant.const (inert p) a) = a := by
  simp [wd_apply]

lemma wd_pos {f : Prof p} (h : 0 < f) : 0 < wd f := by
  obtain ⟨σ,hσ⟩ : ∃ σ, f σ ≠ 0 := by
    by_contra! H
    exact h.ne' (DFunLike.ext _ _ H)
  exact integral_pos_of_integrable_nonneg_nonzero f.continuous f.int h.le hσ

lemma wd_eq_zero {f : Prof p} (h : 0 ≤ f) : wd f = 0 ↔ f = 0 :=
  ⟨fun h0 => by_contra fun e => (wd_pos (h.lt_of_ne (Ne.symm e))).ne' h0, by rintro rfl; simp⟩

lemma wd_pair_ext {f g : Prof p} (h : ∀ k, wd (f*k) = wd (g*k)) : f = g := by
  have nn : 0 ≤ (f-g)*(f-g) := fun _ => mul_self_nonneg _
  have hh : wd ((f-g)*(f-g)) = 0 := by rw [sub_mul, map_sub, h, sub_self]
  ext
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (DFunLike.congr_fun ((wd_eq_zero nn).mp hh) _))

private lemma avg_ok (u : ℝ) (f : Prof p) (σ : inert p) :
    Integrable (fun h : inert.upper p u => f (σ * h.val)) (haarProb _) :=
  ok <| f.continuous.comp (continuous_const.mul continuous_subtype_val)

private lemma resolved_avg_aux (u : ℝ) {f : Prof p} {F : Level} (h : resolved F f) :
    resolved F (fun σ => ∫ g : inert.upper p u, f (σ * g.val) ∂haarProb _) :=
  fun σ τ e => integral_congr_ae (ae_of_all _ fun _ => h _ _ (by rw [map_mul,map_mul,e]))

/-- Right-averaging along upper ramification subgroup. -/
def avg (u : ℝ) : Prof p →ₗ[ℝ] Prof p where
  toFun f := ⟨fun σ => ∫ h : inert.upper p u, f (σ * h.val) ∂haarProb _, by
    obtain ⟨_,hf⟩ := (eventually_resolved f).exists
    exact (resolved_avg_aux u hf).isLocallyConstant⟩
  map_add' f g := by exact DFunLike.ext _ _ fun σ => integral_add (avg_ok u f σ) (avg_ok u g σ)
  map_smul' a f := DFunLike.ext _ _ fun σ =>
    integral_const_mul a (fun h : inert.upper p u => f (σ * h.val))

lemma avg_apply (u : ℝ) (f : Prof p) (σ : inert p) :
    avg u f σ = ∫ h : inert.upper p u, f (σ * h.val) ∂haarProb _ := rfl

lemma resolved.avg (u : ℝ) {f : Prof p} {F : Level} (h : resolved F f) :
    resolved F (avg u f) := resolved_avg_aux u h

lemma avg_nonneg (u : ℝ) {f : Prof p} (h : 0 ≤ f) : 0 ≤ avg u f :=
  fun _ => integral_nonneg (fun _ => h _)

lemma avg_pos (u : ℝ) {f : Prof p} (h : 0 ≤ f) {σ : inert p} (hσ : 0 < f σ) :
    0 < avg u f σ :=
  integral_pos_of_integrable_nonneg_nonzero
    (f.continuous.comp (continuous_const.mul continuous_subtype_val)) (avg_ok u f σ)
    (fun _ => h _) (x := 1) (by simpa using hσ.ne')

lemma avg_mul_of_mem (u : ℝ) (f : Prof p) (σ : inert p) {τ : inert p}
    (h : τ ∈ inert.upper p u) : avg u f (σ*τ) = avg u f σ := by
  simpa only [avg_apply, mul_assoc] using! integral_mul_left_eq_self (μ := haarProb _)
    (fun g : inert.upper p u => f (σ * g.val)) ⟨τ,h⟩

@[simp] lemma wd_avg (u : ℝ) (f : Prof p) : wd (avg u f) = wd f := by
  simp only [wd_apply, avg_apply]
  rw [integral_integral_swap]
  · simp_rw [integral_mul_right_eq_self f]
    simp
  · exact ok (f.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))

lemma avg_nonpos {u : ℝ} (hu : u ≤ 0) (f : Prof p) (σ : inert p) :
    avg u f σ = wd f := by
  rw [← wd_avg u f, wd_apply]
  have eq (τ : inert p) : avg u f τ = avg u f σ := by
    simpa using avg_mul_of_mem u f σ (τ := σ⁻¹ * τ)
      (by rw [inert.upper_nonpos hu]; exact trivial)
  conv_rhs => enter [2, τ]; rw [eq τ]
  simp

lemma avg_mul_avg (u : ℝ) (f g : Prof p) :
    avg u (f * avg u g) = avg u f * avg u g := by
  ext σ
  change _ = avg u f σ * _
  rw [avg_apply, avg_apply u f, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  exact congrArg (_ * ·) (avg_mul_of_mem u g σ h.2)

lemma wd_avg_mul (u : ℝ) (f g : Prof p) : wd (avg u f * g) = wd (f * avg u g) := by
  rw [mul_comm, ← wd_avg u (g * _), ← wd_avg u (f * _), avg_mul_avg, avg_mul_avg, mul_comm]

lemma avg_eq_self (u : ℝ) (f : Prof p)
    (h : ∀ σ τ : inert p, τ ∈ inert.upper p u → f (σ*τ) = f σ) :
    avg u f = f := by
  ext σ
  rw [avg_apply]
  conv_lhs => enter [2,t]; rw [h σ _ t.2]
  simp

lemma avg_avg (u v : ℝ) (f : Prof p) : avg u (avg v f) = avg (min u v) f := by
  have right {u v : ℝ} (h : v ≤ u) (f : Prof p) : avg u (avg v f) = avg v f :=
    avg_eq_self u _ fun σ _ hτ => avg_mul_of_mem v f σ (inert.upper_anti p h hτ)
  rcases le_total v u with h|h
  · rw [min_eq_right h, right h]
  · rw [min_eq_left h]
    apply wd_pair_ext
    intro k
    rw [wd_avg_mul, wd_avg_mul, right h, wd_avg_mul]

/-- Inversion. -/
def reverseProf : Prof p →ₗ[ℝ] Prof p where
  toFun f := ⟨_, f.isLocallyConstant.comp_continuous continuous_inv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma reverseProf_apply (f : Prof p) (σ : inert p) :
    reverseProf f σ = f σ⁻¹ := rfl

lemma reverseProf_nonneg {f : Prof p} (h : 0 ≤ f) : 0 ≤ reverseProf f :=
  fun σ => h σ⁻¹

@[simp] lemma wd_reverseProf (f : Prof p) : wd (reverseProf f) = wd f :=
  integral_inv_eq_self f (haarProb _)

@[simp] lemma reverseProf_reverseProf (f : Prof p) : reverseProf (reverseProf f) = f :=
  DFunLike.ext _ _ fun _ => by simp

lemma wd_reverseProf_mul (f g : Prof p) :
    wd (reverseProf f * g) = wd (f * reverseProf g) := by
  rw [← wd_reverseProf]
  change wd (reverseProf (reverseProf f) * reverseProf g) = _
  rw [reverseProf_reverseProf]

lemma avg_reverseProf (u : ℝ) (f : Prof p) :
    avg u (reverseProf f) = reverseProf (avg u f) := by
  have inv (f : Prof p) : avg u (reverseProf (avg u f)) = reverseProf (avg u f) := by
    refine avg_eq_self u _ fun σ τ hτ => ?_
    let n : (inert.upper p u).Normal := inferInstance
    simpa [mul_assoc] using avg_mul_of_mem u f σ⁻¹
      (n.conj_mem _ ((inert.upper p u).inv_mem hτ) σ)
  apply wd_pair_ext
  intro k
  rw [wd_avg_mul, wd_reverseProf_mul,
    ← inv k, ← wd_avg_mul, ← wd_reverseProf_mul, ← wd_avg_mul, inv]

lemma avg_eventually (f : Prof p) : ∀ᶠ u in atTop, avg u f = f := by
  obtain ⟨F,h⟩ := (eventually_resolved f).exists
  filter_upwards [(color_isUpper p F).eventually_bot] with u hu
  refine avg_eq_self _ _ fun σ τ hτ => h _ _ ?_
  have : color p F τ = 1 := hu.le ⟨τ,hτ,rfl⟩
  rw [map_mul, this, mul_one]

variable {G : Type*} [Group G] [Finite G]

/-- Averaging formula at a finite resolution.
The profile must descend; no separate continuity assumption on the hom. -/
lemma avg_calc (φ : inert p →* G) (u : ℝ) (U : Subgroup G)
    (hU : (inert.upper p u).map φ = U)
    (f : Prof p) (F : G → ℝ) (hf : ∀ σ, f σ = F (φ σ)) (σ : inert p) :
    avg u f σ = (Law.subgroup U).expect (fun g => F (φ σ * g)) := by
  let := Fintype.ofFinite U
  choose k hk ek using (fun i : U => hU.ge i.2)
  have sum (h : inert.upper p u) :
      ∑ i : U, f (σ * k i * h.val) = ∑ i : U, F (φ σ * i.val) := by
    simp only [hf, map_mul, ek, mul_assoc]
    let j : U := ⟨φ h.val, hU.le ⟨_,h.2,rfl⟩⟩
    exact Equiv.sum_comp (Equiv.mulRight j) (fun i => F (φ σ * i.val))
  have eq : ∑ i : U, avg u f (σ * k i) = ∑ i : U, F (φ σ * i.val) := by
    simp only [avg_apply]
    rw [← integral_finsetSum _ (fun _ _ => avg_ok ..)]
    simp [sum]
  rw [Law.expect_subgroup, ← eq]
  simp_rw [avg_mul_of_mem u f σ (hk _)]
  have : (Nat.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp [← Nat.card_eq_fintype_card, this]

lemma wd_calc (φ : inert p →* G) (U : Subgroup G) (hU : (inert.upper p 0).map φ = U)
    (f : Prof p) (F : G → ℝ) (hf : ∀ σ, f σ = F (φ σ)) :
    wd f = (Law.subgroup U).expect F := by
  rw [← avg_nonpos le_rfl f 1, avg_calc φ 0 U hU f F hf]
  simp

lemma avg_calc_sub (φ : inert p →* G) (u : ℝ) (U : Subgroup G)
    (hU : (inert.upper p u).map φ = U)
    (f : Prof p) (F : G → ℝ) (hf : ∀ σ, f σ = F (φ σ)) (σ : inert p) :
    avg u f σ - f σ = (Law.subgroup U).expect (fun g => F (φ σ * g) - f σ) := by
  simp only [avg_calc φ u U hU f F hf, sub_eq_add_neg, Law.expect_add, Law.expect_const]

lemma integrable_avg_sub (f : Prof p) (σ : inert p) (a : ℝ) :
    IntegrableOn (fun u => avg u f σ - f σ) (Ioi a) := by
  obtain ⟨L,h⟩ := (eventually_resolved f).exists
  obtain ⟨F,hF⟩ := h.exists_eq
  simp_rw [avg_calc_sub (color p L).toMonoidHom _ _ rfl f F hF]
  exact (color_isUpper p L).integrableOn_Ioi
    (fun U => (Law.subgroup U).expect (fun g => F (color p L σ * g) - f σ))
    (by simp [hF]) a

/-- Interchange integrals at one resolution, assuming pointwise integrability. -/
lemma wd_integral_of_resolved {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → Prof p)
    (hi : ∀ σ, Integrable (fun x => f x σ) μ) (L : Level) (hr : ∀ x, resolved L (f x))
    (g : Prof p) (hg : ∀ σ, g σ = ∫ x, f x σ ∂μ) :
    wd g = ∫ x, wd (f x) ∂μ := by
  let := Fintype.ofFinite L.G
  let z := Function.invFun (color p L)
  have eq (σ : inert p) : color p L σ = color p L (z (color p L σ)) :=
    (Function.invFun_eq ⟨σ,rfl⟩).symm
  have ef x σ := hr x _ _ (eq σ)
  have eg σ : g σ = g (z (color p L σ)) := by
    rw [hg,hg]
    exact integral_congr_ae (ae_of_all _ fun x => ef x σ)
  let φ := (color p L).toMonoidHom
  rw [wd_calc φ _ rfl g (fun t => g (z t)) eg]
  simp_rw [wd_calc φ _ rfl (f _) (fun t => f _ (z t)) (ef _), Law.expect_eq, smul_eq_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, hg]
  · exact fun _ _ => (hi _).const_mul _

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
