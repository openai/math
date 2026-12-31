module

public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.ClosedMotion

open Set Filter _root_.MeasureTheory
open scoped ContDiff SobolevSolution FastVector FastLp FastSob

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The embedding underlying `SobolevSolution.maxL2L8Norm`, at order 2. -/
def x8Map : Sobolev 2 E →L[ℝ] Leb 2 E × Leb 8 E :=
  HartleySpace.toL2.prod (HartleySpace.toLp 8)

lemma x8_order_two : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 2 E, SobolevSolution.maxL2L8Norm u ≤ C * ‖u‖ :=
  ⟨_, norm_nonneg _, fun u => x8Map.le_opNorm u⟩

/-- Smooth waves, in every Sobolev class. Work this high to never run
out of derivatives, e.g. when proving an energy inequality. -/
structure Wave (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : R3 → E
  allHigh : SobolevSolution.AllOrders toFun

namespace Wave

instance : CoeFun (Wave E) (fun _ => R3 → E) := ⟨toFun⟩

@[ext] lemma ext {f g : Wave E} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma all (u : Wave E) (k) : ∃ f : Sobolev k E, (f : R3 → E) = u := by
  obtain ⟨g, hg⟩ := u.allHigh (max 2 k) (le_max_left ..)
  exact ⟨_, (HartleySpace.coe_toWeight (Weight.polynomial_mono (le_max_right 2 k)) g).trans hg⟩

variable [FiniteDimensional ℝ E]

lemma smooth (u : Wave E) : ContDiff ℝ ∞ u := by
  rw [contDiff_infty]; intro k
  obtain ⟨g, hg⟩ := u.all (k + 2)
  rw [← hg]; exact HartleySpace.contDiff (by exact le_rfl) g

instance : Zero (Wave E) := ⟨⟨0, fun _ hk => ⟨0, funext (HartleySpace.zero_apply hk)⟩⟩⟩

instance : Add (Wave E) where
  add f g := ⟨fun x => f x + g x, fun k hk => by
    obtain ⟨u, hu⟩ := f.all k; obtain ⟨v, hv⟩ := g.all k
    exact ⟨u + v, by rw [← hu, ← hv]; exact funext (HartleySpace.add_apply hk u v)⟩⟩

instance : Neg (Wave E) where
  neg f := ⟨fun x => -f x, fun k hk => by
    obtain ⟨u, hu⟩ := f.all k
    exact ⟨-u, by rw [← hu]; exact funext (HartleySpace.neg_apply hk u)⟩⟩

@[simp] lemma zero_apply (x) : (0 : Wave E) x = 0 := rfl
@[simp] lemma add_apply (f g : Wave E) (x) : (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : Wave E) (x) : (-f) x = -f x := rfl

instance : AddCommGroup (Wave E) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma sub_apply (f g : Wave E) (x) : (f - g) x = f x - g x := by
  simp [sub_eq_add_neg]

section
variable {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]

instance : SMul 𝕜 (Wave E) where
  smul c f := ⟨fun x => c • f x, fun k hk => by
    obtain ⟨u, hu⟩ := f.all k
    exact ⟨c • u, by rw [← hu]; exact funext (HartleySpace.smul_apply hk c u)⟩⟩

instance : Module 𝕜 (Wave E) :=
  Function.Injective.module 𝕜 (M := R3 → E)
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => ext (congrFun h)) (fun _ _ => rfl)

@[simp] lemma smul_apply (c : 𝕜) (f : Wave E) (x) : (c • f) x = c • f x := rfl

end

omit [FiniteDimensional ℝ E] in
private lemma atOrder (k) (f : Wave E) : HartleySpace.HasRepresentative
    (HartleySpace.ofFn (.polynomial k) f) f := by
  obtain ⟨g, e⟩ := f.all k
  exact HartleySpace.ofFn_ae ⟨g, e.eventuallyEq⟩

/-- Read in a Sobolev norm. -/
@[no_expose] def lift (k) : Wave E →ₗ[ℝ] Sobolev k E where
  toFun f := HartleySpace.ofFn (.polynomial k) f
  map_add' f g := (atOrder ..).eq ((atOrder k f).add (atOrder k g)) fun _ => rfl
  map_smul' c f := (atOrder ..).eq ((atOrder k f).smul c) fun _ => rfl

lemma phys (k) (f : Wave E) : HartleySpace.HasRepresentative (lift k f) f := atOrder ..

@[simp] lemma coe_lift (k) (f : Wave E) : (lift k f : R3 → E) = f :=
  (phys k f).coe_eq f.smooth.continuous

lemma lift_inj (k) : Function.Injective (lift (E := E) k) := by
  intro f g h; ext x; rw [← coe_lift k f, ← coe_lift k g, h]

lemma lower {k j} (h : j ≤ k) (f : Wave E) :
    HartleySpace.toWeight (.polynomial j) (lift k f) = lift j f :=
  ((phys k f).toWeight (Weight.polynomial_mono h)).eq (phys j f) fun _ => rfl

lemma norm_lower {k j} (h : j ≤ k) (f : Wave E) : ‖lift j f‖ ≤ ‖lift k f‖ := by
  rw [← lower h]; exact HartleySpace.norm_toWeight_le (Weight.polynomial_mono h) _

lemma lift_smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) (k) (f : Wave E) :
    lift k (c • f) = c • lift k f :=
  (phys ..).eq ((phys k f).smul c) fun _ => rfl

@[no_expose] def embed : Wave E →ₗ[ℝ] Leb 2 E × Leb 8 E :=
  x8Map.toLinearMap.comp (lift 2)

lemma embed_inj : Function.Injective (embed (E := E)) := fun _ _ h =>
  lift_inj 2 (HartleySpace.toL2_injective (congrArg Prod.fst h))

instance : NormedAddCommGroup (Wave E) :=
  NormedAddCommGroup.induced _ _ embed embed_inj

lemma norm_eq (f : Wave E) : ‖f‖ = SobolevSolution.maxL2L8Norm (lift 2 f) := by
  exact le_antisymm le_rfl le_rfl

lemma aestronglyMeasurable (f : Wave E) : AEStronglyMeasurable f volume := by
  simpa only [coe_lift] using (HartleySpace.memLp (lift 2 f)).aestronglyMeasurable

lemma norm_pointwise (f : Wave E) : ‖f‖ = SobolevSolution.maxLpNorm 8 f := by
  rw [norm_eq, SobolevSolution.maxL2L8Norm_eq (by exact le_rfl), coe_lift]

instance {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] : NormedSpace 𝕜 (Wave E) where
  norm_smul_le c f := by
    rw [norm_pointwise, norm_pointwise]
    change SobolevSolution.maxLpNorm 8 (c • (f : R3 → E)) ≤ _
    rw [SobolevSolution.maxLpNorm_eq _ (f.aestronglyMeasurable.const_smul c),
      SobolevSolution.maxLpNorm_eq _ f.aestronglyMeasurable]
    simp [eLpNorm_const_smul, mul_max_of_nonneg _ _ (norm_nonneg _)]

lemma norm_le_lift : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Wave E, ‖f‖ ≤ C * ‖lift 2 f‖ := by
  obtain ⟨C, hc, h⟩ := x8_order_two (E := E)
  exact ⟨C, hc, fun f => h (lift 2 f)⟩

lemma memLp (f : Wave E) {p} [Fact (1 ≤ p)] (hp : 2 ≤ p) : MemLp f p volume := by
  have h := HartleySpace.toLp_ae (by exact le_refl _) hp (lift 2 f)
  rw [coe_lift] at h
  exact (Lp.memLp _).ae_eq h

lemma norm_le_of_eLp [NormedAddCommGroup F]
    {f : Wave E} {g : R3 → F} {C : ℝ} (hc : 0 ≤ C)
    (h₂ : MemLp g 2 volume) (h₈ : MemLp g 8 volume)
    (hle : ∀ p, p = 2 ∨ p = 8 →
      eLpNorm f p volume ≤ ENNReal.ofReal C * eLpNorm g p volume) :
    ‖f‖ ≤ C * SobolevSolution.maxLpNorm 8 g := by
  have h p (hp : p = 2 ∨ p = 8) (hi : MemLp g p volume) :
      (eLpNorm f p volume).toReal ≤ C * (eLpNorm g p volume).toReal := by
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi.eLpNorm_lt_top.ne) (hle p hp)
    simpa [hc] using this
  rw [norm_pointwise, SobolevSolution.maxLpNorm_eq _ f.aestronglyMeasurable,
    SobolevSolution.maxLpNorm_eq _ h₂.aestronglyMeasurable, mul_max_of_nonneg _ _ hc]
  exact max_le_max (h 2 (.inl rfl) h₂) (h 8 (.inr rfl) h₈)

lemma compact_bound {K : Set R3} (hc : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Wave E), Function.support f ⊆ K →
      ∀ M : ℝ, (∀ x, ‖f x‖ ≤ M) → ‖f‖ ≤ C * M := by
  let g := K.indicator (fun _ => (1 : ℝ))
  have hi p : MemLp g p volume :=
    memLp_indicator_const p hc.measurableSet _ (.inr hc.measure_lt_top.ne)
  refine ⟨max (SobolevSolution.maxLpNorm 8 g) 1, lt_of_lt_of_le one_pos (le_max_right ..), ?_⟩
  intro f hs M hM
  have hp := (norm_nonneg _).trans (hM 0)
  rw [mul_comm]
  refine (norm_le_of_eLp hp (hi _) (hi _) ?_).trans
    (mul_le_mul_of_nonneg_left (le_max_left ..) hp)
  intro p _
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul f.aestronglyMeasurable (.of_forall fun x => ?_) _
  by_cases hx : x ∈ K
  · simpa [g, hx] using hM x
  · have : f x = 0 := by by_contra hn; exact hx (hs hn)
    simp [this, g, hx]

lemma norm_mul_le [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : Wave E} {g : Wave F} {C : ℝ} (hc : 0 ≤ C)
    (hle : ∀ p, p = 2 ∨ p = 8 →
      eLpNorm f p volume ≤ ENNReal.ofReal C * eLpNorm g p volume) :
    ‖f‖ ≤ C * ‖g‖ := by
  rw [norm_pointwise g]
  exact norm_le_of_eLp hc (g.memLp le_rfl) (g.memLp (by norm_num)) hle

/-! ## Building waves -/

def ofCompact (f : R3 → E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Wave E :=
  ⟨f, SobolevSolution.allOrders_compact hf hc⟩

@[simp] lemma ofCompact_apply (f : R3 → E) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x) : ofCompact f hf hc x = f x := rfl

def ofLocal (f : R3 → E) (hf : ContDiff ℝ ∞ f) (g : Wave E)
    (hc : HasCompactSupport (fun x => f x - g x)) : Wave E where
  toFun := f
  allHigh k _ := by
    let u := ofCompact _ (hf.sub g.smooth) hc + g
    refine ⟨lift k u, ?_⟩
    rw [coe_lift]
    funext x; simp [u]

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def send (A : E →L[ℝ] F) : Wave E →ₗ[ℝ] Wave F where
  toFun f := ⟨fun x => A (f x), fun k hk =>
    ⟨HartleySpace.map A (lift k f), funext fun x => by rw [HartleySpace.map_apply hk, coe_lift]⟩⟩
  map_add' _ _ := ext fun _ => map_add _ _ _
  map_smul' c _ := ext fun _ => map_smul A c _

@[simp] lemma send_apply (A : E →L[ℝ] F) (f : Wave E) (x) : send A f x = A (f x) := rfl

lemma lift_send (A : E →L[ℝ] F) (k) (f : Wave E) :
    lift k (send A f) = HartleySpace.map A (lift k f) :=
  (phys ..).eq ((phys k f).map A) fun _ => rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Wave E) (x) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

lemma lift_smooth (k : ℕ) (f : Wave E) {n} (hn : n ≤ ∞) :
    ContDiff ℝ n (lift k f) := by rw [coe_lift]; exact f.smooth.of_le hn

lemma diff (f : Wave E) : Differentiable ℝ f := f.smooth.differentiable (by simp)

lemma pd_rep (i) (k) (f : Wave E) :
    (HartleySpace.partialDeriv (.polynomial k) i (lift (k + 1) f) : R3 → E) = partialDeriv i f := by
  funext x
  rw [HartleySpace.partialDeriv_apply (by exact le_refl _) i (lift_smooth _ _ (by simp)), coe_lift]

def D (i : Fin 3) : Wave E →ₗ[ℝ] Wave E where
  toFun f := ⟨partialDeriv i f, fun k _ => ⟨_, pd_rep i k f⟩⟩
  map_add' f g := ext fun x => partialDeriv_add i (f.diff x) (g.diff x)
  map_smul' c f := ext fun x => partialDeriv_const_smul i c f x

lemma lift_D (k) (i) (f : Wave E) : lift k (D i f) = HartleySpace.partialDeriv _ i (lift (k + 1) f) :=
  HartleySpace.ext fun x => by rw [coe_lift, pd_rep]; rfl

lemma norm_D (k) (i) (f : Wave E) : ‖lift k (D i f)‖ ≤ ‖lift (k + 1) f‖ := by
  rw [lift_D]; exact HartleySpace.norm_partialDeriv_le (by exact le_refl _) ..

def laplace : Wave E →ₗ[ℝ] Wave E := ∑ i, (D i).comp (D i)

lemma laplace_eq (f : Wave E) : laplace f = ∑ i, D i (D i f) := by
  simp [laplace, LinearMap.sum_apply]

lemma laplace_apply (f : Wave E) (x) : laplace f x = coordLaplacian f x := by
  rw [laplace_eq, sum_apply]; rfl

lemma lift_laplace (k) (f : Wave E) :
    lift k (laplace f) = HartleySpace.coordLaplacian _ (lift (k + 2) f) := by
  have ht : 2 ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))
  exact HartleySpace.ext fun x => by rw [HartleySpace.coordLaplacian_apply
    (by exact le_refl _) (lift_smooth _ _ ht),
    coe_lift, coe_lift, laplace_apply]

end Wave

/-- X in the preparation proof: smooth waves, measured in L² ∩ L⁸
(with max norm). In this space everything is complex, but the
corresponding real waves are also used. -/
abbrev X := Wave C3

namespace Wave

section

variable (A : ∀ k, Sobolev k C3 →L[ℝ] Sobolev k C3)

/-- A family of complex-linear Sobolev endomorphisms respecting
the embeddings to order zero. -/
structure Compatible : Prop where
  smul (z : ℂ) (f : Sobolev 0 C3) : A 0 (z • f) = z • A 0 f
  lower (k : ℕ) (f : Sobolev k C3) :
    HartleySpace.toWeight _ (A k f) = A 0 (HartleySpace.toWeight _ f)

namespace Compatible
variable {A}

lemma coe (ha : Compatible A) (k) (f : X) :
    (A k (lift k f) : R3 → C3) = A 0 (lift 0 f) := by
  rw [← HartleySpace.coe_toWeight (Weight.polynomial_mono (Nat.zero_le k)), ha.lower,
    Wave.lower (Nat.zero_le k)]

def fn (ha : Compatible A) (f : X) : X where
  toFun := A 0 (lift 0 f)
  allHigh k _ := ⟨_, ha.coe k f⟩

lemma lift_fn (ha : Compatible A) (k) (f : X) :
    lift k (ha.fn f) = A k (lift k f) :=
  HartleySpace.ext fun x => by rw [coe_lift, ha.coe]; rfl

def operator (ha : Compatible A) : X →ₗ[ℂ] X where
  toFun := ha.fn
  map_add' _ _ := lift_inj 0 (by simp only [ha.lift_fn, map_add])
  map_smul' z f := lift_inj 0 (by simp only [RingHom.id_apply, lift_smul, ha.lift_fn, ha.smul])

end Compatible

end

lemma compatLeray : Compatible (fun _ => HartleySpace.leray) :=
  ⟨HartleySpace.leray_smul, fun k f => (HartleySpace.leray_toWeight
    (Weight.polynomial_mono (Nat.zero_le k)) f).symm⟩

lemma compatHeat (t : ℝ) : Compatible (fun _ => HartleySpace.heat (max 0 t)) :=
  ⟨HartleySpace.heatTo_smul (le_max_left ..) (fun _ => le_rfl),
    fun k f => (HartleySpace.heat_toWeight
      (Weight.polynomial_mono (Nat.zero_le k)) (le_max_left ..) f).symm⟩

/-- Leray projection. -/
@[no_expose] def P : X →ₗ[ℂ] X := compatLeray.operator

/-- Heat evolution. Negative times are clipped to zero. -/
@[no_expose] def diffuse (t : ℝ) : X →ₗ[ℂ] X := (compatHeat t).operator

lemma lift_P (k) (f : X) : lift k (P f) = HartleySpace.leray (lift k f) :=
  compatLeray.lift_fn k f

lemma lift_diffuse (k) {t : ℝ} (ht : 0 ≤ t) (f : X) :
    lift k (diffuse t f) = HartleySpace.heat t (lift k f) :=
  calc
    _ = HartleySpace.heat (max 0 t) (lift k f) := (compatHeat t).lift_fn k f
    _ = _ := by rw [max_eq_right ht]

lemma diffuse_apply {t : ℝ} (ht : 0 < t) (f : X) :
    (diffuse t f : R3 → C3) = heat t f := by
  rw [← coe_lift 0 (diffuse t f), lift_diffuse _ ht.le]
  rw [HartleySpace.heat, heatTo_eq _ ht, coe_lift]

lemma diffuse_P {t : ℝ} (ht : 0 ≤ t) (f : X) :
    diffuse t (P f) = P (diffuse t f) := by
  apply lift_inj 0
  rw [lift_diffuse _ ht, lift_P, lift_P, lift_diffuse _ ht]
  exact (HartleySpace.leray_heatTo ht (fun _ => le_rfl) _).symm

lemma proj_proj (f : X) : P (P f) = P f := by
  apply lift_inj 0
  rw [lift_P, lift_P, HartleySpace.leray_leray]

lemma sol_iff (f : X) : Solenoidal f ↔ P f = f := by
  rw [← (lift_inj 0).eq_iff, lift_P, ← HartleySpace.solenoidal_iff, coe_lift]

lemma kills_iff (f : X) : P f = 0 ↔ curl f = 0 := by
  have h : ((HartleySpace.curl (.polynomial 2) (lift 3 f)) : R3 → C3) = curl f := by
    funext x; rw [HartleySpace.curl_apply (by exact le_refl _) (lift_smooth _ _ (by simp)), coe_lift]
  rw [← (lift_inj 3).eq_iff, map_zero, lift_P,
    ← HartleySpace.curl_eq_zero_iff (v := .polynomial 2) (by exact le_refl _), ← h]
  have hz : ((0 : Sobolev 2 C3) : R3 → C3) = 0 := funext (HartleySpace.zero_apply le_rfl)
  rw [← hz]
  exact ⟨fun he => by rw [he], fun he => HartleySpace.ext (congrFun he)⟩

lemma kills_grad (f : X) (a : Wave ℂ) (he : ∀ x, f x = grad a x) : P f = 0 := by
  have hg : lift 0 f = HartleySpace.grad _ (lift 1 a) := HartleySpace.ext fun x => by
    rw [HartleySpace.grad_apply (by exact le_refl _) (lift_smooth _ _ (by simp)),
      coe_lift, coe_lift, he]
  apply lift_inj 0
  rw [lift_P, hg, map_zero, HartleySpace.leray_grad (by exact le_refl _)]

lemma P_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X, ‖P f‖ ≤ C * ‖f‖ := by
  obtain ⟨a, ha, h₂⟩ := leray_lp ℂ le_rfl (by norm_num)
  obtain ⟨b, _, h₈⟩ := leray_lp ℂ (p := 8) (by norm_num) (by norm_num)
  have hc := lt_of_lt_of_le ha (le_max_left a b)
  refine ⟨_, hc, fun f => norm_mul_le hc.le (fun p hp => ?_)⟩
  rw [← coe_lift 2 (P _), ← coe_lift 2 f, lift_P]
  rcases hp with rfl | rfl
  · exact (h₂ _).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left ..)) _)
  · exact (h₈ _).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right ..)) _)

lemma diffuse_norm {t : ℝ} (ht : 0 ≤ t) (f : X) :
    ‖diffuse t f‖ ≤ ‖f‖ := by
  rw [norm_eq, norm_eq, lift_diffuse _ ht]
  have hb := SobolevSolution.maxL2L8Norm_free (by exact le_rfl) zero_lt_one (lift 2 f) ht
  simpa [SobolevSolution.free] using hb

lemma heat_initial (w : Weight) {t : ℝ} (ht : 0 ≤ t) (f : HartleySpace (w.up 1) C3) :
    ‖HartleySpace.heat t (HartleySpace.toWeight w f) -
      HartleySpace.toWeight w f‖ ≤ Real.sqrt t * ‖f‖ := by
  have he := HartleySpace.heatTo_add ht (le_refl 0) (fun _ => le_refl w) (fun _ => w.le_up 1) f
  rw [add_zero, HartleySpace.heatTo_zero (w.le_up 1)] at he
  rw [HartleySpace.heat, ← he]
  exact HartleySpace.norm_heatTo_sub_le w ht f

lemma diffuse_small (f : X) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖diffuse t f - f‖ ≤ C * Real.sqrt t := by
  obtain ⟨A, ha, hA⟩ := norm_le_lift (E := C3)
  refine ⟨A * ‖lift 3 f‖, fun t ht => (hA _).trans ?_⟩
  rw [map_sub, lift_diffuse 2 ht, ← lower (show 2 ≤ 3 by decide) f,
    mul_assoc, mul_comm ‖lift 3 f‖]
  exact mul_le_mul_of_nonneg_left (heat_initial _ ht _) ha

end Wave

/-! ## Hilbert space tools -/

def supFactor (w : Weight) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  ‖HartleySpace.toBoundedContinuous (w := w) (E := E)‖

lemma supFactor_nonneg (w : Weight) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    0 ≤ supFactor w E := norm_nonneg _

lemma sup_bound [FiniteDimensional ℝ E] {w : Weight} (hw : 2 ≤ w.order)
    (f : HartleySpace w E) (x : R3) : ‖f x‖ ≤ supFactor w E * ‖f‖ := by
  exact (HartleySpace.norm_apply_le hw _ _).trans (HartleySpace.toBoundedContinuous.le_opNorm f)

-- Lipschitz quantitatively in H³.
lemma lip_bound [FiniteDimensional ℝ E] (M : ℝ) (hM : 0 ≤ M) :
    ∃ L, ∀ f : Sobolev 3 E, ‖f‖ ≤ M → LipschitzWith L f := by
  let A := supFactor (.polynomial 2) E
  have hA : 0 ≤ A := supFactor_nonneg ..
  have hc : 0 ≤ 3 * (A * M) := by positivity
  refine ⟨⟨_, hc⟩, fun f hf => ?_⟩
  have hd : ContDiff ℝ 1 f := HartleySpace.contDiff (k := 1) (by decide) f
  apply lipschitzWith_of_nnnorm_fderiv_le (hd.differentiable (by simp))
  intro x
  refine (fderiv ℝ f x).opNorm_le_bound hc (fun v => ?_)
  rw [fderiv_eq_sum_partialDeriv]
  calc
    _ ≤ ∑ _i : Fin 3, ‖v‖ * (A * M) := by
      apply norm_sum_le_of_le
      intro i _
      rw [norm_smul]
      have hw : (Weight.polynomial 2).up 1 ≤ Weight.polynomial 3 := by exact le_refl _
      rw [← HartleySpace.partialDeriv_apply hw i hd]
      exact mul_le_mul (PiLp.norm_apply_le ..) ((sup_bound le_rfl _ _).trans
        (mul_le_mul_of_nonneg_left ((HartleySpace.norm_partialDeriv_le hw _ _).trans hf) hA))
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

end

/-!
## Running a smooth solution

We specialize the shared wellposedness theory. Given a smooth drift,
spatially compact (`Wind`), and data in all Sobolev spaces (`Wave`),
the output at any time within the Sobolev-2 lifespan can again be read
as a `Wave` (`evolve`). This keeps formulas exact upon restarting.
-/

open SobolevSolution Wave

variable {𝕜 : Type} [RCLike 𝕜]

/-- Smooth drift with fixed compact support. -/
structure Wind (h : ℝ → R3 → V 3 𝕜) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry h)
  support : ∃ K : Set R3, IsCompact K ∧ ∀ t x, x ∉ K → h t x = 0
  div : ∀ t, coordDivergence (h t) = 0

variable {h : ℝ → R3 → V 3 𝕜} {ν t : ℝ} {f : Wave (V 3 𝕜)}

namespace Wind

lemma smoothAt (hh : Wind h) (t) : ContDiff ℝ ∞ (h t) :=
  hh.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma compact (hh : Wind h) (t) : HasCompactSupport (h t) := by
  obtain ⟨_, hc, he⟩ := hh.support
  exact HasCompactSupport.of_support_subset_isCompact hc
    (fun x hx => by_contra fun hn => hx (he t x hn))

lemma zero : Wind (0 : ℝ → R3 → V 3 𝕜) where
  smooth := contDiff_const
  support := ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩
  div _ := funext fun _ => by simp [coordDivergence]

end Wind

lemma divg_extend (𝕜 : Type) [RCLike 𝕜] {u : R3 → R3}
    (hd : coordDivergence u = 0) : coordDivergence (fun x => ofRealVec 𝕜 (u x)) = 0 :=
  funext fun x => by simp [coordDivergence_ofRealVec, hd]

lemma Wind.extend {h : ℝ → R3 → R3} (hh : Wind h) (𝕜 : Type) [RCLike 𝕜] :
    Wind (extendDrift 𝕜 h) where
  smooth := (ofRealVec 𝕜).contDiff.comp hh.smooth
  support := by
    obtain ⟨_, hc, he⟩ := hh.support
    exact ⟨_, hc, fun t x hx => by rw [extendDrift, he t x hx, map_zero]⟩
  div t := divg_extend 𝕜 (hh.div t)

lemma Wind.smooth_lift (hh : Wind h) (k : ℕ) :
    ContDiff ℝ ∞ (liftDrift (.polynomial k) h) := by
  obtain ⟨_, hc, he⟩ := hh.support
  exact HartleySpace.contDiff_ofFn hc (fun t x hx => by_contra fun hn => hx (he t x hn))
    hh.smooth (k + 1)

def Wind.wave (hh : Wind h) (t : ℝ) : Wave (V 3 𝕜) :=
  ofCompact _ (hh.smoothAt t) (hh.compact t)

lemma ofFn_wave {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k) (u : Wave E) :
    HartleySpace.ofFn (.polynomial k) u = lift k u := by rfl

lemma Wind.liftDrift_eq (hh : Wind h) (k : ℕ) (t : ℝ) :
    liftDrift (.polynomial k) h t = lift (k + 1) (hh.wave t) :=
  ofFn_wave (k + 1) (hh.wave t)

lemma Wind.drift (hh : Wind h) (k : ℕ) : IsDrift (.polynomial k) h where
  cont := (hh.smooth_lift k).continuous
  eq t x := by
    change (show Sobolev (k + 1) _ from liftDrift (.polynomial k) h t) x = _
    exact congrFun ((congrArg HartleySpace.toFun (hh.liftDrift_eq k t)).trans
      (coe_lift (k + 1) (hh.wave t))) x

/-- Still alive through `t`, in the Sobolev-2 theory. -/
def Live (ν : ℝ) (h : ℝ → R3 → V 3 𝕜) (f : Wave (V 3 𝕜)) (t : ℝ) : Prop :=
  0 ≤ t ∧ t < lifespanWithDrift ν 1 h (lift 2 f)

lemma Live.mono (hl : Live ν h f t) {s} (hs : s ∈ Icc 0 t) : Live ν h f s :=
  ⟨hs.1, lt_of_le_of_lt (EReal.coe_le_coe hs.2) hl.2⟩

/-- Smooth output (default arbitrary away from the lifespan). -/
@[no_expose] def evolve (ν : ℝ) (h : ℝ → R3 → V 3 𝕜)
    (f : Wave (V 3 𝕜)) (t : ℝ) : Wave (V 3 𝕜) :=
  HartleySpace.realizing fun g => ∀ k, 2 ≤ k → lift k g = solutionWithDrift ν 1 h (lift k f) t

lemma Wind.lwp (hh : Wind h) (hν : 0 < ν) {k : ℕ} (hk : 2 ≤ k) :
    LWP (.polynomial k) ν 1 h :=
  lwpD hk hν 1 (hh.drift k)

lemma Wind.live_zero (hh : Wind h) (hν : 0 < ν) (f : Wave (V 3 𝕜)) :
    Live ν h f 0 :=
  ⟨le_rfl, by simpa using (hh.lwp hν le_rfl).lifespan_pos (lift 2 f)⟩

namespace Live

lemma life (hl : Live ν h f t) (hν : 0 < ν) (hh : Wind h) {k : ℕ} (hk : 2 ≤ k) :
    t < lifespanWithDrift ν 1 h (lift k f) := by
  rw [← lifespan_polynomial le_rfl hk hν 1 (hh.drift k), lower hk]
  exact hl.2

lemma lift_evolve (hl : Live ν h f t) (hν : 0 < ν) (hh : Wind h)
    {k : ℕ} (hk : 2 ≤ k) :
    lift k (evolve ν h f t) = solutionWithDrift ν 1 h (lift k f) t := by
  let u (j) := solutionWithDrift ν 1 h (lift j f) t
  have hcoe (j) (hj : 2 ≤ j) : (u j : R3 → V 3 𝕜) = u 2 := by
    have eq := (hh.lwp hν hj).solution_toWeight (v := .polynomial 2) le_rfl
      (Weight.polynomial_mono hj) hl.1 (hl.life hν hh hj)
    rw [lower hj] at eq
    exact (HartleySpace.coe_toWeight (Weight.polynomial_mono hj) (u j)).symm.trans
      (congrArg HartleySpace.toFun eq)
  let g : Wave (V 3 𝕜) := ⟨u 2, fun j hj => ⟨_, hcoe j hj⟩⟩
  have hex : ∃ w, ∀ j, 2 ≤ j → lift j w = u j :=
    ⟨g, fun j hj => HartleySpace.ext (congrFun ((coe_lift j g).trans (hcoe j hj).symm))⟩
  exact HartleySpace.realizing_spec hex k hk

lemma deriv (hl : Live ν h f t) (hν : 0 < ν) (hh : Wind h)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun r => lift k (evolve ν h f r))
      (rhs _ ν 1 h s (lift (k + 2) (evolve ν h f s))) (Icc 0 t) s := by
  have hk : 2 ≤ k + 2 := by omega
  have l := hh.lwp hν hk
  have hd := l.hasDerivWithinAt (v := .polynomial k) (by exact le_refl _)
    (l.solves (hl.life hν hh hk)) hs
  rw [(hl.mono hs).lift_evolve hν hh hk]
  refine hd.congr_of_mem ?_ hs
  intro r hr
  rw [← (hl.mono hr).lift_evolve hν hh hk, lower (by omega)]

lemma smooth (hl : Live ν h f t) (hν : 0 < ν) (hh : Wind h) (ht : 0 < t) :
    (∀ k, ContDiffOn ℝ ∞ (fun s => lift k (evolve ν h f s)) (Icc 0 t)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 => evolve ν h f z.1 z.2) (Icc 0 t ×ˢ univ) := by
  have aux k (hk : 2 ≤ k) :
      ∃ (v : Sobolev k (V 3 𝕜)), ∃ u, SolvesWithDrift ν 1 h v t u ∧
        ∀ s ∈ Icc 0 t, ∀ x, u s x = evolve ν h f s x :=
    ⟨_, _, (hh.lwp hν hk).solves (hl.life hν hh hk), fun s hs x => by
      rw [← (hl.mono hs).lift_evolve hν hh hk, coe_lift]⟩
  have hs := smooth_of_solves hν 1 ht (fun s x => evolve ν h f s x)
    (fun k _ => hh.drift k) (fun k _ => (hh.smooth_lift k).contDiffOn) 0 aux
  exact ⟨fun k => hs.1 k _ (fun _ _ => congrFun (coe_lift k _)), hs.2⟩

lemma solenoidal (hl : Live ν h f t) (hν : 0 < ν) (hh : Wind h) (hf : Solenoidal f) :
    Solenoidal (evolve ν h f t) := by
  rw [← coe_lift 2 (evolve ..), hl.lift_evolve hν hh le_rfl]
  exact (hh.lwp hν le_rfl).solenoidal (by rwa [coe_lift]) hl.1 hl.2

/-- Restart. Epochs `t`, `r` may have distinct inputs and drifts,
but the first drift on the overlap must run as the second. -/
lemma follow (hl : Live ν h f t) (hν : 0 < ν) (hh : Wind h)
    {d} (hd : Wind d) {r} (hr : Live ν d (evolve ν h f t) r)
    (he : EqOn (fun s => h (t + s)) d (Icc 0 r)) :
    Live ν h f (t + r) ∧ evolve ν h f (t + r) = evolve ν d (evolve ν h f t) r := by
  have hs := (hh.lwp hν le_rfl).restartD hl.1 hl.2 hr.1 (hd.drift 2) he
  rw [← hl.lift_evolve hν hh le_rfl] at hs
  have hc : Live ν h f (t + r) := ⟨add_nonneg hl.1 hr.1, hs.1.mpr hr.2⟩
  refine ⟨hc, lift_inj 2 ?_⟩
  rw [hc.lift_evolve hν hh le_rfl, hr.lift_evolve hν hd le_rfl]
  exact hs.2 hc.2

end Live

lemma Wind.evolve_zero (hh : Wind h) (hν : 0 < ν) (f : Wave (V 3 𝕜)) :
    evolve ν h f 0 = f := by
  apply lift_inj 2
  rw [(hh.live_zero hν f).lift_evolve hν hh le_rfl]
  exact (hh.lwp hν le_rfl).solution_zero _

lemma Live.congr (hl : Live ν h f t) (hν : 0 < ν) (hh : Wind h)
    {d} (hd : Wind d) (he : EqOn d h (Icc 0 t)) :
    Live ν d f t ∧ evolve ν d f t = evolve ν h f t := by
  have hstep := (hd.live_zero hν f).follow hν hd hh (r := t)
  rw [hd.evolve_zero hν, zero_add] at hstep
  exact hstep hl (by simpa using he)

lemma Live.real {h : ℝ → R3 → R3} {f : Wave R3}
    (hl : Live ν (extendDrift 𝕜 h) (send (ofRealVec 𝕜) f) t)
    (hν : 0 < ν) (hh : Wind h) :
    Live ν h f t ∧ evolve ν (extendDrift 𝕜 h) (send (ofRealVec 𝕜) f) t =
      send (ofRealVec 𝕜) (evolve ν h f t) := by
  have hs := hl.2
  have hw : 2 ≤ (Weight.polynomial 2).order := le_rfl
  rw [lift_send, lifespan_ofReal _ hw hν 1 (hh.drift 2)] at hs
  have hr : Live ν h f t := ⟨hl.1, hs⟩
  refine ⟨hr, lift_inj 2 ?_⟩
  rw [hl.lift_evolve hν (hh.extend _) le_rfl, lift_send, lift_send,
    hr.lift_evolve hν hh le_rfl]
  exact solution_ofReal 𝕜 hw hν (hh.drift 2) hl.1 hs

/-! ## The short dwell at rest -/

/-- Uniform short dwell. -/
lemma dwell {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ t₀ > 0, ∃ C > 0, ∀ t ∈ Ioc 0 t₀, ∃ D > 0,
      ∀ ν ≥ a, ∀ f : X, ‖f‖ ≤ B →
        Live ν 0 f t ∧
        ‖evolve ν 0 f t - diffuse (ν * t) f‖ ≤ C * t ^ (5 / 16 : ℝ) ∧
        ‖lift 4 (evolve ν 0 f t)‖ ≤ D := by
  obtain ⟨_, t₀, h⟩ := smooth_short ha 1 B
  have hw := good_polynomial (le_refl 2)
  obtain ⟨C, hC, hd⟩ := h.dwell ℂ hw
  refine ⟨_, h.pos, _, hC, fun t ht => ?_⟩
  have hv := good_polynomial (show 2 ≤ 4 by decide)
  obtain ⟨D, hD, hl⟩ := h.lipschitz ℂ hw hv ht.1
  refine ⟨_, hD, fun ν hn f hf => ?_⟩
  have ho : |(1 : ℝ)| ≤ 1 := abs_one.le
  have hp := ha.trans_le hn
  rw [norm_eq] at hf
  have ht' : Live ν 0 f t :=
    ⟨ht.1.le, lt_of_le_of_lt (EReal.coe_le_coe ht.2) (h.lifespan_gt hw hn ho hf)⟩
  refine ⟨ht', ?_, ?_⟩
  · rw [norm_eq, map_sub, ht'.lift_evolve hp Wind.zero le_rfl,
      lift_diffuse 2 (mul_nonneg hp.le ht.1.le)]
    exact hd hn ho hf t ht
  · have hL := (hl hn ho hf hf t ⟨le_rfl, ht.2⟩).1
    change ‖HartleySpace.ofFn _ (solutionWithDrift ν 1 0 (lift 2 f) t)‖ ≤ D at hL
    rwa [← ht'.lift_evolve hp Wind.zero le_rfl, coe_lift, ofFn_wave] at hL

end VorticityPreparation.ClosedMotion

end

end OAI.MathematicalPhysics.NavierStokes
