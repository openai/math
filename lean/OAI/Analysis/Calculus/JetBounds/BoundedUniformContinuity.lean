module

public import OAI.Analysis.Calculus.JetBounds.Limit
public import OAI.Analysis.Calculus.JetBounds.Derivative

/-!
# Bounded uniformly C^k functions

With the unit-scale jet norm, a Banach space (for complete target) where translations are strongly
continuous. To put the output of an operator in BUC it suffices to control how
it changes under translation (`uc_of_shift`); this gives a convenient way of
lifting translation-equivariant operators to BUC (`liftCLM`).
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff FastNormed

namespace JetBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounded uniformly C^k functions, with the norm `bcNorm`. -/
structure BUC (k : ℕ) (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  toFun : E → F
  bc' : BoundedContDiff k toFun
  uc' : ∀ i ≤ k, UniformContinuous (iteratedFDeriv ℝ i toFun)

variable {k l i : ℕ} {x : E}
variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]

namespace FastVorticity
-- Compatibility with real scalars is automatic.
scoped instance (priority := high) : IsScalarTower ℝ 𝕜 F := Real.isScalarTower
end FastVorticity

namespace BUC
open scoped FastVorticity

instance : FunLike (BUC k E F) E F where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

@[ext] theorem ext {f g : BUC k E F} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_mk (f : E → F) (h g) : ⇑(mk f h g : BUC k E F) = f := rfl

@[simp] theorem toFun_eq_coe (f : BUC k E F) : f.toFun = f := rfl

theorem bc (f : BUC k E F) : BoundedContDiff k (⇑f) := f.bc'
theorem uc (f : BUC k E F) : ∀ i ≤ k, UniformContinuous (iteratedFDeriv ℝ i (⇑f)) := f.uc'

theorem contDiff (f : BUC k E F) : ContDiff ℝ k (⇑f) := f.bc.contDiff

theorem continuous (f : BUC k E F) : Continuous (⇑f) := f.contDiff.continuous

instance : ContinuousMapClass (BUC k E F) E F := ⟨continuous⟩

theorem contDiff_of_le (f : BUC k E F) (hi : i ≤ k) : ContDiff ℝ i (⇑f) :=
  f.contDiff.of_le (Nat.cast_le.mpr hi)

theorem smooth (f : BUC k E F) (hi : i ≤ k) : ContDiffAt ℝ i (⇑f) x :=
  (f.contDiff_of_le hi).contDiffAt

def copy (f : BUC k E F) (g : E → F) (h : g = f) : BUC k E F :=
  ⟨g, h.symm ▸ f.bc, h.symm ▸ f.uc⟩

def const (c : F) : BUC k E F :=
  ⟨fun _ => c, .const c, fun i _ => by
    cases i with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      exact uniformContinuous_const
    | succ i => rw [iteratedFDeriv_succ_const]; exact uniformContinuous_const⟩

@[simp] theorem const_apply (c : F) (x : E) : (const c : BUC k E F) x = c := rfl

section Algebraic

instance : Zero (BUC k E F) := ⟨const 0⟩
instance : Inhabited (BUC k E F) := ⟨0⟩

instance : Neg (BUC k E F) where
  neg f := ⟨-(⇑f), f.bc.neg, fun i hi => by
    rw [iteratedFDeriv_neg]
    exact (f.uc i hi).neg⟩

instance : Add (BUC k E F) where
  add f g := ⟨fun x => f x + g x, f.bc.add g.bc, fun i hi => by
    rw [fun_iteratedFDeriv_add (f.contDiff_of_le hi) (g.contDiff_of_le hi)]
    exact (f.uc i hi).add (g.uc i hi)⟩

instance : Sub (BUC k E F) where
  sub f g := ⟨fun x => f x - g x, f.bc.sub g.bc, fun i hi => by
    rw [fun_iteratedFDeriv_sub (f.contDiff_of_le hi) (g.contDiff_of_le hi)]
    exact (f.uc i hi).sub (g.uc i hi)⟩

instance : SMul 𝕜 (BUC k E F) where
  smul c f := ⟨fun x => c • f x, f.bc.const_smul c, fun i hi => by
    rw [show iteratedFDeriv ℝ i (fun x => c • f x) = _ from
      funext fun x => iteratedFDeriv_const_smul_apply' (f.smooth (x := x) hi) (a := c)]
    exact (f.uc i hi).const_smul c⟩

@[simp] theorem zero_apply (x : E) : (0 : BUC k E F) x = 0 := rfl
@[simp] theorem neg_apply (f : BUC k E F) (x : E) : (-f) x = -f x := rfl
@[simp] theorem add_apply (f g : BUC k E F) (x : E) : (f + g) x = f x + g x := rfl
@[simp] theorem sub_apply (f g : BUC k E F) (x : E) : (f - g) x = f x - g x := rfl
@[simp] theorem smul_apply (c : 𝕜) (f : BUC k E F) (x : E) : (c • f) x = c • f x := rfl

instance : AddCommGroup (BUC k E F) :=
  letI : SMul ℕ (BUC k E F) := ⟨fun n f =>
    ((n : ℝ) • f).copy (fun x => n • f x) (by funext; rw [smul_apply, Nat.cast_smul_eq_nsmul])⟩
  letI : SMul ℤ (BUC k E F) := ⟨fun n f =>
    ((n : ℝ) • f).copy (fun x => n • f x) (by funext; rw [smul_apply, Int.cast_smul_eq_zsmul])⟩
  Function.Injective.addCommGroup _ DFunLike.coe_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module 𝕜 (BUC k E F) :=
  Function.Injective.module 𝕜
    (⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩ : BUC k E F →+ E → F)
    DFunLike.coe_injective (fun _ _ => rfl)

instance : IsScalarTower ℝ 𝕜 (BUC k E F) := ⟨fun a b f => ext fun x => smul_assoc a b (f x)⟩

end Algebraic

section Norm

instance : NormedAddCommGroup (BUC k E F) :=
  AddGroupNorm.toNormedAddCommGroup {
    toFun := fun f => bcNorm k (⇑f)
    map_zero' := le_antisymm
      ((show JetBoundOn k 1 1
        (fun _ : E => (0 : F)) univ 0 from fun _ _ => .zero).sup_le univ_nonempty)
      (jetSupNorm_nonneg ..)
    add_le' := fun f g => (f.bc.bound.add g.bc.bound).sup_le univ_nonempty
    neg' := fun f => by
      change jetSupNorm _ _ _ (fun x => -f x) _ = _
      simp only [bcNorm, jetSupNorm, show jetNorm k 1 1 (fun x => -f x) = jetNorm k 1 1 (⇑f) from
        funext fun _ => jetNorm_neg]
    eq_zero_of_map_eq_zero' := fun f h => ext fun x =>
      norm_le_zero_iff.mp ((f.bc.everywhere x).norm_le.trans h.le)
  }

theorem norm_eq (f : BUC k E F) : ‖f‖ = bcNorm k (⇑f) := rfl

theorem jetOn (f : BUC k E F) : JetBoundOn k 1 1 (⇑f) univ ‖f‖ := f.bc.bound

theorem jetAt (f : BUC k E F) (x : E) : JetBoundAt k 1 1 (⇑f) x ‖f‖ := f.jetOn.everywhere x

theorem norm_apply_le (f : BUC k E F) (x : E) : ‖f x‖ ≤ ‖f‖ := (f.jetAt x).norm_le

theorem norm_le_iff {f : BUC k E F} {A : ℝ} : ‖f‖ ≤ A ↔ JetBoundOn k 1 1 (⇑f) univ A :=
  ⟨f.jetOn.weaken, fun h => h.sup_le univ_nonempty⟩

@[simp] theorem norm_const (c : F) : ‖(const c : BUC k E F)‖ = ‖c‖ :=
  le_antisymm (norm_le_iff.mpr (.const c)) ((const c : BUC k E F).norm_apply_le 0)

theorem dist_le_iff {f g : BUC k E F} {A : ℝ} :
    dist f g ≤ A ↔ ∀ x, djet k 1 1 (⇑f) x (⇑g) x ≤ A := by
  simp_rw [djet_eq_sub f.contDiff.contDiffAt g.contDiff.contDiffAt]
  rw [dist_eq_norm, norm_le_iff]
  exact ⟨fun h x => (h.everywhere x).le, fun h x _ => ⟨(f - g).contDiff.contDiffAt, h x⟩⟩

theorem djet_le (f g : BUC k E F) (x : E) : djet k 1 1 (⇑f) x (⇑g) x ≤ dist f g :=
  dist_le_iff.mp le_rfl x

theorem dist_apply_le (f g : BUC k E F) (x : E) : dist (f x) (g x) ≤ dist f g :=
  dist_le_djet.trans (f.djet_le g x)

instance : NormedSpace 𝕜 (BUC k E F) :=
  ⟨fun c f => norm_le_iff.mpr (f.jetOn.const_smul c)⟩

end Norm

end BUC

namespace FastVorticity
fast_space 𝕜 (BUC k E F)
end FastVorticity

namespace BUC
open scoped FastVorticity

section Maps

variable (𝕜)

def evalCLM (x : E) : BUC k E F →L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => (f.norm_apply_le x).trans (one_mul _).ge)

@[simp] theorem evalCLM_apply (x : E) (f : BUC k E F) : evalCLM 𝕜 x f = f x := rfl

theorem dist_iter_le (f g : BUC k E F) (hi : i ≤ k) (x : E) :
    dist (iteratedFDeriv ℝ i (⇑f) x) (iteratedFDeriv ℝ i (⇑g) x) ≤ dist f g * i.factorial := by
  rw [dist_eq_norm, dist_eq_norm,
    ← fun_iteratedFDeriv_sub_apply (f.smooth hi) (g.smooth hi)]
  exact ((f - g).jetAt x).iter_unit hi

def order (f : BUC k E F) (h : l ≤ k) : BUC l E F :=
  ⟨f, f.bc.order h, fun i hi => f.uc i (hi.trans h)⟩

@[simp] theorem coe_order (f : BUC k E F) (h : l ≤ k) : ⇑(f.order h) = ⇑f := rfl

theorem norm_order_le (f : BUC k E F) (h : l ≤ k) : ‖f.order h‖ ≤ ‖f‖ :=
  norm_le_iff.mpr (f.jetOn.order h)

def orderCLM (h : l ≤ k) : BUC k E F →L[𝕜] BUC l E F :=
  LinearMap.mkContinuous
    { toFun := fun f => f.order h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => (f.norm_order_le h).trans (one_mul _).ge)

@[simp] theorem orderCLM_apply (h : l ≤ k) (f : BUC k E F) : orderCLM 𝕜 h f = f.order h := rfl

end Maps

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → BUC k E F) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (evalCLM ℝ x) f s

instance : ContinuousEval (BUC k E F) E F where
  continuous_eval := continuous_prod_of_continuous_lipschitzWith _ 1 continuous fun x =>
    .of_dist_le_mul fun f g => by simpa using f.dist_apply_le g x

/-! ## Completeness -/

theorem tendsto_iff {ι : Type*} {p : Filter ι} {u : ι → BUC k E F} {f : BUC k E F} :
    Tendsto u p (𝓝 f) ↔ ∀ i ≤ k, TendstoUniformly (fun n => iteratedFDeriv ℝ i ⇑(u n))
      (iteratedFDeriv ℝ i (⇑f)) p := by
  trans Tendsto (fun z => djet k 1 1 (⇑f) z.2 ⇑(u z.1) z.2) (p ×ˢ ⊤) (𝓝 0)
  swap
  · rw [tendsto_djet_zero_iff zero_lt_one]
    simp_rw [tendstoUniformly_iff_tendsto, tendsto_uniformity_iff_dist_tendsto_zero]
  constructor
  · intro h
    refine squeeze_zero (fun _ => djet_nonneg ..) (fun _ => djet_le ..) ?_
    simpa using (tendsto_const_nhds (x := f)).dist (h.comp tendsto_fst)
  · intro hd
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(hd.eventually (gt_mem_nhds (half_pos hε))).curry] with n hn
    rw [dist_comm]
    exact (dist_le_iff.mpr (fun x => le_of_lt (eventually_top.mp hn x))).trans_lt (half_lt_self hε)

instance [CompleteSpace F] : CompleteSpace (BUC k E F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  let g i x := limUnder atTop fun n => iteratedFDeriv ℝ i ⇑(u n) x
  let f x := iterBase E F (g 0 x)
  have h : ∀ i ≤ k, TendstoUniformly (fun n => iteratedFDeriv ℝ i ⇑(u n)) (g i) atTop := by
    intro i hi
    have hc : UniformCauchySeqOn (fun n => iteratedFDeriv ℝ i ⇑(u n)) atTop univ := by
      refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / i.factorial) (by positivity)
      exact ⟨N, fun m hm n hn x _ => ((u m).dist_iter_le _ hi x).trans_lt
        ((lt_div_iff₀ (by positivity)).mp (hN m hm n hn))⟩
    exact tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto
      (fun _ hx => (hc.cauchySeq hx).tendsto_limUnder))
  obtain ⟨A, hA⟩ := hu.isBounded_range.exists_norm_le
  obtain ⟨hf, hg⟩ := of_iter_limit (f := f) isOpen_univ g (fun _ _ => rfl)
    (.of_forall fun n => (u n).jetOn.weaken (hA _ (mem_range_self n)))
    (fun i hi => (tendstoUniformlyOn_univ.mpr (h i hi)).tendstoLocallyUniformlyOn)
  have hl : ∀ i ≤ k, TendstoUniformly (fun n => iteratedFDeriv ℝ i ⇑(u n))
      (iteratedFDeriv ℝ i f) atTop := fun i hi => by
    rw [show iteratedFDeriv ℝ i f = g i from funext fun _ => hg i hi trivial]
    exact h i hi
  exact ⟨⟨f, ⟨A, hf⟩, fun i hi => (hl i hi).uniformContinuous
    (Frequently.of_forall fun n => (u n).uc i hi)⟩, tendsto_iff.mpr hl⟩

open scoped Uniformity

theorem uc_djet (f : BUC k E F) :
    Tendsto (fun z => djet k 1 1 (⇑f) z.1 (⇑f) z.2) (𝓤 E) (𝓝 0) :=
  (uc_iff_djet zero_lt_one).mp f.uc

section Shift

def shift (f : BUC k E F) (a : E) : BUC k E F :=
  ⟨fun x => f (a + x), f.bc.shift a, fun i hi => by
    rw [iteratedFDeriv_comp_add_left']
    exact (f.uc i hi).comp (uniformContinuous_const.add uniformContinuous_id)⟩

variable (f : BUC k E F)

@[simp] theorem shift_apply (a x : E) : f.shift a x = f (a + x) := rfl

@[simp] theorem shift_zero : f.shift 0 = f := by ext; simp

@[simp] theorem shift_shift (a b : E) : (f.shift a).shift b = f.shift (a + b) := by
  ext; simp only [shift_apply, add_assoc]

@[simp] theorem norm_shift (a : E) : ‖f.shift a‖ = ‖f‖ := by
  have h (g : BUC k E F) b : ‖g.shift b‖ ≤ ‖g‖ := norm_le_iff.mpr (g.jetOn.shift b)
  exact le_antisymm (h f a) (by simpa using h (f.shift a) (-a))

variable (𝕜) in
def shiftLI (a : E) : BUC k E F →ₗᵢ[𝕜] BUC k E F where
  toFun g := g.shift a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' g := g.norm_shift a

@[simp] theorem shiftLI_apply (a : E) : shiftLI 𝕜 a f = f.shift a := rfl

@[simp] theorem dist_shift (g : BUC k E F) (a : E) : dist (f.shift a) (g.shift a) = dist f g :=
  (shiftLI ℝ a).dist_map f g

theorem uniformContinuous_shift : UniformContinuous f.shift := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp
    (f.uc_djet.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨δ, hδ, fun a b hab => lt_of_le_of_lt (dist_le_iff.mpr fun x => ?_) (half_lt_self hε)⟩
  exact (djet_shift a b).le.trans (le_of_lt (h (by simpa)))

theorem continuous_shift : Continuous f.shift := f.uniformContinuous_shift.continuous

theorem continuous_shift_joint : Continuous (fun z : BUC k E F × E => z.1.shift z.2) :=
  continuous_prod_of_continuous_lipschitzWith _ 1 continuous_shift fun a =>
    (shiftLI ℝ a).isometry.lipschitzWith

theorem uniformContinuous : UniformContinuous (⇑f) := by
  simpa [Function.comp_def] using (evalCLM ℝ 0).uniformContinuous.comp f.uniformContinuous_shift

end Shift

/-! ## Operators -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedSpace 𝕜 G] [NormedSpace 𝕜 H]

theorem uc_of_shift {f : E → F} (hf : BoundedContDiff k f) {B : E → ℝ} (h : Tendsto B (𝓝 0) (𝓝 0))
    (hb : ∀ a, JetBoundOn k 1 1 (fun x => f (a + x) - f x) univ (B a)) :
    ∀ i ≤ k, UniformContinuous (iteratedFDeriv ℝ i f) := by
  refine (uc_iff_djet (σ := 1) zero_lt_one).mpr ?_
  have hd : Tendsto (fun p : E × E => p.1 - p.2) (uniformity E) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [← dist_eq_norm]
    exact tendsto_uniformity_iff_dist_tendsto_zero.mp tendsto_id
  refine squeeze_zero (fun _ => djet_nonneg ..) ?_ (h.comp hd)
  rintro ⟨x, y⟩
  refine (djet_iff hf.contDiff.contDiffAt hf.contDiff.contDiffAt).mpr ?_
  simpa [← add_assoc] using ((hb (x - y)).everywhere y).rebase

theorem tendsto_shift (f : BUC k E F) :
    Tendsto (fun a => ‖f.shift a - f‖) (𝓝 0) (𝓝 0) := by
  simpa using ((f.continuous_shift.tendsto 0).sub (tendsto_const_nhds (x := f))).norm

/-- Lift a bounded translation-equivariant linear map to BUC. -/
def liftCLM (L : BUC k E F →ₗ[𝕜] E → G) (C : ℝ)
    (hb : ∀ f, JetBoundOn l 1 1 (L f) univ (C * ‖f‖))
    (hs : ∀ f a x, L (shift f a) x = L f (a + x)) :
    BUC k E F →L[𝕜] BUC l E G :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        have bc : BoundedContDiff l (L f) := ⟨_, hb f⟩
        ⟨L f, bc, uc_of_shift bc (B := fun a => C * ‖f.shift a - f‖)
          (by simpa using f.tendsto_shift.const_mul C) (fun a => by
            have h : (fun x => L f (a + x) - L f x) = L (f.shift a - f) := by
              rw [map_sub]
              funext x; exact congrArg (· - L f x) (hs f a x).symm
            rw [h]
            exact hb _)⟩
      map_add' := fun f g => ext (congrFun (L.map_add f g))
      map_smul' := fun c f => ext (congrFun (L.map_smul c f)) }
    C (fun f => norm_le_iff.mpr (hb f))

def mapCLM (L : F →L[𝕜] G) : BUC k E F →L[𝕜] BUC k E G :=
  liftCLM
    { toFun := fun f x => L (f x)
      map_add' := fun f g => funext fun x => L.map_add (f x) (g x)
      map_smul' := fun c f => funext fun x => L.map_smul c (f x) }
    ‖L‖ (fun f => f.jetOn.map (L.restrictScalars ℝ))
    (fun _ _ _ => rfl)

@[simp] theorem mapCLM_apply (L : F →L[𝕜] G) (f : BUC k E F) (x : E) :
    mapCLM L f x = L (f x) := rfl

theorem differentiableAt (f : BUC (k + 1) E F) : DifferentiableAt ℝ (⇑f) x :=
  f.contDiff.contDiffAt.differentiableAt (by simp)

variable (𝕜) in
def fderivCLM : BUC (k + 1) E F →L[𝕜] BUC k E (E →L[ℝ] F) :=
  liftCLM
    { toFun := fun f => fderiv ℝ (⇑f)
      map_add' := fun f g =>
        funext fun _ => fderiv_fun_add f.differentiableAt g.differentiableAt
      map_smul' := fun c f => funext fun _ => fderiv_fun_const_smul f.differentiableAt c }
    (k + 1) (fun f => by
      change JetBoundOn _ _ _ (fderiv ℝ (⇑f)) _ _
      simpa using f.jetOn.fderiv zero_lt_one)
    (fun f a x => fderiv_comp_add_left (f := ⇑f) ..)

@[simp] theorem coe_fderivCLM (f : BUC (k + 1) E F) :
    ⇑(fderivCLM 𝕜 f) = fderiv ℝ (⇑f) := rfl

section Bilin

variable (L : F →L[𝕜] G →L[𝕜] H)

lemma bilinOn (f : BUC k E F) (g : BUC k E G) :
    JetBoundOn k 1 1 (fun x => L (f x) (g x)) univ (‖L‖ * (‖f‖ * ‖g‖)) := by
  have h := f.jetOn.bilin (L.bilinearRestrictScalars ℝ) g.jetOn
  rw [ContinuousLinearMap.norm_bilinearRestrictScalars] at h
  exact h

def bilin (f : BUC k E F) (g : BUC k E G) : BUC k E H :=
  have bc : BoundedContDiff k (fun x => L (f x) (g x)) := ⟨_, bilinOn L f g⟩
  ⟨_, bc, uc_of_shift bc (B := fun a =>
    ‖L‖ * (‖f.shift a - f‖ * ‖g‖) + ‖L‖ * (‖f‖ * ‖g.shift a - g‖))
    (by
      simpa using ((f.tendsto_shift.mul_const ‖g‖).const_mul ‖L‖).add
        ((g.tendsto_shift.const_mul ‖f‖).const_mul ‖L‖))
    (fun a => by
      simpa only [sub_apply, map_sub, _root_.sub_apply, sub_add_sub_cancel,
          shift_apply, norm_shift] using
        (bilinOn L (f.shift a - f) (g.shift a)).add (bilinOn L f (g.shift a - g)))⟩

@[simp] theorem bilin_apply (f : BUC k E F) (g : BUC k E G) (x : E) :
    bilin L f g x = L (f x) (g x) := rfl

theorem norm_bilin_le (f : BUC k E F) (g : BUC k E G) :
    ‖bilin L f g‖ ≤ ‖L‖ * (‖f‖ * ‖g‖) :=
  norm_le_iff.mpr (bilinOn L f g)

def bilinCLM : BUC k E F →L[𝕜] BUC k E G →L[𝕜] BUC k E H :=
  let M : BUC k E F →ₗ[𝕜] BUC k E G →ₗ[𝕜] BUC k E H :=
    LinearMap.mk₂ 𝕜 (bilin L)
      (fun f f' g => ext fun x => L.map_add₂ (f x) (f' x) (g x))
      (fun c f g => ext fun x => L.map_smul₂ c (f x) (g x))
      (fun f g g' => ext fun x => (L (f x)).map_add (g x) (g' x))
      (fun c f g => ext fun x => (L (f x)).map_smul c (g x))
  M.mkContinuous₂ ‖L‖ fun f g => (norm_bilin_le L f g).trans (mul_assoc ..).ge

@[simp] theorem bilinCLM_apply (f : BUC k E F) (g : BUC k E G) :
    bilinCLM L f g = bilin L f g := rfl

end Bilin

def ofBC {f : E → F} (hf : BoundedContDiff (k + 1) f) : BUC k E F :=
  ⟨f, hf.order (Nat.le_succ _), fun i hi => by
    obtain ⟨A, hA⟩ : BoundedContDiff 1 (iteratedFDeriv ℝ i f) := (hf.order (by omega)).iter
    refine (LipschitzWith.of_dist_le_mul (K := ⟨A, (hA.everywhere 0).nonneg⟩)
      fun x y => ?_).uniformContinuous
    rw [dist_eq_norm, dist_eq_norm]
    exact hA.norm_sub_le_unit le_rfl (convex_univ) trivial trivial⟩

@[simp] theorem coe_ofBC {f : E → F} (hf : BoundedContDiff (k + 1) f) : ⇑(ofBC hf) = f := rfl

end BUC

end JetBounds

end

end OAI.Analysis.Calculus
