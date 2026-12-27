module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert
public import Mathlib.Analysis.InnerProductSpace.Completion


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Orbit
open Set _root_.Filter Filter Metric Bornology Topology RS CAT MeasureTheory
open scoped Real NNReal ENNReal
open Complex (I)


variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A PSD form on a finite dimensional space factors through a Euclidean quotient. -/
lemma factor {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : V → V → ℝ) (nonneg : ∀ x, 0 ≤ B x x) (symm : ∀ x y, B x y = B y x)
    (add : ∀ x y z, B (x+y) z = B x z + B y z)
    (smul : ∀ (r : ℝ) x y, B (r • x) y = r * B x y) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (L : V →ₗ[ℝ] E),
      Function.Surjective L ∧ ∀ x, ‖L x‖ ^ 2 = B x x := by
  let c : PreInnerProductSpace.Core ℝ V :=
    { inner := B
      re_inner_nonneg := nonneg
      conj_inner_symm := fun x y => symm y x
      add_left := add
      smul_left := fun x y r => smul r x y }
  let : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore c
  let L := (SeparationQuotient.mkCLM ℝ V).toLinearMap
  have h : Function.Surjective L := SeparationQuotient.surjective_mk
  refine ⟨_, inferInstance, inferInstance, .of_surjective L h, L, h, fun x => ?_⟩
  change ‖SeparationQuotient.mk x‖ ^ 2 = B x x
  rw [SeparationQuotient.norm_mk]
  exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) _

variable (X A) in
structure Base where
  e : Primitive X
  φ : A → X
  lip : LipAt φ 1
  eqv (g : A) (hg : IsUnit g) :
    ∃ p : X → X, Isometry p ∧
      (∀ f : ℂ → X, e.mass (p ∘ f) = e.mass f) ∧
      ∀ h : A, IsUnit h → p (φ h) = φ (g * h)

lemma near_unit {g : A} (hg : IsUnit g) : ∀ᶠ x in 𝓝 g, IsUnit x :=
  Units.isOpen.mem_nhds hg

lemma cont_inv {g : A} (hg : IsUnit g) : ContinuousAt Ring.inverse g :=
  NormedRing.inverse_continuousAt hg.unit


lemma Base.transfer (o : Base X A) (g : A) (hg : IsUnit g)
    {a b : A} (ha : IsUnit a) (hb : g * a = b) (hs : HasSpeed o.φ b) :
    HasSpeed o.φ a ∧ speed o.φ a = fun u => speed o.φ b (g * u) := by
  let L := ContinuousLinearMap.mul ℝ A g
  change L a = b at hb
  subst b
  obtain ⟨p,hp,-,he⟩ := o.eqv g hg
  have eq : p ∘ o.φ =ᶠ[𝓝 a] o.φ ∘ L := (near_unit ha).mono he
  obtain ⟨hs₁,hs₂⟩ := hs.comp_eq L.hasFDerivAt
  rw [← speed_congr eq] at hs₂
  apply hasSpeed_of
  intro u v
  have := (hs₁.congr eq.symm) u v
  rw [hs₂] at this
  simpa only [Function.comp_apply, hp.dist_eq] using! this

lemma Base.diff (o : Base X A) : HasSpeed o.φ 1 := by
  borelize A
  have he : ∃ᵐ g : A ∂Measure.addHaar, IsUnit g ∧ LipAt o.φ g :=
    frequently_ae_iff.mpr (Measure.measure_pos_of_mem_nhds _
      ((near_unit isUnit_one).and o.lip.eventually)).ne'
  obtain ⟨g,⟨hg,hl⟩,hs⟩ := (he.and_eventually (ae_hasSpeed o.φ)).exists
  exact (o.transfer g hg isUnit_one (mul_one g) (hs hl)).1

variable (X A E) in
structure Lift extends Base X A where
  L : A →L[ℝ] E
  surj : Function.Surjective L
  norm_L (u) : ‖L u‖ = speed φ 1 u

lemma Base.exists_lift (o : Base X A) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
       (_ : FiniteDimensional ℝ E) (p : Lift X A E), p.toBase = o := by
  let B (u v) := HasSpeed.cross o.φ 1 v u / 2
  have diag (u) : B u u = speed o.φ 1 u ^ 2 := by
    dsimp [B, HasSpeed.cross]
    rw [← two_smul ℝ u, o.diff.smul]
    norm_num; ring
  obtain ⟨E,_,_,_,L,hL,hd⟩ := factor B (fun x => diag x ▸ sq_nonneg _)
    (fun x y => congrArg (· / 2) (HasSpeed.cross_symm _ _ y x))
    (fun x y z => by simp [B, o.diff.cross_add, add_div])
    (fun r x y => by simp [B, o.diff.cross_smul, mul_div_assoc])
  refine ⟨E,inferInstance,inferInstance,inferInstance,⟨o, L.toContinuousLinearMap, hL, fun x => ?_⟩,rfl⟩
  exact (sq_eq_sq₀ (norm_nonneg (L x)) (o.diff.nonneg x)).mp ((hd x).trans (diag x))

namespace Lift

variable (o : Lift X A E)

omit [FiniteDimensional ℝ E] in
lemma trace_orbit [FiniteDimensional ℝ E] (o : Lift X A E)
    {f : ℂ → A} {D : ℂ →L[ℝ] A} {z} (hf : HasFDerivAt f D z)
    (hu : IsUnit (f z)) :
    dirDensity (o.φ ∘ f) z = (‖o.L (Ring.inverse (f z) * D 1)‖ ^ 2 +
      ‖o.L (Ring.inverse (f z) * D I)‖ ^ 2) / 2 := by
  obtain ⟨h,h'⟩ := o.transfer _ hu.ringInverse hu (Ring.inverse_mul_cancel _ hu) o.diff
  rw [(h.comp hf).trace, (h.comp_eq hf).2, h', o.norm_L, o.norm_L]

omit [FiniteDimensional ℝ A] in
lemma trace_flat [FiniteDimensional ℝ A]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (o : Lift X A E)
    {f : ℂ → A} {D : ℂ →L[ℝ] A} {z} (hf : HasFDerivAt f D z) :
    dirDensity (o.L ∘ f) z = (‖o.L (D 1)‖ ^ 2 + ‖o.L (D I)‖ ^ 2) / 2 := by
  have h := o.L.hasFDerivAt.comp z hf
  rw [h.hasSpeed.trace, h.speed_eq, h.speed_eq]
  rfl

end Lift

def r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma rpos (n) : 0 < r n := by unfold r; positivity

lemma rlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma rlim' : Tendsto r atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨rlim, Eventually.of_forall rpos⟩

section zoom

def zoom (n : ℕ) (a : A) : A := 1 + r n • a

omit [FiniteDimensional ℝ A] in
lemma tendsto_zoom [FiniteDimensional ℝ A]
    {u : ℕ → A} {a} (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => zoom n (u n)) atTop (𝓝 1) := by
  simpa [zoom] using tendsto_const_nhds (x := (1 : A)) |>.add (rlim.smul hu)

def rn (n : ℕ) : ℝ≥0 := ⟨r n, (rpos n).le⟩

@[simp] lemma rn_val (n) : (rn n : ℝ) = r n := rfl

omit [FiniteDimensional ℝ A] in
lemma zoom_lip [FiniteDimensional ℝ A]
    (n) : LipschitzWith (rn n) (zoom n : A → A) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp [zoom, dist_smul₀, abs_of_pos (rpos n)]

namespace Lift

variable (o : Lift X A E)

omit [FiniteDimensional ℝ E] in
lemma dist_limit [FiniteDimensional ℝ E] (o : Lift X A E)
    {u v : ℕ → A} {a b} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => dist (o.φ (zoom n (u n))) (o.φ (zoom n (v n))) / r n) atTop
      (𝓝 (dist (o.L a) (o.L b))) := by
  rw [dist_eq_norm, ← map_sub, o.norm_L]
  exact o.diff.tendsto rlim' hu hv

def map (u : ℕ → ℂ → A) (n : ℕ) : ℂ → X := o.φ ∘ zoom n ∘ u n

lemma trace_limit {f : ℂ → A} {u : ℕ → ℂ → A} {z : ℂ}
    (hu : Tendsto (fun n => u n z) atTop (𝓝 (f z))) (hf : DifferentiableAt ℝ f z)
    (hd : ∀ᶠ n in atTop, DifferentiableAt ℝ (u n) z)
    (ht : ∀ v, Tendsto (fun n => fderiv ℝ (u n) z v) atTop (𝓝 (fderiv ℝ f z v))) :
    Tendsto (fun n => dirDensity (o.map u n) z / r n ^ 2) atTop
      (𝓝 (dirDensity (o.L ∘ f) z)) := by
  rw [o.trace_flat hf.hasFDerivAt]
  have ht' (v : ℂ) : Tendsto
      (fun n => ‖o.L (Ring.inverse (zoom n (u n z)) * fderiv ℝ (u n) z v)‖ ^ 2)
      atTop (𝓝 (‖o.L (fderiv ℝ f z v)‖ ^ 2)) := by
    have h := ((cont_inv isUnit_one).tendsto.comp (tendsto_zoom hu)).mul (ht v)
    simpa using ((o.L.continuous.tendsto _).comp h).norm.pow 2
  refine (((ht' _).add (ht' _)).div_const 2).congr' ?_
  filter_upwards [hd, (tendsto_zoom hu).eventually (near_unit isUnit_one)] with n hn hunit
  have h : HasFDerivAt (zoom n ∘ u n) (r n • fderiv ℝ (u n) z) z :=
    (hn.hasFDerivAt.const_smul (r n)).const_add 1
  dsimp only [map]
  rw [o.trace_orbit h hunit]
  simp only [smul_apply, mul_smul_comm, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (rpos n), Function.comp_apply]
  have := rpos n
  field_simp

end Lift
end zoom
end BSD.Ad.Orbit
namespace BSD.Ad.Orbit
open Set _root_.Filter Filter Metric Bornology Topology RS CAT MeasureTheory
open scoped Real NNReal ENNReal
open Complex (I)


variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
 [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Equi-Lipschitz on compacta, pointwise convergence, a.e. derivative convergence. -/
structure Approaches (u : ℕ → ℂ → V) (f : ℂ → V) : Prop where
  good : LocallyLipschitz f
  val (z) : Tendsto (fun n => u n z) atTop (𝓝 (f z))
  lip {K : Set ℂ} (hK : IsCompact K) :
    ∃ L, ∀ᶠ n in atTop, LipschitzOnWith L (u n) K
  jet : ∀ᵐ z : ℂ, DifferentiableAt ℝ f z ∧
    (∀ᶠ n in atTop, DifferentiableAt ℝ (u n) z) ∧
    ∀ v, Tendsto (fun n => fderiv ℝ (u n) z v) atTop (𝓝 (fderiv ℝ f z v))

namespace Approaches

variable {u : ℕ → ℂ → V} {f : ℂ → V}

omit [FiniteDimensional ℝ V] in
lemma bound [FiniteDimensional ℝ V] {u : ℕ → ℂ → V} {f : ℂ → V}
    (hu : Approaches u f) {K} (hK : IsCompact K) :
    ∃ C, ∀ᶠ n in atTop, ∀ z ∈ K, ‖u n z‖ ≤ C := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨L,hL⟩ := hu.lip (hK.insert 0)
  refine ⟨L * R + (‖f 0‖ + 1), ?_⟩
  filter_upwards [hL, (hu.val 0).norm.eventually (gt_mem_nhds (lt_add_one _))]
    with n hn h0 z hz
  refine (norm_le_norm_add_norm_sub (u n 0) (u n z)).trans ?_
  rw [← dist_eq_norm, dist_comm, add_comm]
  exact add_le_add ((hn.dist_le_mul _ (mem_insert_of_mem 0 hz)
    _ (mem_insert _ _)).trans (by gcongr; exact hR hz)) h0.le

lemma fixed (hf : LocallyLipschitz f) : Approaches (fun _ => f) f where
  good := hf
  val _ := tendsto_const_nhds
  lip hK := by
    obtain ⟨L,hL⟩ := lipschitz_compact hK (fun z _ => hf z)
    exact ⟨L, .of_forall fun _ => hL⟩
  jet := by
    have h (n : ℕ) : ∀ᵐ z : ℂ, z ∈ closedBall 0 n →
        DifferentiableWithinAt ℝ f (closedBall 0 n) z := by
      obtain ⟨L,hL⟩ := lipschitz_compact (isCompact_closedBall 0 (n : ℝ)) (fun z _ => hf z)
      exact hL.ae_differentiableWithinAt_of_mem
    filter_upwards [ae_all_iff.mpr h] with z hz
    obtain ⟨n,hn⟩ := exists_nat_gt (dist z 0)
    have hd := (hz n hn.le).differentiableAt (closedBall_mem_nhds_of_mem hn)
    exact ⟨hd, .of_forall fun _ => hd, fun _ => tendsto_const_nhds⟩

omit [FiniteDimensional ℝ V] in
lemma constants [FiniteDimensional ℝ V]
    {x : ℕ → V} {a} (hx : Tendsto x atTop (𝓝 a)) :
    Approaches (fun n _ => x n) (fun _ => a) where
  good _ := lipAt_const
  val _ := hx
  lip _ := ⟨0, .of_forall fun _ => (LipschitzWith.const _).lipschitzOnWith⟩
  jet := by simp

omit [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
lemma pair [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {u : ℕ → ℂ → V} {f : ℂ → V}
    (hu : Approaches u f) {t : ℕ → ℂ → W} {g} (ht : Approaches t g) :
    Approaches (fun n z => (u n z, t n z)) (fun z => (f z, g z)) where
  good := hu.good.prodMk ht.good
  val z := (hu.val z).prodMk_nhds (ht.val z)
  lip hK := by
    obtain ⟨L,hL⟩ := hu.lip hK
    obtain ⟨M,hM⟩ := ht.lip hK
    exact ⟨_, hL.mp (hM.mono fun _ hg hf => hf.prodMk hg)⟩
  jet := by
    filter_upwards [hu.jet, ht.jet] with z ⟨hf,hf',hf''⟩ ⟨hg,hg',hg''⟩
    refine ⟨hf.prodMk hg, (hf'.and hg').mono (fun _ h => h.1.prodMk h.2), fun v => ?_⟩
    rw [(hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv]
    refine ((hf'' v).prodMk_nhds (hg'' v)).congr' ?_
    filter_upwards [hf', hg'] with n a b
    rw [(a.hasFDerivAt.prodMk b.hasFDerivAt).fderiv]; rfl

omit [FiniteDimensional ℝ W] in
lemma post [FiniteDimensional ℝ W] {u : ℕ → ℂ → V} {f : ℂ → V}
    (hu : Approaches u f) {p : V → W} (hp : ContDiff ℝ 1 p) :
    Approaches (fun n => p ∘ u n) (p ∘ f) where
  good := hp.locallyLipschitz.comp hu.good
  val z := (hp.continuous.tendsto _).comp (hu.val z)
  lip hK := by
    obtain ⟨L,hL⟩ := hu.lip hK
    obtain ⟨C,hC⟩ := hu.bound hK
    obtain ⟨M,hM⟩ := lipschitz_compact (isCompact_closedBall 0 C)
      (fun x _ => hp.locallyLipschitz x)
    refine ⟨M*L, ?_⟩
    filter_upwards [hL,hC] with n h b
    exact hM.comp h (fun z hz => mem_closedBall_zero_iff.mpr (b z hz))
  jet := by
    have hd := hp.differentiable (by simp)
    filter_upwards [hu.jet] with z ⟨hf,hf',hf''⟩
    refine ⟨(hd _).comp _ hf, hf'.mono (fun _ h => (hd _).comp _ h), fun v => ?_⟩
    rw [fderiv_comp z (hd _) hf]
    have hc : Continuous (fun x : (V →L[ℝ] W) × V => x.1 x.2) :=
      continuous_fst.clm_apply continuous_snd
    refine ((hc.tendsto _).comp
      ((((hp.continuous_fderiv (by simp)).tendsto _).comp (hu.val z)).prodMk_nhds
      (hf'' v))).congr' ?_
    filter_upwards [hf'] with n h
    rw [fderiv_comp z (hd _) h]
    rfl

lemma smul {t : ℕ → ℂ → ℝ} {g} (ht : Approaches t g) (hu : Approaches u f) :
    Approaches (fun n z => t n z • u n z) (fun z => g z • f z) :=
  (ht.pair hu).post (p := fun x => x.1 • x.2) (by fun_prop)

lemma splice (hu : Approaches u f) {t v} (ht : Approaches t f)
    (hv : LocallyLipschitz (v : ℂ → ℝ)) :
    Approaches (fun n z => u n z + v z • (t n z - u n z)) f := by
  have := ((hu.pair ht).pair (fixed hv)).post
    (p := fun x => x.1.1 + x.2 • (x.1.2 - x.1.1)) (by fun_prop)
  simpa [Function.comp_def] using this

end Approaches

/-- Zooming a smooth test gives an approach to the linearization. -/
def test (f : ℂ → V) (z : ℂ) (n : ℕ) (w : ℂ) : V :=
  (r n)⁻¹ • (f (z + r n • w) - f z)

omit [FiniteDimensional ℝ V] in
lemma blows_into [FiniteDimensional ℝ V]
    {s : Set V} {z} (hs : s ∈ 𝓝 z) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ w : V, ‖w‖ ≤ R → z + r n • w ∈ s := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [(rlim.mul_const R).eventually (gt_mem_nhds ((zero_mul R).symm ▸ hε))]
    with n hn w hw
  apply h
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (rpos n)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (rpos n).le) hn

omit [FiniteDimensional ℝ V] in
lemma approaches_test [FiniteDimensional ℝ V]
    {f : ℂ → V} {z} (hf : ContDiffAt ℝ 1 f z) :
    Approaches (test f z) (fderiv ℝ f z) where
  good := (fderiv ℝ f z).lipschitzWith.locallyLipschitz
  val _ := tangent_fderiv (hf.differentiableAt (by simp)).hasFDerivAt rlim' tendsto_const_nhds
  lip hK := by
    obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨L,s,hs,h⟩ := hf.lipAt
    refine ⟨L, ?_⟩
    filter_upwards [blows_into hs R] with n hn
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have h' := h.dist_le_mul _ (hn a (mem_closedBall_zero_iff.mp (hR ha)))
      _ (hn b (mem_closedBall_zero_iff.mp (hR hb)))
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg (rpos n).le] at h'
    rw [test, test, dist_smul₀, norm_inv, Real.norm_of_nonneg (rpos n).le,
      inv_mul_le_iff₀ (rpos n), dist_sub_right]
    exact h'.trans (by apply le_of_eq; ring)
  jet := by
    filter_upwards with w
    have ht : Tendsto (fun n => z + r n • w) atTop (𝓝 z) := (tendsto_ray z w).comp rlim'
    have hd : ∀ᶠ n in atTop, HasFDerivAt (test f z n) (fderiv ℝ f (z + r n • w)) w := by
      filter_upwards [ht.eventually (hf.eventually (by simp))] with n hn
      have hl : HasFDerivAt (fun w => z + r n • w)
          (r n • ContinuousLinearMap.id ℝ ℂ) w :=
        ((hasFDerivAt_id _).const_smul (r n)).const_add z
      have h := ((((hn.differentiableAt (by simp)).hasFDerivAt.comp w hl).sub_const
        (f z)).const_smul (r n)⁻¹)
      convert! h using 1
      apply ContinuousLinearMap.ext; intro x
      simp [(rpos n).ne']
    refine ⟨(fderiv ℝ f z).differentiableAt, hd.mono (fun _ h => h.differentiableAt),
      fun v => ?_⟩
    rw [(fderiv ℝ f z).hasFDerivAt.fderiv]
    refine (((hf.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).tendsto.comp ht).congr' ?_
    filter_upwards [hd] with n hn
    rw [hn.fderiv]; rfl

lemma larger {s : Set ℂ} (h : IsBounded s) :
    ∃ K, IsCompact K ∧ ∀ z ∈ s, K ∈ 𝓝 z := by
  obtain ⟨R,hR⟩ := h.subset_ball 0
  exact ⟨_, isCompact_closedBall 0 R, fun _ hz => closedBall_mem_nhds_of_mem (hR hz)⟩

namespace Approaches

variable {u : ℕ → ℂ → A} {f : ℂ → A} (o : Lift X A E)

omit [FiniteDimensional ℝ E] in
lemma map_lip [FiniteDimensional ℝ E] {u : ℕ → ℂ → A} {f : ℂ → A} (o : Lift X A E)
    (hu : Approaches u f) {K} (hK : IsCompact K) :
    ∃ C, ∀ᶠ n in atTop, LipschitzOnWith (C * rn n) (o.map u n) K := by
  obtain ⟨L,s,hs,h⟩ := o.lip
  obtain ⟨R,hR⟩ := hu.bound hK
  obtain ⟨M,hM⟩ := hu.lip hK
  refine ⟨L * M, ?_⟩
  filter_upwards [blows_into hs R, hR, hM] with n h₁ h₂ h₃
  rw [mul_assoc, mul_comm M]
  exact h.comp ((zoom_lip n).comp_lipschitzOnWith h₃) (fun z hz => h₁ _ (h₂ z hz))

lemma map_good (hu : Approaches u f) {s} (h : IsBounded s) :
    ∀ᶠ n in atTop, ∀ z ∈ s, LipAt (o.map u n) z := by
  obtain ⟨K,hK,hs⟩ := larger h
  obtain ⟨L,hL⟩ := hu.map_lip o hK
  exact hL.mono fun _ hl z hz => hl.lipAt (hs z hz)

lemma limit_dir (hu : Approaches u f) {s} (h : IsBounded s) (hs : MeasurableSet s) :
    Tendsto (fun n => ((dir X).mass (o.map u n)).real s / r n ^ 2) atTop
      (𝓝 (((dir E).mass (o.L ∘ f)).real s)) := by
  obtain ⟨K,hK,hk⟩ := larger h
  obtain ⟨L,hL⟩ := hu.map_lip o hK
  rw [dir_mass_real hs (fun z _ => o.L.lipschitzWith.lipAt.comp (hu.good z))]
  refine Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun n z => dirDensity (o.map u n) z / r n ^ 2)
    (fun _ => (L : ℝ) ^ 2) ?_ ?_ (integrableOn_const h.measure_lt_top.ne) ?_)
  · filter_upwards [hu.map_good o h] with n hn
    rw [integral_div, dir_mass_real hs hn]
  · filter_upwards [hu.map_good o h] with n hn
    exact ((aemeasurable_dirDensity hn).div_const _).aestronglyMeasurable
  · filter_upwards [hu.map_good o h, hL] with n hn hl
    filter_upwards [ae_hasSpeed_of_lip hn, ae_restrict_mem hs] with z hd hz
    rw [Real.norm_of_nonneg (div_nonneg (dirDensity_nonneg _ _) (sq_nonneg _)),
      div_le_iff₀ (pow_pos (rpos n) _)]
    simpa [mul_pow] using hd.dir_bound_lip (hk z hz) hl
  · filter_upwards [ae_restrict_of_ae hu.jet] with z ⟨hf,hd,ht⟩
    exact o.trace_limit (hu.val z) hf hd ht

end Approaches

section compactSupport
variable {K : Set ℂ} {M : Type*} [MetricSpace M]

def Out (K : Set ℂ) (f : ℂ → M) : Prop := ∃ x, ∀ z ∉ K, f z = x

omit [MetricSpace M] in
lemma Out.comp [MetricSpace M]
    {f : ℂ → M} (hf : Out K f) {Y : Type*} [MetricSpace Y] (p : M → Y) :
    Out K (p ∘ f) :=
  hf.elim fun x h => ⟨p x, fun z hz => congrArg p (h z hz)⟩

lemma Out.larger (hK : IsCompact K) : ∃ J, IsCompact J ∧
    ∀ (f : ℂ → M), Out K f → ∀ L, LipschitzOnWith L f J → LipschitzWith L f := by
  obtain ⟨p,hp⟩ : Kᶜ.Nonempty := nonempty_compl.mpr hK.ne_univ
  obtain ⟨R,hR,hK⟩ := hK.isBounded.subset_closedBall_lt 0 p
  refine ⟨_, isCompact_closedBall p (R+R), fun f ⟨x,hx⟩ L h => ?_⟩
  have sub := hK.trans (closedBall_subset_closedBall (show R ≤ R+R by linarith))
  have key (a b) (ha : a ∈ K) : dist (f a) (f b) ≤ L * dist a b := by
    by_cases hb : b ∈ closedBall p (R+R)
    · exact h.dist_le_mul _ (sub ha) _ hb
    · rw [hx b (mt (@sub b) hb), ← hx p hp]
      apply (h.dist_le_mul a (sub ha) p (mem_closedBall_self (by linarith))).trans
      gcongr
      rw [mem_closedBall] at hb
      linarith [mem_closedBall.mp (hK ha), dist_triangle b a p, dist_comm a b]
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  by_cases ha : a ∈ K
  · exact key a b ha
  by_cases hb : b ∈ K
  · rw [dist_comm, dist_comm a]
    exact key b a hb
  rw [hx a ha, hx b hb, dist_self]; positivity

lemma Out.total {f : ℂ → M} (hf : Out K f) (hK : IsCompact K)
    (c : Charge M) (hc : ∀ x, c.mass (fun _ : ℂ => x) = 0) :
    (c.mass f).real univ = (c.mass f).real K := by
  obtain ⟨x,hx⟩ := hf
  have he : ∀ z ∈ Kᶜ, f =ᶠ[𝓝 z] (fun _ => x) :=
    fun _ hz => (hK.isClosed.isOpen_compl.eventually_mem hz).mono hx
  rw [measureReal_def, ← measure_add_measure_compl hK.measurableSet,
    c.congr hK.measurableSet.compl he, hc, Measure.coe_zero, Pi.zero_apply, add_zero]
  rfl

def Lift.delta (o : Lift X A E) (u : ℕ → ℂ → A) (s : Set ℂ) (n : ℕ) : ℝ :=
  ((o.e.mass (o.map u n)).real s - ((dir X).mass (o.map u n)).real s) / r n ^ 2

/-- Anomaly tends to zero on compactly supported approaches, by flat zoom. -/
lemma Approaches.limit_zero (o : Lift X A E) {u : ℕ → ℂ → A} {f}
    (hu : Approaches u f) (hK : IsCompact K)
    (hu' : ∀ n, Out K (u n)) (hf : Out K f) :
    Tendsto (o.delta u K) atTop (𝓝 0) := by
  have hout := hf.comp o.L
  have hm (n) : Out K (o.map u n) := ((hu' n).comp (zoom n)).comp o.φ
  obtain ⟨_,hJ,h⟩ := Out.larger (M := E) hK
  obtain ⟨_,hl⟩ := lipschitz_compact hJ
    (fun z _ => o.L.lipschitzWith.lipAt.comp (hu.good z))
  have hflat := h _ hout _ hl
  obtain ⟨_,hJ,h⟩ := Out.larger (M := X) hK
  obtain ⟨C,hC⟩ := hu.map_lip o hJ
  choose s hs using o.surj
  refine Tendsto.congr' ?_ (Primitive.flat_limit (fun _ => o.e) (.of_forall rpos)
    (fun n x => o.φ (zoom n (s x))) ?_ hK hflat hout (F := o.map u) C ?_ ?_ ?_)
  · filter_upwards with n
    rw [(hm n).total hK _ o.e.mass_const, (hm n).total hK _ dir_const]
    rfl
  · intro x y
    simpa only [hs] using o.dist_limit (a := s x) (b := s y)
      tendsto_const_nhds tendsto_const_nhds
  · filter_upwards [hC] with n hn
    refine ⟨?_, hm n⟩
    simpa only [← rn_val, ← NNReal.coe_mul, Real.toNNReal_coe] using h _ (hm n) _ hn
  · intro z
    simpa only [hs, dist_self] using!
      o.dist_limit (b := s (o.L (f z))) (hu.val z) tendsto_const_nhds
  · rw [hout.total hK _ dir_const]
    refine (hu.limit_dir o hK.isBounded hK.measurableSet).congr' ?_
    filter_upwards with n
    rw [(hm n).total hK _ dir_const]

end compactSupport
end BSD.Ad.Orbit

end OAI.NumberTheory.BirchSwinnertonDyer
