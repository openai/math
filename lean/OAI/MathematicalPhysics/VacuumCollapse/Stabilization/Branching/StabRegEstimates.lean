module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegCanonical
import Mathlib.LinearAlgebra.Vandermonde
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierYoung
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBilinear
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Spacetime regularity estimates

We establish the deterministic estimates behind the regularity arguments.
In particular, temporal differentiation in a mixed gauge with spatial Sobolev
norm costs one time cube order; we lose no cube order passing back, thanks
to scalarization and the mean value theorem. We relate these gauges to
the pure spacetime cube gauges. We include the extension of representatives
at time ends; and some applications of spatial extension and
paradifferential estimates to canonical regularity and the wave operators.

This module proves `RegAPI`, `WaveRegAPI` and `CanonLogAPI`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open scoped Extensions.Matrix
open SmoothBranching

sb_fix_matrix
open scoped FastGround

/-! ## Extension at the ends of a slab

If a field is intrinsically C^k on a slab, it has a representative C^k including
ends (that is, C^k on a neighborhood of the slab). Standard reflection argument:
use a linear combination of different reflection slopes to match moments.
-/

namespace SlabExtension

variable {ι X E : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : ι → X → X} {s u : Set X} {w c : ι → ℝ} {f : X → E} {k : ℕ}

def Moments (k : ℕ) (w c : ι → ℝ) : Prop :=
  ∀ j ≤ k, ∑ i, c i * w i ^ j = 1

/-- Reflect by maps with normal slopes wᵢ and identity tangential part.
Differentiate the extension on both sides. In the normal part one gains
a factor wᵢ in each term; by induction those extensions are again smooth,
since moments suffice for both parts. -/
theorem glue (hs : (s ∪ u) ∩ closure s ⊆ s) (hu : (s ∪ u) ∩ closure u ⊆ u)
    (hq : UniqueDiffOn ℝ s)
    (hm : ∀ i, MapsTo (R i) u s) (he : ∀ i, EqOn (R i) id (s ∩ u))
    (P : X →L[ℝ] X)
    (hd : ∀ i x, HasFDerivAt (R i) (w i • P + (ContinuousLinearMap.id ℝ X - P)) x)
    (hc : Moments k w c) (hf : ContDiffOn ℝ k f s) :
    ∃ g, ContDiffOn ℝ k g (s ∪ u) ∧ EqOn g f s ∧
      EqOn g (∑ i, fun x => c i • f (R i x)) u := by
  classical
  induction k generalizing E c
  all_goals
    let a := ∑ i, fun x => c i • f (R i x)
    let g := s.piecewise f a
    have gs : EqOn g f s := piecewise_eqOn ..
    have gu : EqOn g a u := by
      intro x hx
      by_cases h : x ∈ s
      · rw [gs h]
        unfold a
        simp only [Finset.sum_apply, he _ (show x ∈ s ∩ u from ⟨h,hx⟩), ← Finset.sum_smul]
        have hw : ∑ i, c i = 1 := by simpa using hc 0 (Nat.zero_le _)
        rw [hw, one_smul, id_eq]
      · exact ite_eq_right h
    refine ⟨g, ?_, gs, gu⟩
  case zero =>
    have ua : ContinuousOn a u := by
      simp only [a, Finset.sum_fn]
      exact continuousOn_finsetSum _ fun i _ => continuousOn_const.smul
        (hf.continuousOn.comp (fun x _ => (hd i x).continuousAt.continuousWithinAt) (hm i))
    rw [Nat.cast_zero, contDiffOn_zero]
    refine fun x hx => ContinuousWithinAt.union ?_ ?_
    · by_cases h : x ∈ closure s
      · exact hf.continuousOn.congr gs _ (hs ⟨hx,h⟩)
      · exact (HasFDerivWithinAt.of_notMem_closure (𝕜 := ℝ) (f' := 0) h).continuousWithinAt
    · by_cases h : x ∈ closure u
      · exact ua.congr gu _ (hu ⟨hx,h⟩)
      · exact (HasFDerivWithinAt.of_notMem_closure (𝕜 := ℝ) (f' := 0) h).continuousWithinAt
  case succ k ih _ _ =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hq] at hf
    let Q := ContinuousLinearMap.id ℝ X - P
    obtain ⟨A,hA,A₁,A₂⟩ := ih (c := fun i => c i * w i)
      (fun j hj => by simpa only [mul_assoc, ← pow_succ'] using hc (j+1) (by omega))
      (hf.2.2.clm_comp (contDiffOn_const (c := P)))
    obtain ⟨B,hB,B₁,B₂⟩ := ih (fun j hj => hc j (by omega))
      (hf.2.2.clm_comp (contDiffOn_const (c := Q)))
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    refine fun x hx => ⟨s ∪ u, by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
      by simp, A+B, fun y hy => .union ?_ ?_, hA.add hB⟩
    · by_cases h : y ∈ closure s
      · have hy' := hs ⟨hy,h⟩
        rw [Pi.add_apply, A₁ hy', B₁ hy', ← ContinuousLinearMap.comp_add]
        unfold Q
        rw [add_sub_cancel, ContinuousLinearMap.comp_id]
        exact (hf.1 y hy').hasFDerivWithinAt.congr gs (gs hy')
      · exact .of_notMem_closure h
    · by_cases h : y ∈ closure u
      · have hy' := hu ⟨hy,h⟩
        rw [Pi.add_apply, A₂ hy', B₂ hy', Finset.sum_apply, Finset.sum_apply,
          ← Finset.sum_add_distrib]
        refine .congr (.sum fun i _ => ?_) gu (gu hy')
        have d := ((hf.1 _ (hm i hy')).hasFDerivWithinAt.comp y
          (hd i y).hasFDerivWithinAt (hm i)).const_smul (c i)
        rw [ContinuousLinearMap.comp_add, smul_add, ContinuousLinearMap.comp_smul,
          smul_smul] at d
        exact d
      · exact .of_notMem_closure h

open Matrix in
theorem moments (k : ℕ) :
    ∃ w c : Fin (k+1) → ℝ, (∀ i, w i ∈ Icc (-1) 0) ∧ Moments k w c := by
  let w (i : Fin (k+1)) := -(i:ℝ) / (k+1)
  have hw : Function.Injective w := fun _ _ h =>
    Fin.ext (Nat.cast_injective (neg_injective ((div_left_inj' (by positivity)).mp h)))
  let A := vandermonde w
  refine ⟨w, 1 ᵥ* A⁻¹, ?_, ?_⟩
  · intro i
    have h : (i:ℝ) < k+1 := by exact_mod_cast i.isLt
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
      div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)⟩
  · have h : 1 ᵥ* A⁻¹ ᵥ* A = 1 := by
      rw [vecMul_vecMul, nonsing_inv_mul A
        (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hw)), vecMul_one]
    exact fun j hj => congrFun h ⟨j, by omega⟩

open Branching.Ground SmoothBranching.Ground

variable {T : Set ℝ} {g : V 4 → E}

def slab (T : Set ℝ) : Set (V 4) := {z | z 0 ∈ T}

/-- Extend at left end, if present. -/
theorem left (hT : Span T) (hf : ContDiffOn ℝ k g (slab T)) :
    ∃ S f, Span S ∧ T ⊆ S ∧ (∀ t ∈ T, ∃ t' ∈ S, t' < t) ∧
      ContDiffOn ℝ k f (slab S) ∧ EqOn f g (slab T) := by
  by_cases h : ∀ t ∈ T, ∃ t' ∈ T, t' < t
  · exact ⟨T,g,hT,Subset.rfl,h,hf,fun _ _ => rfl⟩
  push Not at h
  obtain ⟨t, ht, low⟩ := h
  obtain ⟨x,hx,y,hy,hxy⟩ := hT.nontrivial.exists_lt
  have hty := (low _ hx).trans_lt hxy
  let a := 2*t-y
  have ha : a < t := by unfold a; linarith
  let U := Icc a t
  obtain ⟨w,c,hw,hc⟩ := moments k
  let p : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let e : V 4 := Pi.single 0 1
  let P := p.smulRight e
  let L i := w i • P + (ContinuousLinearMap.id ℝ _ - P)
  let R i z := L i z + ((1-w i)*t) • e
  have hR i z : R i z = z + ((1-w i)*(t-z 0)) • e := by
    change w i • (z 0 • e) + (z - z 0 • e) + _ = _
    module
  have hs : (slab T ∪ slab U) ∩ closure (slab T) ⊆ slab T := by
    rintro z ⟨hz,h⟩
    rcases hz with hz | hz
    · exact hz
    · have htz : z ∈ {b : V 4 | t ≤ b 0} := closure_minimal (s := slab T)
        (fun v hz => low (v 0) hz) (isClosed_le continuous_const (continuous_apply 0)) h
      change z 0 ∈ T
      rw [hz.2.antisymm htz]
      exact ht
  have hu : (slab T ∪ slab U) ∩ closure (slab U) ⊆ slab U := by
    exact fun z h => (isClosed_Icc.preimage p.continuous).closure_subset h.2
  have hm : ∀ i, MapsTo (R i) (slab U) (slab T) := by
    intro i z hz
    obtain ⟨hz₁,hz₂⟩ := hz
    obtain ⟨h₁,h₂⟩ := hw i
    unfold a at hz₁
    apply hT.convex.ordConnected.out ht hy
    simp only [hR, e, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    constructor <;> nlinarith
  have he : ∀ i, EqOn (R i) id (slab T ∩ slab U) := by
    intro i z hz
    have hz' := hz.2.2.antisymm (low _ hz.1)
    rw [hR, hz', sub_self, mul_zero, zero_smul, add_zero, id_eq]
  obtain ⟨f,hf',eq,_⟩ := glue hs hu hT.uniqueDiffOn_slab hm he P
    (fun i _ => (L i).hasFDerivAt.add_const _) hc hf
  have hv : Convex ℝ (T ∪ U) := (IsPreconnected.union t ht (right_mem_Icc.mpr ha.le)
    hT.convex.isPreconnected isPreconnected_Icc).convex
  exact ⟨_,f,⟨hv,hT.nontrivial.mono subset_union_left⟩,subset_union_left,
    fun _ hz => ⟨a, .inr ⟨le_rfl,ha.le⟩, ha.trans_le (low _ hz)⟩,hf',eq⟩

open scoped Pointwise in
theorem extend (hT : Span T) (hf : ContDiffOn ℝ k g (slab T)) :
    ∃ f, (∀ z ∈ slab T, ContDiffAt ℝ k f z) ∧ EqOn f g (slab T) := by
  obtain ⟨S,f,hS,hTS,h₁,hf,e⟩ := left hT hf
  have nS : Span (-S) := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hS.nontrivial
    exact ⟨hS.convex.neg,-x, by simpa, -y, by simpa, by simpa⟩
  obtain ⟨U,F,hU,hSU,h₂,hF,e'⟩ :=
    left nS (hf.comp contDiffOn_id.neg (fun _ hz => hz))
  have neg {x} (hx : x ∈ S) : -x ∈ -S := by simpa
  refine ⟨fun z => F (-z), fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨a,ha,ha'⟩ := h₁ _ hz
    obtain ⟨b,hb,hb'⟩ := h₂ _ (neg (hTS hz))
    refine ContDiffAt.comp _ (hF.contDiffAt ?_) contDiffAt_id.neg
    have : U ∈ 𝓝 (-z 0) := mem_of_superset (Icc_mem_nhds hb' (neg_lt_neg ha'))
      (hU.convex.ordConnected.out hb (hSU (neg ha)))
    exact (continuous_apply 0).continuousAt.preimage_mem_nhds this
  · simpa using ((e' (show -z ∈ slab (-S) from neg (hTS hz))).trans (by simpa using e hz))

end SlabExtension

namespace Ground
open SmoothBranching.Ground

open SmoothBranching.Gauge Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Ground E} {T : Set ℝ} {X : Set (V 3)} {k j : ℕ} {r s : ℝ}

theorem Iso_class_rep' [CompleteSpace E] (hu : Iso (k+1) T u r) (hT : Span T) :
    ∃ v : Ground E, EqOn v u T ∧ v.Class k T := by
  have hc := (cube_ofNorm_iff.mp hu).2.contDiffOn zero_lt_one zero_lt_one
    (.inr ⟨convex_slab hT.convex, hT.interior_slab_nonempty⟩) (Nat.lt_succ_self _)
  obtain ⟨v,hv,e⟩ := SlabExtension.extend hT hc
  refine ⟨Ground.curry v, fun t ht => funext fun x => ?_, ?_⟩
  · exact (e (show tx t x ∈ SlabExtension.slab T from ht)).trans (uncurry_tx ..)
  · simpa only [Class, uncurry_curry] using! fun t ht x => hv (tx t x) ht

/-! ## Temporal differentiation for cubes -/

theorem time_iff (hT : Span T) {f f' : ℝ → E}
    (hd : ∀ t ∈ T, HasDerivWithinAt f (f' t) T t)
    (hc : ContinuousOn f' T) :
    ofNorm.cube (j+1) T f r ↔ ofNorm.cube 0 T f r ∧ ofNorm.cube j T f' r := by
  let L := ContinuousLinearMap.toSpanSingletonLIE ℝ E
  have e : EqOn (fderivWithin ℝ f T) (L ∘ f') T :=
    fun _ ht => (hd _ ht).hasFDerivWithinAt.fderivWithin (hT.uniqueDiffOn _ ht)
  have he : ofNorm.cube j T f' r ↔ ofNorm.cube j T (fderivWithin ℝ f T) r := by
    rw [show ofNorm = (ofNorm.pull L : Gauge E) from
      Gauge.ext fun _ _ => by change ‖_‖ ≤ _ ↔ ‖L _‖ ≤ _; rw [L.norm_map], cube_pull_iff]
    exact ⟨fun h => cube_congr h e.symm, fun h => cube_congr h e⟩
  rw [he]
  have hfd : DifferentiableOn ℝ f T := fun _ ht => (hd _ ht).differentiableWithinAt
  constructor
  · intro h
    refine ⟨cube_of_le h (Nat.zero_le _), cube_ofNorm_iff.mpr ⟨h.1, ?_⟩⟩
    simpa only [div_one] using (cube_ofNorm_iff.mp h).2.derivWithin
      zero_lt_one zero_lt_one (.inr ⟨hT.convex,hT.interior_nonempty⟩) hfd
      ((L.continuous.comp_continuousOn hc).congr e)
  · rintro ⟨h,h'⟩
    refine ⟨h.1, fun b hb t ha ht => ?_⟩
    rcases b.axes.eq_empty_or_nonempty with hz | ⟨i,hi⟩
    · exact h.2 b (by simp [Box.dim, hz]) t ha ht
    · have he' : (b.erase i).dim ≤ j := by
        rw [← Box.dim_erase_add_one hi] at hb
        omega
      refine (ha.cdif_le_via_deriv ht hT.convex hfd hi (h'.2 _ he')).trans_eq ?_
      rw [Box.step_erase_axes hi]; ring

theorem cprod (hc : u.ClassOn k T X) {t x} (ht : t ∈ T) (hx : x ∈ X) :
    ContDiffAt ℝ k (Function.uncurry u) (t,x) := by
  have e : Function.uncurry u = u.uncurry ∘ txCLE 3 :=
    funext fun _ => (uncurry_tx ..).symm
  rw [e]
  exact (hc _ ht _ hx).comp (f := txCLE 3) (t,x) ((txCLE 3).contDiff.contDiffAt)

theorem cspace (hc : u.ClassOn k T X) {t x} (ht : t ∈ T) (hx : x ∈ X) :
    ContDiffAt ℝ k (u t) x :=
  (cprod hc ht hx).comp _ (contDiffAt_const.prodMk contDiffAt_id)

theorem ctime (hc : u.ClassOn k T X) {t x} (ht : t ∈ T) (hx : x ∈ X) :
    ContDiffAt ℝ k (fun y => u y x) t :=
  (cprod hc ht hx).comp (f := fun y => (y,x)) t (contDiffAt_id.prodMk contDiffAt_const)

theorem RgOn_dt_iff' (hc : u.ClassOn 1 T X) (hT : Span T) :
    RgOn k (j+1) T X u r ↔ RgOn k 0 T X u r ∧ RgOn k j T X u.dt r := by
  have d (b : Box) (x : Cu (V 3)) (hx : b.At (x ∈ X)) (s : ℝ) :
      let D := fun v : Ground E => cdif b.axes (fun t => v t x)
      ofNorm.cube (j+1) T (D u) s ↔ ofNorm.cube 0 T (D u) s ∧ ofNorm.cube j T (D u.dt) s := by
    have e (v : Ground E) : cdif b.axes (fun t => v t x) = fun t => cdif b.axes (v t x) :=
      funext fun _ => cdif_apply ..
    dsimp only
    rw [e, e]
    exact time_iff hT
      (fun _ ht => hasDerivWithinAt_cdif fun _ hi =>
        ((ctime hc ht (hx hi)).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
      (fun _ ht => tendsto_cdif fun _ hi =>
        (ctime hc.dt ht (hx hi)).continuousAt.continuousWithinAt)
  constructor
  · intro h
    refine ⟨RgOn_of_le h le_rfl (Nat.zero_le _), ?_⟩
    have p := cube_flip h
    exact cube_flip (f := fun x t => u.dt t x) ⟨p.1, fun b hb x ha hx =>
      ((d b x hx _).mp (p.2 b hb x ha hx)).2⟩
  · rintro ⟨h,h'⟩
    exact cube_flip (f := fun x t => u t x) ⟨h.1, fun b hb x ha hx =>
      (d b x hx _).mpr ⟨(cube_flip h).2 b hb x ha hx, (cube_flip h').2 b hb x ha hx⟩⟩

theorem spatial_cdif (hc : u.ClassOn k T X) (b : Box) {t : Cu ℝ} (ht : b.At (t ∈ T)) :
    ContDiffOn ℝ k (cdif b.axes (u t)) X := by
  intro x hx
  rw [cdif, Finset.sum_fn]
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.sum fun a hi => ?_)
  exact (cspace hc (ht.vertex (Finset.mem_powerset.mp hi)) hx).const_smul
    ((-1:ℤ) ^ (b.axes \ a).card)

theorem spatial_dx (hc : u.ClassOn 1 T X) (b : Box) {t : Cu ℝ} (ht : b.At (t ∈ T)) (i) :
    EqOn (pd i (cdif b.axes (u t))) (cdif b.axes (u.dx i t)) X := by
  intro x hx
  rw [cdif, pd_sum, cdif, Finset.sum_apply]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, pd_const_smul]
    rfl
  · exact fun a hi => ((cspace hc (ht.vertex (Finset.mem_powerset.mp hi)) hx).const_smul
      ((-1:ℤ) ^ (b.axes \ a).card)).differentiableAt (by simp)

theorem RgOn_dx' (hu : RgOn (k+1) j T X u r) (hc : u.ClassOn 1 T X)
    (hX : IsOpen X) (i : Fin 3) : RgOn k j T X (u.dx i) r :=
  ⟨hu.1, fun b hb t ha ht => cube_congr
    (cube_pd (hu.2 b hb t ha ht) (by simpa using spatial_cdif hc b ht) hX i)
    (spatial_dx hc b ht i)⟩

theorem WS_dx' (hu : WS (s+1) j T u r) (hc : u.Class 1 T) (i : Fin 3) :
    WS s j T (u.dx i) r := by
  rw [WS, sob_add] at hu
  refine ⟨hu.1, fun b hb t ha ht => ?_⟩
  have e := spatial_dx (classOn_univ.mpr hc) b ht i
  rw [eqOn_univ] at e
  rw [← e]
  exact TorBall.take_pd (hu.2 b hb t ha ht)
    (by simpa [contDiffOn_univ] using spatial_cdif (classOn_univ.mpr hc) b ht) i

omit [NormedSpace ℝ E] in
theorem per_cdif (hp : u.Per T) (b : Box) {t : Cu ℝ} (ht : b.At (t ∈ T)) :
    TPer (cdif b.axes (u t)) := by
  intro x i
  rw [cdif_apply, cdif_apply]
  exact cdif_congr fun _ hi => hp _ (ht hi) x i

/-! ## Spatial conversions -/

theorem Rg_ws' [CompleteSpace E] (hu : Rg (k+1) j T u r) (hp : u.Per T) :
    WS k j T u (((3:ℕ)+1:ℝ)^k * r) := by
  refine ⟨mul_nonneg (by positivity) hu.1, fun b hb t ha ht => ?_⟩
  have h := hu.2 b hb t ha ht
  rw [mul_assoc]
  exact torBall_of_jnorm (per_cdif hp b ht)
    (contDiffOn_univ.mp (cube_contDiffOn h isOpen_univ))
    (fun x => cube_jnorm h isOpen_univ (mem_univ x))

theorem WS_rg' [FiniteDimensional ℝ E] (hu : WS (k+2) j T u r) :
    Rg k j T u (jetEmbedC 3 k (k+2) * r) := by
  have hk : k + ((3:ℕ):ℝ)/2 < k+2 := by norm_num
  have hC := (jetEmbedC_pos 3 k (k+2)).le
  refine ⟨mul_nonneg hC hu.1, fun b hb t ha ht => ?_⟩
  rw [mul_assoc]
  have h := hu.2 b hb t ha ht
  exact (cube_jnorm_open_iff convex_univ isOpen_univ
    (TorBall.contDiff h hk).contDiffOn).mpr
    ⟨mul_nonneg hC (TorBall.nonneg h),fun x _ => TorBall.jnorm_le h hk x⟩

/-! ## Time dependence of Fourier coefficients -/

variable {t : ℝ}

theorem uniform_prev (hc : u.Class k T) (hp : u.Per T) (ht : t ∈ T) :
    TendstoUniformly u (u t) (𝓝[T] t) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  let D := {p : ℝ × V 3 | dist (u t p.2) (u p.1 p.2) < ε}
  let K := Icc (0 : V 3) (0+1)
  have h : {t} ×ˢ K ⊆ interior D := by
    rintro ⟨y,x⟩ ⟨(rfl : y = t),-⟩
    have h₁ := ((hc.space ht).continuous.comp continuous_snd).continuousAt
      (x := (y,x))
    have h₂ := (cprod hc.onSpace ht (mem_univ x)).continuousAt
    exact mem_interior_iff_mem_nhds.mpr ((h₁.dist h₂).eventually_lt
      continuousAt_const (by simpa [Function.uncurry]))
  obtain ⟨U,V,hU,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior h
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (h₁ rfl))] with y hy hy' x
  obtain ⟨l,hl⟩ := exists_grid_Icc 0 x
  rw [← hp _ ht x l, ← hp _ hy x l]
  exact show (y,x + grid l) ∈ D from interior_subset (h₃ ⟨hy',h₂ hl⟩)

theorem slope_uniform (hc : u.Class 1 T) (hp : u.Per T) (hT : Span T) (ht : t ∈ T) :
    TendstoUniformly (slope u t) (u.dt t) (𝓝[T \ {t}] t) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendstoUniformly_iff.mp (uniform_prev hc.dt (hp.dt hc hT) ht) _ (half_pos hε))
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ,hδ,?_⟩
  rintro y ⟨hy,hy',hyt : y ≠ t⟩ x
  let S := Metric.ball t δ ∩ T
  have hd (z : ℝ) (hz : z ∈ S) : HasDerivWithinAt (fun z => z • u.dt t x - u z x)
      (u.dt t x - u.dt z x) S z := by
    simpa using! (((hasDerivAt_id z).smul_const (u.dt t x)).sub
      (hc.hasDerivAt hz.2 x)).hasDerivWithinAt (s := S)
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [← mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr (sub_ne_zero.mpr hyt)), ← norm_smul]
  have m := ((convex_ball t δ).inter hT.convex).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun z hz => by rw [← dist_eq_norm]; exact (h hz x).le)
    (show t ∈ S from ⟨Metric.mem_ball_self hδ,ht⟩) (show y ∈ S from ⟨hy,hy'⟩)
  rw [smul_sub]
  change ‖_ - (y-t) • ((y-t)⁻¹ • (u y x - u t x))‖ ≤ _
  rw [smul_inv_smul₀ (sub_ne_zero.mpr hyt), sub_smul, mul_comm]
  rwa [sub_sub_sub_comm]

theorem ray_slope (hc : u.Class 1 T) (hp : u.Per T) (hT : Span T) (ht : t ∈ T)
    (L : E →L[ℝ] ℝ) :
    WTendsto 1 (fun y => rayAnalyze L (slope u t y)) (𝓝[T \ {t}] t)
      (rayAnalyze L (u.dt t)) := by
  refine wtendsto_ray_uniform (hc.dt.space ht).continuous ?_ (slope_uniform hc hp hT ht) L
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_module]
  exact ((hc.space hy.1).continuous.sub (hc.space ht).continuous).const_smul _

/-- Scalarize the norm: a finite Fourier test of a scalar projection of the field. -/
structure Probe (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) where
  L : E →L[ℝ] ℝ
  hL : ‖L‖ ≤ 1
  z : Arr (Λ 3)
  hz : FinSupp z
  hb : Ball (sob s)⁻¹ z 1

variable (p : Probe E s)

def Probe.dot : Arr (Λ 3) →L[ℝ] ℂ :=
  ∑ i ∈ p.hz.finset, (starRingEnd ℂ) (p.z i) • ContinuousLinearMap.proj i

def Probe.test := p.dot.toLinearMap ∘ₗ rayAnalyze p.L

theorem test_eq (g : V 3 → E) :
    p.test g = Micro.pair p.z (rayAnalyze p.L g) := by
  rw [p.hz.pair_eq_sum_left]
  change p.dot _ = _
  rw [Probe.dot, sum_apply]
  rfl

theorem test_cube (hu : WS s j T u r) :
    ofNorm.cube j T (p.test ∘ u) r := by
  rw [← one_mul r]
  refine cube_map p.test ⟨zero_le_one, fun g a hg => ?_⟩ hu
  change ‖_‖ ≤ _
  rw [one_mul, test_eq]
  exact ball_iff_dual.mp (TorBall.test hg p.hL) _ p.hz p.hb

theorem of_test_cube (hr : 0 ≤ r) (hc : u.Class k T) (hp : u.Per T)
    (h : ∀ p : Probe E s, ofNorm.cube j T (p.test ∘ u) r) : WS s j T u r := by
  refine ⟨hr, fun b hb t ha ht => TorBall.of_test (per_cdif hp b ht)
    (contDiffOn_univ.mp (spatial_cdif hc.onSpace b ht)).continuous (fun L hL =>
      ball_iff_dual.mpr fun z hz hz' => ?_)⟩
  let p : Probe E s := ⟨L,hL,z,hz,hz'⟩
  have ht' : ‖p.test (cdif b.axes (u t))‖ ≤ r * b.step b.axes := by
    rw [map_cdif]
    exact (h p).2 b hb t ha ht
  rw [test_eq] at ht'
  exact ht'

theorem probe_iff (hc : u.Class 1 T) (hp : u.Per T) (hT : Span T) :
    ofNorm.cube (j+1) T (p.test ∘ u) r ↔
      ofNorm.cube 0 T (p.test ∘ u) r ∧ ofNorm.cube j T (p.test ∘ u.dt) r := by
  apply time_iff hT
  · intro t ht
    refine hasDerivWithinAt_iff_tendsto_slope.mpr ?_
    have e : slope (p.test ∘ u) t = p.test ∘ slope u t := by
      funext y
      simp only [slope_def_module, Function.comp_apply, map_smul, map_sub]
    rw [e]
    exact (p.dot.continuous.tendsto _).comp (ray_slope hc hp hT ht p.L).tendsto
  · intro t ht
    have h := wtendsto_ray_uniform (hc.dt.space ht).continuous
      (mem_of_superset self_mem_nhdsWithin fun y hy => (hc.dt.space hy).continuous)
      (uniform_prev hc.dt (hp.dt hc hT) ht) p.L
    exact (p.dot.continuous.tendsto _).comp h.tendsto

theorem WS_dt_iff' (hc : u.Class 1 T) (hT : Span T) :
    WS s (j+1) T u r ↔ WS s 0 T u r ∧ WS s j T u.dt r := by
  constructor
  · intro hu
    have hp := WS_per hu
    exact ⟨WS_of_le hu le_rfl (Nat.zero_le _), of_test_cube hu.1 hc.dt (hp.dt hc hT)
      fun p => ((probe_iff p hc hp hT).mp (test_cube p hu)).2⟩
  · rintro ⟨hu,h⟩
    exact of_test_cube hu.1 hc (WS_per hu) fun p =>
      (probe_iff p hc (WS_per hu) hT).mpr ⟨test_cube p hu, test_cube p h⟩

/-! ## Differentiation preserves spatial extendibility -/

variable {O : Set (V 3)} {st : Stencil 3}

theorem dt_sends (h : st.Inward O) (hT : Span T) (hc : u.Class 1 T)
    (he : ∀ t ∈ T, Physical.Sends (st.sextend O) (u t) (u t)) (ht : t ∈ T) :
    Physical.Sends (st.sextend O) (u.dt t) (u.dt t) := by
  have hp : u.Per T := fun _ ht => (he _ ht).per
  have : (𝓝[T \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp (hT.uniqueDiffOn _ ht).accPt
  refine ⟨hp.dt hc hT _ ht, (hc.dt.space ht).continuous, fun L => ?_⟩
  have hy := ray_slope hc hp hT ht L
  have hm : Maps 1 1 (st.sextend O) := by
    obtain ⟨_,_,hm⟩ := st.bd_sextend' 0
    simpa using (hm O h.torOpen.isOpen).maps
  refine tendsto_nhds_unique_of_eventuallyEq hy.tendsto (hy.map hm).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_module, map_smul, map_sub, LinearMap.map_smul_of_tower, map_sub,
    ← (he y hy.1).ray, ← (he t ht).ray]

variable [FiniteDimensional ℝ E]

theorem extend_sends (h : st.Inward O) {f : V 3 → E} (hs : 2 ≤ s)
    (hf : (torGauge (sob s)).mem f) :
    Physical.Sends (st.sextend O) f (st.extendPhys O f) := by
  obtain ⟨_,_,hm⟩ := st.bd_sextend' s
  exact TorBall.sends_lift_sob hf.choose_spec (hm O h.torOpen.isOpen).maps
    (st.flip_sextend' O) (by norm_num; linarith)

theorem dt_extendPhys' (h : st.Inward O) (hT : Span T) (hc : u.Class 1 T)
    (hu : ∀ t ∈ T, (torGauge (sob 5)).mem (u t))
    (he : ∀ t ∈ T, st.extendPhys O (u t) = u t)
    (ht : t ∈ T) {f : V 3 → E} (hs : 2 ≤ s)
    (hf : (torGauge (sob s)).mem f) (hf' : EqOn f (u.dt t) O) :
    st.extendPhys O f = u.dt t := by
  have d := dt_sends h hT hc (fun t ht => by
    simpa only [he t ht] using extend_sends h (by norm_num) (hu t ht)) ht
  refine (extend_sends h hs hf).unique ⟨d.per,d.continuous,fun L => ?_⟩
  conv_lhs => rw [d.ray]
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  obtain ⟨_,hf⟩ := hf
  let M := Complex.ofRealCLM.comp L
  exact Stencil.sextend_zero' h ((gone_analyze_iff' h.torOpen
    ((d.per.sub (TorBall.per hf)).map M)
    (M.continuous.comp (d.continuous.sub (TorBall.continuous hf)))).mpr
      (fun x hx => by simp [hf' hx]))

/-! ## Extension from intrinsic spacetime regularity -/

section
variable [ParaPhysAPI]

theorem local_ext (st : Stencil 3) (k : ℕ) (hk : 6 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O → ∀ {f : V 3 → E}, TPer (O.indicator f) → ∀ {r},
      (∀ X, IsOpen X → Convex ℝ X → X ⊆ O → ofNorm.cube (k+1) X f r) →
      let g := st.extendPhys O (O.indicator f)
      TorBall (sob (k-1)) g (C*r) ∧ EqOn g f O := by
  obtain ⟨C,hC,h⟩ := st.extendPhys_intrinsic (E := E) hk
  refine ⟨C,hC,fun {O} ho {f} hp {r} hf => ?_⟩
  have jet x (hx : x ∈ O) : ContDiffAt ℝ k f x ∧ ‖f x‖ ≤ r ∧
      ‖iteratedFDeriv ℝ k f x‖ ≤ r := by
    obtain ⟨ε,hε,hX⟩ := Metric.isOpen_iff.mp ho.torOpen.isOpen x hx
    have hx' := Metric.mem_ball_self (x := x) hε
    have hb := hf _ Metric.isOpen_ball (convex_ball ..) hX
    exact ⟨(cube_contDiffOn hb Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds _ hε),
      cube_apply hb hx',
      (iteratedFDeriv_le_jnorm le_rfl).trans (cube_jnorm hb Metric.isOpen_ball hx')⟩
  exact h ho hp (fun x hx => (jet x hx).1.contDiffWithinAt)
    (hf ∅ isOpen_empty convex_empty (empty_subset _)).1
    (fun x hx => (jet x hx).2.1) (fun x hx => (jet x hx).2.2)

theorem Tri_extendPhys_intrinsic' (st : Stencil 3) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O → ∀ {T : Set ℝ} {u : Ground E} {r : ℝ},
      Per (fun t => O.indicator (u t)) T →
      (∀ X, IsOpen X → Convex ℝ X → X ⊆ O → IsoOn (k+10) T X u r) →
      let v := fun t => st.extendPhys O (O.indicator (u t))
      Tri (k+8) k T v (C*r) ∧ ∀ t ∈ T, EqOn (v t) (u t) O := by
  choose c hc h using fun i : Fin (k+1) =>
    local_ext (E := E) st (k+9-i) (by omega)
  have he : ∀ᶠ C : ℝ in atTop, ∀ i, c i ≤ C :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨C,hC,hc'⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨C,hC,fun {O} ho {T u r} hp hu => ?_⟩
  have hr := (hu ∅ isOpen_empty convex_empty (empty_subset _)).1
  let d : (V 3 → E) →+ (V 3 → E) := ⟨⟨O.indicator, by simp⟩, O.indicator_add⟩
  have reg (i : Fin (k+1)) (X) (hx : IsOpen X) (hv : Convex ℝ X) (hs : X ⊆ O) :
      RgOn (k+9-i+1) i T X u r :=
    IsoOn_rg (hu _ hx hv hs) (by omega)
  refine ⟨⟨mul_nonneg hC.le hr, fun i =>
    ⟨mul_nonneg hC.le hr, fun b hb t ha ht => ?_⟩⟩, ?_⟩
  · have hh : TPer (d (cdif b.axes (u t))) := by
      rw [map_cdif]
      exact per_cdif hp b ht
    have est := (h i ho hh (fun X hx hv hs => (reg i X hx hv hs).2 b hb t ha ht)).1
    change TorBall _ (cdif b.axes (st.extendPhys O (d (u t)))) _
    rw [← map_cdif, ← map_cdif, show (k:ℝ)+8-i = ((k+9-i:ℕ):ℝ)-1 by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring, mul_assoc]
    exact est.mono (mul_le_mul_of_nonneg_right (hc' i) (mul_nonneg hr (b.step_nonneg _)))
  · exact fun _ ht => (h 0 ho (hp _ ht)
      (fun X hx hv hs => RgOn_apply (reg 0 X hx hv hs) ht)).2

end

public theorem makeRegAPI [ParaPhysAPI] : RegAPI where
  WS_rg k := ⟨_,jetEmbedC_pos _ k _,WS_rg'⟩
  Rg_ws _ := ⟨_,by positivity,Rg_ws'⟩
  RgOn_dt_iff := RgOn_dt_iff'
  WS_dt_iff := WS_dt_iff'
  RgOn_dx := RgOn_dx'
  WS_dx := WS_dx'
  Iso_class_rep := Iso_class_rep'
  WS_closed hs _ _ _ := isClosed_cube (isClosed_torBall
    (fits_one_sob (by norm_num; linarith)))
  WS_compact hs _ _ := isCompact_cube (isCompact_torBall_sob (by norm_num; linarith))
  WS_complete hs _ _ := (torGauge_valid _).cube_complete
    (torGauge_complete (fits_one_sob (by norm_num; linarith)))
  dt_extendPhys h hT hc hu he ht := dt_extendPhys' h hT hc hu he ht (by norm_num)
  Tri_extendPhys_intrinsic := Tri_extendPhys_intrinsic'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ground.makeRegAPI

/-! ## Logarithmic estimate for canonical fields -/

open SmoothBranching.Micro.ParaLocal

omit [FiniteDimensional ℝ E] in
theorem jet_bound (hc : u.Class 1 T) (ht : t ∈ T) (x : V 3) (hr : 0 ≤ r) :
    ‖u.j1 t x‖ ≤ r ↔ ‖u t x‖ ≤ r ∧ ‖u.dt t x‖ ≤ r ∧ ∀ i, ‖u.dx i t x‖ ≤ r := by
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hr]
  simp only [hc.grad ht, Fin.forall_fin_succ, derivSlice_succ]
  rfl

public theorem makeCanonLogAPI : CanonLogAPI where
  canon_tame {E} _ _ _ st := by
    obtain ⟨C,hC,h₀⟩ := st.canon_log0 (E:=E)
    obtain ⟨F,hF,h₁⟩ := st.canon_log1 (E:=E)
    let D := max (jetEmbedC 3 2 5) 3
    have hD : 3 ≤ D := le_max_right ..
    have hD' : 0 < D := by linarith
    have hs : ((2:ℕ):ℝ) + ((3:ℕ):ℝ)/2 < 5 := by norm_num
    refine ⟨max C F * D, by positivity, ?_⟩
    intro O ho T hT u B hu hc he t ht x A hA N
    have hB := hu.1
    rw [mul_assoc]
    rw [show D * (((N:ℝ)+1)*A + (dyad N)⁻¹*B) = logPrice (D*A) (D*B) N by unfold logPrice; ring]
    intro r
    have ha : A ≤ D*A := le_mul_of_one_le_left hA (by linarith)
    have hb := mul_nonneg hD'.le hB
    have hp := logPrice_nonneg (hA.trans ha) hb N
    let S := O ∩ st.halo x
    have hS (i) : O ∩ Metric.ball x (st.patch i).reach ⊆ S :=
      fun z hz => ⟨hz.1,mem_iUnion.mpr ⟨i,hz.2⟩⟩
    have jet {f : V 3 → E} (hf : TorBall (sob 5) f B) {j} (hj : j ≤ 2) (z) :
        ‖iteratedFDeriv ℝ j f z‖ ≤ D*B :=
      (hf.norm_iteratedFDeriv_le hs hj z).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) hB)
    have val {f : V 3 → E} (hf : TorBall (sob 5) f B) (hf' : st.extendPhys O f = f)
        (h : ∀ z ∈ S, ‖f z‖ ≤ A) : ‖f x‖ ≤ r := by
      refine (h₀ ho (by norm_num) ⟨_,hf⟩ hf' hS
        (fun _ _ => (hf.contDiff hs).contDiffAt.of_le (by decide))
        (hA.trans ha) hb (fun z hz => (h z hz).trans ha) ?_ N).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) hp)
      exact fun z _ => by
        simpa only [norm_iteratedFDeriv_one] using jet hf (by decide : 1 ≤ 2) z
    have hut := WS_apply hu ht
    have hud := WS_apply ((WS_dt_iff' hc hT).mp hu).2 ht
    have hd := dt_extendPhys' ho hT hc (fun _ hy => ⟨_,WS_apply hu hy⟩) he ht
      (by norm_num) ⟨_,hud⟩ (fun _ _ => rfl)
    refine ⟨val hut (he _ ht), fun hh => ?_⟩
    have hr : 0 ≤ r := mul_nonneg (le_max_of_le_left hC.le) hp
    have hz (z) (h : z ∈ S) := (jet_bound hc ht z hA).mp (hh z h)
    refine (jet_bound hc ht x hr).mpr ⟨val hut (he _ ht) (fun z h => (hz z h).1),
      val hud hd (fun z h => (hz z h).2.1), fun i => ?_⟩
    have hj (z) (h : z ∈ S) : ‖fderiv ℝ (u t) z‖ ≤ D*A :=
      (norm_fderiv_le_sum_pd _ _).trans ((Finset.sum_le_sum
        (fun i _ => (hz z h).2.2 i)).trans (by
          simpa using mul_le_mul_of_nonneg_right hD hA))
    have est := (h₁ ho (by norm_num) ⟨_,hut⟩ (he _ ht) hS
      (fun _ _ => by simpa using (hut.contDiff hs).contDiffAt)
      (hA.trans ha) hb (fun z h => (hz z h).1.trans ha)
      hj (fun z _ => jet hut le_rfl z)).2 N
    refine ((fderiv ℝ (u t) x).le_opNorm (Pi.single i 1)).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact est.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ground.makeCanonLogAPI

end Ground

/-! ## Wave operators -/

namespace Micro
open SmoothBranching.Micro
namespace WaveChoice
open SmoothBranching.Micro.WaveChoice

open Branching.WJ SmoothBranching.WJ

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {r s t : ℝ}

def fee (r s t : ℝ)
    (m : ParaCfg 3 → (V 3 → E →L[ℝ] F) → (V 3 → E) → (V 3 → F)) : Prop :=
  ∀ st, ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ c, c.stencil = st →
    ∀ {a A f B}, TorBall (sob r) a A → TorBall (sob s) f B →
      (torGauge (sob 5)).mem f → TorBall (sob t) (m c a f) (C * c.scale ^ p * A * B)

theorem fee_arith {A B C D L P Q x y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hl : 0 ≤ L) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (p q : ℕ) :
    C*x^p*(L*A)*(P*B) + D*y^q*(L*A)*(Q*B) ≤
      max 1 (C*L*P + D*L*Q) * (x+y)^max p q * A * B := by
  calc
    _ ≤ C*(x+y)^max p q*(L*A)*(P*B) + D*(x+y)^max p q*(L*A)*(Q*B) := by
        gcongr
        · exact (pow_le_pow_right₀ hx (le_max_left p q)).trans
            (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _)
        · exact (pow_le_pow_right₀ hy (le_max_right p q)).trans
            (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) _)
    _ = (C*L*P + D*L*Q) * (x+y)^max p q * A * B := by ring
    _ ≤ _ := by gcongr; exact le_max_right ..

omit [FiniteDimensional ℝ F] in
theorem fee_two
    (st st' : Stencil 3) (L : G →L[ℝ] E →L[ℝ] F) (P Q : E →ₗ[ℝ] E)
    {m : ParaCfg 3 → (V 3 → E →L[ℝ] F) → (V 3 → E) → (V 3 → F)}
    (h : fee r s t m) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {c d : ParaCfg 3}, c.stencil = st → d.stencil = st' →
      ∀ {l j A B}, TorBall (sob r) l A → TorBall (sob s) j B →
        (torGauge (sob 5)).mem j →
        TorBall (sob t) (-(m c (L ∘ l) (P ∘ j) + m d (L ∘ l) (Q ∘ j)))
          (C * (c.scale + d.scale)^p * A * B) := by
  obtain ⟨C,hC,p,h₁⟩ := h st
  obtain ⟨D,hD,q,h₂⟩ := h st'
  let P' := P.toContinuousLinearMap
  let Q' := Q.toContinuousLinearMap
  let R := C * ‖L‖ * ‖P'‖ + D * ‖L‖ * ‖Q'‖
  refine ⟨max 1 R, by positivity, max p q, ?_⟩
  rintro c d hc hd l j A B hl hj ⟨_,hj'⟩
  have bc := h₁ _ hc (hl.clm L) (hj.clm P') ⟨_,TorBall.clm hj' P'⟩
  have bd := h₂ _ hd (hl.clm L) (hj.clm Q') ⟨_,TorBall.clm hj' Q'⟩
  refine (bc.add bd).neg.mono ?_
  exact fee_arith hl.nonneg hj.nonneg hC.le hD.le (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) c.one_le_scale d.one_le_scale _ _

variable [ParaAPI]

theorem fee_main (s : ℝ) : fee 6 s s (E := E) (F := F)
    (fun c a f => physMul (some c) a f) := by
  intro st
  obtain ⟨C,hC,h⟩ := st.bd_phys_low (E:=E) (F:=F) (r:=6) (by norm_num) s
  norm_num only at h
  refine ⟨C,hC,⌈|s|⌉₊,fun c hc _ _ _ _ ha hf hf' => (h c hc ha hf hf').mono ?_⟩
  have hA := ha.nonneg
  have hB := hf.nonneg
  rw [← Real.rpow_natCast]
  gcongr
  · exact c.one_le_scale
  · exact Nat.le_ceil _

theorem fee_diff (hg : ParaGain 3 r s t 0) : fee r s t (E := E) (F := F)
    (fun c a f => physMul none a f - physMul (some c) a f) := by
  intro st
  have h := st.bd_sub_phys_poly (E:=E) (F:=F) hg
  norm_num only at h
  exact h

theorem tends (m : Option (ParaCfg 3)) (L : G →L[ℝ] E →L[ℝ] F) (P : E →ₗ[ℝ] E)
    {Z : Type} {q : Filter Z} {l : Z → V 3 → G} {j : Z → V 3 → E} {l₀ j₀ A B}
    (bl : ∀ᶠ z in q, TorBall (sob 7) (l z) A) (bj : ∀ᶠ z in q, TorBall (sob 6) (j z) B)
    (hl : Tendsto l q (𝓝 l₀)) (hj : Tendsto j q (𝓝 j₀)) :
    Tendsto (fun z => physMul m (L ∘ l z) (P ∘ j z)) q (𝓝 (physMul m (L ∘ l₀) (P ∘ j₀))) := by
  have hl' : Tendsto (fun z => L ∘ l z) q (𝓝 (L ∘ l₀)) := tendsto_pi_nhds.mpr fun x =>
    (L.continuous.tendsto _).comp (tendsto_pi_nhds.mp hl x)
  have hj' : Tendsto (fun z => P ∘ j z) q (𝓝 (P ∘ j₀)) := tendsto_pi_nhds.mpr fun x =>
    (P.toContinuousLinearMap.continuous.tendsto _).comp (tendsto_pi_nhds.mp hj x)
  cases m with
  | none =>
    exact tendsto_pi_nhds.mpr fun x =>
      ((continuous_fst.clm_apply continuous_snd).tendsto _).comp
        ((tendsto_pi_nhds.mp hl' x).prodMk_nhds (tendsto_pi_nhds.mp hj' x))
  | some c =>
    exact c.tendsto_phys' (by norm_num) (by norm_num)
      (bl.mono fun _ h => h.clm L) (bj.mono fun _ h => h.clm P.toContinuousLinearMap) hl' hj'

omit [FiniteDimensional ℝ F] [ParaAPI] in
theorem actual_bd [FiniteDimensional ℝ G]
    (L : G →L[ℝ] E →L[ℝ] F) (P : E →ₗ[ℝ] E) (hs : 5 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : V 3 → G} {j : V 3 → E} {A B},
      TorBall (sob s) l A → TorBall (sob s) j B →
      TorBall (sob s) (-(fun x => L (l x) (P (j x)))) (C * A * B) := by
  have h : SobProd 3 s s s := .inl ⟨by linarith,le_rfl,le_rfl,by norm_num; linarith⟩
  obtain ⟨C,_,hb⟩ := h.tor_bilin L
  let P' := P.toContinuousLinearMap
  refine ⟨max 1 (C * ‖P'‖), by positivity, fun {l j A B} hl hj =>
    (hb hl (hj.clm P')).neg.mono ?_⟩
  rw [mul_left_comm A, ← mul_assoc, ← mul_assoc]
  have := hl.nonneg
  have := hj.nonneg
  gcongr
  exact le_max_right ..

public theorem makeWaveRegAPI : WaveRegAPI where
  bd_physAccel_para {I K} _ _ _ _ st st' s := by
    simp only [physAccel_apply]
    exact (fee_two st st' (LC.residL I K) jetMain jetPot (fee_main s) : _)
  bd_physAccel_diff {I K} _ _ _ _ st st' _ _ _ hg := by
    obtain ⟨C,hC,p,h⟩ := fee_two st st' (LC.residL I K) jetMain jetPot (fee_diff hg)
    refine ⟨C,hC,p,fun hc hd _ _ _ _ hl hj hj' => ?_⟩
    rw [physAccel_apply, physAccel_apply, ← neg_sub', add_sub_add_comm]
    exact h hc hd hl hj hj'
  bd_physAccel_actual {I K} _ _ _ _ _ hs := by
    obtain ⟨C,hC,h⟩ := actual_bd (LC.residL I K) noTT hs
    refine ⟨C,hC,fun {l j _ _} hl hj => ?_⟩
    rw [funext (physAccel_actual l j)]
    exact h hl hj
  tendsto_physAccel {I K} _ _ _ _ c _ _ _ _ _ _ _ _ bl bj hl hj := by
    simp only [physAccel_apply]
    exact ((tends c.mainT (LC.residL I K) jetMain bl bj hl hj).add
      (tends c.potT (LC.residL I K) jetPot bl bj hl hj)).neg

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Micro.WaveChoice.makeWaveRegAPI

end WaveChoice
end Micro

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
