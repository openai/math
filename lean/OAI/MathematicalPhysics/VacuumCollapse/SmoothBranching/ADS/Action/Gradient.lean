module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIClip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Freight.Freight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole.AlgebraChassis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIPersonalize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge.Coefficients
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootProofFormPow

/-!
# The regular action equation and tile estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Gradient

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open CEFE Matrix Reflection RM Micro MeasureTheory Filter Set
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

open scoped PolyFamily
open Pack

/-!
## The gradient on physical fields

Lemmas towards the regular action equation of ADS xlocal.
We derive physical-side formulas allowing evaluation on piecewise
smooth data satisfying the wall condition. This includes evaluation
of the raw Hessian on such data, with spectral symmetry used to extend
the characterization of the raw part of the force from the physical
to the doubled region. That characterization (`Charged.tile`) includes
the pump and nonlinear contributions, subject to a pointwise check
on the tensors.

We also prove the clipped error and finite-propagation results.
Next section: the normalized operators, estimates on the gauge part of
the force, and assembly.
-/

section Physical

/-!
### Tiles and finite memory

Operators in this part of ADS xlocal are built up from differential
and finite-memory retarded operators. Thus although a gauge force
contains *adjoints*, one has exact interior localization formulas:
one can compute a tile of the force knowing the data on a slightly wider
interval. Here we set up the finite-propagation calculus, and prove
this localization with an L² estimate.
-/

section Buffers

variable {E F G I J K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Fintype I] [Fintype J] [Fintype K]

section
variable [Period]
variable {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {r s : ℝ}

lemma arc_continuous (t : ℝ) : Continuous (fun s => arc s t) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact (arc_sub_arc_le ..).trans (arc_le ..)

def Inside (t s : ℝ) (f : ESU → E) : Prop :=
  ∀ p, s < arc p.1 t → f p = 0

/-- Propagation checked on real smooth fields (with circular time
distance). -/
def Buffer (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ)) (r : ℝ)
    (T : COp I J) : Prop :=
  ∃ U, Enacts d e U T ∧
    ∀ {t s f}, Per f → Cm ESU ∞ f → Inside t s f → Inside t (s + r) (U f)

namespace Buffer
variable {S T : COp I J}

theorem mono (h : Buffer d e r T) (le : r ≤ s) : Buffer d e s T := by
  obtain ⟨U, a, b⟩ := h
  exact ⟨U, a, fun hp hf hx p hh => b hp hf hx p (lt_of_le_of_lt (by gcongr) hh)⟩

theorem add (h : Buffer d e r S) (k : Buffer d e r T) : Buffer d e r (S + T) := by
  obtain ⟨U, a, b⟩ := h
  obtain ⟨V, c, g⟩ := k
  exact ⟨_, a.add c, fun hp hf hx p hh =>
    add_eq_zero_iff_eq_neg.mpr (by rw [b hp hf hx p hh, g hp hf hx p hh, neg_zero])⟩

theorem sub (h : Buffer d e r S) (k : Buffer d e r T) : Buffer d e r (S - T) := by
  obtain ⟨U, a, b⟩ := h
  obtain ⟨V, c, g⟩ := k
  exact ⟨_, a.sub c, fun hp hf hx p hh =>
    sub_eq_zero.mpr ((b hp hf hx p hh).trans (g hp hf hx p hh).symm)⟩

theorem comp [BaseAPI] {e' : G ≃ₗ[ℝ] (K → ℝ)} {R : COp J K}
    (h : Buffer e e' s R) (k : Buffer d e r T) : Buffer d e' (r + s) (R ⊚ T) := by
  obtain ⟨U, a, b⟩ := h
  obtain ⟨V, c, g⟩ := k
  refine ⟨_, a.comp c, ?_⟩
  intro t l f hp hf hx
  rw [← add_assoc]
  exact b (c.per hp hf) (c.smooth hp hf) (g hp hf hx)

variable {U : (ESU → E) → ESU → F} [BaseAPI]

lemma null (a : Enacts d e U T) : U 0 = 0 := by
  simpa only [MatOp.ap_zero, rfn_zero] using (a.rfn SwiftC.zero).symm

theorem germ (a : Enacts d e U T)
    (h : ∀ {p f g}, f =ᶠ[𝓝 p] g → U f p = U g p) : Buffer d e 0 T := by
  refine ⟨_, a, ?_⟩
  intro t s f _ _ hx p hp
  rw [add_zero] at hp
  have hh := ((arc_continuous t).comp continuous_fst).continuousAt (x := p)
  have he : f =ᶠ[𝓝 p] 0 := (hh.eventually (lt_mem_nhds hp)).mono hx
  rw [h he, null a]
  rfl

theorem instant {L : ESU → E → F} (a : Enacts d e (fun f p => L p (f p)) T) :
    Buffer d e 0 T :=
  germ a fun h => congrArg _ h.self_of_nhds

theorem memory (a : Enacts d e U T)
    (h : ∀ {p f g}, EqOn f g (splitSlab (Icc (p.1 - 1 / 2) p.1)) → U f p = U g p) :
    Buffer d e (1 / 2) T := by
  refine ⟨_, a, ?_⟩
  intro t s f _ _ hx p hp
  refine Eq.trans (h (g := 0) ?_) (congrFun (null a) p)
  rintro q ⟨⟨hl, hr⟩, -⟩
  have b := arc_le p.1 q.1
  rw [abs_of_nonneg (sub_nonneg.mpr hr)] at b
  exact hx q (by linarith only [b, hl, hp, arc_triangle p.1 q.1 t])

end Buffer
end

/-! #### Unrolling a periodic window -/

section
open RM.Period
variable [Period]

def patch (i : Pane) : Set ESU := {p | arc p.1 (mark i) ≤ 3}

lemma patch_ms (i) : MeasurableSet (patch i) :=
  (isClosed_le ((arc_continuous _).comp continuous_fst) continuous_const).measurableSet

lemma unfold_patch (i) :
    (cellVol (mark i - len / 2)).restrict (patch i) = slabVol (unroll i) := by
  have h : 3 < len / 2 := by
    rw [len]
    nlinarith only [valid, Real.pi_gt_three]
  rw [Freight.cell_eq, slabVol, slabVol, Measure.restrict_restrict (patch_ms i)]
  congr 1
  refine Set.ext fun p => ?_
  constructor
  · rintro ⟨(a : arc p.1 (mark i) ≤ 3), hl, hr⟩
    rw [arc_comm, arc,
      show fold _ = mark i - p.1 from (toIcoMod_eq_self _).mpr
        ⟨by linarith only [hr], by linarith only [hl]⟩, abs_le] at a
    exact ⟨by linarith only [a.2], by linarith only [a.1]⟩
  · rintro ⟨hl, hr⟩
    exact ⟨(arc_le ..).trans (abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩),
      by linarith only [h, hl], by linarith only [h, hr]⟩

variable [BaseAPI]

lemma unfold_wrap (i) :
    MeasurePreserving cylWrap (slabVol (unroll i)) (cylVol.restrict (patch i)) := by
  have hp : Per (fun p => arc p.1 (mark i)) := fun p => arc_periodic_left _ _
  have he : cylWrap ⁻¹' patch i = patch i :=
    Set.ext fun p => by
      show arc (cylWrap p).1 (mark i) ≤ 3 ↔ _
      rw [hp.wrap p]
      rfl
  rw [← unfold_patch]
  have h := (mp_cylWrap (mark i - len / 2)).restrict_preimage (patch_ms i)
  rwa [he] at h

omit [NormedSpace ℝ E] in
lemma unfold_norm (i) {f : ESU → E} (hp : Per f) (hf : MemLp f 2 cylVol) :
    lpNorm ((patch i).indicator f) 2 cylVol = lpNorm f 2 (slabVol (unroll i)) := by
  refine Eq.trans (b := lpNorm f 2 (cylVol.restrict (patch i))) ?_ ?_
  · rw [lpNorm, lpNorm, eLpNorm_indicator_eq_eLpNorm_restrict (patch_ms i)]
  · rw [← ltwo_comp (hf.restrict (patch i)) (unfold_wrap i),
      show f ∘ cylWrap = f from funext hp.wrap]

end

/-! #### Moving a tile across an adjoint -/

section
variable [BaseAPI] [GalaxyAPI] [Period]
variable {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {T : COp I J}

lemma tile_test (i : Pane) (d : E ≃ₗ[ℝ] (I → ℝ))
    {f} (hp : Per f) (hf : Cm ESU ∞ f) :
    ∃ g, Per g ∧ Cm ESU ∞ g ∧ Inside (mark i) 1 g ∧ tile i (cf d f) = cf d g := by
  have h := tile_shutter i
  refine ⟨fun p => tileFn i p.1 • f p, fun p => congrArg₂ _ (h.periodic _) (hp p),
    (Freight.lift h.smooth).smul hf, ?_, ?_⟩
  · intro p hx
    dsimp only
    rw [tileFn, window_zero ((by norm_num : (3 : ℝ) / 4 ≤ 1).trans hx.le)]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_smul]
  · rw [cf_def, RM.tile,
      scalarOp_coeff h.memLp (memLp_enc d (memLp_cylVol hf.continuous)), cf_def]
    exact congrArg coeff (funext fun p => (Complex.coe_smul ..).trans (map_smul _ _ _).symm)

omit [Fintype J] [BaseAPI] in
lemma pair_tile_dag {C} (b : MBd 1 1 T C) (i : Pane)
    {x} (hx : Fits 1 x) {y} (hy : Fits 1 y) :
    pair x (tile i (T† y)) = pair (T (tile i x)) y := by
  have m : MMaps 1 1 (tile (I := I) i) := (tile_shutter i).mbd.maps
  rw [m.law' (b.dag_one.maps.maps.ap hy) (by simpa only [inv_one] using hx),
    (tile_shutter i).dag,
    b.maps.law (m.maps.ap hx) (by simpa only [inv_one] using hy)]

lemma tile_mask (h : Buffer d e 1 T) {C} (b : MBd 1 1 T C) (i : Pane)
    {f} (hf : MemLp f 2 cylVol) :
    tile i (T† (cf e f)) = tile i (T† (cf e ((patch i).indicator f))) := by
  obtain ⟨U, a, h⟩ := h
  refine ext_via_cf d fun x xp xs => ?_
  have hx := fits_cf d (memLp_cylVol xs.continuous)
  have hf' := hf.indicator (patch_ms i)
  rw [pair_tile_dag b i hx (fits_cf e hf), pair_tile_dag b i hx (fits_cf e hf')]
  obtain ⟨g, gp, gs, gi, eq⟩ := tile_test i d xp xs
  have hm : MemLp (U g) 2 cylVol := memLp_cylVol (a.smooth gp gs).continuous
  rw [eq, a.cf gp gs, pair_cf e hm hf, pair_cf e hm hf']
  refine congrArg _ (integral_congr_ae (.of_forall fun p => ?_))
  dsimp only
  by_cases hp : p ∈ patch i
  · rw [indicator_of_mem hp]
  · rw [h gp gs gi p (lt_of_lt_of_le (by norm_num) (le_of_not_ge hp)),
      map_zero, zero_dotProduct, zero_dotProduct]
end

section
variable [StationAPI]
variable {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {T : PerOp I J}

lemma bounded (s : Station 0 T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ [Period], MBd 1 1 T C := by
  obtain ⟨C, h⟩ := s.mbd 0
  simp only [add_zero, SobWt.zero] at h
  exact ⟨max C 0, le_max_right .., fun {_} => h.mono (le_max_left ..)⟩

lemma maps (s : Station 0 T) [Period] : MMaps 1 1 T :=
  let ⟨_, _, h⟩ := bounded s
  h.maps

variable [BaseAPI] [GalaxyAPI]

/-- Localized force estimate for a stationary operator of order zero
with finite propagation. Note we do *not* have to apply the
finite-propagation assumption to non-smooth data. -/
lemma local_bound (s : Station 0 T) (h : ∀ [Period], Buffer d e 1 T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [Period] (i : Pane) {f}, Per f → MemLp f 2 cylVol →
      Ball 1 (tile i (T† (cf e f))) (C * lpNorm f 2 (slabVol (unroll i))) := by
  obtain ⟨C, c, b⟩ := bounded s
  refine ⟨C * packCost e, mul_nonneg c (packCost_nonneg _), ?_⟩
  intro _ i f hp hf
  rw [tile_mask h b i hf, mul_assoc, ← unfold_norm i hp hf]
  have hg := hf.indicator (patch_ms i)
  exact (tile_shutter i).mbd.bd.ap_same
    (b.dag_one.bd.ap ((fits_cf e hg).self.mono (wnorm_cf_le e hg)))
end

end Buffers

/-!
### Clipped errors and their reflections

Pushforward of an equation defect into phase duals, wall doubling,
and then taking the adjoint of extraction. We handle L² and temporal
Sobolev bounds, and parity (ADS xlocal).

At this point the extraction itself can still be abstract: it suffices
to know basic identities, stationarity of order zero and finite
propagation.
-/

section Cuts

variable {E F I J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype I] [Fintype J]

open SlabLaw ReflectionAPI

/-! #### Error insertion on physical fields -/

lemma l2_stationary [FiniteDimensional ℝ E] {L : S3 → E → F}
    (lin : ∀ q, IsLinearMap ℝ (L q))
    (smooth : ∀ x, Cm S3 ∞ (fun q => L q x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure ESU} {f}, MemLp f 2 μ →
      MemLp (fun p => L p.2 (f p)) 2 μ ∧
      lpNorm (fun p => L p.2 (f p)) 2 μ ≤ C * lpNorm f 2 μ := by
  let M := fun q => ((lin q).mk' _).toContinuousLinearMap
  have hc : Continuous M := continuous_clm_apply.mpr fun x => (smooth x).continuous
  obtain ⟨r, b⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let C := max 0 r
  have hC : 0 ≤ C := le_max_left ..
  refine ⟨C, hC, ?_⟩
  intro μ f hf
  have h : ∀ᵐ p ∂μ, ‖L p.2 (f p)‖ ≤ ‖C • f p‖ := .of_forall fun p => by
    rw [norm_smul, Real.norm_of_nonneg hC]
    exact (M p.2).le_of_opNorm_le (le_trans (b _ trivial) (le_max_right ..)) _
  have hm := hf.const_smul C
  refine ⟨hm.mono ?_ h, (ltwo_mono hm h).trans ?_⟩
  · exact ((hc.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable
      (continuous_snd.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  · rw [ltwo_smul, abs_of_nonneg hC]

lemma l2_doubled [FiniteDimensional ℝ E] {T : S3 → E → E} {d} (ht : Turns T d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ {f}, MemLp f 2 (iSlabVol I) →
      MemLp (doubled T f) 2 (slabVol I) ∧
      lpNorm (doubled T f) 2 (slabVol I) ≤ C * lpNorm f 2 (iSlabVol I) := by
  obtain ⟨C, c, h⟩ := l2_stationary ht.lin ht.smooth
  refine ⟨1 + C, by positivity, ?_⟩
  intro I hI f hf
  have up : doubled T f =ᵐ[iSlabVol I] f :=
    (ae_pos hI).mono fun _ hp => ite_eq_left hp.le
  have dn : doubled T f =ᵐ[volESU.restrict (iSlabD I)] fun p => T p.2 (f (ESU.mirror p)) :=
    (ae_neg hI).mono fun _ hp => ite_eq_right hp.not_ge
  obtain ⟨hm, b⟩ := h (hf.comp_measurePreserving (mp_mirror_half hI))
  have m := hf.ae_eq up.symm
  have n := hm.ae_eq dn.symm
  rw [SlabLaw.split hI]
  refine ⟨eltwo_add_measure.trans_lt (ENNReal.add_lt_top.mpr ⟨m.eLpNorm_lt_top, n.eLpNorm_lt_top⟩),
    (ltwo_add_measure m n).trans ?_⟩
  rw [ltwo_congr up, ltwo_congr dn, add_mul, one_mul]
  rw [ltwo_comp hf (mp_mirror_half hI)] at b
  exact add_le_add le_rfl b

section
variable {r t : ESU → Res}

lemma congr_error [ReflectionAPI] (h : EqOn r t ESU.half) :
    doubledError r = doubledError t :=
  funext fun _ => Freight.eq_doubled (I := univ)
     (fun _ hx => congrArg (pushError _) (h hx.2)) trivial

lemma per_error [Period] (h : Per r) : Per (doubledError r) :=
  Freight.per_doubled fun p => congrArg (pushError p) (h p)

variable [ErrorAPI]

lemma smooth_push (x) : Cm S3 ∞ (fun q => pushError (0, q) x) :=
  ((I₀_snd_cm 0).prodMk cm_const).postcomp ErrorAPI.pushError_smooth

variable [ReflectionAPI]

def errorMap : (ESU → Res) →ₗ[ℝ] (ESU → Phase) where
  toFun := doubledError
  map_add' r t := by
    refine Eq.trans ?_ (Freight.doubled_add (viaPhase_unit .wall).toTurns _ _)
    exact congrArg (doubled _) (funext fun _ => (ErrorAPI.pushError_lin _).map_add ..)
  map_smul' c r := by
    refine Eq.trans ?_ (Freight.doubled_scalar (viaPhase_unit .wall).toTurns (fun _ => c) _)
    exact congrArg (doubled _) (funext fun _ => (ErrorAPI.pushError_lin _).map_smul ..)

lemma slab_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ {r}, MemLp r 2 (iSlabVol I) →
      MemLp (doubledError r) 2 (slabVol I) ∧
      lpNorm (doubledError r) 2 (slabVol I) ≤ C * lpNorm r 2 (iSlabVol I) := by
  obtain ⟨C, c, h⟩ := l2_stationary (fun q => ErrorAPI.pushError_lin (0, q)) smooth_push
  obtain ⟨D, d, k⟩ := l2_doubled (viaPhase_unit .wall).toTurns
  refine ⟨D * C, mul_nonneg d c, ?_⟩
  intro I hI r hr
  rw [mul_assoc]
  obtain ⟨m, b⟩ := k hI (h hr).1
  exact ⟨m, b.trans (mul_le_mul_of_nonneg_left (h hr).2 d)⟩

lemma cyl_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [Period] {r}, MemLp r 2 (cylVol.restrict ESU.half) →
      MemLp (doubledError r) 2 cylVol ∧
      lpNorm (doubledError r) 2 cylVol ≤ C * lpNorm r 2 (cylVol.restrict ESU.half) := by
  obtain ⟨C, c, h⟩ := slab_error
  refine ⟨C, c, ?_⟩
  intro _ r
  rw [← cellVol_zero, Freight.cell_restrict, Freight.cell_eq]
  exact h measurableSet_Ioc

lemma mem_error [Period] (h : MemLp r 2 (cylVol.restrict ESU.half)) :
    MemLp (doubledError r) 2 cylVol :=
  let ⟨_, _, k⟩ := cyl_error
  (k h).1

lemma ballast_error [LocalPWAPI] [ConAPI] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [Period] {r}, Per r → Cm ESU ∞ r →
      Ball (temp k) (cf phase (doubledError r)) (C * dNorm k (cylVol.restrict ESU.half) r) := by
  obtain ⟨C, c, h⟩ := exists_dNorm_stationary k (fun x => (smooth_push x).of_le Freight.finite_ord)
    (fun _ => ErrorAPI.pushError_lin _)
  obtain ⟨D, d, g⟩ := Freight.ballast phase (viaPhase_unit .wall).toTurns k
  refine ⟨D * C, mul_nonneg d.le c.le, ?_⟩
  intro _ r hp hr
  rw [mul_assoc]
  have hs : Cm ESU ∞ (fun p => pushError p (r p)) :=
    (I₀_cm.prodMk hr).postcomp ErrorAPI.pushError_smooth
  exact (g hs (fun p => congrArg (pushError p) (hp p))).mono
    (mul_le_mul_of_nonneg_left (h (Freight.dgood_half hr)).2 d.le)
end

/-! #### Parity -/

section
variable [ReflectionAPI]

lemma z_wall (p) : ESU.z (wall.map p) = -ESU.z p := by
  rw [map_z, show connSign wall = -1 by rfl, neg_one_mul]

lemma z_inv (p) : ESU.z (inversion.map p) = ESU.z p := by
  rw [map_z, show connSign inversion = 1 by rfl, one_mul]

lemma wall_doubled {T : S3 → E → E} {d} (h : Turns T d) (f : ESU → E)
    (p) (hp : ESU.z p ≠ 0) :
    wall.pull T (doubled T f) p = doubled T f p := by
  unfold Reflection.pull doubled
  rw [z_wall]
  rcases hp.lt_or_gt with hp | hp
  · rw [ite_eq_left (neg_nonneg.mpr hp.le), ite_eq_right hp.not_ge]
    rfl
  · rw [ite_eq_right (neg_neg_of_pos hp).not_ge, ite_eq_left hp.le]
    exact congrFun (pull_inv h wall f) p

lemma inversion_doubled {T : Reflection → S3 → E → E}
    {d} (h : Turns (T wall) d) (hc : TurnComm T) (w : ℝ)
    {f} (hf : ∀ p ∈ ESU.half, inversion.pull (T inversion) f p = w • f p) :
    inversion.pull (T inversion) (doubled (T wall) f) = w • doubled (T wall) f := by
  funext p
  rw [Pi.smul_apply, Reflection.pull, doubled, z_inv, doubled]
  split
  · exact hf p ‹_›
  rename_i hp
  refine (congrFun (pull_comm hc inversion wall f) p).trans ?_
  rw [Reflection.pull, hf, (h.lin _).map_smul]
  · rfl
  · show 0 ≤ ESU.z _
    rw [z_wall]
    exact neg_nonneg.mpr (le_of_not_ge hp)

omit [ReflectionAPI] in
lemma instant_lin : IsLinearMap ℝ Strip.instant := by unfold Strip.instant; poly_fam

variable [CovarianceAPI] [SymmetryAPI]

lemma push_instant (p : ESU) (x) :
    pushError p (Strip.instant (viaPhase inversion p.2 x)) =
      viaPhase inversion p.2 (pushError (inversion.map p) (Strip.instant x)) := by
  apply SymmetryAPI.pushError_via
  · rw [show connSign inversion = 1 by rfl, one_smul]
    refine Eq.trans ?_ (CovarianceAPI.turn_dt_one turnAlg_unit.toTurns p.2 x.a).symm
    unfold Strip.instant
    dsimp only [viaPhase, Res.F, Phase.a, viaConn]
    rw [show connSign inversion = 1 by rfl, one_smul]
  · exact (CovarianceAPI.turn_dt_two turnLor_unit.toTurns p.2 x.F).symm
  · exact ((turnTri_turns turnHP_turns).lin _).map_zero.symm

lemma inversion_error [ErrorAPI] {r} (w : ℝ) {g} (s : ℝ → ℝ)
    (hg : ∀ p ∈ ESU.half, pullPhase inversion g p = w • g p)
    (hr : ∀ p ∈ ESU.half, r p = s p.1 • Strip.instant (g p)) :
    pullPhase inversion (doubledError r) = w • doubledError r := by
  apply inversion_doubled (viaPhase_unit wall).toTurns viaPhase_comm
  intro p hp
  have hi : inversion.map p ∈ ESU.half := by show 0 ≤ ESU.z _; rw [z_inv]; exact hp
  have h : viaPhase inversion p.2 (g (inversion.map p)) = _ := hg p hp
  dsimp only [Reflection.pull]
  rw [hr _ hi, hr _ hp, (ErrorAPI.pushError_lin _).map_smul,
    ((viaPhase_unit _).lin _).map_smul, ← push_instant, h, instant_lin.map_smul,
    (ErrorAPI.pushError_lin _).map_smul, (ErrorAPI.pushError_lin p).map_smul, smul_comm]
  rfl
end

section
variable [BaseAPI] [Period]
variable {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {T : COp I J}

lemma const_cf {L : E → F} (a : Enacts d e (fun f p => L (f p)) T)
    (h : IsLinearMap ℝ L) {f} (hf : MemLp f 2 cylVol) :
    T (cf d f) = cf e (fun p => L (f p)) := by
  rw [a.transfer (Enacts.const _ _ h) (fun _ _ _ => rfl)]
  exact Pack.constOp_cf _ _ h hf

omit [BaseAPI] [Period] in
lemma cbarState (x : CField Ix.State) : cbar x = barOp x := by
  funext i
  rw [cbar_apply]
  rfl

omit [Fintype I] [Fintype J] [Period] in
lemma bar_fixed (b : MMaps 1 1 T) (h : barMat T = T)
    {x} (hx : Fits 1 x) (e : barOp x = x) :
    barOp (T x) = T x := by
  rw [← barMat_ap_barOp (fun j => (b.hasSum_ap hx j).summable), h, e]

end

lemma mbd_temporal {X : PerOp I J} [BaseAPI] [StationAPI] (h : Station 0 X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [Period] s, MBd (temp s) (temp s) X C := by
  obtain ⟨C, c, b⟩ := bounded h
  obtain ⟨_, _, hf⟩ := h.coherent
  refine ⟨C, c, ?_⟩
  intro _ s
  have a : MBd (temp 0) (temp 0) X C := by simpa only [SobWt.zero] using b
  have e : X = _ := hf
  rw [e, mbd_temp_fiberOp_iff, sub_self] at a ⊢
  exact a

/-! #### Applying the adjoint extraction -/

section
variable [Period] [RawKit]

lemma maps_back [RawStation] [StationAPI] : MMaps 1 1 projectPhase† :=
  maps RawStation.phase.dag

def clips [ErrorAPI] [ReflectionAPI] : (ESU → Res) →ₗ[ℝ] StateField where
  toFun := clipError
  map_add' r t := by
    rw [clipError_eq, clipError_eq, clipError_eq]
    rw [show doubledError (r + t) = _ from map_add errorMap r t, map_add, MatOp.ap_add]
    rfl
  map_smul' c r := by
    rw [clipError_eq, clipError_eq]
    rw [show doubledError (c • r) = _ from map_smul errorMap c r, map_smul,
      ← Complex.coe_smul c ((cf _) _), MatOp.ap_smul, Complex.coe_smul]
    rfl

variable [BaseAPI] [RawStation] [StationAPI]

omit [BaseAPI] in
lemma mirror_back [MirrorOK] [RawBasic] (r) {x} (hx : Fits 1 x) :
    reflectState r (projectPhase† x) = projectPhase† (reflectPhase r x) := by
  have e := congrArg MatOp.dag (RawBasic.phase_reflect r)
  rw [MatOp.dag_mul, MatOp.dag_mul, MirrorOK.state.dag, MirrorOK.phase.dag] at e
  rw [← (MirrorOK.state.mbd r).maps.mul_ap maps_back hx, e,
    maps_back.mul_ap (MirrorOK.phase.mbd r).maps hx]

lemma bar_back [RawBasic] {x} (hx : Fits 1 x) (e : barOp x = x) :
    barOp (projectPhase† x) = projectPhase† x := by
  refine bar_fixed maps_back ?_ hx e
  have h : cbarMat projectPhase† = barMat projectPhase† := by
    refine MatOp.ext fun _ _ => ?_
    rw [cbarMat_get]
    rfl
  rw [← h, ← dag_cbarMat, RawBasic.phase_bar]
end

lemma reflect_phase [ReflectionAPI] [BaseAPI] [Period] {f} (hf : MemLp f 2 cylVol) (r) :
    reflectPhase r (cf phase f) = cf phase (pullPhase r f) :=
  (viaPhase_unit r).toTurns.pullOp_cf phase hf r

lemma mem_valA [ReflectionAPI] [ErrorAPI] [Period]
    {r} (h : MemLp r 2 (cylVol.restrict ESU.half)) :
    MemLp (fun p => (doubledError r p).a) 2 cylVol :=
  (asCLM ((by poly_fam : IsLinearMap ℝ Phase.a).mk' _)).comp_memLp' (mem_error h)

lemma double_A [ReflectionAPI] [ErrorAPI] {r : ESU → Res}
    (h : ∀ p ∈ ESU.half, (r p).F = 0) (p) :
    Pencil.onlyA (doubledError r p).a = doubledError r p := by
  unfold doubledError doublePhase doubled
  split
  · dsimp only [pushError, AtI.pushError]
    rw [h p ‹_›, ErrorAPI.pushB_lin.map_zero]
    rfl
  rename_i hp
  dsimp only [Reflection.pull, pushError, AtI.pushError]
  rw [h (wall.map p) (by show 0 ≤ ESU.z _; rw [z_wall]; exact neg_nonneg.mpr (le_of_not_ge hp)),
    ErrorAPI.pushB_lin.map_zero]
  dsimp only [viaPhase, Phase.a, Phase.b, Phase.c, Phase.F]
  rw [((turnTwo_unit turnAlg_unit).lin _).map_zero, smul_zero,
    ((turnOne_unit turnLor_unit).lin _).map_zero,
    ((turnTwo_unit turnLor_unit).lin _).map_zero]
  rfl

lemma cut_conn [BaseAPI] [ReflectionAPI] [ErrorAPI] [Period]
    [RawKit] [RawStation] [StationAPI] (eqn : projectConn = phaseA ⊚ projectPhase)
    {r} (h : MemLp r 2 (cylVol.restrict ESU.half))
    (hf : ∀ p ∈ ESU.half, (r p).F = 0) :
    clipError r = projectConn† (errorA r) := by
  have s : Station 0 phaseA := by
    unfold phaseA
    refine Station.congr (station_matrixOp (f := fun _ => Pencil.rowA) (fun _ _ => cm_const))
      (fun {_} => matrixOp_const _)
  rw [clipError_eq, eqn, MatOp.dag_mul, errorA,
    maps_back.mul_ap (maps s.dag) (fits_cf _ (mem_valA h)),
    const_cf LiftPole.en_Ad (by unfold Pencil.onlyA; poly_fam) (mem_valA h),
    funext (double_A hf)]

/- Transfer periodic L² control to the physical-half slab. -/

omit [NormedSpace ℝ E] in
lemma i_unroll [Period] [BaseAPI] (i : Pane) {r : ESU → E} (hp : Per r)
    (h : MemLp r 2 (cylVol.restrict ESU.half)) :
    MemLp r 2 (iSlabVol (unroll i)) := by
  have a := (unfold_wrap i).restrict_preimage closed_half.measurableSet
  have b := (h.mono_measure
    (Measure.restrict_mono_measure Measure.restrict_le_self _)).comp_measurePreserving a
  rw [show r ∘ cylWrap = r from funext hp.wrap,
    show cylWrap ⁻¹' ESU.half = ESU.half from rfl,
    slabVol, Measure.restrict_restrict closed_half.measurableSet, inter_comm] at b
  exact b

lemma away_vol : ∀ᵐ p ∂volESU, ESU.z p ≠ 0 := by
  simpa only [ae_iff, not_not, ne_eq] using SlabLaw.vol_wall

lemma away [Period] : ∀ᵐ p ∂cylVol, ESU.z p ≠ 0 := by
  rw [← cellVol_zero]
  exact ae_restrict_of_ae away_vol

section
variable [RawKit] [RawStation] [StationAPI] [ReflectionAPI] [ErrorAPI] [BaseAPI]

/-! #### Collecting the estimates -/

lemma clip_global :
    ∃ C : ℝ, ∀ [Period] {r}, MemLp r 2 (cylVol.restrict ESU.half) →
      wnorm 1 (clipError r) ≤ C * lpNorm r 2 (cylVol.restrict ESU.half) := by
  obtain ⟨C, c, b⟩ := bounded RawStation.phase.dag
  obtain ⟨D, _, h⟩ := cyl_error
  refine ⟨C * packCost phase * D, ?_⟩
  intro _ r hr
  rw [clipError_eq, mul_assoc, mul_assoc]
  obtain ⟨m, h⟩ := h hr
  have := b.bd.ap ((fits_cf phase m).self.mono ((wnorm_cf_le phase m).trans
      (mul_le_mul_of_nonneg_left h (packCost_nonneg _))))
  exact this.wnorm_le

lemma clip_local [GalaxyAPI] (buf : ∀ [Period], Buffer state phase 1 projectPhase) :
    ∃ C : ℝ, ∀ [Period] (i : Pane) {r},
      MemLp r 2 (cylVol.restrict ESU.half) → Per r →
      wnorm 1 (tile i (clipError r)) ≤ C * lpNorm r 2 (iSlabVol (unroll i)) := by
  obtain ⟨C, c, h⟩ := local_bound RawStation.phase buf
  obtain ⟨D, _, g⟩ := slab_error
  refine ⟨C * D, ?_⟩
  intro _ i r hr hp
  rw [clipError_eq, mul_assoc]
  exact (h i (per_error hp) (mem_error hr)).wnorm_le.trans
    (mul_le_mul_of_nonneg_left (g measurableSet_Icc (i_unroll i hp hr)).2 c)

lemma clip_temporal [LocalPWAPI] [ConAPI] (k : ℕ) :
    ∃ C : ℝ, ∀ [Period] {r}, Per r → Cm ESU ∞ r →
      Fits (temp k) (clipError r) ∧
      wnorm (temp k) (clipError r) ≤ C * dNorm k (cylVol.restrict ESU.half) r := by
  obtain ⟨C, _, b⟩ := mbd_temporal RawStation.phase.dag
  obtain ⟨D, _, h⟩ := ballast_error k
  refine ⟨C * D, ?_⟩
  intro _ r hp hr
  rw [clipError_eq, mul_assoc]
  exact ⟨((b _).bd.ap (h hp hr)).fits, ((b _).bd.ap (h hp hr)).wnorm_le⟩

theorem clip [RawBasic] [CovarianceAPI] [SymmetryAPI] [MirrorOK] [GalaxyAPI]
    [LocalPWAPI] [ConAPI]
    (eqn : ∀ [Period], projectConn = phaseA ⊚ projectPhase)
    (buf : ∀ [Period], Buffer state phase 1 projectPhase) :
    ClipAPI where
  add _ _ := map_add clips _ _
  sub _ _ := map_sub clips _ _
  smul _ _ _ := map_smul clips _ _
  congr h := by rw [clipError_eq, clipError_eq, congr_error h]
  fits h := maps_back.maps.ap (fits_cf _ (mem_error h))
  fitsA h := fits_cf _ (mem_valA h)
  clip_conn h hf := cut_conn eqn h hf
  pair_clip h _ hv _ hf := by
    rw [clipError_eq, ← (maps RawStation.phase).law' hv
        (by rw [inv_one]; exact fits_cf _ (mem_error h)),
      ← hf.coeff_eq, cf_def, pair_coeff (memLp_enc phase (mem_error h)) hf.memLp]
    simp only [star_enc]
  bar h := by
    rw [clipError_eq, cbarState]
    exact bar_back (fits_cf _ (mem_error h)) (bar_cf _ _)
  wall h := by
    rw [clipError_eq, mirror_back _ (fits_cf _ (mem_error h)), reflect_phase (mem_error h)]
    exact congrArg _ (cf_congr _ (away.mono fun p hp =>
      wall_doubled (viaPhase_unit _).toTurns _ p hp))
  inversion h w _ s hg hr := by
    rw [clipError_eq, mirror_back _ (fits_cf _ (mem_error h)), reflect_phase (mem_error h),
      inversion_error w s hg hr, map_smul, ← Complex.coe_smul w ((cf _) _),
      MatOp.ap_smul, Complex.coe_smul]
  bound := clip_global
  tile_bound := clip_local buf
  temporal := clip_temporal

end

end Cuts

/-!
### Matching and measurements

Physical-side preliminaries for evaluating the action matrix in ADS
xlocal. Entries have a simple wall condition, and we track carefully the
resulting matching conditions on doubled fields. These will allow
applying the exterior differentiation formulas on the spectral side.
Notably the first covariant derivative of the measurement `ha₁(a)`
also has matching traces (one may then take the full gradient);
this follows from the flat homotopy identity.

We also record dNorm estimates for differentiating the measurements.
-/

section Edges

variable {E F I J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype I] [Fintype J]

open SlabLaw ReflectionAPI

section
variable [Period] {f : ESU → E}

/-- Piecewise smooth and periodic. -/
structure Cloth (f : ESU → E) : Prop where
  pw : PW univ f
  per : Per f

lemma Cloth.first {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {A B M w z U D}
    (hf : Cloth f) (h : FirstOp d e A B M w z U D) : Cloth (U f) :=
  ⟨h.pw hf.pw, h.per hf.per⟩

lemma Cloth.retarded (hf : Cloth f) {T : PhysicalOp E F}
    (h : Retarded T) : Cloth (T f) :=
  ⟨h.pw hf.pw, h.per hf.pw hf.per⟩

variable [LocalPWAPI]

lemma Cloth.map (hf : Cloth f) {g : E → F}
    (hg : ContDiff ℝ ∞ g) : Cloth (fun p => g (f p)) :=
  ⟨hf.pw.comp hg, hf.per.map _⟩

lemma Cloth.sub (hf : Cloth f) {g} (hg : Cloth g) : Cloth (f - g) :=
  ⟨hf.pw.sub hg.pw, hf.per.sub hg.per⟩

lemma Cloth.mem (hf : Cloth f) {q} : MemLp f q cylVol := hf.pw.memLp_cyl

lemma Cloth.rep (hf : Cloth f) (d : E ≃ₗ[ℝ] (I → ℝ)) :
    CRep (cf d f) (enc d ∘ f) :=
  crep_cf d hf.per hf.mem

lemma Cloth.fits [BaseAPI] (hf : Cloth f) (d : E ≃ₗ[ℝ] (I → ℝ)) :
    Fits 1 (cf d f) :=
  fits_cf d hf.mem
end

omit [NormedSpace ℝ E] in
lemma agree_trace {f g : ESU → E} {p} (hz : ESU.z p = 0)
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (he : ∀ q : ESU, 0 < ESU.z q → f q = g q) :
    f p = g p := by
  have hp : p ∈ closure ESU.phys := by
    rw [closure_phys]
    exact hz.ge
  let : (𝓝[ESU.phys] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousWithinAt (s := ESU.phys)) hg.continuousWithinAt
    (eventually_mem_nhdsWithin.mono he)

lemma continuous_mends [ReflectionAPI] {f : ESU → E} (pw : PW univ f)
    (hf : Continuous f) : Mends₀ univ f := by
  obtain ⟨a, b, t⟩ := pw
  refine ⟨a, b, t, fun p _ hz => ?_⟩
  have ca := (t.plus_cm p ⟨trivial, hz.ge⟩).continuousAt
  have cb := (t.minus_cm p ⟨trivial, hz.le⟩).continuousAt
  refine (agree_trace hz ca hf.continuousAt (fun _ h => (t.plus ⟨trivial, h⟩).symm)).trans ?_
  have mir := (map_smooth wall).continuous.continuousAt (x := p)
  have cb' : ContinuousAt b (wall.map p) := by rwa [fixed hz]
  suffices (f ∘ wall.map) p = (b ∘ wall.map) p by
    simpa only [Function.comp_apply, fixed hz, id_eq] using this
  exact agree_trace hz (hf.continuousAt.comp mir) (cb'.comp mir) fun _ h =>
    t.minus ⟨trivial, (z_wall _).trans_lt (neg_neg_of_pos h)⟩

lemma twin_doubled [ReflectionAPI] [FiniteDimensional ℝ E]
    {T : S3 → E → E} {d} (h : Turns T d) {f} (hf : Cm ESU ∞ f) :
    Twin univ (doubled T f) f (wall.pull T f) :=
  ⟨fun _ hx => ite_eq_left hx.2.le, fun _ hx => ite_eq_right hx.2.not_ge,
    fun _ _ => .of_forall hf, fun _ _ => .of_forall fun _ => pull_smooth le_rfl h _ hf.cmAt⟩

/-! #### On entries -/

def a (u) := fun p => (doublePhase u p).a
def b (u) := fun p => (doublePhase u p).b
def c (u) := fun p => (doublePhase u p).c

section
variable [Period] [ReflectionAPI] {u : ESU → Phase} (hu : Entry u)
include hu

lemma doubled_twin : Twin univ (doublePhase u) u (pullPhase wall u) :=
  twin_doubled (viaPhase_unit wall).toTurns hu.smooth

lemma clothed : Cloth (doublePhase u) :=
  ⟨(doubled_twin hu).pw, Freight.per_doubled hu.per⟩

lemma doubled_adm [CovarianceAPI] (p) : Admissible p (doublePhase u p) := by
  unfold doublePhase doubled
  split
  · exact hu.adm p ‹_›
  rename_i hp
  refine (CovarianceAPI.admissible_via _ _ _).2 (hu.adm _ ?_)
  show 0 ≤ ESU.z _
  rw [z_wall]
  exact neg_nonneg.mpr (le_of_not_ge hp)

variable [LocalPWAPI]

lemma cloth_a : Cloth (a u) := (clothed hu).map (g := Phase.a) (by poly_fam)

lemma mend_a [EdgeAPI] : Mends₀ univ (a u) := by
  refine ⟨_, _, (doubled_twin hu).comp (φ := Phase.a) (by poly_fam), fun p _ hp => ?_⟩
  show _ = viaConn wall p.2 (u (wall.map p)).a
  rw [fixed hp]
  exact ((EdgeAPI.vanishes_iff hp (hu.adm p hp.ge).a).mp (hu.wall p hp).vanishes).symm

lemma mend_a' [EdgeAPI] {I} : Mends₁ I (a u) := by
  obtain ⟨_, _, t, h⟩ := mend_a hu
  exact ⟨_, _, t, fun p _ hp => congrArg _ (h p trivial hp)⟩

lemma mend_b [EdgeAPI] : Mends₂ univ (b u) := by
  refine ⟨_, _, (doubled_twin hu).comp (φ := Phase.b) (by poly_fam), fun p _ hp => ?_⟩
  show _ = pull₂ _ (-connSign wall • turnTwo turnAlg p.2 (u (wall.map p)).b)
  rw [fixed hp, show connSign wall = -1 by rfl, neg_neg, one_smul]
  exact EdgeAPI.fixes_two hp (hu.adm p hp.ge).b

lemma mend_c : Mends₁ univ (c u) := by
  refine ⟨_, _, (doubled_twin hu).comp (φ := Phase.c) (by poly_fam), fun p _ hp => ?_⟩
  show _ = pull₁ _ (turnOne turnLor p.2 (u (wall.map p)).c)
  rw [fixed hp]
  exact (hu.wall p hp).c

end

lemma double_plus {u : ESU → Phase} {p} (hp : 0 < ESU.z p) :
    doublePhase u =ᶠ[𝓝 p] u :=
  (continuous_z.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hx =>
    ite_eq_left (le_of_lt hx)

lemma double_minus {u : ESU → Phase} {p} (hp : ESU.z p < 0) :
    doublePhase u =ᶠ[𝓝 p] pullPhase wall u :=
  (continuous_z.continuousAt.eventually (gt_mem_nhds hp)).mono fun _ hx =>
    ite_eq_right (not_le.mpr hx)

section
variable [Period] [ReflectionAPI] {u : ESU → Phase} (hu : Entry u)
include hu

lemma state_clothed [BaseAPI] : Cloth (doubleState (graph u)) :=
  ⟨Freight.pw_doubled (viaState_unit _).toTurns (graph_cm hu.smooth),
    Freight.per_doubled (Freight.per_graph hu.smooth hu.per)⟩

lemma high_clothed [ExtOpAPI] : Cloth (doubledHigh u) :=
  ⟨Freight.pw_doubled (turnTwo_unit turnLor_unit).toTurns (high_cm hu.smooth),
    Freight.per_doubled (show Per (high u) from
      (first_highDiff.per (hu.per.map Phase.c)).add (hu.per.map Phase.F))⟩

variable [GeoExterior]

lemma double_high {p} (hp : ESU.z p ≠ 0) :
    high (doublePhase u) p = doubledHigh u p := by
  unfold doubledHigh doubled
  rcases hp.lt_or_gt with hp | hp
  · rw [high_germ (double_minus hp), ite_eq_right hp.not_ge]
    let f := fun x => (u x).c
    have hf : Cm ESU ∞ f := hu.smooth.postcomp (p := Phase.c) (by poly_fam)
    rw [Reflection.pull, high, high, ((turnTwo_unit turnLor_unit).lin _).map_add]
    apply congrArg₂
    · change highDiff (wall.pull (turnOne turnLor) f) p =
        wall.pull (turnTwo turnLor) (highDiff f) p
      exact GeoExterior.highDiff_reflect wall (hf.cmAt.of_le (by simp))
    · rfl
  · rw [high_germ (double_plus hp), ite_eq_left hp.le]

lemma double_graph [ExtOpAPI] {p} (hp : ESU.z p ≠ 0) :
    graph (doublePhase u) p = doubleState (graph u) p := by
  unfold doubleState doubled
  rcases hp.lt_or_gt with hp | hp
  · rw [graph_germ (double_minus hp), ite_eq_right hp.not_ge]
    dsimp only [graph, viaState, State.grad, State.vals, pullPhase, Reflection.pull]
    refine congrArg (Prod.mk _) ?_
    let f := fun x => (u x).a
    let g := wall.pull (turnOne turnAlg) f
    have eqn : (fun x => (viaPhase wall x.2 (u (wall.map x))).a) = connSign wall • g := rfl
    rw [eqn]
    have hf : Cm ESU ∞ f := hu.smooth.postcomp (p := Phase.a) (by poly_fam)
    have hg : CmAt ESU 1 g p := (pull_smooth le_rfl (turnOne_unit turnAlg_unit).toTurns
      wall hf.cmAt).of_le (by simp)
    rw [show connSign wall = -1 by rfl, neg_one_smul, neg_one_smul]
    have h0 : connGrad 0 p = 0 := by
      simpa only [sub_self] using first_connGrad.sub hg hg
    rw [← zero_sub g, first_connGrad.sub (f := 0) cmAt_const hg, h0, zero_sub]
    apply congrArg Neg.neg
    exact GeoExterior.connGrad_reflect (a := f) (p := p) wall (hf.cmAt.of_le (by simp))
  · rw [graph_germ (double_plus hp), ite_eq_left hp.le]
end

lemma m_sub [LocalPWAPI] {tr : ESU → E → E} {f g}
    (hf : Mends tr univ f) (hg : Mends₀ univ g)
    (sub : ∀ p x y, tr p (x - y) = tr p x - tr p y) :
    Mends tr univ (f - g) := by
  obtain ⟨_, _, t, h⟩ := hf
  obtain ⟨_, _, v, k⟩ := hg
  refine ⟨_, _, t.sub v, fun p _ hp => ?_⟩
  simp only [Pi.sub_apply, sub, h p trivial hp]
  dsimp only [id_eq] at k
  rw [k p trivial hp]

section
variable [Primitive] [PrimitivePhysical]
  [Period] [ReflectionAPI] [LocalPWAPI] {u : ESU → Phase} (hu : Entry u)
include hu

lemma cloth_ha : Cloth (entryHa u) :=
  (cloth_a hu).retarded retarded_ha₁

lemma mend_ha : Mends₀ univ (entryHa u) :=
  continuous_mends (cloth_ha hu).pw (retarded_ha₁.continuous (cloth_a hu).pw)

variable [ExtOpAPI]

lemma mend_dha [EdgeAPI] [CovarianceAPI] : Mends₀ univ (connDiff₀ (entryHa u)) := by
  have m := (cloth_a hu).first first_connDiff
  have m2 := continuous_mends (m.retarded retarded_ha₂).pw (retarded_ha₂.continuous m.pw)
  obtain ⟨_, _, t, k⟩ := m_sub (mend_a hu) m2 (by intros; rfl)
  refine ⟨_, _, t.congr ?_, k⟩
  intro p hp
  rw [Pi.sub_apply]
  refine eq_sub_of_add_eq (ha_exact₁ hp.2 (mend_a' hu) (fun q _ => (doubled_adm hu q).a) ?_)
  intro q hq
  have e := congrArg Phase.a (wall_doubled (viaPhase_unit wall).toTurns u q hq.2)
  change connSign wall • wall.pull (turnOne turnAlg) (a u) q = (a u) q at e
  rw [show connSign wall = -1 by rfl, neg_one_smul] at e
  exact neg_eq_iff_eq_neg.mp e

lemma mend_r : Mends₁ univ (entryR u) := by
  have m := high_clothed hu
  refine m_sub (mend_c hu)
    (continuous_mends (m.retarded retarded_hc₂).pw (retarded_hc₂.continuous m.pw)) ?_
  intro p x y
  exact map_sub (Sym.pull₁_bil.toLinearMap (tangent p)) x y
end

/-! #### Costing exterior differentiation -/

lemma dNorm_first
    {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {A B M w z U D}
    (h : FirstOp d e A B M w z U D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} {μ f}, DGood (k + 1) μ f →
      DGood k μ (U f) ∧ dNorm k μ (U f) ≤ C * dNorm (k + 1) μ f := by
  have := d.symm.finiteDimensional
  let L := asCLM (h.cold_lin.mk' _)
  let W := fun i => asCLM (h.wedge_bil.toLinearMap (ESU.leg i))
  refine ⟨‖L‖ + ∑ i, ‖W i‖, by positivity, ?_⟩
  intro k μ f hf
  let g := fun (s : Finset (Fin 4)) p =>
    L (f p) + ∑ i ∈ s, W i (Ederiv i f p)
  rw [show U f = g Finset.univ from funext (h.expand f)]
  generalize (Finset.univ : Finset (Fin 4)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [g, Finset.sum_empty, add_zero]
    have le : k + ([] : List (Fin 4)).length ≤ k + 1 := Nat.le_succ _
    exact ⟨(hf.eds le).clm L, ((hf.eds le).dNorm_clm L).trans
      (mul_le_mul_of_nonneg_left (dNorm_eds le) (norm_nonneg _))⟩
  | @insert i s hi ih =>
    rw [show g (insert i s) = fun p => W i (Ederiv i f p) + g s p by
      funext p; unfold g; rw [Finset.sum_insert hi, add_left_comm],
      Finset.sum_insert hi, add_left_comm ‖L‖, add_mul]
    have le : k + [i].length ≤ k + 1 := le_rfl
    have a := (hf.eds le).clm (W i)
    exact ⟨a.add ih.1, (a.dNorm_add ih.1).trans (add_le_add
      (((hf.eds le).dNorm_clm _).trans
       (mul_le_mul_of_nonneg_left (dNorm_eds le) (norm_nonneg _))) ih.2)⟩

lemma cloth_good [LocalPWAPI] [Period] {f : ESU → E}
    (hf : Cloth f) {x y : ℝ} {k} : DGood k (slabVol (Icc x y)) f := by
  refine ⟨(ae_restrict_of_ae away_vol).mono ?_, (hf.pw.mono (subset_univ _)).dFits_slab k⟩
  intro _ h
  exact (hf.pw.cmAt (by rw [interior_univ]; exact ⟨trivial, h⟩)).of_le Freight.finite_ord

lemma not_slice (t : ℝ) : ∀ᵐ p ∂volESU, p.1 ≠ t :=
  Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x ∂volume, x ≠ t by
    rw [ae_iff]; simp only [not_not, ne_eq]; exact measure_singleton t)

lemma dnorm_vanish {x y : ℝ} {f : ESU → E} {k}
    (h : ∀ p ∈ Slab (Icc x y), ESU.z p ≠ 0 → f p = 0) :
    dNorm k (slabVol (Icc x y)) f = 0 := by
  refine (dNorm_congr ?_).trans Freight.dnorm_zero
  filter_upwards [ae_restrict_mem (ms_slab measurableSet_Icc),
    ae_restrict_of_ae (not_slice x), ae_restrict_of_ae (not_slice y),
    ae_restrict_of_ae away_vol] with p hp hx hy hz
  have box : p.1 ∈ Ioo x y := ⟨hp.1.lt_of_ne hx.symm, hp.2.lt_of_ne hy⟩
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds box),
    continuous_z.continuousAt.eventually (eventually_ne_nhds hz)] with q hq hz
  exact h q (Ioo_subset_Icc_self hq) hz

end Edges

/-!
### Evaluating rigid compositions
-/

section Hot

open LiftPole Pencil

variable {E F G I J K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Fintype I] [Fintype J] [Fintype K]

variable [Period]

lemma Cloth.add [LocalPWAPI] {f g : ESU → E} (hf : Cloth f) (hg : Cloth g) :
    Cloth (f + g) :=
  ⟨hf.pw.add hg.pw, hf.per.add hg.per⟩

/-- Evaluating an operator on piecewise smooth data. Keep track of rigidity
so that we can proceed compositionally. -/
structure Run (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ)) (T : COp I J)
    (f : ESU → E) (g : ESU → F) : Prop where
  rigid : Rigid T
  out : Cloth f → Cloth g
  eqn : Cloth f → T (cf d f) = cf e g

namespace Run
variable {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)} {e' : G ≃ₗ[ℝ] (K → ℝ)}
  {T S : COp I J} {R : COp J K} {f : ESU → E} {g g' : ESU → F}

@[elab_without_expected_type]
theorem first [StationAPI] {A B M w z U} {D : PerOp I J}
    (h : FirstOp d e A B M w z U D) (hm : M f) :
    Run d e D f (U f) :=
  ⟨h.station.rigid, (·.first h), fun hf => h.cf hf.per hm⟩

@[elab_without_expected_type]
theorem retarded [StationAPI] {A B m a U} {D : PerOp I J}
    (h : RetardedSpec d e A B m a U D) (k : Retarded U) :
    Run d e D f (U f) :=
  ⟨h.station.rigid, (·.retarded k), fun hf => h.cf hf.per hf.pw⟩

theorem congr [BaseAPI] (h : Run d e T f g) (hg' : Cloth g')
    (he : ∀ p, ESU.z p ≠ 0 → g p = g' p) :
    Run d e T f g' :=
  ⟨h.rigid, fun _ => hg', fun hf => (h.eqn hf).trans (cf_congr _ (away.mono he))⟩

variable [LocalPWAPI]

theorem add (h : Run d e T f g) (k : Run d e S f g') :
    Run d e (T + S) f (g + g') :=
  ⟨h.rigid.add k.rigid, fun hf => (h.out hf).add (k.out hf),
    fun hf => by rw [MatOp.add_ap, h.eqn hf, k.eqn hf, map_add]⟩

theorem sub (h : Run d e T f g) (k : Run d e S f g') :
    Run d e (T - S) f (g - g') :=
  ⟨h.rigid.sub k.rigid, fun hf => (h.out hf).sub (k.out hf),
    fun hf => by rw [MatOp.sub_ap, h.eqn hf, k.eqn hf, map_sub]⟩

variable [BaseAPI]

theorem const {L : E → F} (a : Enacts d e (fun f p => L (f p)) T)
    (lin : IsLinearMap ℝ L) : Run d e T f (fun p => L (f p)) := by
  have := d.symm.finiteDimensional
  have hh : ContDiff ℝ ∞ L := (asCLM (lin.mk' _)).contDiff
  exact ⟨a.rigid, fun hf => hf.map hh, fun hf => const_cf a lin hf.mem⟩

theorem comp {u} (k : Run e e' R g u) (h : Run d e T f g) :
    Run d e' (R ⊚ T) f u :=
  ⟨k.rigid.mul h.rigid, fun hf => k.out (h.out hf), fun hf => by
    rw [k.rigid.mul_ap_mild h.rigid (MildC.of_one (hf.fits d)), h.eqn hf, k.eqn (h.out hf)]⟩

end Run

lemma cloth_smooth {f : ESU → E} (hp : Per f) (hf : Cm ESU ∞ f) : Cloth f :=
  ⟨⟨f, f, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .of_forall hf,
    fun _ _ => .of_forall hf⟩, hp⟩

lemma cloth_I : Cloth ESU.I₀ :=
  cloth_smooth (fun _ => rfl) (cm_I.comp (cd_snd S3.reg))

lemma Cloth.prodMk [LocalPWAPI] {f : ESU → E} {g : ESU → F} (hf : Cloth f) (hg : Cloth g) :
    Cloth (fun p => (f p, g p)) :=
  ⟨hf.pw.prodMk hg.pw, fun p => Prod.ext (hf.per p) (hg.per p)⟩

lemma cloth_proj : Cloth (fun p : ESU => Pencil.proj p.2) :=
  cloth_smooth (fun _ => rfl)
    ((Pack.cm_matrix phase phase cm_proj).comp (cd_snd S3.reg))

section
variable [LocalPWAPI] [BaseAPI] {f : ESU → Phase}

lemma run_A : Run phase packA phaseA f (fun p => (f p).a) :=
  .const en_A (by poly_fam)
lemma run_C : Run phase packC phaseC f (fun p => (f p).c) :=
  .const en_C (by poly_fam)

lemma run_proj (h : ∀ p, Admissible p (f p)) : Run phase phase phaseProj f f where
  rigid := en_proj.rigid
  out := id
  eqn hf := (matrixOp_cf phase phase Internal.project_lin cloth_proj.mem hf.mem).trans
    (congrArg _ (funext fun p => Internal.project_eq (h p)))

lemma run_mass : Run phase phase phaseMass f (fun p => pay p (f p)) where
  rigid := en_mass.rigid
  out hf := (cloth_I.prodMk hf).map
    (show ContDiff ℝ ∞ (Function.uncurry payAt) by unfold Function.uncurry payAt; poly_fam)
  eqn hf := by
    have cm := Pack.cm_matrix phase phase
      (show ∀ x, Cm ESU ∞ (fun p => pay p x) from fun x => (cm_pay x).comp (cd_snd S3.reg))
    unfold phaseMass
    rewrite [← show (fun p => matrix phase phase (pay p)) = _ from funext pay_matrix]
    exact matrixOp_cf phase phase pay_lin (memLp_cylVol cm.continuous) hf.mem

end

/-- The physical field realizing the raw Hessian on a doubled entry.
Note the exterior differentiation of component b, coming from
the kinetic **adjoint**. -/
def hot (u) (p) :=
  pay p (doublePhase u p) +
    onlyB (pushB (connDiff (a u) p)) +
    onlyA (driveTri (connDiff₂ (b u) p))

lemma run_hot [LocalPWAPI] [ReflectionAPI] [EdgeAPI] [DriveAdjointAPI]
    [BaseAPI] [StationAPI] [ExtOpAPI]
    {u} (hu : Entry u) :
    Run phase phase phaseK (doublePhase u) (hot u) := by
  have D := Run.first first_connDiff (mend_a' hu)
  have D₂ := Run.first first_connDiff₂ (mend_b hu)
  rw [K_cell]
  exact (run_mass.add ((Run.const en_Bd (by unfold onlyB; poly_fam)).comp
    ((Run.const en_drive drive_lin).comp
      (D.comp run_A)))).add
    ((Run.const en_Ad (by unfold onlyA; poly_fam)).comp
      ((Run.const en_driveA DriveAdjointAPI.driveTri_linear).comp
        (D₂.comp (Run.const en_B (by poly_fam)))))

open ReflectionAPI

/-- A doubled L² field. -/
structure EvenField (f : ESU → Phase) : Prop where
  per : Per f
  mem : MemLp f 2 cylVol
  wall_eq : ∀ p, ESU.z p ≠ 0 → viaPhase wall p.2 (f (wall.map p)) = f p

section
variable [ReflectionAPI] {f g : ESU → Phase}

lemma EvenField.reflect [BaseAPI] (hf : EvenField f) :
    reflectPhase wall (cf phase f) = cf phase f :=
  (reflect_phase hf.mem wall).trans (cf_congr _ (away.mono hf.wall_eq))

lemma EvenField.add (hf : EvenField f) (hg : EvenField g) : EvenField (f + g) :=
  ⟨hf.per.add hg.per, hf.mem.add hg.mem, fun p hp =>
    ((viaPhase_unit wall).lin _ |>.map_add ..).trans
      (congrArg₂ _ (hf.wall_eq p hp) (hg.wall_eq p hp))⟩

lemma even_error [ErrorAPI] {r} (hp : Per r) (hm : MemLp r 2 cylVol) :
    EvenField (doubledError r) :=
  ⟨per_error hp, mem_error (hm.restrict _), wall_doubled (viaPhase_unit wall).toTurns _⟩

variable [LocalPWAPI]

lemma even_double {u} (hu : Entry u) : EvenField (doublePhase u) :=
  ⟨(clothed hu).per, (clothed hu).mem, wall_doubled (viaPhase_unit wall).toTurns _⟩

variable [BaseAPI]

lemma Cloth.even (hf : Cloth f)
    (h : reflectPhase wall (cf phase f) = cf phase f) : EvenField f := by
  refine ⟨hf.per, hf.mem, ?_⟩
  intro p hp
  have cm {q} (hq : ESU.z q ≠ 0) : CmAt ESU ∞ f q :=
    hf.pw.cmAt (by rw [interior_univ]; exact ⟨trivial, hq⟩)
  have v := (viaPhase_unit wall).toTurns
  have pp : Per (pullPhase wall f) := by
    intro q
    unfold pullPhase Reflection.pull
    exact congrArg (viaPhase wall q.2) (hf.per (wall.map q))
  have cc : ContinuousAt (pullPhase wall f) p :=
    (pull_smooth le_rfl v wall (cm (by rwa [z_wall, Ne, neg_eq_zero]))).continuousAt
  obtain ⟨_, _, k⟩ := l2_stationary v.lin v.smooth
  rw [reflect_phase hf.mem] at h
  apply enc_injective phase
  show enc phase (pullPhase wall f p) = _
  rw [← toFn_cf_at phase pp (k (hf.mem.comp_measurePreserving (cylVol_reflection wall))).1 cc,
    h, toFn_cf_at phase hf.per hf.mem (cm hp).continuousAt]

lemma even_hot [EdgeAPI] [DriveAdjointAPI] [StationAPI] [ExtOpAPI]
    {u} (hu : Entry u) : EvenField (hot u) := by
  have h := run_hot hu
  have c := clothed hu
  have k := (en_reflectPhase wall).rigid
  have m := MildC.of_one (c.fits phase)
  apply (h.out c).even
  rw [← h.eqn c, ← k.mul_ap_mild h.rigid m, ← K_reflect,
    h.rigid.mul_ap_mild k m, (even_double hu).reflect]

end

end Hot

/-!
### Cancellation on tiles
-/

section Cancellation

open ReflectionAPI

/-! #### Residual of periodic data -/

section
variable [Period] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma per_ed {f : ESU → E} (h : Per f) (i) : Per (Ederiv i f) := by
  intro p
  rw [← Ederiv_shift, show _ = f from funext h]

lemma per_one {f : ESU → Frm E} (h : Per f) : Per (Ed₁ f) := by
  intro p
  refine congrArg d₁ (funext fun i => funext fun j => ?_)
  rw [ED₁, ED₁, per_ed h i p, h p]

lemma per_two {f : ESU → Two E} (h : Per f) : Per (Ed₂ f) := by
  intro p
  refine congrArg d₂ (funext fun i => ?_)
  rw [ED₂, ED₂, per_ed h i p, h p]

lemma per_splitDeriv {z} (h : Per z) : Per (splitDeriv z) := fun p =>
  Prod.ext (funext fun i => per_ed (h.map Split.I) i p)
    (Prod.ext (per_one (h.map Split.U) p)
      (Prod.ext (per_two (h.map Split.b) p) (per_one (h.map Split.a) p)))

lemma per_residual {u} (h : Per u) : Per (residual u) := by
  have k : Per (toSplit u) := fun p =>
    congrArg (fun x : Phase => x.split p) (h p)
  intro p
  simp only [residual, k p, per_splitDeriv k p]
end

section
variable [Period] [ReflectionAPI] [CovarianceAPI]
variable {f g : ESU → Phase} {i : Pane}

/-- Propagate physical interior agreement (on admissible test phases)
by reflection and periodicity. -/
lemma extend_pairing (hf : EvenField f) (hg : EvenField g)
    (h : ∀ p, |p.1 - mark i| < 3 → 0 < ESU.z p → ∀ v, Admissible p v →
      phase v ⬝ᵥ phase (f p) = phase v ⬝ᵥ phase (g p)) {p}
    (hp : arc p.1 (mark i) < 3) (hz : ESU.z p ≠ 0) {v} (hv : Admissible p v) :
    phase v ⬝ᵥ phase (f p) = phase v ⬝ᵥ phase (g p) := by
  have north (p) (hp : arc p.1 (mark i) < 3) (hz : 0 < ESU.z p)
      (v) (hv : Admissible p v) :
      phase v ⬝ᵥ phase (f p) = phase v ⬝ᵥ phase (g p) := by
    obtain ⟨n, hn⟩ := exists_fold (p.1 - mark i)
    rw [← hf.per.zshift n p, ← hg.per.zshift n p]
    refine h (ESU.shift (n • Period.len) p) ?_ hz v ⟨hv.a, hv.b⟩
    show |p.1 + n • Period.len - mark i| < 3
    rwa [add_sub_right_comm, ← hn]
  rcases hz.lt_or_gt with hs|hs
  · let t := viaPhase_unit wall
    let w := viaPhase wall (wall.space p.2) v
    have e : viaPhase wall p.2 w = v := t.inv wall p.2 v
    have kw : Admissible (wall.map p) w :=
      (CovarianceAPI.admissible_via wall p w).mp (by rwa [e])
    rw [← e, ← hf.wall_eq p hz, ← hg.wall_eq p hz, t.dot, t.dot]
    exact north (wall.map p) hp (by rw [z_wall]; exact neg_pos.mpr hs) w kw
  · exact north p hp hs v hv

variable [BaseAPI] [StationAPI] [GalaxyAPI]

lemma cancel {T : PerOp Ix.State Ix.Phase} (s : Station 0 T)
    (proj : phaseProj ⊚ T = T)
    (buf : Buffer state phase 1 T)
    (hf : EvenField f) (hg : EvenField g)
    (h : ∀ p, |p.1 - mark i| < 3 → 0 < ESU.z p → ∀ v, Admissible p v →
      phase v ⬝ᵥ phase (f p) = phase v ⬝ᵥ phase (g p)) :
    tile i (T† (cf phase f)) = tile i (T† (cf phase g)) := by
  obtain ⟨C, _, b⟩ := bounded s
  obtain ⟨U, a, k⟩ := buf
  have re := LiftPole.en_proj.comp a
  rw [proj] at re
  refine ext_via_cf state fun x xp xs => ?_
  have hx := fits_cf state (memLp_cylVol xs.continuous)
  obtain ⟨y, yp, ys, yi, eq⟩ := tile_test i state xp xs
  have hm := memLp_cylVol (p := 2) (re.smooth yp ys).continuous
  rw [pair_tile_dag b i hx (fits_cf phase hf.mem), pair_tile_dag b i hx (fits_cf phase hg.mem),
    eq, re.cf yp ys, pair_cf phase hm hf.mem, pair_cf phase hm hg.mem]
  refine congrArg _ (integral_congr_ae (away.mono ?_))
  intro p hz
  by_cases hp : arc p.1 (mark i) < 3
  · exact extend_pairing hf hg h hp hz (Internal.project_admissible ..)
  · dsimp only [Function.comp_apply]
    rw [k yp ys yi p (lt_of_lt_of_le (by norm_num) (not_lt.mp hp)),
      (Internal.project_lin p).map_zero, map_zero, zero_dotProduct, zero_dotProduct]
end

/-! #### Connecting the physical pairing and the Euler identity -/

def higherCharge (p : ESU) (P u v : Phase) :=
  triple p P.solder u.a u v + triple p P.solder v.a u u / 2 +
    (quart p u.a u.a u v + quart p u.a v.a u u) / 2

open LiftPole

/-- Physical variation, assuming the pointwise correction charge. -/
lemma point_charge [PairingAPI] [DriveAdjointAPI]
    {p : ESU} {P x v y η β}
    (hy : phase v ⬝ᵥ phase y = bias * (Bridge.hess p P x v + higherCharge p P x v)) :
    phase v ⬝ᵥ phase
      (pay p x + onlyB (pushB η) + Pencil.onlyA (driveTri β) + y) =
    bias * (increment p P x η v 0 + w13 algPair v.a β) := by
  have h : pair22 x.b 0 = 0 :=
    map_zero (PairingAPI.pair22_bil.toLinearMap x.b)
  simp only [map_add, dotProduct_add, hy, dot_pay, dot_onlyB, dot_onlyA, dot_drive, packA,
    DriveAdjointAPI.dot_driveTri, increment, second, h, Bridge.hess, higherCharge,
    Internal.quadratic_comm p 1 v x]
  ring

section
variable [Period] [StagePt] {u : ESU → Phase}

def delta (u : ESU → Phase) :=
  residual (pump + u) - residual pump

lemma per_delta (bg : Background pump) (hu : Entry u) : Per (delta u) :=
  (per_residual (bg.per.add hu.per)).sub (per_residual bg.per)

lemma mem_delta [BaseAPI] (bg : Background pump) (hu : Entry u) : MemLp (delta u) 2 cylVol :=
  (memLp_cylVol (residual_cm (f := pump + u) (bg.smooth.add hu.smooth)).continuous).sub
    (memLp_cylVol (residual_cm bg.smooth).continuous)

structure Charged (u y : ESU → Phase) extends EvenField y where
  dot (p) (hz : 0 < ESU.z p) (v) :
    phase v ⬝ᵥ phase (y p) =
      bias * (Bridge.hess p (pump p) (u p) v + higherCharge p (pump p) (u p) v)

variable [PairingAPI] [ErrorAPI] [DriveAdjointAPI] [EulerLagrangeAPI] {y} {i : Pane}

lemma Charged.north (bg : Background pump) (hu : Entry u)
    (hy : Charged u y) (hg : ∀ p ∈ iSlab (unroll i), (pump p + u p).Good p)
    (p) (hp : |p.1 - mark i| < 3) (hz : 0 < ESU.z p) (v) (hv : Admissible p v) :
    phase v ⬝ᵥ phase ((hot u + y) p) = phase v ⬝ᵥ phase (doubledError (delta u) p) := by
  have good : ∀ᶠ q in 𝓝 p, (pump q + u q).Good q := by
    have ct : Continuous (fun x : ESU => |x.1 - mark i|) := by fun_prop
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds hp),
      SlabLaw.continuous_z.continuousAt.eventually (lt_mem_nhds hz)] with q hq hqz
    rw [abs_lt] at hq
    exact hg q ⟨⟨by linarith only [hq.1], by linarith only [hq.2]⟩, hqz.le⟩
  have h := double_plus (u := u) hz
  rw [doubledError, doublePhase, doubled, ite_eq_left hz.le, ErrorAPI.pushError_pair,
    delta, Pi.sub_apply,
    ← EulerLagrangeAPI.increment (bg.smooth.cmAt.of_le (by simp))
      (hu.smooth.cmAt.of_le (by simp)) (.of_forall bg.good) good (bg.c_zero p) hv,
    Pi.add_apply, hot, h.self_of_nhds,
    connDiff_germ (show a u =ᶠ[𝓝 p] _ from h.fun_comp Phase.a),
    connDiff₂_germ (show b u =ᶠ[𝓝 p] _ from h.fun_comp Phase.b)]
  exact point_charge (hy.dot p hz v)

variable [BaseAPI] [ReflectionAPI] [CovarianceAPI] [LocalPWAPI] [GalaxyAPI]
  [StationAPI] [ExtOpAPI] [EdgeAPI]

/-- Tile identity for the raw part of the gradient, assuming that the
algebraic correction has the expected charge. -/
lemma Charged.tile [RawKit] [RawStation]
    (proj : phaseProj ⊚ projectPhase = projectPhase)
    (buf : Buffer state phase 1 projectPhase)
    (bg : Background pump) (hu : Entry u)
    (hy : Charged u y) (hg : ∀ p ∈ iSlab (unroll i), (pump p + u p).Good p) :
    RM.tile i (projectPhase† (cf phase (hot u + y))) = RM.tile i (clipError (delta u)) :=
  cancel RawStation.phase proj buf
    ((even_hot hu).add hy.toEvenField) (even_error (per_delta bg hu) (mem_delta bg hu))
    (hy.north bg hu hg)

end

end Cancellation

end Physical

/-!
## Force and Gram terms
-/

section Receipt

/-!
### Reduction to measurement and coefficient calculations
-/

section Seating

open ReflectionAPI

section
variable [Period]

abbrev Sq := Matrix Ix.Phase Ix.Phase ℂ

/-- Covariant bounded matrix-valued coefficient on the double. -/
structure Paint (M : ESU → Sq) : Prop where
  per : Per M
  mem : MemLp M ⊤ cylVol
  real (p i j) : star (M p i j) = M p i j
  reflect {p} (hz : ESU.z p ≠ 0) :
    M p * viaPhaseMat wall p.2 = viaPhaseMat wall p.2 * M (wall.map p)

namespace Paint
variable {M N : ESU → Sq}

theorem add (h : Paint M) (k : Paint N) : Paint (M + N) where
  per := h.per.add k.per
  mem := h.mem.add k.mem
  real _ _ _ := by simp only [Pi.add_apply, Matrix.add_apply, star_add, h.real, k.real]
  reflect hz := by simp only [Pi.add_apply, add_mul, mul_add, h.reflect hz, k.reflect hz]

theorem smul (h : Paint M) {c : ℂ} (r : star c = c) : Paint (c • M) where
  per := h.per.const_smul c
  mem := h.mem.const_smul c
  real _ _ _ := by
    simp only [Pi.smul_apply, Matrix.smul_apply, star_smul, r, h.real]
  reflect hz := by rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, h.reflect hz]

end Paint
end

section
variable [RawKit] [StagePt]

def coat (u : ESU → Phase) : ESU → Sq :=
  baseMatrix +
    (1 / 6 : ℂ) • (fun p => powMatrix p (entryZ u p)) +
    (2 / 3 : ℂ) • (fun p => powMatrix p ((1 / 2 : ℂ) • entryZ u p))

def extra (u : ESU → Phase) (p : ESU) : Phase := re phase (coat u p *ᵥ entryZ u p)

variable [Period]

/-- The pointwise formula required from the coefficient calculation. -/
structure Palette (u : ESU → Phase) : Prop extends Paint (coat u) where
  amount (p) (hz : 0 < ESU.z p) (v) :
    enc phase v ⬝ᵥ (coat u p *ᵥ entryZ u p) =
      ((bias * (Bridge.hess p (pump p) (u p) v + higherCharge p (pump p) (u p) v) : ℝ) : ℂ)

variable {u : ESU → Phase}

lemma coat_force [KitPt] (h : Assembled) :
    entryForce u = opEmpty (entryData u) +
      (projectPhase† ⊚ (matrixOp (coat u) ⊚ projectPhase)) (entryData u) := by
  rw [entryForce, induced, h.k, selfEnergy, selfEnergy, coat]
  simp only [map_add, map_smul, MatOp.add_mul, MatOp.mul_add, MatOp.smul_mul, MatOp.mul_smul,
    MatOp.add_ap, MatOp.smul_ap, add_assoc]
  rfl

lemma Palette.encode (h : Palette u) (p) :
    enc phase (extra u p) = coat u p *ᵥ entryZ u p := by
  refine enc_re_of_star _ ?_
  funext i
  simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', h.real,
    entryZ, Function.comp_apply, enc_apply]
  simp only [Complex.star_def, Complex.conj_ofReal]

variable [BaseAPI] [LocalPWAPI] [ReflectionAPI]

lemma Palette.rep (h : Palette u) (hu : Entry u) :
    CRep ((matrixOp (coat u)) (cf phase (doublePhase u))) (enc phase ∘ extra u) := by
  rw [show enc phase ∘ extra u = _ from funext h.encode]
  exact ((clothed hu).rep phase).mat h.per h.mem

omit [RawKit] [StagePt] [Period] [BaseAPI] [LocalPWAPI] in
lemma z_flip {p} (hz : ESU.z p ≠ 0) :
    viaPhaseMat wall p.2 *ᵥ entryZ u (wall.map p) = entryZ u p := by
  simp only [viaPhaseMat, entryZ, Function.comp_apply]
  rw [matrix_mulVec_enc phase phase ((viaPhase_unit wall).lin _)]
  have e := wall_doubled (viaPhase_unit wall).toTurns u p hz
  unfold Reflection.pull at e
  unfold doublePhase
  rw [e]

lemma Palette.charged (h : Palette u) (hu : Entry u) :
    Charged u (extra u) where
  per := (h.per.map₂ (even_double hu).per
    (fun M x => re phase (M *ᵥ enc phase x)))
  mem := by
    have k := (h.rep hu).memLp.continuousLinearMap_comp (asCLM (re phase))
    change MemLp (fun p => re phase (enc phase (extra u p))) 2 cylVol at k
    simpa only [re_enc] using k
  wall_eq p hz := by
    apply enc_injective phase
    rw [← show viaPhaseMat wall p.2 *ᵥ _ = _ from
      matrix_mulVec_enc phase phase ((viaPhase_unit wall).lin p.2) _,
      h.encode, h.encode, mulVec_mulVec, ← h.reflect hz, ← mulVec_mulVec, z_flip hz]
  dot p hz v := by
    apply Complex.ofReal_injective
    rw [← dot_enc, h.encode, h.amount p hz]

end

/-- Discrepancy between the normalized empty Hessian and the transferred
physical Hessian, i.e. just the penalty terms on a well-formed graph. -/
def penalty [Period] [RawKit] (u) :=
  opEmpty (entryData u) - projectPhase† (cf phase (hot u))

def loss [Period] [Primitive] (u) (i) :=
  dNorm 2 (slabVol (unroll i)) (entryHa u) + dNorm 1 (slabVol (unroll i)) (entryR u)

/-- Obligations specific to the normalized graph construction. -/
structure Seat [RawKit] [Primitive] : Prop where
  proj [Period] : phaseProj ⊚ projectPhase = projectPhase
  buf [Period] : Buffer state phase 1 projectPhase
  read [Period] {u} (hu : Entry u) :
    projectPhase (entryData u) = cf phase (doublePhase u)
  penalty_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ [Period] {u}, Entry u →
    ∀ i, Ball 1 (tile i (penalty u)) (C * loss u i)

lemma loss_nonneg [Period] [Primitive] (u i) : 0 ≤ loss u i :=
  add_nonneg dNorm_nonneg dNorm_nonneg

section

/-- Background-independent fitting and parity. -/
structure InFrame (x : StateField) : Prop where
  fits : Fits 1 x
  flip : reflectState wall x = x
  bar : barOp x = x

lemma InFrame.plus {x y} (hx : InFrame x) (hy : InFrame y) : InFrame (x + y) where
  fits := hx.fits.add hy.fits
  flip := by rw [MatOp.ap_add, hx.flip, hy.flip]
  bar := by rw [map_add, hx.bar, hy.bar]

variable [Period] [BaseAPI] [ReflectionAPI]

lemma frame_data [LocalPWAPI] {u} (hu : Entry u) : InFrame (entryData u) where
  fits := (state_clothed hu).fits state
  flip := by
    have t := viaState_unit wall
    exact (t.toTurns.pullOp_cf state (state_clothed hu).mem wall).trans
      (cf_congr _ (away.mono (wall_doubled t.toTurns _)))
  bar := bar_cf state _

variable [RawKit] [RawStation] [StationAPI] [RawBasic] [MirrorOK]

lemma EvenField.back {f} (hf : EvenField f) :
    InFrame (projectPhase† (cf phase f)) := by
  have b := fits_cf phase hf.mem
  exact ⟨maps_back.maps.ap b, by rw [mirror_back wall b, hf.reflect],
    bar_back b (bar_cf _ _)⟩

omit [ReflectionAPI] in
lemma InFrame.vac {x} (hx : InFrame x) : InFrame (opEmpty x) := by
  have m : MMaps 1 1 opEmpty := maps RawStation.k
  refine ⟨m.maps.ap hx.fits, ?_, bar_fixed m ?_ hx.fits hx.bar⟩
  · have n := (MirrorOK.state.mbd wall).maps
    rw [← n.mul_ap m hx.fits, ← RawBasic.k_reflect, m.mul_ap n hx.fits, hx.flip]
  · have he : cbarMat opEmpty = barMat opEmpty := by
      refine MatOp.ext fun _ _ => ?_
      rw [cbarMat_get]
      rfl
    rw [← he, RawBasic.k_bar]
end

section
variable [BaseAPI] [ReflectionAPI] [LocalPWAPI] [RawKit] [Primitive]
  [RawStation] [StationAPI] [Period] [StagePt] [KitPt]
  (s : Seat) (h : Assembled) {u : ESU → Phase} (hu : Entry u)
  (k : Palette u)
include s h hu k

lemma force_corrected : entryForce u = opEmpty (entryData u) +
    projectPhase† (cf phase (extra u)) := by
  have x := (frame_data hu).fits
  have m : MMaps 1 1 projectPhase := maps RawStation.phase
  have p := mmaps_matrixOp k.mem
  have e : cf phase (extra u) = _ := (cf_def ..).trans (k.rep hu).coeff_eq
  rw [coat_force h, maps_back.mul_ap (p.mul m) x, p.mul_ap m x, s.read hu, e]

lemma onPaper [RawBasic] [MirrorOK] [PersonalizeAPI] : OnPaper u := by
  have d := frame_data hu
  have m : InFrame (entryForce u) := by
    rw [force_corrected s h hu k]
    exact d.vac.plus (k.charged hu).toEvenField.back
  have r : CRep (projectPhase (entryData u)) (entryZ u) := by
    rw [s.read hu]; exact (clothed hu).rep phase
  exact ⟨d.fits, m.fits, r, d.flip, m.flip, (cbarState _).trans d.bar, (cbarState _).trans m.bar,
    PersonalizeAPI.var h.background d.fits r (memLp_enc _ (clothed hu).mem)⟩

variable [ExtOpAPI] [GalaxyAPI] [DriveAdjointAPI] [CovarianceAPI] [EdgeAPI]
  [PairingAPI] [ErrorAPI] [EulerLagrangeAPI]

lemma transfer_force {i : Pane}
    (hg : ∀ p ∈ iSlab (unroll i), (pump p + u p).Good p)
    (r : ESU → Res) :
    tile i (entryForce u - clipError r) =
      tile i (penalty u) + tile i (clipError (delta u - r)) := by
  rw [show clipError (delta u - r) = clipError (delta u) - clipError r from map_sub clips _ _,
    MatOp.ap_sub, MatOp.ap_sub, ← add_sub_assoc,
    ← (k.charged hu).tile s.proj s.buf h.background hu hg,
    penalty, ← MatOp.ap_add, map_add (cf phase), MatOp.ap_add projectPhase†,
    ← add_assoc, sub_add_cancel,
    force_corrected s h hu k]

end

theorem seat_euler [BaseAPI] [ReflectionAPI] [LocalPWAPI] [RawKit] [Primitive]
    [RawStation] [StationAPI] [RawBasic] [MirrorOK] [PersonalizeAPI]
    [ExtOpAPI] [GalaxyAPI] [DriveAdjointAPI] [CovarianceAPI] [EdgeAPI]
    [PairingAPI] [ErrorAPI] [EulerLagrangeAPI] [ClipAPI]
    (s : Seat)
    (k : ∀ [Period] [StagePt] {u}, Background pump → Entry u → Palette u) :
    EulerAPI := by
  have cost : ∃ C : ℝ, ∀ [Period] [StagePt] [KitPt], Assembled →
      ∀ (i : Pane) {u}, Entry u → (∀ p ∈ iSlab (unroll i), (pump p + u p).Good p) →
      ∀ {r}, Per r → MemLp r 2 cylVol → Ball 1 (tile i (entryForce u - clipError r))
        (C * (loss u i + lpNorm (delta u - r) 2 (iSlabVol (unroll i)))) := by
    obtain ⟨C, _, cp⟩ := s.penalty_cost
    obtain ⟨D, cq⟩ := ClipAPI.tile_bound
    refine ⟨max C D, ?_⟩
    intro _ _ _ h i u hu hg r hp hr
    have bg := h.background
    rw [transfer_force s h hu (k bg hu) hg r, mul_add]
    have m := ((mem_delta bg hu).sub hr).restrict ESU.half
    have f := (tile_shutter i).mbd.maps.maps.ap (ClipAPI.fits m)
    refine ((cp hu i).mono (mul_le_mul_of_nonneg_right (le_max_left ..) (loss_nonneg u i))).add
      (f.self.mono ((cq i m ((per_delta bg hu).sub hp)).trans ?_))
    exact mul_le_mul_of_nonneg_right (le_max_right ..) lpNorm_nonneg
  obtain ⟨C, b⟩ := cost
  constructor
  · intro _ _ _ h u hu
    exact onPaper s h hu (k h.background hu)
  · intro _ _ _ h i u hu hg hA hR r hp hm hr
    have w := b h i hu hg hp hm
    have e : delta u - r =ᵐ[iSlabVol (unroll i)] 0 :=
      (ae_restrict_mem (SlabLaw.ms_half measurableSet_Icc)).mono
        fun _ hx => sub_eq_zero.mpr (hr hx).symm
    rw [ltwo_congr e, loss, unroll, dnorm_vanish hA, dnorm_vanish hR, lpNorm_zero,
      add_zero, add_zero,
      mul_zero, MatOp.ap_sub] at w
    exact sub_eq_zero.mp w.eq_zero
  · refine ⟨C, ?_⟩
    intro _ _ _ h i u hu hg r hp hm
    exact (b h i hu hg hp hm).wnorm_le

end Seating

/-!
### Evaluation and estimates for the Gram terms
-/

section Penalty

variable {E F G I J K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Fintype I] [Fintype J] [Fintype K]

section
variable [BaseAPI] [StationAPI] [Period]
  {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)}

@[elab_without_expected_type]
lemma Buffer.first {A B M w z U} {D : PerOp I J}
    (h : FirstOp d e A B M w z U D) :
    Buffer d e 0 D :=
  .germ h.enacts (fun h' => h.congr h')

@[elab_without_expected_type]
lemma Buffer.retarded {A B m a U} {D : PerOp I J}
    (h : RetardedSpec d e A B m a U D) (k : Retarded U) :
    Buffer d e (1 / 2) D :=
  .memory (h.enacts k) (fun h' => k.memory_half h')

omit [StationAPI] in
lemma Buffer.leading {e' : G ≃ₗ[ℝ] (K → ℝ)} {R : COp J K} {T : COp I J} {r}
    (h : Buffer e e' 0 R) (k : Buffer d e r T) :
    Buffer d e' r (R ⊚ T) :=
  (h.comp k).mono (by rw [add_zero])
end

section
variable [Primitive]

/-- Tiles of this operator's output are estimated by the gauge discrepancy. -/
def Fine (T : PerOp Ix.State Ix.State) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ [Period] {u}, Entry u →
    ∀ i, Ball 1 (tile i (T (entryData u))) (C * loss u i)

theorem Fine.add {T S : PerOp Ix.State Ix.State} (h : Fine T) (k : Fine S) :
    Fine (T + S) := by
  obtain ⟨C, c, h⟩ := h
  obtain ⟨D, d, k⟩ := k
  refine ⟨C + D, add_nonneg c d, ?_⟩
  intro _ u hu i
  rw [MatOp.add_ap, MatOp.ap_add, add_mul]
  exact (h hu i).add (k hu i)

/-- A gauge measurement evaluated on entries. Keep a derivative count,
allowing further differentiation of the basic measurements. -/
structure Mark (d : E ≃ₗ[ℝ] (I → ℝ)) (T : PerOp Ix.State I)
    (k : ℕ) (z : (ESU → Phase) → ESU → E) : Prop where
  buf [Period] : Buffer state d 1 T
  run [Period] {u} (hu : Entry u) : Run state d T (doubleState (graph u)) (z u)
  cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ [Period] {u}, Entry u →
    ∀ i, dNorm k (slabVol (unroll i)) (z u) ≤ C * loss u i

variable [BaseAPI] [StationAPI] [ReflectionAPI] [LocalPWAPI]
  {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)}
  {T : PerOp Ix.State I} {Z : (ESU → Phase) → ESU → E} {k : ℕ}

lemma Mark.first (m : Mark d T (k + 1) Z)
    {A B M w z U} {D : PerOp I J}
    (h : FirstOp d e A B M w z U D)
    (hm : ∀ [Period] {u}, Entry u → M (Z u)) :
    Mark e (D ⊚ T) k (U ∘ Z) where
  buf := (Buffer.first h).leading m.buf
  run hu := (Run.first h (hm hu)).comp (m.run hu)
  cost := by
    obtain ⟨C, c, b⟩ := m.cost
    obtain ⟨L, l, g⟩ := dNorm_first h
    refine ⟨L * C, mul_nonneg l c, ?_⟩
    intro _ u hu i
    rw [mul_assoc]
    exact (g (cloth_good ((m.run hu).out (state_clothed hu)))).2.trans
      (mul_le_mul_of_nonneg_left (b hu i) l)

theorem Mark.fine [GalaxyAPI] (m : Mark d T k Z) (s : Station 0 T) :
    Fine (T† ⊚ T) := by
  obtain ⟨C, c, b⟩ := m.cost
  obtain ⟨L, l, g⟩ := local_bound s m.buf
  refine ⟨L * C, mul_nonneg l c, ?_⟩
  intro _ u hu i
  have r := m.run hu
  have w := state_clothed hu
  rw [entryData, mul_assoc, r.rigid.dag.mul_ap_mild r.rigid (MildC.of_one (w.fits state)),
    r.eqn w]
  refine (g i (r.out w).per (r.out w).mem).mono (mul_le_mul_of_nonneg_left ?_ l)
  rw [← dNorm_zero]
  exact (dNorm_order (Nat.zero_le k)).trans (b hu i)

omit [StationAPI] [Fintype I] in
lemma fine_zero (t : ∀ [Period], Rigid T)
    (null : ∀ [Period] {u}, Entry u → T (entryData u) = 0) :
    Fine (T† ⊚ T) := by
  refine ⟨0, le_rfl, ?_⟩
  intro _ u hu i
  rw [t.dag.mul_ap_mild t (MildC.of_one (frame_data hu).fits), null hu, MatOp.ap_zero,
    MatOp.ap_zero, zero_mul]
  exact .zero

end

open LiftPole Pencil

structure Reader (L : PerOp Ix.State Ix.Phase) : Prop where
  buf [Period] : Buffer state phase (1 / 2) L
  run [Period] {u} : Entry u → Run state phase L (doubleState (graph u)) (doublePhase u)

abbrev GraphRow : PerOp Ix.Phase Ix.State :=
  statePhase† + stateGrad† ⊚ (connGradOp ⊚ phaseA)

section
variable [BaseAPI] [StationAPI] [ReflectionAPI] [LocalPWAPI] [ExtOpAPI]
    {L : PerOp Ix.State Ix.Phase}

omit [StationAPI] [LocalPWAPI] [ExtOpAPI] in
lemma Reader.read (l : Reader L) [Period] {u} (hu : Entry u) :
    L (entryData u) = cf phase (doublePhase u) :=
  (l.run hu).eqn (state_clothed hu)

lemma run_graph [GeoExterior] [EdgeAPI] [Period] {u} (hu : Entry u) :
    Run phase state GraphRow (doublePhase u) (doubleState (graph u)) := by
  have d := Run.first first_connGrad (mend_a hu)
  refine ((Run.const en_Pd (by unfold onlyP; poly_fam)).add
    ((Run.const en_Gd (by unfold onlyG; poly_fam)).comp (d.comp run_A))).congr
      (state_clothed hu) ?_
  intro p hz
  rw [← double_graph hu hz]
  exact Prod.ext (add_zero _) (zero_add _)

lemma reader_of_graph [GeoExterior] [EdgeAPI] [CovarianceAPI]
    (buf : ∀ [Period], Buffer state phase (1 / 2) L)
    (eqn : ∀ [Period], L ⊚ GraphRow = phaseProj) :
    Reader L := by
  refine ⟨buf, ?_⟩
  intro _ u hu
  have t : Rigid L := let ⟨_, a, _⟩ := buf; a.rigid
  have g := run_graph hu
  have c := clothed hu
  refine ⟨t, fun _ => c, fun _ => ?_⟩
  rw [← g.eqn c, ← t.mul_ap_mild g.rigid (MildC.of_one (c.fits phase)), eqn]
  exact (run_proj (doubled_adm hu)).eqn c

lemma Reader.excess [GeoExterior] [EdgeAPI] (l : Reader L)
    [Period] {u} (hu : Entry u) :
    (1 - GraphRow ⊚ L) (entryData u) = 0 := by
  rw [MatOp.sub_ap, MatOp.one_ap]
  exact sub_eq_zero.mpr (((run_graph hu).comp (l.run hu)).eqn (state_clothed hu)).symm

lemma run_high [GeoExterior] [Period] {u} (hu : Entry u) :
    Run phase packF phaseHigh (doublePhase u) (doubledHigh u) := by
  have d := Run.first first_highDiff (mend_c hu)
  unfold phaseHigh
  exact ((d.comp run_C).add (Run.const en_F (by poly_fam))).congr (high_clothed hu)
    (fun p hp => by
      rw [← double_high hu hp]
      unfold high c
      rfl)

omit [ReflectionAPI] [LocalPWAPI] in
lemma buf_high [Period] : Buffer phase packF 0 phaseHigh := by
  unfold phaseHigh
  exact ((Buffer.first first_highDiff).leading (.instant en_C)).add (.instant en_F)

variable [Primitive] [PrimitivePhysical] [PrimitiveSpectral]

omit [ReflectionAPI] [ExtOpAPI] in
lemma Reader.ha (l : Reader L) :
    Mark alg (ha₁Op ⊚ (phaseA ⊚ L)) 2 entryHa where
  buf := ((Buffer.retarded spec_ha₁ retarded_ha₁).comp
    ((Buffer.instant en_A).leading l.buf)).mono (by norm_num)
  run hu := (Run.retarded spec_ha₁ retarded_ha₁).comp (run_A.comp (l.run hu))
  cost := ⟨1, zero_le_one, fun _ _ => by rw [one_mul]; exact le_add_of_nonneg_right dNorm_nonneg⟩

lemma Reader.r [GeoExterior] (l : Reader L) :
    Mark packC ((phaseC - hc₂Op ⊚ phaseHigh) ⊚ L) 1 entryR where
  buf := by
    intro _
    have b := ((Buffer.retarded spec_hc₂ retarded_hc₂).comp buf_high).mono
      (show _ ≤ 1 / 2 by rw [zero_add])
    exact ((((Buffer.instant en_C).mono (by norm_num)).sub b).comp l.buf).mono (by norm_num)
  run hu := (run_C.sub ((Run.retarded spec_hc₂ retarded_hc₂).comp (run_high hu))).comp (l.run hu)
  cost := ⟨1, zero_le_one, fun _ _ => by rw [one_mul]; exact le_add_of_nonneg_left dNorm_nonneg⟩

end

lemma Reader.seat_of_fine [RawKit] [Primitive] [DriveAdjointAPI] [ExtOpAPI]
    [BaseAPI] [StationAPI] [ReflectionAPI] [EdgeAPI] [LocalPWAPI]
    (l : Reader projectPhase)
    (proj : ∀ [Period], phaseProj ⊚ projectPhase = projectPhase)
    {T : PerOp Ix.State Ix.State}
    (empty : ∀ [Period], opEmpty = projectPhase† ⊚ (phaseK ⊚ projectPhase) + T)
    (fine : Fine T) :
    Seat where
  proj := proj
  buf := l.buf.mono (by norm_num)
  read hu := l.read hu
  penalty_cost := by
    obtain ⟨C, c, h⟩ := fine
    refine ⟨C, c, ?_⟩
    intro _ u hu i
    have k := (run_hot hu).comp (l.run hu)
    have w := k.eqn (state_clothed hu)
    change (phaseK ⊚ projectPhase) (entryData u) = _ at w
    rw [penalty, empty, MatOp.add_ap,
      (l.run hu).rigid.dag.mul_ap_mild k.rigid (MildC.of_one (frame_data hu).fits),
      w, add_sub_cancel_left]
    exact h hu i

end Penalty

end Receipt

/-!
## Specialize to Bridge's normalized data
-/

section Special

open LiftPole Bridge
section
variable [Primitive] [Tools] [PrimitivePhysical]

lemma buf_read [Period] : Buffer state phase (1 / 2) readPhase := by
  have i := Buffer.instant (L := fun _ x => x) (Enacts.one phase)
  have a := Buffer.instant en_A
  have p := Buffer.instant en_P
  have d := Buffer.instant en_Ad
  have c : Buffer state packA (1 / 2) takeConn := by
    rw [takeConn]
    have v := Buffer.retarded spec_lrVal retarded_lrVal
    have g := Buffer.retarded spec_lrGrad retarded_lrGrad
    exact ((v.comp (a.leading p)).add (g.comp (.instant en_G))).mono (by rw [zero_add])
  rw [readPhase, phaseTail]
  exact (Buffer.instant en_proj).leading
    ((((i.sub (d.leading a)).leading p).mono (by norm_num)).add (d.leading c))

variable [LocalPWAPI] [CovarianceAPI]

theorem mkClipAPI [RawStation] [ErrorAPI] [RawBasic] [SymmetryAPI] [GalaxyAPI] [ConAPI] :
    ClipAPI := clip CoreAPI.projectConn_eq (buf_read.mono (by norm_num))

variable [GeoExterior] [EdgeAPI]

lemma reader : Reader readPhase :=
  reader_of_graph buf_read (by intro _; simpa only [graphOp] using! read_graph)

lemma low_ha : Mark alg lowHa 2 entryHa := by
  unfold lowHa readConn
  exact reader.ha

lemma high_ha :
    Mark Pencil.packGrad highHa 0 (connGrad ∘ connDiff₀ ∘ entryHa) := by
  unfold highHa
  exact (low_ha.first first_connDiff₀ mend_ha).first first_connGrad (fun h => mend_dha h)

lemma low_r : Mark Pencil.packC lowR 1 entryR := by
  unfold lowR residualOp
  exact reader.r

lemma high_r : Mark Pencil.packF highR 0 (highDiff ∘ entryR) := by
  unfold highR
  exact low_r.first first_highDiff (fun h => mend_r h)

theorem seat [GalaxyAPI] [DriveAdjointAPI] : Seat := by
  refine Reader.seat_of_fine reader proj_read (T := Bridge.penalty) ?_ ?_
  · intro _
    rw [raw_k, vacuumK, raw_phase]
  · have x : Fine (Bridge.gram excess) := by
      refine fine_zero mono_excess.station.rigid ?_
      intro _ u hu
      rw [excess, graphOp]
      exact reader.excess hu
    have a := low_ha.fine (mono_lowHa.station.mono (by norm_num))
    have b := high_ha.fine mono_highHa.station
    have c := low_r.fine mono_lowR.station
    have d := high_r.fine mono_highR.station
    unfold Bridge.penalty
    exact (((x.add a).add b).add c).add d

end

section
variable [Primitive] [StagePt] [RawBasic]

lemma draw (p v x) :
    (1 / 6 : ℂ) • (v ⬝ᵥ powMatrix p x *ᵥ x) +
      (2 / 3 : ℂ) • (v ⬝ᵥ powMatrix p ((1 / 2 : ℂ) • x) *ᵥ x) =
    triAt p x x v + triAt p v x x / 2 +
      (quartAt p x x x v + quartAt p x v x x) / 2 := by
  rw [powMatrix_dot, powMatrix_dot,
    Years.linear_triAt.shuffle.three.map_smul,
    Years.linear_quartAt.shuffle.four.map_smul,
    Years.linear_quartAt.shuffle.three.map_smul]
  simp only [smul_eq_mul, triShuffle, quartShuffle]
  rw [triAt_swap _ x v, quartAt_swap_right _ x x v, quartAt_swap_left _ v]
  ring

variable [PairingAPI] [TensorAPI]

lemma amount (u : ESU → Phase) (p) (hz : 0 < ESU.z p) (v) :
    enc phase v ⬝ᵥ (coat u p *ᵥ entryZ u p) =
      ((bias * (Bridge.hess p (pump p) (u p) v + higherCharge p (pump p) (u p) v) : ℝ) : ℂ) := by
  simp only [coat, Pi.add_apply, Pi.smul_apply, entryZ, Function.comp_apply, baseMatrix,
    (double_plus hz).self_of_nhds, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [add_assoc, draw, base_enc, hess_comm _ _ v]
  simp only [tri_enc, quart_enc, bothSolder, sideSign, ite_eq_left hz.le, one_mul, one_smul,
    higherCharge]
  norm_cast
  ring

omit [PairingAPI] [RawBasic] in
lemma real_pow (p x i j) :
    star (powMatrix p (enc phase x) i j) = powMatrix p (enc phase x) i j := by
  simp only [powMatrix, of_apply, triShuffle, quartShuffle, Bridge.unit_eq, tri_enc, quart_enc,
    Complex.star_def, map_add, map_div₀, map_ofNat, Complex.conj_ofReal]

open CoeffLiving
variable [CoeffLiving] [Period]

omit [PairingAPI] [TensorAPI] in
lemma paint_base (bg : Background pump) : Paint baseMatrix :=
  ⟨base_per bg, base_memLp bg, fun _ => RawBasic.baseCell_real _ _, CoeffLiving.base_reflect bg _⟩

variable [MirrorOK] [ReflectionAPI] [LocalPWAPI]

omit [PairingAPI] in
lemma paint_pow (bg : Background pump) {u} (hu : Entry u) (c : ℝ) :
    Paint (fun p => powMatrix p ((c : ℂ) • entryZ u p)) where
  per := powMatrix_per (tri_per bg) quart_per
    ((clothed hu).per.map (fun x => (c : ℂ) • enc phase x))
  mem := powMatrix_memLp (tri_memLp bg) quart_memLp
    ((memLp_enc phase (clothed hu).mem).const_smul (c : ℂ))
  real p i j := by
    rw [entryZ, Function.comp_apply, Complex.coe_smul, ← map_smul]
    exact real_pow _ _ _ _
  reflect {p} hz := by
    conv_lhs => rw [← z_flip hz, ← mulVec_smul]
    exact powMatrix_reflect bg.inversion _ hz _

theorem palette {u} (bg : Background pump) (hu : Entry u) : Palette u := by
  have p := paint_pow bg hu 1
  have q := paint_pow bg hu (1 / 2)
  simp only [Complex.ofReal_one, one_smul] at p
  push_cast at q
  exact ⟨((paint_base bg).add (p.smul (by simp))).add (q.smul (by simp)), amount u⟩

end

theorem mkEulerAPI [Primitive] [Tools] [PrimitivePhysical]
    [LocalPWAPI] [CovarianceAPI] [GeoExterior] [EdgeAPI]
    [GalaxyAPI] [DriveAdjointAPI] [PairingAPI] [TensorAPI]
    [CoeffLiving] [RawStation] [RawBasic] [PersonalizeAPI]
    [ErrorAPI] [EulerLagrangeAPI] [ClipAPI] :
    EulerAPI :=
  seat_euler seat palette

end Special

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Gradient.mkClipAPI
  SmoothBranching.ADS.Action.Gradient.mkEulerAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Gradient
