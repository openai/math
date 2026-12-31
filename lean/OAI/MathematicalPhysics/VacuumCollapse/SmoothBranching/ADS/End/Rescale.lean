module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsAJ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Headline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Panels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Changing units

Tracking geodesics, emitters, Jacobi and clock observables under
a constant rescaling of the physical metric.

The compactification is not changed. In particular there is no rescaling of
the wall clock near the last cut. In applying the inner echo construction,
the wall clock will be treated as the listener in the original units; some
linear factors for amplitudes could thus be very large or small, but do not
affect the asymptotic statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End.Rescale

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

public section

open Lor Set Filter Topology
open scoped Matrix ContDiff

variable {M : Mfd 4} {g : Lor M} {U : Set M} {c ℓ : ℝ}

/-! ## Geodesic flow -/

lemma hasCovWithinAt (hc : c ≠ 0) :
    M.HasCovWithinAt (g.scale c).mat = M.HasCovWithinAt g.mat := by
  have e : M.pchrist (g.scale c).mat = M.pchrist g.mat := by
    unfold Mfd.pchrist
    simp only [Lor.scale_mat, Mfd.inChart_smul, Coord.christApply_smul hc]
  funext y v u w I t
  apply propext
  constructor
  · exact fun h => ⟨h.hasVel, e ▸ h.hasDeriv⟩
  · exact fun h => ⟨h.hasVel, e.symm ▸ h.hasDeriv⟩

lemma geoOn (hc : c ≠ 0) : (g.scale c).GeoOn = g.GeoOn := by
  unfold GeoOn
  rw [hasCovWithinAt hc]

lemma evolution (hc : c ≠ 0) : (g.scale c).geoEvolution = g.geoEvolution := by
  unfold geoEvolution
  rw [geoOn hc]

lemma lives (hc : c ≠ 0) : (g.scale c).Lives = g.Lives := by
  unfold Lives
  rw [evolution hc]

lemma life (hc : c ≠ 0) : (g.scale c).life = g.life := by
  unfold Lor.life
  rw [lives hc]

lemma flow (hc : c ≠ 0) : (g.scale c).flow = g.flow := by
  unfold Lor.flow
  rw [evolution hc]

lemma pos (hc : c ≠ 0) : (g.scale c).pos = g.pos := by
  unfold Lor.pos
  rw [flow hc]

lemma bil_eq (x : M) (v w : V 4) :
    bil ((g.scale c).mat x) v w = c * bil (g.mat x) v w := smul_bil ..

lemma normSq_eq (p : Tangent M) : (g.scale c).normSq p = c * g.normSq p := smul_bil ..

lemma tendsto (h : 0 < c) :
    Tendsto (c * ·) (𝓝[<] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have e : Tendsto (fun x => x) (𝓝[<] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using e.const_mul c
  · filter_upwards [self_mem_nhdsWithin] with x hx using mul_neg_of_pos_of_neg h hx

/-! ## Normal Jacobi volume -/

variable {γ : ℝ → Tangent M} {a r : ℝ} {mass : Bool}

section
variable [GeoCore]

lemma isJacobiOn {Y : ℝ → V 4} {I J : Set ℝ} (h : g.IsJacobiOn γ Y J)
    (hm : MapsTo (r * ·) I J) :
    g.IsJacobiOn (fun t => r • γ (r*t)) (fun t => Y (r*t)) I := by
  obtain ⟨D, F, ho, hγ, hF, hg, hc⟩ := h
  let f (x : ℝ × ℝ) := (x.1, r*x.2)
  have hf : ContDiff ℝ 1 f :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  refine ⟨f ⁻¹' D, fun p => r • F (f p), ho.preimage hf.continuous,
    fun _ ht => ⟨(hγ _ (hm ht)).1, congrArg (r • ·) (hγ _ (hm ht)).2⟩,
    hF.comp hf.continuous.continuousOn (mapsTo_preimage ..), ?_, ?_⟩
  · exact fun u => (hg u).scale r (fun _ => id)
  · intro e he
    refine ⟨fun p hp hs => ?_, fun _ ht => (hc e he).2 _ (hm ht)⟩
    have d := ((hc e he).1 (f p) hp hs).comp p hf.contDiffAt
    simp only [Tangent.smul_vec, Tangent.smul_base, Matrix.mulVec_smul]
    exact d.fst.prodMk ((contDiffAt_const (c := r)).smul d.snd)

lemma collapse (hr : 0 < r) (hc : c ≠ 0) (h : g.JacobiCollapse mass a γ) :
    (g.scale c).JacobiCollapse mass (r⁻¹*a) (fun t => r • γ (r*t)) := by
  intro b hb hb' k hk Y hY horth
  have hm : MapsTo (r⁻¹ * ·) (Ioo (r*b) 0) (Ioo b 0) := fun t ht =>
    ⟨by simpa [hr.ne'] using mul_lt_mul_of_pos_left ht.1 (inv_pos.mpr hr),
     mul_neg_of_pos_of_neg (inv_pos.mpr hr) ht.2⟩
  have e : a ≤ r*b := by simpa [hr.ne'] using mul_le_mul_of_nonneg_left hb hr.le
  let J i t := Y i (r⁻¹*t)
  have j i : g.IsJacobiOn γ (J i) (Ioo (r*b) 0) := by
    simpa only [IsJacobiOn, geoOn hc, inv_smul_smul₀ hr.ne', mul_inv_cancel_left₀ hr.ne']
      using isJacobiOn (hY i) hm
  have z := h (r*b) e (mul_neg_of_pos_of_neg hr hb') k hk J j (fun i t ht => by
    simpa [hr.ne', bil_eq, bil_smul_left, bil_smul_right, hc] using horth i _ (hm ht))
  have s := (z.const_mul (c ^ Fintype.card (Fin k))).comp (tendsto hr)
  rw [mul_zero] at s
  refine s.congr' (.of_forall fun t => ?_)
  rw [Function.comp_apply, ← Matrix.det_smul]
  congr 1
  ext i j
  simp [J, hr.ne', bil_eq]

end

/-! ## Curvature -/

lemma curvaturePair (hc : c ≠ 0) (e : OpenPartialHomeomorph M (V 4)) (x : M) :
    (g.scale c).curvaturePair e x = c⁻¹ ^ 2 • g.curvaturePair e x := by
  unfold Lor.curvaturePair Coord.K Coord.P
  rw [Lor.inChart_scale, Lor.scale_mat, Pi.smul_apply, Coord.riemann_smul hc,
    Pi.smul_apply, Curvature.k_smul _ _ hc, Curvature.p_smul _ _ hc]
  symm
  exact Complex.ext (Complex.smul_re _ _) (Complex.smul_im _ _)

lemma spins {f : ℝ → ℂ} (h : Emitter.Spins f a) (hr : 0 < r) (hc : 0 < c) :
    Emitter.Spins (fun t => c • f (r*t)) (r⁻¹*a) := by
  intro b hb B hB
  have hp := inv_pos.mpr hr
  obtain ⟨u, v, ha, hb, huv, hv, hmag, hang⟩ := h (r*b) (mul_neg_of_pos_of_neg hr hb)
    (B * r ^ 2 / c) (by positivity)
  refine ⟨r⁻¹*u, r⁻¹*v, mul_lt_mul_of_pos_left ha hp,
    by simpa [hr.ne'] using mul_lt_mul_of_pos_left hb hp, mul_lt_mul_of_pos_left huv hp,
    mul_neg_of_pos_of_neg hp hv, ?_, ?_⟩
  · intro t ht
    have ht₁ := mul_le_mul_of_nonneg_left ht.1 hr.le
    have ht₂ := mul_le_mul_of_nonneg_left ht.2 hr.le
    rw [mul_inv_cancel_left₀ hr.ne'] at ht₁ ht₂
    apply (mul_lt_mul_iff_left₀ (pow_pos hr 2)).mp
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact ((div_lt_iff₀ hc).mp (hmag _ ⟨ht₁, ht₂⟩)).trans_eq (by ring)
  · intro z hz
    obtain ⟨t, ht, he⟩ := hang z hz
    refine ⟨r⁻¹*t, ⟨mul_le_mul_of_nonneg_left ht.1 hp.le,
      mul_le_mul_of_nonneg_left ht.2 hp.le⟩, ?_⟩
    rw [Emitter.phase_smul hc, mul_inv_cancel_left₀ hr.ne', he]

lemma kretsch (hc : c ≠ 0) (x : M) :
    (g.scale c).kretsch x = c⁻¹ ^ 2 * g.kretsch x := by
  unfold Lor.kretsch
  rw [Lor.scale_mat, M.riemann_smul hc, Pi.smul_apply, Pi.smul_apply, Curvature.k_smul _ _ hc]

lemma emitter [GeoCore] {wind : Bool} (h : g.IsEmitter U wind mass a γ)
    (hc : 0 < c) (hr : 0 < r) (hm : mass → c * r^2 = 1) :
    (g.scale c).IsEmitter U wind mass (r⁻¹*a) (fun t => r • γ (r*t)) := by
  have hr' : MapsTo (r * ·) (Ioo (r⁻¹*a) 0) (Ioo a 0) := fun _ ht =>
    ⟨by simpa [hr.ne'] using mul_lt_mul_of_pos_left ht.1 hr, mul_neg_of_pos_of_neg hr ht.2⟩
  have winds (hw : wind) : (g.scale c).Winds (r⁻¹*a) (fun t => (γ (r*t)).base) := by
    obtain ⟨e, he, m, sp⟩ := h.winds hw
    have p : 0 < c⁻¹ ^ 2 := by positivity
    refine ⟨e, he, m.comp hr', fun z => ?_⟩
    rw [show z = c⁻¹ ^ 2 • (c⁻¹ ^ 2)⁻¹ • z from (smul_inv_smul₀ p.ne' z).symm]
    simp only [curvaturePair hc.ne', ← smul_sub]
    exact spins (sp _) hr p
  refine
    { neg := mul_neg_of_pos_of_neg (inv_pos.mpr hr) h.neg
      geo := by rw [geoOn hc.ne']; exact h.geo.scale _ hr'
      mem := fun _ ht => h.mem _ (hr' ht)
      causal := fun _ ht => (g.scale_causal hc).mpr (Cone.causal.smul (h.causal _ (hr' ht)) hr.le)
      ne := fun _ ht => smul_ne_zero hr.ne' (h.ne _ (hr' ht))
      norm := ?_
      jacobi := collapse hr hc.ne' h.jacobi
      k_fast := ?_
      winds := winds }
  · intro t ht
    rw [normSq_eq, normSq, Tangent.smul_base, Tangent.smul_vec, bil_smul_left, bil_smul_right,
      ← normSq, h.norm _ (hr' ht)]
    split_ifs with hm'
    · linear_combination -hm hm'
    · simp
  · intro B
    set d := r⁻¹ ^ 2 * c⁻¹ ^ 2
    have hd : 0 < d := by unfold d; positivity
    refine (tendsto (inv_pos.mpr hr)).frequently ?_
    refine (h.k_fast (B / d)).mono fun t ht => ?_
    rw [Tangent.smul_base, mul_inv_cancel_left₀ hr.ne', kretsch hc.ne', abs_mul, abs_sq]
    exact ((div_lt_iff₀ hd).mp ht).trans_eq (by unfold d; ring)

lemma panels (hc : 0 < c) {H : Set M} (h : g.Panels U H) : (g.scale c).Panels U H := by
  intro x hx
  obtain ⟨f, O, ho, hx, hf, hh⟩ := h x hx
  refine ⟨f, O, ho, hx, hf, fun y hy => ?_⟩
  obtain ⟨hu, hz, hk⟩ := hh y hy
  refine ⟨hu, hz, fun he => ?_⟩
  obtain ⟨k, kn, kc, kq, kj⟩ := hk he
  refine ⟨c⁻¹ • k, smul_ne_zero (inv_ne_zero hc.ne') kn,
    (g.scale_causal hc).mpr (Cone.causal.smul kc (inv_nonneg.mpr hc.le)), ?_, ?_⟩
  · rw [bil_eq, bil_smul_left, bil_smul_right, kq]; simp
  · rw [kj, Lor.scale_mat, Pi.smul_apply, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_inv_smul₀ hc.ne']

/-! ## Jacobi transfer -/

lemma jacPair (hc : c ≠ 0) : (g.scale c).IsJacPair = g.IsJacPair := by
  unfold IsJacPair
  rw [hasCovWithinAt hc, Lor.scale_mat, Mfd.riemannOp_smul _ hc]

section
variable [ConnectAPI]

lemma jacPair_smul {I : Set ℝ} {w : ℝ → V 4 × V 4} (hc : c ≠ 0) :
    g.IsJacPair γ I (c • w) ↔ g.IsJacPair γ I w := by
  have op (r : ℝ) (x : M) (u v : V 4) :
      M.riemannOp g.mat x u u (r • v) = r • M.riemannOp g.mat x u u v := by
    funext i
    simp only [Mfd.riemannOp, Coord.riemannOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_
    ring
  have key {w} (r : ℝ) (h : g.IsJacPair γ I w) : g.IsJacPair γ I (r • w) := by
    intro t ht
    refine ⟨(h t ht).1.const_smul _, ?_⟩
    rw [Pi.smul_apply, Prod.smul_fst, op]
    exact (h t ht).2.const_smul r
  exact ⟨fun h => inv_smul_smul₀ hc w ▸ key c⁻¹ h, key c⟩

lemma jacNorm (hℓ : ℓ ≠ 0) : (g.scale (ℓ^2)).jacNorm = g.jacNorm := by
  funext γ a b s
  let c := ℓ^2
  have hc : c ≠ 0 := pow_ne_zero _ hℓ
  have hn (x : M) (v : V 4) (w : V 4 × V 4) :
      Screen.Normal ((g.scale c).mat x) v w ↔ Screen.Normal (g.mat x) v (ℓ • w) := by
    simp [Screen.Normal, bil_eq, bil_smul_right, hc, hℓ]
  have hs (x : M) (s : ℝ) (w : V 4 × V 4) :
      Screen.size ((g.scale c).mat x) s w = Screen.size (g.mat x) s (ℓ • w) := by
    simp [Screen.size, bil_eq, bil_smul_left, bil_smul_right, c, sq, ← mul_assoc]
  unfold Lor.jacNorm
  refine congrArg sSup (Set.ext fun z => ?_)
  rw [mem_ofPred_eq, mem_ofPred_eq]
  refine (Equiv.smulRight hℓ).exists_congr fun w => ?_
  rw [jacPair hc, hn, hs, hs]
  rw [show (Equiv.smulRight hℓ) w = ℓ • w from rfl, jacPair_smul hℓ]
  rfl

lemma j (hℓ : ℓ ≠ 0) : (g.scale (ℓ^2)).j = g.j := by
  unfold Lor.j
  rw [jacNorm hℓ, flow (pow_ne_zero _ hℓ)]

end

lemma sameTail (hc : c ≠ 0) : (g.scale c).SameTail = g.SameTail := by
  unfold SameTail
  rw [flow hc]

lemma finalNull {p : Tangent M} {L : ℝ} (hc : 0 < c) :
    (g.scale c).FinalNull U p L ↔ g.FinalNull U p L := by
  constructor
  · intro h
    refine ⟨(g.scale_causal hc).mp h.causal, ?_, h.ne, h.pos,
      by simpa only [lives hc.ne'] using h.lives⟩
    simpa [normSq_eq, hc.ne'] using h.null
  · intro h
    exact ⟨(g.scale_causal hc).mpr h.causal, by rw [normSq_eq, h.null, mul_zero], h.ne, h.pos,
      by rw [lives hc.ne']; exact h.lives⟩

lemma jacobi [ConnectAPI] {f : Firmware} {scr : Script} (hℓ : ℓ ≠ 0)
    (h : Obs.Jacobi f scr g U a γ) : Obs.Jacobi f scr (g.scale (ℓ^2)) U a γ := by
  have p := sq_pos_of_ne_zero hℓ
  refine ⟨h.neg, h.max_pos, fun t ht => ?_, fun q L => ?_, ?_⟩
  · rw [finalNull p, lives p.ne', sameTail p.ne']
    exact h.ray t ht
  · rw [finalNull p, sameTail p.ne', j hℓ]
    exact h.red q L
  · simp only [finalNull p, sameTail p.ne', j hℓ]
    exact h.others

/-! ## Arrival readings -/

open Obs

lemma observer (hc : c ≠ 0) : Observer (g.scale c) = Observer g := by
  funext U γ a
  apply propext
  constructor
  · exact fun h => ⟨h.neg, by simpa only [geoOn hc] using h.geo, h.mem, h.time⟩
  · exact fun h => ⟨h.neg, by rw [geoOn hc]; exact h.geo, h.mem, h.time⟩

lemma watch (hc : c ≠ 0) : Obs.watch (g.scale c) = Obs.watch g := by
  unfold Obs.watch
  rw [observer hc]

lemma observers (hc : c ≠ 0) : Obs.observers (g.scale c) = Obs.observers g := by
  unfold Obs.observers
  rw [watch hc]

lemma arrivalAt {f : Firmware} {scr : Script} {w : Dials} {h : Lor M} {B : Set M}
    {H : Cylinder M} {sky : sph 2 → Listener M} {γ : Bool → ℝ → Tangent M}
    {τ : Bool → ℝ → ℝ} (hc : 0 < c) (cov : Covers h (g.scale c) U B)
    (ha : ArrivalAt f scr w g U h B H sky γ τ) :
    ArrivalAt f scr w (g.scale c) U h B H sky γ τ := by
  obtain ⟨hl, θ, he, ha, hp⟩ := ha
  exact ⟨⟨hl.sky_reads, by rw [watch hc.ne']; exact hl.watch_reads, cov, hl.surveyable⟩, θ, he,
    by rw [observers hc.ne']; exact ⟨ha, hp.scale hc⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End.Rescale
