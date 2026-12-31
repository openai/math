module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactGeoBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.Geo
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactCurrent
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lead
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeStripProbes

/-!
# Redshift and slab steps

The exterior improvement for bulk probes and one slice (Scene.Exterior)
extends through the horizon, using positivity of the redshift deformation.
Then we also obtain summed slab control of slice probes, running a similar
current with a time cutoff.

Both steps use a common localized flux estimate.
Use a stationary frame vector to test the superenergy of a single jet times
a cutoff. Where that cutoff is active, either the jet is already small
in bulk, or we have boundedness, vanishing cutoff derivatives to leading
order, and strict positivity of the multiplier strain. In both cases
lower-order and source errors can be discarded.

Stokes then shows smallness (where the cutoff is fully on) on the last
slice, as well as in bulk. We do not require a prior bound on last-slice
norms relative to the target scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

namespace Redshift
open SmoothBranching

/-! ## Multiplier data and bulk hypotheses -/

/-- Data of one current, to be used on a prefix. -/
private structure Multiplier (s : Scene) where
  j : ℕ
  hj : j ≤ s.n
  cut : Jet s.d.zone ℝ
  T : V 4 → V 4
  smooth {z} : Geo.Here 0 z → ContDiffAt ℝ ∞ T z
  steady (z) : T (tx 0 (sp z)) = T z
  support (p : Probe s.d.zone) :
    Ev (cut p.x ≠ 0) → 0 < p.rad ∧ Timelike (T p.pole)

/-- Adjust a bulk probe to reflect a different target amplitude. -/
private def adjust {z : Zone} {a : Hy ℝ} (ha : Ev (0 < a)) (p : Probe z) : Probe z :=
  ⟨p.x, a * p.A, (ha.and p.pos).mono fun h => mul_pos h.1 h.2⟩

namespace Multiplier

variable {s : Scene} (m : Multiplier s)

/-- Bulk hypotheses where the cutoff is active. In addition we'll ask
that on the initial face, the cutoff is bounded at the target amplitude. -/
private def Input (p : Probe s.d.zone) : Prop :=
  s.Bulk p ∧ ‖s.F m.j p.x‖ ≲ p.A ∧
    ∃ c dc, Near (𝓝 c) (m.cut p.x) ∧ Near (𝓝 dc) (m.cut.parts p.x) ∧
      (‖s.F m.j p.x‖ ≺₀ p.A ∨
        dc = 0 ∧ Geo.Strict (Geo.nabla 0 p.pole m.T))

private def Gain (a : Hy ℝ) (p : Probe s.d.zone) : Prop :=
  Near (𝓝 1) (m.cut p.x) → ‖s.F m.j p.x‖ ≺₀ a * p.A

variable {t : s.d.Time} {p : Probe s.d.zone}

private def Tjet : Jet s.d.zone (V 4) :=
  Jet.of _ m.T fun z => m.smooth
    ⟨by rw [norm_zero]; norm_num,
      s.d.good.x_pos z.property,
      (z.property.2.2.trans s.d.good.inner.2).trans_lt (by norm_num)⟩

private def U : Jet s.d.zone (Tensor m.j) :=
  m.cut • s.F m.j

private def J : Jet s.d.zone (V 4) :=
  -s.fr.current m.Tjet m.U m.U

private lemma steady_pd (i z) :
    pd i m.T (tx 0 (sp z)) = pd i m.T z := by
  have eq : (fun w => m.T (tx 0 (sp z) - z + w)) = m.T := by
    funext w
    rw [← m.steady, sp_add, sp_sub, sp_tx, sub_self, zero_add, m.steady]
  rw [pd, ← sub_add_cancel (tx 0 (sp z)) z, ← fderiv_comp_add_left, eq]
  rfl

private lemma near_T (g : s.GeoOK p) :
    Near (𝓝 (m.T p.pole)) (m.Tjet p.x) :=
  (p.near_pole.map_nhds (m.smooth g.here).continuousAt).congr (.of_forall (m.steady _))

private lemma near_cov (g : s.GeoOK p) :
    Near (𝓝 (Geo.nabla 0 p.pole m.T)) (s.fr.cov lor m.Tjet p.x) := by
  have parts : Near (𝓝 (fun i => pd i m.T p.pole)) (m.Tjet.parts p.x) := by
    refine near_pi.mpr fun i => ?_
    apply ((p.near_pole.map_nhds ((m.smooth g.here).continuousAt_fderiv (by simp))).clm_apply
      (.const (e4 i))).congr (.of_forall ?_)
    intro
    have h : Zone.Represents m.Tjet.run m.T := Jet.represents_of _
    exact (m.steady_pd i _).trans ((h.P i).eq _)
  exact ((Near.const changeFrm).clm_apply g.e_lim).clm_apply
    (parts.add (((Near.const (actFrm lor)).clm_apply g.Γ_lim).clm_apply (m.near_T g)))

/-! ## Divergence: reduction to the deformation term -/

private lemma cov_product {j} [UIdx] (z : s.d.zone.Loc) (χ : Jet s.d.zone ℝ)
    (u : Jet s.d.zone (Tensor j)) :
    s.fr.covJet (χ • u) z = prepend j (changeFrm (s.fr.e z) (χ.parts z)) (u z) +
      χ z • s.fr.covJet u z := by
  have cv (v) (a) : row a (s.fr.covJet (j := j) v z) =
      ∑ i, s.fr.e z i a • (Jet.P i v z + action j (s.fr.Γ z i) (v z)) := rfl
  apply row_ext
  intro a
  rw [map_add, map_smul, row_prepend, changeFrm_apply, cv, cv,
    Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Jet.run_parts, Jet.P, Jet.D_smul, Jet.run_add, Jet.run_smul,
    Jet.run_smul, Jet.run_smul, map_smul, add_assoc, ← smul_add, smul_add,
    smul_assoc, smul_comm _ (χ z)]
  rfl

private def error [UIdx] (z : s.d.zone.Loc) : Tensor (m.j+1) :=
  prepend m.j (changeFrm (s.fr.e z) (m.cut.parts z)) (s.F m.j z) +
  m.cut z • (s.stepErr m.j z + s.bad m.j z +
    prepend m.j (s.wt z) (s.F m.j z))

private lemma cov_good [UIdx] (z : s.d.zone.Loc) :
    s.fr.covJet m.U z - m.error z ∈ good m.j := by
  rw [U, cov_product, error, add_sub_add_left_eq_sub, ← smul_sub]
  apply Submodule.smul_mem
  convert s.sub_bad_mem m.j z using 1
  simp only [Scene.stepErr, Jet.run_sub, Jet.run_ap, Jet.run_const]
  abel

private lemma wt_prec {j} (hj : j ≤ s.n) (b : s.Bulk p) {v : Tensor j}
    (hf : Lead (s.F j p.x) p.A v) :
    Lead (prepend j (s.wt p.x) (s.F j p.x)) p.A 0 := by
  obtain ⟨w, hw⟩ := Lead.exists (.of_forall one_pos) b.wt_bd
  have prod := (hw.clm (prepend j)).ap1 hf
  suffices w = 0 ∨ v = 0 by
    rcases this with h | h <;> simpa only [h, map_zero, zero_apply] using prod
  rcases hj.lt_or_eq with lt | rfl
  · exact .inr (hf.eq_zero (b.tiny j (Nat.le_of_lt_succ lt)))
  have := (hw.norm.mul1 (hf.norm.pow 2)).eq_zero_real b.wt_loss
  simpa only [mul_eq_zero, norm_eq_zero, sq_eq_zero_iff] using this

private lemma error_prec (b : s.Bulk p) {v : Tensor m.j} {c : ℝ} {dc : V 4}
    (hf : Lead (s.F m.j p.x) p.A v)
    (hc : Near (𝓝 c) (m.cut p.x)) (hd : Near (𝓝 dc) (m.cut.parts p.x))
    (hz : v = 0 ∨ dc = 0) :
    Lead (m.error p.x) p.A 0 := by
  have hstep := Lead.of_little p.pos (b.step m.hj)
  have hbad := Lead.of_little p.pos (b.bad m.hj (fun i hi =>
    b.tiny i (Nat.le_of_lt_succ (hi.trans_le m.hj))))
  have d := ((lead_one.mpr b.e_lim).clm changeFrm).ap1 (lead_one.mpr hd)
  have h := ((d.clm (prepend _)).ap1 hf).add
    ((lead_one.mpr hc).smul1 ((hstep.add hbad).add (wt_prec m.hj b hf)))
  rcases hz with z | z <;> simpa [error, z] using h

private lemma div_neg [UIdx] (K : Jet s.d.zone (V 4)) (z : s.d.zone.Loc) :
    (-K).div z = -K.div z := by
  simp only [Jet.run_div, Jet.P, Jet.D_neg, Jet.run_neg, Pi.neg_apply, Finset.sum_neg_distrib]

private lemma balance (h : s.fr.Valid) [UIdx] (z : s.d.zone.Loc) :
    -(m.J.div z) = s.fr.dens z *
      (source m.j (m.Tjet z) (m.error z) (m.U z) +
       source m.j (m.Tjet z) (m.error z) (m.U z) +
       (2*(m.j:ℝ)+3) * strain m.j (m.Tjet z) (s.fr.cov lor m.Tjet z) (m.U z) (m.U z)) := by
  have src := source_good (m.Tjet z) (m.cov_good z) (m.U z)
  rw [map_sub, sub_apply, sub_eq_zero] at src
  rw [← src, J, div_neg, neg_neg, h.div_current, strain_symPart]
  rfl

private lemma balance_prec (h : s.fr.Valid) (g : s.GeoOK p) {u}
    (hf : Lead (m.U p.x) p.A u) (he : Lead (m.error p.x) p.A 0) :
    Lead (-(m.J.div p.x)) (p.A ^ 2) (vol (Geo.θ 0 p.pole) *
      ((2*(m.j:ℝ)+3) * strain m.j (m.T p.pole) (Geo.nabla 0 p.pole m.T) u u)) := by
  have t := lead_one.mpr (m.near_T g)
  have d := lead_one.mpr (m.near_cov g)
  have src := ((t.map (source_smooth _).continuous.continuousAt).ap1 he).apSq hf
  have eng := (((t.map (strain_smooth _).continuous.continuousAt).ap1 d).ap1 hf).apSq hf
  simp only [map_zero, zero_apply] at src
  simp only [@balance _ m h]
  simpa only [zero_add] using
    (lead_one.mpr g.dens_lim).mul1 ((src.add src).add ((Lead.const (2*(m.j:ℝ)+3)).mul1 eng))

/-! ## Positive divergence contribution -/

private lemma strain_pos {j} {v D} (hv : Timelike v) (hD : Geo.Strict D)
    {u : Tensor j} (hu : u ≠ 0) : 0 < strain j v D u u := by
  let q : Frm (V 4) →ₗ[ℝ] ℝ :=
    { toFun := fun d => strain j v d u u
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  rw [← strain_symPart]
  apply hD q
  · intro a b ha hb
    simp only [q, LinearMap.coe_mk, AddHom.coe_mk, strain_symPart, strain_rankOne]
    exact bel_nonneg hv.causal ha hb u
  · intro a ha
    simp only [q, LinearMap.coe_mk, AddHom.coe_mk, strain_symPart, strain_rankOne]
    exact bel_pos hv ha ha hu

private def Tiny (p : Probe s.d.zone) : Prop :=
  Lead (m.U p.x) p.A 0

private lemma gain {a : Hy ℝ} {ha : Ev (0 < a)}
    (hu : m.Tiny (adjust ha p)) : m.Gain a p := by
  intro hc
  have ev := (lead_one.mpr hc).ev_pos one_pos
  have hf := (lead_one.mpr (hc.inv one_ne_zero)).smul1 hu
  rw [smul_zero] at hf
  apply Lead.little
  exact hf.congr (ev.mono fun h => inv_smul_smul₀ h.ne' _)

private lemma U_off (ho : Ev (m.cut p.x = 0)) : Ev (m.U p.x = 0) :=
  ho.mono fun h => by rw [U, Jet.run_smul, h, zero_smul]

private lemma tiny_off (ho : Ev (m.cut p.x = 0)) : m.Tiny p :=
  (Lead.zero p.pos).congr ((m.U_off ho).mono Eq.symm)

private lemma div_charge (h : s.fr.Valid)
    (hi : Ev (m.cut p.x ≠ 0) → m.Input p) :
    Lower (-(m.J.div p.x)) (p.A ^ 2) ∧
      (m.J.div p.x ≺₀ p.A ^ 2 → m.Tiny p) := by
  by_cases ho : Ev (m.cut p.x = 0)
  · refine ⟨.of_nonneg ((m.U_off ho).mono ?_), fun _ => m.tiny_off ho⟩
    intro i hz
    simp [m.balance h, hz]
  have hon := ev_not.mpr ho
  obtain ⟨b, bound, c, dc, hc, hd, hb⟩ := hi hon
  obtain ⟨v, hv⟩ := Lead.exists p.pos bound
  have hu : Lead (m.U p.x) p.A (c • v) := (lead_one.mpr hc).smul1 hv
  have balance := m.balance_prec h b.toGeoOK hu
    (m.error_prec b hv hc hd (hb.imp hv.eq_zero And.left))
  by_cases hz : c • v = 0
  · rw [hz] at hu balance
    exact ⟨balance.lower (by simp), fun _ => hu⟩
  have strict := (hb.resolve_left fun hf =>
    hz (by rw [hv.eq_zero hf, smul_zero])).2
  have pos := mul_pos b.here.vol_pos (mul_pos
    (show (0:ℝ) < 2*m.j+3 from by positivity)
    (strain_pos (m.support p hon).2 strict hz))
  refine ⟨balance.lower pos.le, fun tiny => (pos.ne' (balance.eq_zero_real ?_)).elim⟩
  exact (neg_same _).1.trans_little tiny

/-! ## Boundary terms -/

private def FluxOK (p : Probe s.d.zone) (c : Hy ℝ) : Prop :=
  Lower c (p.A ^ 2) ∧ (c ≺₀ p.A ^ 2 ↔ m.Tiny p)

private def flux [UIdx] (z : s.d.zone.Loc) (n : V 4) :
    Tensor m.j →L[ℝ] Tensor m.j →L[ℝ] ℝ :=
  s.fr.dens z • bel m.j (m.Tjet z) (-grad (s.fr.e z) n) (m.Tjet z)

private lemma flux_eq [UIdx] (z : s.d.zone.Loc) (n) :
    n ⬝ᵥ m.J z = m.flux z n (m.U z) (m.U z) := by
  simp only [dotProduct_comm n, J, Jet.run_neg, neg_dotProduct, FrameFields.run_current_dot,
    flux, map_neg, smul_apply, neg_apply, smul_eq_mul, mul_neg]

private lemma flux_charge (n : Hy (V 4))
    (g : 0 < p.rad → s.GeoOK p)
    (hn : s.GeoOK p → ∃ N, Near (𝓝 N) n ∧ Timelike (-grad (Geo.e 0 p.pole) N)) :
    m.FluxOK p (n ⬝ᵥ m.J p.x) := by
  simp only [flux_eq]
  by_cases ho : Ev (m.cut p.x = 0)
  · have z : m.flux p.x n (m.U p.x) (m.U p.x) ≺₀ p.A ^ 2 := by
      intro C hC
      exact (m.U_off ho).mono fun h => by simpa [h] using mul_nonneg hC.le (sq_nonneg _)
    exact ⟨.of_little z, fun _ => m.tiny_off ho, fun _ => z⟩
  obtain ⟨hp, ht⟩ := m.support p (ev_not.mpr ho)
  have gp := g hp
  obtain ⟨N, hN, htN⟩ := hn gp
  let q := vol (Geo.θ 0 p.pole) • bel m.j (m.T p.pole)
    (-grad (Geo.e 0 p.pole) N) (m.T p.pole)
  have pos : ∀ u, u ≠ 0 → 0 < q u u := fun _ h =>
    mul_pos gp.here.vol_pos (bel_pos ht htN ht h)
  have hq : Lead (m.flux p.x n) 1 q := by
    have ha := m.near_T gp
    have hb := (((Near.const gradL).clm_apply gp.e_lim).clm_apply hN).neg
    exact lead_one.mpr (gp.dens_lim.smul
      (((ha.map_nhds (bel_smooth m.j).continuous.continuousAt).clm_apply hb).clm_apply ha))
  refine ⟨.of_nonneg (hq.coercive pos _).1, fun h =>
    Lead.of_little p.pos (hq.coercive_little pos h), fun h => ?_⟩
  apply Lead.little_real
  simpa only [map_zero] using (hq.ap1 h).apSq h

private lemma time (r : s.Ready t) (hp : Ev (p.x.val 0 ≤ t.val)) :
    m.FluxOK p (m.J p.x 0) := by
  simpa only [e4, single_dotProduct, one_mul] using
    m.flux_charge (e4 0) (fun h => r.geo p h hp)
      (fun g => ⟨_, .const _, g.here.timelike_t⟩)

private lemma inner (r : s.Ready t) (hin : ∀ [UIdx], s.d.tube.a = 0.50001)
    (hp : Ev (p.x.val ∈ s.d.tube.dom t.val ∧ x p.x.val = s.d.tube.a)) :
    m.FluxOK p (m.J.innerFlux p.x) := by
  have rad : p.rad = 0.50001 :=
    p.near_rad.unique ((Near.const _).congr (hp.mono fun h => (h.2.trans hin).symm))
  simp only [Jet.run_innerFlux]
  refine m.flux_charge _ (fun h => r.geo p h (hp.mono fun h => h.1.1.2))
    (fun g => ⟨_, ?_, g.here.timelike_x (by rw [p.x_pole, rad]; norm_num)⟩)
  exact p.near_covX.congr (.of_forall (covX_eq (s.d.good.x_lt p.x.property)))

private lemma outer (hz : p.rad = 0) : m.FluxOK p (m.J.outerFlux p.x) := by
  simp only [Jet.run_outerFlux]
  exact m.flux_charge _ (fun h => (h.ne' hz).elim) (fun g => (g.rad_pos.ne' hz).elim)

variable {a : Hy ℝ}

private lemma initial (r : s.Ready t) (ha : Ev (0 < a))
    (hcut : ∀ p : Probe s.d.zone, Ev (p.x.val 0 = 0) → m.cut p.x ≲ a) :
    ∀ᶠ p in (0 : s.d.Time).slice.probes, Lower (-(m.J p.x 0)) ((a * p.A)^2) := by
  filter_upwards [Test.compact_iff.mp r.init, (0 : s.d.Time).slice_mem] with p h hp
  apply Lower.of_little
  apply (neg_same _).1.trans_little
  apply (m.time (p := adjust ha p) r (hp.mono fun h => h.1.trans_le t.mem.1)).2.mpr
  by_cases ho : Ev (m.cut p.x = 0)
  · exact m.tiny_off ho
  obtain ⟨hs, htop⟩ := h (m.support p (ev_not.mpr ho)).1
  have hf : Lead (s.F m.j p.x) p.A 0 := by
    apply Lead.of_little p.pos
    rcases m.hj.lt_or_eq with lt | eq
    · exact hs.tiny _ (Nat.le_of_lt_succ lt)
    · rw [eq]
      exact htop
  obtain ⟨_, hc⟩ := Lead.exists_real ha (hcut p (hp.mono fun h => h.1))
  have h := hc.smul hf
  rw [smul_zero] at h
  exact h

/-! ## Conclusion of the localized estimate -/

/-- Flux and bulk gain for a localized current. -/
private theorem estimate (r : s.Ready t) (hin : ∀ [UIdx], s.d.tube.a = 0.50001)
    (ha : Ev (0 < a))
    (hcut : ∀ p : Probe s.d.zone, Ev (p.x.val 0 = 0) → m.cut p.x ≲ a)
    (hb : ∀ᶠ p in t.bulk.probes, Ev (m.cut p.x ≠ 0) → m.Input (adjust ha p)) :
    (∀ᶠ p in t.bulk.probes, m.Gain a p) ∧ (∀ᶠ p in t.slice.probes, m.Gain a p) := by
  have hd := hb.mono fun p => m.div_charge (p := adjust ha p) r.valid
  have ht := t.slice_mem.mono fun p hp => m.time (p := adjust ha p) r (hp.mono fun h => h.1.le)
  have stokes := t.stokes_vanish (r := a^2) m.J
  simp only [← mul_pow] at stokes
  obtain ⟨bulk, last, -⟩ := stokes (hd.mono fun _ h => h.1) (ht.mono fun _ h => h.1)
    (m.initial r ha hcut)
    (t.innerWall_mem.mono fun p h => (m.inner (p := adjust ha p) r hin h).1)
    ((s.outer_rad t).mono fun p h => (m.outer (p := adjust ha p) h).1)
  exact ⟨(hd.and bulk).mono fun _ h => m.gain (h.1.2 h.2),
    (ht.and last).mono fun _ h => m.gain (h.1.2.mp h.2)⟩

end Multiplier

/-! ## Extension through the horizon -/

variable {s : Scene} {t : s.d.Time} {p : Probe s.d.zone}

/-- Redshift cutoff supported where the strain is strict.
Its derivative is supported strictly in the exterior. -/
private def hood (x : ℝ) : ℝ :=
  Real.smoothTransition (2000*x - 998)

private lemma smooth : ContDiff ℝ ∞ hood :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma hood_one {x : ℝ} (hx : 1/2 ≤ x) :
    hood =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [le_mem_nhds (show 0.4995 < x by linarith only [hx])] with y hy
  exact Real.smoothTransition.one_of_one_le (by linarith only [hy])

private lemma hood_side (h : Ev (s.d.radial hood smooth p.x ≠ 0)) :
    x p.pole ∈ Set.Icc 0.499 0.66 := by
  rw [p.x_pole]
  refine ⟨(Near.const _).le p.near_rad (h.mono ?_), p.rad_le⟩
  intro _ ne
  by_contra! lt
  exact ne (Real.smoothTransition.zero_of_nonpos (by rw [Drum.jx_apply]; linarith only [lt]))

private def red (s : Scene) : Multiplier s where
  j := s.n
  hj := le_rfl
  cut := s.d.radial hood smooth
  T := Geo.Zi
  smooth := Geo.Here.cZi
  steady z := Geo.static_Zi z 0
  support p h := by
    have side := hood_side h
    exact ⟨p.x_pole ▸ lt_of_lt_of_le (by norm_num) side.1,
      Geo.timelike_Z side⟩

private lemma adjust_one : adjust (a := 1) (.of_forall one_pos) p = p := by
  cases p
  simp [adjust]

private lemma rad_parts (f) (hf : ContDiff ℝ ∞ f) :
    Near (𝓝 (deriv f p.rad • covX p.pole)) ((s.d.radial f hf).parts p.x) :=
  near_pi.mpr (p.near_P_radial f hf)

private lemma input_red [CartanAPI] [Model.Solution] (r : s.Ready t) (e : s.Exterior t) :
    ∀ᶠ p in t.bulk.probes, Ev ((red s).cut p.x ≠ 0) →
      (red s).Input (adjust (a := 1) (.of_forall one_pos) p) := by
  filter_upwards [Test.compact_iff.mp (r.bulk.and e.off)] with p h hon
  obtain ⟨b, off⟩ := h ((red s).support p hon).1
  have side := hood_side hon
  have ne : p.rad ≠ 1/3 := ne_of_gt (p.x_pole ▸ lt_of_lt_of_le (by norm_num) side.1)
  rw [adjust_one]
  refine ⟨b, b.off ne, _, _, p.near_radial hood smooth, rad_parts hood smooth, ?_⟩
  rcases lt_or_ge p.rad (1/2) with lt | ge
  · exact .inl (off lt ne)
  · right
    rw [(hood_one ge).deriv_eq, deriv_const, zero_smul]
    exact ⟨rfl, Geo.strict side⟩

private lemma full_of_gain (h : (red s).Gain 1 p)
    (outside : p.rad < 1/2 → s.Full p true) : s.Full p true := by
  rcases lt_or_ge p.rad (1/2) with lt | ge
  · exact outside lt
  have hc := p.near_radial hood smooth
  rw [(hood_one ge).self_of_nhds] at hc
  specialize h hc
  simp only [one_mul] at h
  exact h

end Redshift

open Redshift
variable {s : Scene} {t : s.d.Time}

/-- The last step of compact bulk and terminal energy improvement. -/
public theorem Scene.vanish [CartanAPI] [Model.Solution]
    (hin : ∀ [UIdx], s.d.tube.a = 0.50001)
    (r : s.Ready t) (e : s.Exterior t) : s.Vanish t := by
  obtain ⟨bulk, last⟩ := (red s).estimate r hin (.of_forall one_pos)
    (fun p _ => (lead_one.mpr (p.near_radial hood smooth)).bound_real) (input_red r e)
  exact ⟨r, e.both,
    ((bulk.filter_mono t.bulk.compact_le).and e.off).mono
      fun _ h ne => full_of_gain h.1 (fun lt => h.2 lt ne),
    ((last.filter_mono t.slice.compact_le).and e.flux).mono
      fun _ h => full_of_gain h.1 h.2⟩

namespace Redshift
open SmoothBranching.Ultra.Extensions

/-! ## Last-slice estimate from bulk in the preceding unit time window -/

variable {p : Probe s.d.zone}

/-- Window ending at t. -/
private def lag (t : s.d.Time) : Jet s.d.zone ℝ :=
  (Jet.coord s.d.zone).get 0 - Jet.const _ (t.val - 1)

private def patch (t : s.d.Time) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Jet s.d.zone ℝ :=
  (lag t).post Real.smoothTransition
    (fun _ => Real.smoothTransition.contDiff.contDiffAt) * s.d.radial f hf

variable {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f}

private lemma patch_on (hon : Ev (patch t f hf p.x ≠ 0)) :
    Ev (t.val - 1 ≤ p.x.val 0) ∧ p.rad ∈ tsupport f := by
  simp only [patch, lag, Jet.run_mul, Jet.run_post, Jet.run_sub,
    Jet.run_get, Jet.run_coord, Jet.run_const, mul_ne_zero_iff, ev_and] at hon
  refine ⟨hon.1.mono fun h => le_of_not_gt fun lt =>
    h (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr lt.le)), ?_⟩
  exact not_not.mp (mt (p.radial_zero f hf) (ev_not.mp hon.2))

private lemma patch_full (ht : Ev (p.x.val 0 = t.val)) (hp : f p.rad = 1) :
    Near (𝓝 1) (patch t f hf p.x) := by
  rw [← hp]
  apply (p.near_radial f hf).congr
  exact ht.mono fun h => by
    simp [patch, lag, h, Real.smoothTransition.one_of_one_le]

private lemma lag_partial (t : s.d.Time) (i) [UIdx] (z) :
    (lag t).P i z = e4 i 0 := by
  rw [lag, Jet.P, Jet.D_sub, Jet.D_get, Jet.D_coord, Jet.D_const,
    Jet.run_sub, Jet.run_zero, sub_zero]
  rfl

private lemma patch_near (hp : Ev (p.x.val 0 ∈ Set.Icc (t.val - 1) t.val)) :
    ∃ c dc, Near (𝓝 c) (patch t f hf p.x) ∧ Near (𝓝 dc) ((patch t f hf).parts p.x) := by
  have hI : Ev (lag t p.x ∈ Set.Icc (0:ℝ) 1) :=
    hp.mono fun h => ⟨sub_nonneg.mpr h.1,
      (sub_le_sub h.2 (le_refl (t.val - 1))).trans (show _ ≤ 1 from by simp)⟩
  obtain ⟨r, -, hr⟩ := isCompact_Icc.exists_near hI
  have cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc := hr.map_nhds cd.continuous.continuousAt
  have hd := hr.map_nhds ((cd.contDiffAt (x := r)).continuousAt_fderiv (by simp))
  have hf0 := p.near_radial f hf
  let dc (i) := fderiv ℝ Real.smoothTransition r (e4 i 0) * f p.rad +
    Real.smoothTransition r * (deriv f p.rad * covX p.pole i)
  refine ⟨_, dc, hc.mul hf0, near_pi.mpr fun i => ?_⟩
  apply (((hd.clm_apply (.const (e4 i 0))).mul hf0).add
    (hc.mul (p.near_P_radial f hf i))).congr
  apply Ev.of_forall
  intro
  rw [← lag_partial t i p.x, Jet.run_parts, patch]
  simp only [Jet.P, Jet.D_mul, Jet.D_post]
  rfl

variable {a : Hy ℝ}

/-- Energy gain on last slice on an open compact-part region of radial limits,
if we have smallness already in bulk in that region in the preceding unit
window. Used for slabs beyond the first. -/
private lemma of_window
    (hin : ∀ [UIdx], s.d.tube.a = 0.50001)
    (r : s.Ready t) (ha : Ev (0 < a)) (ht : Ev (1 < t.val))
    {j : ℕ} (hj : j ≤ s.n) {I : Set ℝ} (hI : IsOpen I) (hi : I ⊆ Set.Ioi 0)
    (hb : ∀ᶠ p in t.bulk.probes, Ev (t.val - 1 ≤ p.x.val 0) → p.rad ∈ I →
      s.Bulk (adjust ha p) ∧ ‖s.F j p.x‖ ≺₀ a*p.A) :
    ∀ᶠ p in t.slice.probes, p.rad ∈ I → ‖s.F j p.x‖ ≺₀ a*p.A := by
  apply eventually_radial hI
  intro f hf hs
  let m : Multiplier s := {
    j := j
    hj := hj
    cut := patch t f hf
    T := fun _ => e4 0
    smooth := fun _ => contDiffAt_const
    steady := fun _ => rfl
    support := fun _ hon => ⟨hi (hs (patch_on hon).2), .e4_zero⟩ }
  have hcut (p : Probe s.d.zone) (hp : Ev (p.x.val 0 = 0)) :
      patch t f hf p.x ≲ a := by
    have hz : Ev (patch t f hf p.x = 0) := by
      by_contra hh
      exact ev_not.mp (ht.and hp |>.mono fun h =>
        not_le.mpr (h.2.trans_lt (sub_pos.mpr h.1))) (patch_on (ev_not.mpr hh)).1
    exact (Bound.of_ev_eq hz).trans .zero
  have input : ∀ᶠ p in t.bulk.probes, Ev (patch t f hf p.x ≠ 0) →
      m.Input (adjust ha p) := by
    filter_upwards [hb, t.bulk_mem] with p h hmem hon
    obtain ⟨ht', hs'⟩ := patch_on hon
    obtain ⟨b, tiny⟩ := h ht' (hs hs')
    obtain ⟨_, _, hc, hd⟩ := patch_near (hf := hf) (ev_and.mpr
      ⟨ht', hmem.mono fun h => h.1.2⟩)
    exact ⟨b, tiny.bound, _, _, hc, hd, .inl tiny⟩
  filter_upwards [(m.estimate r hin ha hcut input).2, t.slice_mem] with p gain hmem _ hone
  exact gain (patch_full (hmem.mono fun h => h.1) hone)

private lemma of_window_all
    (hin : ∀ [UIdx], s.d.tube.a = 0.50001)
    (r : s.Ready t) (ha : Ev (0 < a)) (ht : Ev (1 < t.val)) {n : ℕ}
    (hb : ∀ᶠ p in t.bulk.probes, Ev (t.val - 1 ≤ p.x.val 0) → 0 < p.rad →
      s.Bulk (adjust ha p) ∧ (s.n < n ∨ p.rad ≠ 1/3 → s.Full (adjust ha p) true)) :
    ∀ᶠ p in t.slice.compact, ∀ j ≤ s.n, j < n ∨ p.rad ≠ 1/3 → ‖s.F j p.x‖ ≺₀ a * p.A := by
  refine eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun hj => ?_
  let I := {x : ℝ | 0 < x ∧ (j < n ∨ x ≠ 1/3)}
  have op : IsOpen I := isOpen_Ioi.inter (isOpen_const.union isClosed_singleton.isOpen_compl)
  have k := of_window hin r ha ht hj op (fun _ h => h.1) (hb.mono fun p h w hp => by
    obtain ⟨b, top⟩ := h w hp.1
    refine ⟨b, ?_⟩
    rcases hj.lt_or_eq with lt | eq
    · exact b.tiny _ (Nat.le_of_lt_succ lt)
    · subst j
      exact top hp.2)
  exact Test.compact_iff.mpr (k.mono fun _ h l d => h ⟨l,d⟩)

end Redshift

open Kerr.Gauge

private lemma cover_window {k} {T t x : ℝ} (hk : 0 < k)
    (ht : t ∈ slab T k) (lo : t - 1 ≤ x) (hi : x ≤ t) :
    x ∈ slab T k ∨ x ∈ slab T (k-1) := by
  rcases le_or_gt (tick k) x with h | h
  · exact .inl ⟨h, hi.trans ht.2⟩
  · have e : tick k = tick (k-1) + 32 := by rw [← tick_succ, Nat.sub_add_cancel hk]
    exact .inr (mem_slab.mpr ⟨by linarith only [e, ht.1, lo],
      e ▸ h.le, hi.trans (slab_subset ht).2⟩)

/-- After compact improvement on every prefix, upgrade to summable
slice estimates on the controlled regions (off trapping at top order).
The preceding-slab amplitude is accounted for along with the current one. -/
public theorem Scene.slabs
    (hin : ∀ [UIdx], s.d.tube.a = 0.50001)
    (v : ∀ u, u ≤ t → s.Vanish u)
    {n : ℕ}
    (top : ∀ᶠ p in t.bulk.compact, s.n < n ∨ p.rad ≠ 1/3 → s.Full p true) :
    Slabs s.F t s.n n := by
  have vt := v t le_rfl
  have bulk := t.often_of_bulk (Test.compact_iff.mp (vt.bulk.and top))
  unfold Slabs
  majorize [often_pos, often_atom 0, bulk, often_prev bulk] with k a ha atom now prev
  intro u hu
  have le : u ≤ t := Drum.Time.le_iff.mpr (hu.mono fun h => (slab_subset h).2)
  have vu := v u le
  rcases ev_or.mp (show Ev (k = 0 ∨ 0 < k) from .of_forall (Nat.eq_zero_or_pos _)) with hk | hk
  · -- First slab: no extra amplitude required.
    filter_upwards [vu.last, vu.flux] with p h flux j hle _
    have tiny : ‖s.F j p.x‖ ≺₀ p.A := by
      rcases hle.lt_or_eq with lo | eq
      · exact h.tiny _ (Nat.le_of_lt_succ lo)
      · rw [eq]
        exact flux
    have b : p.A ≲ a*p.A := by
      simpa only [one_mul] using (atom hk).mul (Bound.rfl (x := p.A))
    exact tiny.trans_bound b
  apply of_window_all hin vu.toReady ha
  · exact (hk.and hu).mono fun h =>
      (lt_of_lt_of_le (by norm_num [tick] : 1 < tick 1) ((tick_mono h.1).trans h.2.1))
  have loc := (((t.strip_iff _).mp now).and ((t.strip_iff _).mp (prev hk))).filter_mono
    (Drum.Time.bulk_mono le)
  filter_upwards [loc, u.bulk_mem] with p h mem w
  have hw : Ev (p.x.val 0 ∈ slab t.val k ∨ p.x.val 0 ∈ slab t.val (k-1)) := by
    filter_upwards [hk, hu, w, mem] with _ hk hu w mem using cover_window hk hu w mem.1.2
  rcases ev_or.mp hw with hw | hw
  · exact h.1 hw (adjust ha p).pos
  · exact h.2 hw (adjust ha p).pos

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C
