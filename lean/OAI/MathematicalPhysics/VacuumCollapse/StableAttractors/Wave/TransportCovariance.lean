module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PathAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPoint

-- end internal

/-!
# Coordinate covariance of wave ray transport

For general coordinate changes we give pointwise covariance of the
full phase velocity and generator. For time-preserving coordinate
changes (`align`) we also transport trajectories.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

open CAt.Extensions
open scoped TensRing

open Ray (Phase)
open scoped Matrix.Norms.Elementwise
open Set Filter Topology

variable {ι : Type}

section

/-- The factor d(time on target)/d(time on source) along null rays. -/
def rayClock (q : X 4 → WP) (φ : X 4 → X 4) (p : Phase 4) : ℝ :=
  let v := (q p.1).ell.mv p.2
  ((jac φ p.1).mv v) 0 / v 0

/-- Coordinate correspondence hypotheses: operator for `L` on source coordinates
agrees with pulled operator for `M` times multiplier `a`. No mixing of components.
Only principal and first-order terms needed. -/
structure WaveMapAt [DecidableEq ι] (L M : LinearEq ι)
    (φ : X 4 → X 4) (a : X 4 → ℝ) (x : X 4) : Prop where
  dg : DifferentiableAt ℝ L.prin x
  dh : DifferentiableAt ℝ M.prin (φ x)
  good : (L.prin x).Good
  good' : (M.prin (φ x)).Good
  c2 : CAt 2 φ x
  det : (jac φ x).det ≠ 0
  diff : DifferentiableAt ℝ a x
  ne : a x ≠ 0
  principal : ∀ᶠ y in 𝓝 x,
    (L.prin y).ell.pull (jac φ y).tp = a y • (M.prin (φ y)).ell
  first (i : Fin 4) :
    a x • (M (φ x)).b i = (∑ j, jac φ x i j • (L x).b j) -
      (∑ j, ∑ k, (L.prin x).ell j k * pds [j, k] φ x i) • (1 : Matrix ι ι ℝ)

namespace WaveMapAt

variable [DecidableEq ι] {L M : LinearEq ι} {φ : X 4 → X 4} {a : X 4 → ℝ}
  {p : Phase 4} (h : WaveMapAt L M φ a p.1)

include h

-- begin internal

omit h in
private theorem tp_lift (hd : (jac φ p.1).det ≠ 0) :
    (jac φ p.1).tp.mv (Ray.lift φ p).2 = p.2 := by
  simp only [Ray.lift, Mat.tp_inv]
  exact Mat.mv_inv_mv (by simpa only [Mat.det_tp]) _

omit h in
private theorem vel_aux {g g' J : Mat 4} {c : ℝ} (hm : g.pull J.tp = c • g') (η : X 4) :
    J.mv (g.mv (J.tp.mv η)) = c • g'.mv η := by
  rw [← Mat.smul_mv, ← hm, Mat.pull, Mat.tp_tp, Mat.mm_mv, Mat.mm_mv]

-- end internal

/-- Drift transforms by a density correction from divergence. -/
theorem drift_map :
    waveDrift (fun x => (L.prin x).ell) p.1 (L p.1).b p.2 =
      a p.1 • waveDrift (fun x => (M.prin x).ell) (φ p.1)
        (M (φ p.1)).b (Ray.lift φ p).2 +
      (fderiv ℝ (fun x => Real.log (a x / (jac φ x).det)) p.1 ((L.prin p.1).ell.mv p.2)
        / 2) • (1 : Matrix ι ι ℝ) := /-impl-/ by
  let η := (Ray.lift φ p).2
  have hc : DifferentiableAt ℝ (fun _ => η) p.1 := differentiableAt_const _
  have hc' : DifferentiableAt ℝ (fun _ => η) (φ p.1) := differentiableAt_const _
  have hJ := djac h.c2
  have ht := hJ.thenPost (Mat.smooth_tp.differentiable (by simp) _)
  have hζ := diff_mv ht hc
  have hd := div_map h.c2 h.det h.diff h.ne
    (diff_mv (diff_ell h.dg) hζ) (diff_mv (diff_ell h.dh) hc')
    (h.principal.mono fun y hy => vel_aux hy η)
  rw [divAll_mv h.dg hζ, divAll_mv h.dh hc'] at hd
  simp only [pd_mv _ ht hc, pd_const, Mat.mv_zero, add_zero, pd_tp _ hJ, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, ellDer] at hd
  rw [← tp_lift h.det]
  change _ = a p.1 • waveDrift _ _ _ η + (logD _ _ _ / 2) • _
  rw [logD_div h.diff h.ne (ddet h.c2) h.det]
  ext r s
  have he (i) := congrArg (fun m : Matrix ι ι ℝ => m r s) (h.first i)
  simp only [waveDrift, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.sum_apply] at he ⊢
  simp only [Mat.mv_apply, Mat.tp_apply, pd_jac_apply h.c2] at hd ⊢
  tens_ring [hd, he]

-- begin internal

private def speed (q : X 4 → WP) (u : Phase 4) := (q u.1).ell.mv u.2 0

private theorem map_ev :
    ∀ᶠ u in 𝓝 p,
      fullQuadratic L.prin u = a u.1 * fullQuadratic M.prin (Ray.lift φ u) ∧
      rayClock L.prin φ u = a u.1 * speed M.prin (Ray.lift φ u) / speed L.prin u := by
  filter_upwards [continuousAt_fst h.principal,
    continuousAt_fst ((ddet h.c2).continuousAt.eventually_ne h.det)] with u hm hd
  have hη := tp_lift (p := u) hd
  constructor
  · have hg := Mat.pull_bil (L.prin u.1).ell (jac φ u.1).tp (Ray.lift φ u).2 (Ray.lift φ u).2
    rw [hm, Mat.smul_bil, hη] at hg
    exact hg.symm
  · have hg := vel_aux hm (Ray.lift φ u).2
    rw [hη] at hg
    simp only [rayClock, hg]
    rfl

-- end internal

variable (hn : (L.prin p.1).ell.bil p.2 p.2 = 0) (hz : p.2 ≠ 0)
include hn hz

theorem null_map :
    (M.prin (φ p.1)).ell.bil (Ray.lift φ p).2 (Ray.lift φ p).2 = 0 ∧
      (Ray.lift φ p).2 ≠ 0 := /-impl-/ by
  have ht := h.map_ev.self_of_nhds.1
  rw [show fullQuadratic L.prin p = 0 from hn] at ht
  refine ⟨(mul_eq_zero.mp ht.symm).resolve_left h.ne, fun hz' => hz ?_⟩
  rw [← tp_lift h.det, hz', Mat.mv_zero]

-- begin internal

omit h hn hz in
private theorem speed_aux {q : WP} (hg : q.Good) {ζ : X 4} (hn : q.ell.bil ζ ζ = 0)
    (hz : ζ ≠ 0) : q.ell.mv ζ 0 ≠ 0 := by
  obtain ⟨e, he⟩ := hg.exists_cov hn
  rw [he]
  apply hg.speed_ne e
  intro hc
  apply hz
  rw [he, hc]
  simp [cov, root, WP.quad_bil]

private theorem speedL : speed L.prin p ≠ 0 :=
  speed_aux h.good hn hz

private theorem speedM : speed M.prin (Ray.lift φ p) ≠ 0 :=
  speed_aux h.good' (h.null_map hn hz).1 (h.null_map hn hz).2

omit hn hz in
private theorem diff_lift : DifferentiableAt ℝ (Ray.lift φ) p :=
  (Ray.lift_reg (k := 1) h.c2 h.det).diff1

omit hn hz in
private theorem diff_a : DifferentiableAt ℝ (fun z => a z.1) p :=
  differentiableAt_fst.thenPost h.diff

-- end internal

theorem rayClock_ne : rayClock L.prin φ p ≠ 0 := /-impl-/ by
  rw [h.map_ev.self_of_nhds.2]
  exact div_ne_zero (mul_ne_zero h.ne (h.speedM hn hz)) (h.speedL hn hz)

theorem rayClock_diff : DifferentiableAt ℝ (rayClock L.prin φ) p := /-impl-/ by
  have hL := (move_speed (ζ := p.2) h.dg).diff
  have hM := h.diff_lift.thenPost (move_speed h.dh).diff
  exact ((h.diff_a.mul hM).mul (hL.inv (h.speedL hn hz))).congr_of_eventuallyEq
    (h.map_ev.mono fun _ he => he.2)

/-- Covariance of the Hamiltonian ray equations. -/
theorem ham_map :
    fderiv ℝ (Ray.lift φ) p (hamVec L.prin p.1 p.2) =
      rayClock L.prin φ p • hamVec M.prin (φ p.1) (Ray.lift φ p).2 := /-impl-/ by
  have ho := Ray.lift_omega h.c2 h.det
  apply Ray.omega_ext
  intro v
  obtain ⟨u, rfl⟩ := (Ray.bijective_of_symplectic ho).2 v
  rw [ho, Ray.omega_smul_R, h.map_ev.self_of_nhds.2,
    div_mul_eq_mul_div, eq_div_iff (h.speedL hn hz)]
  have h0 := move_quadratic h.dh h.good' (h.speedM hn hz)
  have he := (move_quadratic h.dg h.good (h.speedL hn hz) u).eq
    ((Moves.of_diff h.diff_a).mul ((Moves.of_diff h.diff_lift).trans (h0 _)))
    (h.map_ev.mono fun _ hq => hq.1)
  have hn' : fullQuadratic M.prin (Ray.lift φ p) = 0 := (h.null_map hn hz).1
  tens_ring! [hn', he]

-- begin internal

/-- Differentiate the ratio via `det/clock = speed(L)/speed(M) / (a/det)`. -/
private theorem log_map :
    logD (fun z => (jac φ z.1).det / rayClock L.prin φ z) p (hamVec L.prin p.1 p.2) =
      (speed L.prin p)⁻¹ *
        (speedDer L.prin p.1 p.2 - a p.1 * speedDer M.prin (φ p.1) (Ray.lift φ p).2 -
          logD (fun x => a x / (jac φ x).det) p.1 ((L.prin p.1).ell.mv p.2)) := by
  let d x := a x / (jac φ x).det
  have hd : DifferentiableAt ℝ d p.1 := h.diff.mul ((ddet h.c2).inv h.det)
  have nd : d p.1 ≠ 0 := div_ne_zero h.ne h.det

  have hL : DifferentiableAt ℝ (speed L.prin) p := (move_speed h.dg).diff
  have hm : DifferentiableAt ℝ (speed M.prin) (Ray.lift φ p) := (move_speed h.dh).diff
  have hM := h.diff_lift.thenPost hm
  have nL := h.speedL hn hz
  have nM := h.speedM hn hz
  have hratio : DifferentiableAt ℝ
      (fun z => speed L.prin z / speed M.prin (Ray.lift φ z)) p := hL.mul (hM.inv nM)

  have he : (fun z => Real.log ((jac φ z.1).det / rayClock L.prin φ z)) =ᶠ[𝓝 p]
      (fun z => Real.log (speed L.prin z / speed M.prin (Ray.lift φ z) / d z.1)) := by
    filter_upwards [h.map_ev] with z hZ
    rw [hZ.2]
    simp only [d, div_eq_mul_inv, mul_inv_rev, inv_inv]
    exact congrArg Real.log (by tens_ring)
  unfold logD
  rw [he.fderiv_eq]
  refine (logD_div hratio (div_ne_zero nL nM) (differentiableAt_fst.thenPost hd) nd _).trans ?_
  rw [logD_div hL nL hM nM, logD_eq hL nL, logD_eq hM nM, h.diff_lift.thenPost_apply hm,
    h.ham_map hn hz, map_smul, smul_eq_mul, h.map_ev.self_of_nhds.2]
  unfold logD speed
  erw [fderiv_speed h.dg, fderiv_speed (ζ := (Ray.lift φ p).2) h.dh,
    ((Moves.id p _).fst.trans (.of_diff (hd.log nd))).velocity]
  simp only [hamVec, Prod.smul_fst, map_smul]
  unfold speed at nM
  tens_ring [mul_inv_cancel₀ nM]

-- end internal

/-- Half-density covariance of the generator, including the change of slicing. -/
theorem gen_map :
    gen L p.1 p.2 = rayClock L.prin φ p • gen M (φ p.1) (Ray.lift φ p).2 -
      (fderiv ℝ (fun z : Phase 4 =>
          Real.log ((jac φ z.1).det / rayClock L.prin φ z))
        p (hamVec L.prin p.1 p.2) / 2) • (1 : Matrix ι ι ℝ) := /-impl-/ by
  have nl := h.speedL hn hz
  have hlog := h.log_map hn hz
  unfold logD at hlog
  rw [hlog, h.map_ev.self_of_nhds.2, div_eq_inv_mul, mul_smul, mul_smul]
  erw [gen_eq (x := φ p.1) (h.speedM hn hz),
    ← inv_smul_smul₀ nl (gen L p.1 p.2), gen_eq nl, h.drift_map]
  ext r s
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
  tens_ring

end WaveMapAt

end

/-! ### Alignment -/

-- begin internal

private theorem det_invert {c : Change} (hd : c.1.det ≠ 0) :
    c.invert.1.det ≠ 0 := by
  simpa [Change.invert] using hd

private theorem temporal_pull {g : Mat 4} (hg : Temporal g)
    {c : Change} (ht : c.time) (hd : c.1.det ≠ 0) :
    Temporal (g.pull c.1.inv) ∧ (g.pull c.1.inv).inv 0 0 = g.inv 0 0 := by
  have hd' := det_invert hd
  have ht' : c.invert.1 0 = dtCov := Eq.trans (ht.invert hd) Mat.one_time_row
  exact ⟨hg.pull_time hd' ht', Mat.inv_zero_pull_time g hd' ht'⟩

-- end internal

theorem wpOf_pull {g : Mat 4} (hg : Temporal g)
    {c : Change} (ht : c.time) (hd : c.1.det ≠ 0) :
    (wpOf g).pull c = wpOf (g.pull c.1.inv) := /-impl-/ by
  obtain ⟨hg', he⟩ := temporal_pull hg ht hd
  apply WP.ell_injective
  rw [WP.pull_ell _ ht, hg.ell_wpOf, hg'.ell_wpOf, he, Mat.smul_pull, Mat.inv_pull, Mat.inv_inv hd]

theorem wpOf_invChange {g : Mat 4} (hg : Temporal g)
    {φ : X 4 → X 4} {x : X 4} (ht : (changeJet φ x).time) (hd : (jac φ x).det ≠ 0) :
    (wpOf g).pull (invChange φ x) = wpOf (g.pull (jac φ x)) := /-impl-/ by
  have he : (invChange φ x).1.inv = jac φ x := Mat.inv_inv hd
  rw [wpOf_pull (c := invChange φ x) hg (ht.invert hd) (det_invert hd), he]

theorem WP.Good.pull {p : WP} (h : p.Good) {c : Change} (ht : c.time) (hd : c.1.det ≠ 0) :
    (p.pull c).Good := /-impl-/ by
  rw [← h.wpOf_metric, wpOf_pull h.temporal ht hd]
  exact (temporal_pull h.temporal ht hd).1.wpOf_good

namespace LinearEq
open scoped Price

variable [DecidableEq ι] {M : LinearEq ι} {φ : X 4 → X 4} {x : X 4} {k : ℕ∞}

-- begin internal

private theorem inv_time (hc : Ray.ChartAt k φ x) : (invChange φ x).time :=
  (changeJet_time (hc.reg.diff le_add_self) hc.time).invert hc.det

private theorem principal_align (M : LinearEq ι) (hc : Ray.ChartAt k φ x) :
    ((M.align φ).prin x).ell.pull (jac φ x).tp = (M.prin (φ x)).ell := by
  change ((M.prin (φ x)).pull (invChange φ x)).ell.pull _ = _
  rw [WP.pull_ell _ (inv_time hc),
    show (invChange φ x).1 = (jac φ x).inv from rfl, Mat.tp_inv, Mat.inv_pull_cancel]
  simpa using hc.det

-- end internal

theorem align_good (hc : Ray.ChartAt k φ x) (hg : (M.prin (φ x)).Good) :
    ((M.align φ).prin x).Good := /-impl-/
  hg.pull (inv_time hc) (det_invert (c := changeJet φ x) hc.det)

theorem cAt_align [Fintype ι] (hφ : CAt (k+2) φ x) (hd : (jac φ x).det ≠ 0)
    (hM : CAt k M (φ x)) :
    CAt k (M.align φ) x := /-impl-/
  (Coeff.cAt_pull ((hφ.lower le_self_add).thenPost hM) (cAt_invChange hφ hd) : _)

-- begin internal

private theorem b_pull (p : Coeff ι) {c : Change} (ht : c.invert.time) (hd : c.1.det ≠ 0)
    (i : Fin 4) :
    p.b i = (∑ j, c.1 i j • (p.pull c.invert).b j) -
      c.tr (p.p.pull c.invert) i • (1 : Matrix ι ι ℝ) := by
  ext r s
  have he (j : Fin 4) : (p.pull c.invert).b j r s =
      (∑ k, c.invert.1 j k * p.b k r s) - c.invert.tr p.p j * (1 : Matrix ι ι ℝ) r s := by
    rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rfl
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, he, Change.tr,
    WP.pull_ell _ ht]
  unfold Change.invert Change.hess Mat.pull Mat.mm Mat.tp
  dsimp only
  tens_ring [Mat.mm_inv_sum hd]

-- end internal

/-- The `WaveMapAt` criterion holds between the aligned equation and the original. -/
theorem waveMapAt_align (hc : Ray.ChartAt 1 φ x) (hg : (M.prin (φ x)).Good)
    (hM : DifferentiableAt ℝ M.prin (φ x)) :
    WaveMapAt (M.align φ) M φ 1 x := /-impl-/ by
  refine ⟨?_, hM, align_good hc hg, hg, hc.reg, hc.det,
    differentiableAt_const _, one_ne_zero, ?_, ?_⟩
  · -- WP pull only sees the first slot of Change.
    have hs (u : WP × Change) : CAt 1 (fun v => v.1.pull v.2) u :=
      WP.cAt_pull contDiffAt_fst contDiffAt_snd
    have hi : CAt 1 (fun y => ((jac φ y).inv, 0) : X 4 → Change) x :=
      ((jac_reg hc.reg).matInv hc.det).prodMk contDiffAt_const
    exact (((hc.reg.diff le_self_add).thenPost hM).prodMk hi.diff1).thenPost (hs _).diff1
  · filter_upwards [hc.eventually (by decide)] with y hy
    rw [principal_align _ hy, Pi.one_apply, one_smul]
  intro i
  rw [Pi.one_apply, one_smul]
  simp only [← pd_jac_apply hc.reg]
  exact b_pull (c := changeJet φ x) _ (inv_time hc) hc.det i

-- begin internal

open Ray (event lift cot hamil ChartAt)
open Function (uncurry)

private theorem jac_zero (hc : ChartAt k φ x) (v) : (jac φ x).mv v 0 = v 0 := by
  change jac φ x 0 ⬝ᵥ v = _
  rw [hc.jac_time, dtCov_dot]

private def tails : Phase 4 →L[ℝ] Phase 3 := (X.tailL 3).prodMap (X.tailL 3)

private theorem cot_snd {t : ℝ} {z : Phase 3} (hc : ChartAt k φ (event t z)) :
    let J := (jac φ (event t z)).slice.tp
    J.det ≠ 0 ∧ J.mv (cot φ t z).2 = z.2 := by
  intro J
  have hd : J.det ≠ 0 := by simpa only [J, Mat.det_tp, hc.slice_det] using hc.det
  refine ⟨hd, ?_⟩
  have hf : DifferentiableAt ℝ φ (X.cons t z.1) := hc.reg.diff le_add_self
  simp only [cot, lift, Ray.jac_slice hf, Mat.tp_inv]
  exact Mat.mv_inv_mv hd _

private theorem tails_lift {t : ℝ} {z : Phase 3} (hc : ChartAt k φ (event t z))
    (q : X 4 → WP) (e : Bool) :
    tails (lift φ (liftCov q e t z)) = cot φ t z := by
  let η := (lift φ (liftCov q e t z)).2
  have he : (jac φ (event t z)).tp.mv η = (liftCov q e t z).2 :=
    WaveMapAt.tp_lift (p := liftCov q e t z) hc.det
  have ht := congrArg X.tail he
  have hz : (dtCov (n := 3)).tail = 0 := by ext; simp [X.tail_apply, dtCov]
  rw [Mat.mv_tail_split, Mat.tp_tp, hc.jac_time, hz, smul_zero, zero_add] at ht
  refine Prod.ext rfl (Mat.mv_injective (cot_snd hc).1 ?_)
  rw [(cot_snd hc).2]
  exact ht.trans (X.tail_cons _ _)

private theorem cov_map {q q' : WP} (hq : q.Good) (hq' : q'.Good)
    (hc : ChartAt k φ x) (hm : q.ell.pull (jac φ x).tp = q'.ell)
    {ξ : X 3} (hz : ξ ≠ 0) (e : Bool) {η : X 4}
    (he : (jac φ x).tp.mv η = cov q e ξ) :
    η = cov q' e η.tail := by
  have hp : q'.ell.bil η η = 0 := by rw [← hm, Mat.pull_bil, he, hq.null]
  obtain ⟨e', he'⟩ := hq'.exists_cov hp
  have hv : q'.ell.mv η 0 = q.ell.mv (cov q e ξ) 0 := by
    rw [← hm, Mat.pull, Mat.mm_mv, Mat.mm_mv, Mat.tp_tp, he, jac_zero hc]
  rw [he', WP.speed, WP.speed] at hv
  have : e = e' := by
    cases e <;> cases e' <;> try rfl
    all_goals
      simp only [sign, Bool.false_eq_true, ↓reduceIte] at hv
      price only [hv, hq.2 _ hz]
  exact this ▸ he'

-- end internal

variable {t : ℝ} {z : Phase 3}
  (hc : Ray.ChartAt 1 φ (Ray.event t z))
  (hg : (M.prin (φ (Ray.event t z))).Good)
  (hM : DifferentiableAt ℝ M.prin (φ (Ray.event t z)))
  (e : Bool)
  (hz : z.2 ≠ 0)
include hc hg hz

/-- The graph lift to full phase space is compatible with alignment. -/
theorem align_liftCov :
    Ray.lift φ (liftCov (M.align φ).prin e t z) =
      liftCov M.prin e t (Ray.cot φ t z) := /-impl-/ by
  let p := liftCov (M.align φ).prin e t z
  let η := (lift φ p).2
  have ht : η.tail = (cot φ t z).2 :=
    congrArg Prod.snd (tails_lift hc (M.align φ).prin e)
  have he := cov_map (align_good hc hg) hg hc (principal_align M hc) hz e (η := η)
    (WaveMapAt.tp_lift (p := p) hc.det)
  rw [ht] at he
  exact Prod.ext hc.event_cot.symm (by simp only [liftCov, hc.event_cot]; exact he)

include hM

-- begin internal

private theorem setup :
    let q := (M.align φ).prin
    let p := liftCov q e t z
    WaveMapAt (M.align φ) M φ 1 p.1 ∧
      (q p.1).ell.bil p.2 p.2 = 0 ∧ p.2 ≠ 0 ∧
      ∀ᶠ u in 𝓝 p, rayClock q φ u = 1 := by
  intro q p
  have hm : WaveMapAt (M.align φ) M φ 1 p.1 := waveMapAt_align hc hg hM
  have hs : (q p.1).ell.mv p.2 0 ≠ 0 := hm.good.speed_ne e hz
  refine ⟨hm, hm.good.null e z.2, fun h => hs (by rw [h, Mat.mv_zero]; rfl), ?_⟩
  have hf := continuousAt_fst (p := p)
  filter_upwards [hf.eventually (hc.eventually (by decide)),
    (move_speed hm.dg).diff.continuousAt.eventually_ne hs] with u hu hd
  simp only [rayClock, jac_zero hu]
  exact div_self hd

-- end internal

/-- Covariance in reduced phase space. -/
theorem align_hamil :
    fderiv ℝ (Function.uncurry (Ray.cot φ)) (t, z)
        (1, Ray.hamil (ham (M.align φ).prin e t) z) =
      Ray.hamil (ham M.prin e t) (Ray.cot φ t z) := /-impl-/ by
  obtain ⟨hm, hn, hp, hclock⟩ := setup hc hg hM e hz
  let C := uncurry (liftCov (M.align φ).prin e)
  have hc0 := (Ray.event_reg t z).continuousAt
  have he : uncurry (cot φ) =ᶠ[𝓝 (t, z)] fun y => tails (lift φ (C y)) := by
    filter_upwards [hc0.eventually (hc.eventually (by decide))] with y hy
    exact (tails_lift hy _ _).symm
  have hr := lift_ray hm.dg hm.good hz e
  have hl := (Moves.of_diff hm.diff_lift).change rfl (hm.ham_map hn hp)
  refine (((hr.trans hl).map tails).congr he).velocity.trans ?_
  have ha := align_liftCov hc hg e hz
  rw [← hc.event_cot] at hg hM
  rw [hamil_eq hM hg (hc.cot_snd_ne hz) e, ← ha, hclock.self_of_nhds, one_smul]
  rfl

/-- Generator change under alignment: the only discrepancy comes from the Jacobian. -/
theorem align_bmat :
    bmat (M.align φ) e t z = bmat M e t (Ray.cot φ t z) -
      (fderiv ℝ (fun y => Real.log (jac φ y).det) (Ray.event t z)
        (X.cons 1 (Ray.hamil (ham (M.align φ).prin e t) z).1) / 2)
      • (1 : Matrix ι ι ℝ) := /-impl-/ by
  obtain ⟨hm, hn, hp, hclock⟩ := setup hc hg hM e hz
  let p := liftCov (M.align φ).prin e t z
  let v := liftCov M.prin e t (cot φ t z)
  have he : (fun u : Phase 4 =>
      Real.log ((jac φ u.1).det / rayClock (M.align φ).prin φ u)) =ᶠ[𝓝 p]
      fun u => Real.log (jac φ u.1).det := by
    filter_upwards [hclock] with u hu
    rw [hu, div_one]
  have hd : DifferentiableAt ℝ (fun y => Real.log (jac φ y).det) p.1 :=
    (ddet hc.reg).log hc.det
  have ha : lift φ p = v := align_liftCov hc hg e hz
  change gen (M.align φ) p.1 p.2 = gen M v.1 v.2 - _
  rw [cons_hamil hm.dg hm.good hz e, ← ha,
    hm.gen_map hn hp, hclock.self_of_nhds, one_smul,
    (((Moves.id p _).fst.trans (.of_diff hd)).congr he).velocity]
  rfl

end LinearEq

/-! ### Trajectory and weight consequences -/

namespace Track

variable [Fintype ι] [DecidableEq ι]
  {M : LinearEq ι} {φ : X 4 → X 4} {s t : ℝ} {z : Phase 3} {e : Bool}

-- begin internal

open Ray (event cot hamil freq)

private theorem factor_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.sqrt (|a| / |b|) = Real.exp (-(Real.log b / 2)) / Real.exp (-(Real.log a / 2)) := by
  rw [← Real.exp_log_eq_abs ha, ← Real.exp_log_eq_abs hb, ← Real.exp_sub,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_one_div]
  rw [← Real.exp_sub, neg_sub_neg, sub_div]

-- end internal

/-- Push a solution of the aligned system back to the original chart. -/
theorem of_align (h : Track (M.align φ) e s t z)
    (hm : ∀ r ∈ uIcc s t,
      let p := Ray.event r (traj (M.align φ).prin e s r z)
      Ray.ChartAt 1 φ p ∧ (M.prin (φ p)).Good ∧ CAt 2 M (φ p)) :
    Track M e s t (Ray.cot φ s z) ∧
      ∀ r ∈ uIcc s t,
        let Z := traj (M.align φ).prin e s r z
        traj M.prin e s r (Ray.cot φ s z) = Ray.cot φ r Z ∧
        transport (M.align φ) e s r z =
          Real.sqrt (|(jac φ (Ray.event s z)).det| / |(jac φ (Ray.event r Z)).det|) •
            transport M e s r (Ray.cot φ s z) := /-impl-/ by
  let q := (M.align φ).prin
  let Z r := traj q e s r z
  let W r := cot φ r (Z r)
  have wi : W s = cot φ s z := by simp only [W, Z, traj_self]
  have hd {r} (hr : r ∈ uIcc s t) : DifferentiableAt ℝ M.prin (φ (event r (Z r))) :=
    (hm r hr).2.2.fst.differentiableAt (by decide)
  have hZ {r} (hr : r ∈ uIcc s t) := Moves.of_deriv (h.mono hr).deriv

  -- The cotangent lift W solves the original ray equation.
  have hw (r) (hr : r ∈ uIcc s t) : (W r).2 ≠ 0 ∧ CAt 2 M (event r (W r)) ∧
      (M.prin (event r (W r))).Good ∧ HasDerivAt W (hamil (ham M.prin e r) (W r)) r := by
    obtain ⟨hc, hg, hM⟩ := hm r hr
    dsimp only [W, Z, q]
    rw [hc.event_cot, ← LinearEq.align_hamil hc hg (hd hr) _ (h.ne r hr)]
    exact ⟨hc.cot_snd_ne (h.ne r hr), hM, hg,
      (((Moves.id r 1).pair (hZ hr)).trans (.of_diff hc.cot_reg.diff1)).to_deriv⟩
  obtain ⟨hp, he⟩ := RayPath.of_solution (q := M.prin) (e := e) wi (fun r hr => (hw r hr).1)
    (fun r hr => (hw r hr).2.1.fst) (fun r hr => (hw r hr).2.2.1)
    (fun r hr => (hw r hr).2.2.2.hasDerivWithinAt)
  have hT : Track M e s t (cot φ s z) :=
    ⟨hp, fun r hr => by rw [he r hr]; exact (hw r hr).2.1.lower (by decide)⟩
  refine ⟨hT, fun r hr => ⟨he r hr, ?_⟩⟩

  -- Compare transport by a scalar factor; align_bmat gives the required rate.
  let f r := Real.exp (-(Real.log (jac φ (event r (Z r))).det / 2))
  have hi := (hm s left_mem_uIcc).1.det
  rw [← congrArg (event s) (traj_self q e s z), factor_eq hi (hm r hr).1.det]
  have g := PathAux.fiber_track (hT.mono hr)
  refine g.fiber_factor (PathAux.fiber_track (h.mono hr)) (f := f) (Real.exp_ne_zero _) ?_
  intro u hu
  replace hu := uIcc_subset_uIcc_left hr hu
  obtain ⟨hc, hg, -⟩ := hm u hu
  have v := (Moves.id u 1).cons (hZ hu).fst
  have df := (v.trans (.of_diff ((ddet hc.reg).log hc.det))).to_deriv
  have du := (df.div_const 2).neg.exp.congr_deriv (mul_comm ..)
  refine ⟨_, ?_, du.hasDerivWithinAt⟩
  change _ = bmat M e u (traj M.prin e s u _) + _
  rw [he u hu, neg_smul]
  exact LinearEq.align_bmat hc hg (hd hu) e (h.ne u hu)

-- begin internal

/-- Range of the combined density/frequency factor, by normalizing the frequency. -/
private theorem factor_set (j : ℝ) {K : Set (Mat 4)} (hK : IsCompact K)
    (hd : ∀ g ∈ K, g.det ≠ 0) :
    ∃ S : Set ℝ, IsCompact S ∧ (∀ c ∈ S, 0 < c) ∧
      ∀ {φ : X 4 → X 4} {t : ℝ} {z : Phase 3}, Ray.ChartAt 1 φ (event t z) →
        jac φ (event t z) ∈ K → z.2 ≠ 0 →
        Real.sqrt |(jac φ (event t z)).det| * (freq (cot φ t z) / freq z) ^ j ∈ S := by
  let L := K ∩ {g | g.slice.det = g.det}
  let T := L ×ˢ Metric.sphere (0 : X 3) 1
  let r (p : Mat 4 × X 3) := len p.2 / len (p.1.slice.tp.mv p.2)
  let f (p : Mat 4 × X 3) := Real.sqrt |p.1.det| * r p ^ j
  have hs : Continuous (Mat.slice (n := 3)) := by unfold Mat.slice; fun_prop
  have hT : IsCompact T :=
    (hK.inter_right (isClosed_eq (Mat.continuous_det.comp hs) Mat.continuous_det)).prod
      (isCompact_sphere ..)
  have hr (p) (hp : p ∈ T) : 0 < f p ∧ ContinuousAt f p := by
    have hg := hd p.1 hp.1.1
    have ht : p.1.slice.tp.det ≠ 0 := by rwa [Mat.det_tp, hp.1.2]
    have hn : p.2 ≠ 0 := by intro h; simpa [h] using hp.2
    have hm : 0 < len (p.1.slice.tp.mv p.2) := by
      apply len_pos.mpr
      rw [← Mat.mv_zero p.1.slice.tp]
      exact (Mat.mv_injective ht).ne hn
    have h : 0 < r p := div_pos (len_pos.mpr hn) hm
    refine ⟨mul_pos (by positivity) (Real.rpow_pos_of_pos h j), ?_⟩
    have hc : ContinuousAt r p := by
      unfold r Mat.mv Mat.tp Mat.slice
      exact .div (by fun_prop) (by fun_prop) hm.ne'
    exact (Mat.continuous_det.comp continuous_fst).abs.sqrt.continuousAt.mul
      (hc.rpow continuousAt_const (.inl h.ne'))
  have hf : ContinuousOn f T := fun p hp => (hr p hp).2.continuousWithinAt
  refine ⟨f '' T, hT.image_of_continuousOn hf, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hr p hp).1
  intro φ t z hc hk hz
  let η := (cot φ t z).2
  let J := jac φ (event t z)
  have hn : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr (hc.cot_snd_ne hz)
  have he : J.slice.tp.mv η = z.2 := (LinearEq.cot_snd hc).2
  refine ⟨(J, ‖η‖⁻¹ • η), ⟨⟨hk, hc.slice_det⟩, ?_⟩, ?_⟩
  · simpa [norm_smul] using inv_mul_cancel₀ hn
  · simp only [f, r, Mat.mv_smul, len_smul, he,
      mul_div_mul_left _ _ (abs_ne_zero.mpr (inv_ne_zero hn))]
    rfl

private theorem factor_mul {d e x y a b : ℝ} (j : ℝ)
    (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt e * (b/y)^j * ((y/x)^j * Real.sqrt (d/e)) =
      Real.sqrt d * (a/x)^j * (b/a)^j := by
  have path {z : ℝ} (hz : 0 < z) : (b/z)^j * (z/x)^j = (b/x)^j := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hz.ne']
  rw [Real.sqrt_div hd.le]
  tens_ring [path hy, path ha, mul_div_cancel₀ (Real.sqrt d) (Real.sqrt_pos.mpr he).ne']

-- end internal

/-- Uniform two-sided comparability of weighted transport under chart changes
with Jacobians in a compact subset of GL. -/
theorem weight_align (j : ℝ) {K : Set (Mat 4)} (hK : IsCompact K)
    (hd : ∀ g ∈ K, g.det ≠ 0) :
    ∃ C > 0, ∀ {M : LinearEq ι} {φ : X 4 → X 4} {s t : ℝ} {z : Phase 3} {e : Bool},
      Track (M.align φ) e s t z →
      (∀ r ∈ uIcc s t,
        let p := Ray.event r (traj (M.align φ).prin e s r z)
        Ray.ChartAt 1 φ p ∧ (M.prin (φ p)).Good ∧ CAt 2 M (φ p) ∧ jac φ p ∈ K) →
      ‖weightedTransport (M.align φ) e j s t z‖ ≤
        C * ‖weightedTransport M e j s t (Ray.cot φ s z)‖ ∧
      ‖weightedTransport M e j s t (Ray.cot φ s z)‖ ≤
        C * ‖weightedTransport (M.align φ) e j s t z‖ := /-impl-/ by
  obtain ⟨S, hS, hpos, hs⟩ := factor_set j hK hd
  have hc : ContinuousOn (fun p => p.1 / p.2) (S ×ˢ S) :=
    continuousOn_fst.div continuousOn_snd (fun _ hp => (hpos _ hp.2).ne')
  obtain ⟨C, hC⟩ := (hS.prod hS).exists_bound_of_continuousOn hc
  have hb {x y} {m n : Matrix ι ι ℝ} (hx : x ∈ S) (hy : y ∈ S) (hm : x • m = y • n) :
      ‖m‖ ≤ max 1 C * ‖n‖ := by
    rw [← inv_smul_smul₀ (hpos _ hx).ne' m, hm, smul_smul, ← div_eq_inv_mul, norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((hC (y, x) ⟨hy, hx⟩).trans (le_max_right _ _)) (norm_nonneg _)
  have cmp {x y} {m n : Matrix ι ι ℝ} (hx : x ∈ S) (hy : y ∈ S) (hm : x • m = y • n) :=
    And.intro (hb hx hy hm) (hb hy hx hm.symm)

  refine ⟨_, lt_of_lt_of_le zero_lt_one (le_max_left 1 C), ?_⟩
  intro M φ s t z e h hm
  obtain ⟨_, he⟩ := h.of_align fun r hr => by
    obtain ⟨h1, h2, h3, -⟩ := hm r hr
    exact ⟨h1, h2, h3⟩
  obtain ⟨h1, h2⟩ := he t right_mem_uIcc
  have hi := hm s left_mem_uIcc
  rw [traj_self] at hi
  have hf := hm t right_mem_uIcc
  have hsi := hs hi.1 hi.2.2.2 h.start_ne
  have hsf := hs hf.1 hf.2.2.2 h.end_ne
  refine cmp hsf hsi ?_
  simp only [weightedTransport, h1, h2, smul_smul]
  rw [factor_mul j (abs_pos.mpr hi.1.det) (abs_pos.mpr hf.1.det)
    (Ray.freq_pos.mpr h.start_ne) (Ray.freq_pos.mpr h.end_ne)
    (Ray.freq_pos.mpr (hi.1.cot_snd_ne h.start_ne)) (Ray.freq_pos.mpr (hf.1.cot_snd_ne h.end_ne))]

end Track

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
