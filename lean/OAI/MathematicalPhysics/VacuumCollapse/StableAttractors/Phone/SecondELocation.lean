module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone.SecondETransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStowBarrier

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Location of the stabilization rooms (V E4)

The bad zone is the open region on the rim side of the horizon.
Finite-time propagation barriers for the *free* equation give
one of the two criteria from `Transfer`.
We package one scalar function `f` (the certificate) giving
where the bad zone starts. `guard` is a level region of `f`,
expanding to eventually cover late-time copies of (interior)
the whole cylinder or (exterior) any compact in the bad zone.
If forcing and initial support avoid the guard, any entry of
wave support into the guard is ruled out
using the local spacelike criterion `Descends` (`cleared_move`).
Apply this on a long interval; read the solution on a late copy
as a solution on the original block (`orbit`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone

set_option autoImplicit false

open Set Filter MeasureTheory Wave Cyl
open Weak (Test)
open scoped Topology Accelerate FastAdditive

/-- A stage with a periodic geometry certificate. -/
structure Echo (ι : Type) [Fintype ι] (s : Side) where
  L : LinearEq ι
  g : GField
  h : Horizon
  f : X 4 → ℝ
  a : ℝ
  p : ℝ
  c : ℝ
  k : ℕ∞
  kg : ℕ∞
  reg : COn 200 L (Cyl.tube 1)
  prin : ∀ x ∈ Cyl.tube 1, L.prin x = wpOf (g x)
  geo : GoodSide kg s g
  hor : IsHorizon k s g univ h
  cert : Cert k s g univ h f c
  hk : 1 ≤ k
  pos : 0 < p
  lp : Periodic L p
  fp : Periodic f p

-- Jacobian trick for a regular level: the identity there has a
-- within-derivative with a kernel (adjust by the level constraint).

private lemma null_level (f : X 4 → ℝ) (r : ℝ) {D : Set (X 4)}
    (he : ∀ x ∈ D, f x = r) (v : X 4 → X 4)
    (hd : ∀ x ∈ D, DifferentiableAt ℝ f x ∧ fderiv ℝ f x (v x) ≠ 0) :
    volume D = 0 := by
  let w x := (fderiv ℝ f x (v x))⁻¹ • v x
  let F x := ContinuousLinearMap.id ℝ (X 4) - (fderiv ℝ f x).smulRight (w x)
  rw [← image_id D]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := F) _ ?_ ?_
  · intro x hx
    refine ((hasFDerivAt_id x).sub (((hd x hx).1.hasFDerivAt.sub_const r).smul_const
      (w x))).hasFDerivWithinAt.congr ?_ ?_
    · intro y hy; simp [he y hy]
    · simp [he x hx]
  · intro x hx
    have h := (hd x hx).2
    change (F x).toLinearMap.det = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Ne, LinearMap.ker_eq_bot]
    intro hi
    refine h ?_
    have hz : v x = 0 := by
      apply hi
      rw [map_zero]
      change v x - fderiv ℝ f x (v x) • w x = 0
      rw [show w x = _ from rfl, smul_smul, mul_inv_cancel₀ h, one_smul, sub_self]
    rw [hz, map_zero]

private lemma ae_proj (i : Fin 4) (r : ℝ) :
    ∀ᵐ x : X 4, x i ≠ r := by
  rw [ae_iff]
  simp only [not_not, ne_eq]
  refine null_level (fun x => x i) r (fun _ h => h) (fun _ _ => 1) ?_
  intro x _
  have d := hasFDerivAt_apply (𝕜 := ℝ) i x
  exact ⟨d.differentiableAt, by rw [d.fderiv]; exact one_ne_zero⟩

namespace Echo
variable {ι : Type} [Fintype ι] {s : Side} (e : Echo ι s)

abbrev b := e.a + e.p
lemma ab : e.a < e.b := lt_add_of_pos_right _ e.pos

variable {x : X 4}

lemma temp (hx : x ∈ Cyl.tube 1) : Temporal (e.g x) :=
  (e.geo.good _ hx).eventually_temporal.self_of_nhds

lemma f_reg : COn 1 e.f (Cyl.tube 1) := fun x hx =>
  (e.cert.reg x trivial hx).lower e.hk

lemma neg (hx : x ∈ Cyl.tube 1) :
    e.f x < 0.25 ↔ gap e.h x < 0 := e.cert.lt x trivial hx

lemma ae_level {r} (hr : 0.25 ≤ r) :
    ∀ᵐ x, x ∈ Cyl.tube 1 → e.f x ≠ r := by
  rw [ae_iff]
  simp only [not_forall, ne_eq, not_not, exists_prop]
  refine null_level e.f r (fun x hx => hx.2) radial ?_
  intro x hx
  have hg : 0 ≤ gap e.h x := le_of_not_gt fun hn =>
    (hr.trans_eq hx.2.symm).not_gt ((e.neg hx.1).mpr hn)
  exact ⟨(e.f_reg _ hx.1).diff1,
    (e.cert.pos.trans_le (e.cert.slope x trivial hx.1 hg)).ne'⟩

private lemma good (hx : x ∈ Cyl.tube 1) : (e.L.prin x).Good := by
  rw [e.prin _ hx]
  exact (e.temp hx).wpOf_good

lemma valid {t u} (h : t < u) : (free e.L).CylValid 200 s.boundary (ball 1) t u := by
  exact ⟨⟨fun _ hx => e.reg _ hx.2, fun _ hx => e.good hx.2,
      fun _ hf => (List.not_mem_nil hf).elim⟩,
    unit_cylDomain, h, e.geo.barrier (fun _ hx => e.prin _ hx.2),
    fun _ _ hf => (List.not_mem_nil hf).elim⟩

include e in
lemma deep (t u : ℝ) :
    ∀ᵐ x ∂μ (cyl (ball 1) t u), x ∈ interior (cyl (ball 1) t u) := by
  rw [μ, ae_restrict_iff' (unit_cylDomain.compact_cyl t u).measurableSet, interior_cyl, ball_interior]
  filter_upwards [ae_proj 0 t, ae_proj 0 u, e.ae_level (r := 1) (by norm_num)]
    with x ht hu h hx
  refine ⟨⟨hx.1.1.lt_of_ne' ht, hx.1.2.lt_of_ne hu⟩,
    (show rad x ≤ 1 from hx.2).lt_of_ne (fun eq => h hx.2 ?_)⟩
  rw [e.cert.rim x trivial hx.2 (by rw [eq]; norm_num), eq]

def whole {t u : ℝ} (h : t < u) : Stage ι :=
  ⟨e.L, s.boundary, ball 1, t, u, e.valid h, e.deep _ _⟩

abbrev w := e.whole e.ab

lemma quasi [DecidableEq ι] (hd : UpperRate e.L 1 0) : QuasiCompact e.w.A 1 :=
  e.w.valid.quasi le_rfl le_rfl (by norm_num)
    (hd.cylDecay e.ab (e.reg.lower (by decide))
      (by change Periodic e.L (e.a + e.p - e.a); rw [add_sub_cancel_left]; exact e.lp)
      (fun _ _ => rfl))

def bad := interior e.w.D ∩ {x | 0.25 < e.f x}

lemma open_bad : IsOpen e.bad := by
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  have hm : x ∈ Cyl.tube 1 := (interior_subset hx.1).2
  exact inter_mem (isOpen_interior.mem_nhds hx.1)
    ((e.f_reg x hm).continuousAt (lt_mem_nhds hx.2))

end Echo

/-- A time window in the punctured good region. -/
def zone (h : Horizon) (r t : ℝ) : Set (X 4) :=
  {x | x 0 ∈ Ioo r t ∧ gap h x < 0 ∧ 0 < rad x}

lemma zone_room {h : Horizon} {a p r t} (hr : a ≤ r) (ht : t ≤ a + p) :
    zone h r t ⊆ room a p h :=
  fun _ hx => ⟨⟨hr.trans_lt hx.1.1, hx.1.2.trans_le ht⟩, hx.2⟩

namespace Echo
variable {ι : Type} [Fintype ι] {s : Side} (e : Echo ι s)

lemma zone_interior {r t} (hr : e.a ≤ r) (ht : t ≤ e.b) :
    zone e.h r t ⊆ interior e.w.D := by
  change _ ⊆ interior (cyl (ball 1) e.a e.b)
  rw [interior_cyl, ball_interior]
  intro x hx
  exact ⟨⟨hr.trans_lt hx.1.1, hx.1.2.trans_le ht⟩, e.hor.rad_lt_of_gap hx.2.1.le⟩

lemma zone_open (r t) : IsOpen (zone e.h r t) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (e.hor.open_gap_neg.inter (isOpen_lt continuous_const continuous_rad))

lemma zone_cover {r t} (hr : e.a ≤ r) (h : r < t) (ht : t ≤ e.b) :
    e.w.Room e.bad (zone e.h r t) := by
  refine ⟨e.zone_open _ _, (e.zone_interior hr ht).trans interior_subset, r, t, hr, h, ht, ?_⟩
  filter_upwards [e.w.deep, ae_restrict_of_ae (e.ae_level le_rfl),
    ae_restrict_of_ae (ae_proj (Fin.succ 0) 0)] with x hx ne nx time
  have hm : x ∈ Cyl.tube 1 := (interior_subset hx).2
  rcases (ne hm).lt_or_gt with hn|hn
  · exact .inr ⟨time, (e.neg hm).mp hn, len_pos.mpr
      (fun hz => nx (congrFun hz 0))⟩
  · exact .inl ⟨hx, hn⟩

/-! ## Support barrier, on a solution over a long time interval -/

-- Domain for homogeneous local propagation: restrict to tube
-- for outflow; for inflow use zero extension.

private def ambient : Side → Set (X 4)
  | .inner => Cyl.tube 1
  | .outer => univ

private lemma incl (s) : Cyl.tube 1 ⊆ ambient s := by
  cases s
  · exact Subset.rfl
  · exact subset_univ _

private lemma past {x} (hx : x ∈ Cyl.tube 1) :
    PastFace (wpOf (e.g x)).metric (ambient s) x := by
  cases s with
  | outer => exact PastFace.of_mem univ_mem
  | inner =>
    rcases (show rad x ≤ 1 from hx).lt_or_eq with lt|eq
    · exact PastFace.of_mem ((continuous_rad.continuousAt.eventually
        (gt_mem_nhds lt)).mono fun _ hy => hy.le)
    let f y := rad y - 1
    have hd : CAt 1 f x := (rad_cAt (by rw [eq]; norm_num)).sub (CAt.const _)
    have t := e.temp hx
    refine ⟨{f}, fun F hF => ?_, ?_⟩
    · obtain rfl := Finset.mem_singleton.mp hF
      refine ⟨hd, t.wpOf_isTime.mpr (t.isTime_iff.mpr (fun v hv hn => ?_))⟩
      have h : 0 < fderiv ℝ f x v := by
        unfold f
        rw [fderiv_sub_const]
        simpa [Side.sign] using e.geo.rim_nonzero eq hv hn
      rw [dotProduct_comm]
      exact h.trans_eq (fderiv_eq_sum f x v)
    · exact .of_forall fun y => by simp [f, ambient, Cyl.tube]

-- Closed support in the tube of (u, ∂₀u).

private def fail (u : X 4 → V ι) : Set (X 4) :=
  closure {x | x ∈ Cyl.tube 1 ∧ ¬ (u x = 0 ∧ pd 0 u x = 0)}

variable {u : X 4 → V ι} {x : X 4}

private lemma not_fail (hx : x ∈ Cyl.tube 1) (hz : x ∉ fail u) :
    u x = 0 ∧ pd 0 u x = 0 := by
  by_contra h
  exact hz (subset_closure ⟨hx, h⟩)

private lemma fail_tube (hx : x ∈ fail u) : x ∈ Cyl.tube 1 :=
  closure_minimal (fun _ hy => hy.1) (tube_closed 1) hx

private lemma fail_jet (s) (hx : x ∈ fail u) :
    ¬ j u =ᶠ[𝓝[ambient s] x] 0 := by
  intro hz
  obtain ⟨y, ⟨hy, hp⟩, h⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (eventually_nhdsWithin_iff.mp hz)).exists
  exact hp ⟨congrFun (h (incl s hy)) none, congrFun (h (incl s hy)) (some 0)⟩

private lemma no_fail (hz : ∀ᶠ y in 𝓝 x, y ∈ Cyl.tube 1 → u y = 0 ∧ pd 0 u y = 0) :
    x ∉ fail u := fun hx =>
  (mem_closure_iff_frequently.mp hx) (hz.mono fun _ h h' => h'.2 (h h'.1))

-- Near points away from forcing, any support point
-- is fed by support points locally in its past.

private lemma descends {a b : ℝ}
    (hu : CylReg 2 s.boundary (ball 1) a b u)
    (hx : x ∈ fail u) (xt : x 0 ∈ Ioo a b)
    (zero : ∀ᶠ y in 𝓝 x, y ∈ cyl (ball 1) a b → e.w.res u y = 0) :
    Descends (e.g x) (fail u) x := by
  -- For the inflow case extend coefficients with good principal part.
  obtain ⟨B, hB, _, hr, _, hg⟩ := e.L.torify unit_cylDomain e.pos e.lp
    (k := 200) e.reg (fun _ hy => e.good hy)
  have xd := fail_tube hx
  have bx : B.prin x = wpOf (e.g x) :=
    (congrArg Prod.fst (hB xd)).trans (e.prin x xd)
  have ht : ∀ᶠ y : X 4 in 𝓝 x, y 0 ∈ Ioo a b :=
    (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds xt)
  have outside {y} (yd : y ∈ ambient s) (yt : y 0 ∈ Ioo a b) (yn : y ∉ Cyl.tube 1) :
      u =ᶠ[𝓝 y] 0 := by
    have bc : s.boundary = .supp := by cases s; exact (yn yd).elim; rfl
    filter_upwards [(tube_closed 1).isOpen_compl.mem_nhds yn,
      (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds yt)] with z zn zt
    exact hu.supported bc z ⟨Ioo_subset_Icc_self zt, zn⟩
  suffices d : Descends (B.prin x).metric (fail u) x by
    rw [bx] at d
    intro F hF
    exact d F (fun f hf => ⟨(hF _ hf).1, (e.temp xd).wpOf_isTime.mpr (hF _ hf).2⟩)
  have ev : ∀ᶠ y in 𝓝[ambient s] x, CAt 2 u y ∧ pds [0, 0] u y = (B y).acc u y := by
    filter_upwards [self_mem_nhdsWithin, ht.filter_mono nhdsWithin_le_nhds,
      zero.filter_mono nhdsWithin_le_nhds] with y yd yt yz
    by_cases yn : y ∈ Cyl.tube 1
    · rw [hB yn]
      have mem : y ∈ cyl (ball 1) a b := ⟨Ioo_subset_Icc_self yt, yn⟩
      exact ⟨hu.smooth y mem, sub_eq_zero.mp ((free_resid ..).symm.trans (yz mem))⟩
    · have z := outside yd yt yn
      refine ⟨(CAt.const _).congr_of_eventuallyEq z, ?_⟩
      rw [pds_congr _ z, Coeff.acc_congr _ z, Coeff.acc_zero]
      exact pds_const_of_ne_nil _ (by simp) _
  refine Energy.descends_wave (incl s xd) (by rw [bx]; exact e.past xd)
    ⟨_, ev, Energy.Quiet.of_linear ⟨?_, fun _ _ => hg _⟩ hr.continuous.snd.continuousOn
      (fun _ hy => hy.1) (fun _ hy => hy.2)⟩ (fail_jet _ hx) ?_
  · intro y hy
    exact CAt.lower hr.fst.contDiffAt (by decide)
  · filter_upwards [self_mem_nhdsWithin, ht.filter_mono nhdsWithin_le_nhds]
      with y yd yt yn
    by_cases hz : y ∈ Cyl.tube 1
    · exact not_fail hz yn
    · exact ⟨(outside yd yt hz).eq_of_nhds,
        (pd_congr _ (outside yd yt hz)).trans (pd_const _ _)⟩

/-! ## Repetition -/

private def d (n : ℕ) := n * e.p
private def move (n : ℕ) (x : X 4) := x + X.cons (e.d n) 0

private lemma dn (n) : 0 ≤ e.d n := mul_nonneg (Nat.cast_nonneg n) e.pos.le
private lemma dm : StrictMono e.d := fun _ _ h =>
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) e.pos

private lemma d_succ (n) : e.a + e.d (n+1) = e.b + e.d n := by
  unfold b d
  push_cast
  ring

private lemma move_cyl (n : ℕ) {D} (hx : x ∈ cyl D e.a e.b) :
    e.move n x ∈ cyl D (e.a + e.d n) (e.b + e.d n) := by
  refine ⟨⟨add_le_add_left hx.1.1 _, add_le_add_left hx.1.2 _⟩, ?_⟩
  simpa [move] using hx.2

private lemma move_periodic {α : Type} {F : X 4 → α} (hp : Periodic F e.p)
    (n : ℕ) (x : X 4) : F (e.move n x) = F x :=
  hp.nat_mul n x

private lemma move_pd (u : X 4 → V ι) (n) (i) :
    pd i (u ∘ e.move n) = pd i u ∘ e.move n :=
  pd_comp_add_right ..

private lemma move_res (u : X 4 → V ι) (n) (x) :
    e.w.res (u ∘ e.move n) x = e.w.res u (e.move n x) := by
  change (free e.L).resid _ _ = (free e.L).resid _ _
  rw [free_resid, free_resid, e.move_periodic e.lp]
  unfold Coeff.acc Coeff.vel WP.vel jet
  simp only [move, Function.comp_def, pds_comp_add_right, pd_comp_add_right]

private lemma move_trace (u : X 4 → V ι) (n) (t) :
    e.w.tr (u ∘ e.move n) t = e.w.tr u (t + e.d n) := by
  have st (v : X 4 → V ι) : slice (v ∘ e.move n) t = slice v (t + e.d n) := by
    funext y
    simp only [slice, Function.comp_apply, move, ← X.cons_add, add_zero]
  unfold Stage.tr cylTrace
  rw [st, move_pd, st]

variable {n : ℕ}

-- From block 0 through block n+2. We test on block n+1,
-- so there's room for local propagation even at the top seam.

private def long (n : ℕ) : Stage ι :=
  e.whole (t := e.a) (u := e.b + e.d (n+2))
    (e.ab.trans_le (le_add_of_nonneg_right (e.dn _)))

private lemma sub_long (n) {D} : cyl D e.a e.b ⊆ cyl D e.a (e.b + e.d (n+2)) :=
  fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans (le_add_of_nonneg_right (e.dn _))⟩, hx.2⟩

private lemma reg_short (h : (e.long n).Reg u) : e.w.Reg u :=
  ⟨fun _ hx => h.smooth _ (e.sub_long _ hx),
    fun hb _ hx => h.supported hb _ (e.sub_long _ hx)⟩

private lemma init_cut {y : E ι} (h : e.w.Reg u)
    (he : e.w.tr u e.a = y.val.val) :
    e.w.tr u e.a = (e.w.cut y.val).val := by
  refine Eq.trans ?_ (e.w.dom.cutOp_val ..).symm
  rw [← he]
  exact (h.trace_cut e.w.dom e.w.lt e.w.left).symm

-- Forcing only in block 0. From the value y at top of block 0,
-- identify solution on block n+1.

private lemma orbit (h : (e.long n).Reg u)
    (hh : ∀ x ∈ (e.long n).D, e.b ≤ x 0 → e.w.res u x = 0)
    (y : E ι) (he : e.w.tr u e.b = y.val.val) :
    e.w.Free (e.w.U^[n] y) (u ∘ e.move (n+1)) := by
  let v i := u ∘ e.move (i+1)
  let claim i := e.w.Free (e.w.U^[i] y) (v i)
  have step (i) (hi : i ≤ n) (eq : e.w.tr (v i) e.a = (e.w.U^[i] y).val.val) : claim i := by
    have m {D x} (hx : x ∈ cyl D e.a e.b) :
        e.move (i+1) x ∈ cyl D e.a (e.b + e.d (n+2)) ∧ e.b ≤ e.move (i+1) x 0 := by
      have hs := e.move_cyl (i+1) hx
      rw [e.d_succ] at hs
      have l := (le_add_of_nonneg_right (e.dn i)).trans hs.1.1
      exact ⟨⟨⟨e.ab.le.trans l, hs.1.2.trans
        (add_le_add_right (e.dm.monotone (by omega)) _)⟩, hs.2⟩, l⟩
    have r : e.w.Reg (v i) :=
      ⟨fun x hx => (h.smooth _ (m hx).1).comp x (contDiffAt_id.add contDiffAt_const),
        fun hb _ hx => h.supported hb _ (m hx).1⟩
    exact ⟨r, fun x hx => (e.move_res u _ x).trans (hh _ (m hx).1 (m hx).2), e.init_cut r eq⟩
  suffices all : ∀ i ≤ n, claim i from all n le_rfl
  intro i hi
  induction i with
  | zero =>
    apply step _ hi
    unfold v
    rw [move_trace, d_succ]
    simpa [d] using he
  | succ i ih =>
    apply step _ hi
    unfold v
    rw [move_trace, d_succ, ← move_trace, Function.iterate_succ_apply']
    exact e.w.free_last (ih (by omega))

/-! ## Exponentially moving guard -/

private def guard (r : ℝ) (x : X 4) : Prop :=
  s.sign * propLevel s e.c e.a r (x 0) ≤ s.sign * (e.f x - 0.25)

private def weight (t : ℝ) := Real.exp ((-s.sign * (e.c / 2)) * t)
private def score (x : X 4) := (e.f x - 0.25) / e.weight (x 0 - e.a)

private lemma score_guard (r x) :
    e.guard r x ↔ s.sign * r ≤ s.sign * e.score x := by
  rw [score, mul_div_assoc', weight, le_div_iff₀ (Real.exp_pos _), mul_assoc]
  rfl

private lemma score_move (x) (n) :
    e.score (e.move n x) = e.score x / e.weight (e.d n) := by
  unfold score
  rw [e.move_periodic e.fp, ← div_mul_eq_div_div]
  change (_ - _) / e.weight (x 0 + e.d n - e.a) = _
  rw [add_sub_right_comm]
  simp only [weight, mul_add, Real.exp_add]

private lemma score_cont : ContinuousOn e.score e.w.D :=
  ((e.f_reg.continuousOn.mono (fun _ hx => hx.2)).sub continuousOn_const).div
    (by unfold weight; fun_prop) (fun _ _ => Real.exp_ne_zero _)

private lemma score_sep {K} (hk : IsCompact K) (hs : K ⊆ e.bad) :
    ∃ r > 0, ∀ x ∈ K, r < e.score x := by
  rcases K.eq_empty_or_nonempty with he|hne
  · exact ⟨_, zero_lt_one, by simp [he]⟩
  obtain ⟨x, hx, hm⟩ := hk.exists_isMinOn hne
    (e.score_cont.mono (fun _ h => interior_subset (hs h).1))
  have hp : 0 < e.score x := div_pos (sub_pos.mpr (hs hx).2) (Real.exp_pos _)
  obtain ⟨r, hr, hl⟩ := exists_between hp
  exact ⟨r, hr, fun _ h => hl.trans_le (hm h)⟩

private lemma score_upper :
    ∃ r > 0, ∀ x ∈ e.w.D, e.score x < r := by
  obtain ⟨C, h⟩ := e.w.comp.exists_bound_of_continuousOn e.score_cont
  obtain ⟨r, hr⟩ := exists_gt (max 0 C)
  exact ⟨r, (lt_of_le_of_lt (le_max_left ..) hr), fun x hx =>
    (le_abs_self _).trans_lt ((h x hx).trans_lt ((le_max_right ..).trans_lt hr))⟩

private lemma d_large : Tendsto (fun n => e.d (n+1)) atTop atTop :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const e.pos).comp (tendsto_add_atTop_nat 1)

-- Clearing principle. Work in the slab from lo through block n+1.
-- Restrict the support to that slab and apply the compact
-- first-contact lemma to exclude the guard. Hypotheses:
-- guard clear of support at time lo; guard free of forcing.

private lemma cleared_move {lo r} (hl : e.a < lo) (ht : lo ≤ e.b) (hr : 0 < r)
    (hu : (e.long n).Reg u)
    (bot : ∀ x ∈ Cyl.tube 1, x 0 = lo → e.guard r x → x ∉ fail u)
    (src : ∀ x, e.guard r x → ∀ᶠ y in 𝓝 x, y ∈ (e.long n).D → e.w.res u y = 0)
    (hx : x ∈ e.w.D) (xg : e.guard r (e.move (n+1) x)) :
    e.move (n+1) x ∉ fail u := by
  let B := cyl (ball 1) lo (e.b + e.d (n+1)) ∩ fail u
  have hb : IsCompact B := (unit_cylDomain.compact_cyl ..).inter_right isClosed_closure
  intro xf
  have xb : e.move (n+1) x ∈ B := by
    have m := e.move_cyl (n+1) hx
    rw [e.d_succ] at m
    have ml := (ht.trans (le_add_of_nonneg_right (e.dn n))).trans m.1.1
    exact ⟨⟨⟨ml, m.1.2⟩, m.2⟩, xf⟩
  refine (e.cert.propagate e.hk e.a hr hb (fun _ hy => ⟨hy.1.2, trivial⟩)
    (fun _ hy => e.temp hy.1.2) ?_ _ xb).not_ge xg
  intro z hz guard F hF
  have lt := hz.1.1.1.lt_of_ne' (fun he => bot z hz.1.2 he guard hz.2)
  have hi : e.b + e.d (n+1) < e.b + e.d (n+2) :=
    add_lt_add_right (e.dm (by omega)) _
  have d := frequently_nhdsWithin_iff.mp (e.descends hu hz.2
    ⟨hl.trans lt, hz.1.1.2.trans_lt hi⟩ (src z guard) F hF)
  rw [frequently_nhdsWithin_iff]
  exact (d.and_eventually ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds lt))).mono
    fun _ h => ⟨h.1.1, ⟨⟨h.2.le, h.1.1.1.le.trans hz.1.1.2⟩, fail_tube h.1.2⟩, h.1.2⟩

end Echo

namespace Echo
variable {ι : Type} [Fintype ι]

section Interior
variable (e : Echo ι .inner)

private lemma guard_inner {r} (hr : 0 < r) :
    ∃ n, ∀ x ∈ e.w.D, e.guard r (e.move (n+1) x) := by
  obtain ⟨R, _, h⟩ := e.score_upper
  have hp : 0 < -Side.inner.sign * (e.c / 2) := by
    simpa [Side.sign] using (half_pos e.cert.pos)
  have lim : Tendsto (fun n => r * e.weight (e.d (n+1))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (e.d_large.const_mul_atTop hp)).const_mul_atTop hr
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_ge_atTop R)).exists
  refine ⟨n, fun x hx => ?_⟩
  rw [score_guard, score_move, Side.sign, neg_one_mul, neg_one_mul, neg_le_neg_iff]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr ((h x hx).le.trans hn)

private lemma bottom {K} (hk : IsCompact K) (hs : K ⊆ e.bad) :
    ∃ t ∈ Ioc e.a e.b, ∀ x ∈ K, t < x 0 := by
  rcases K.eq_empty_or_nonempty with he|hne
  · exact ⟨_, ⟨e.ab, le_rfl⟩, by simp [he]⟩
  obtain ⟨x, hx, hm⟩ := hk.exists_isMinOn hne (continuous_apply 0).continuousOn
  have ht := (hs hx).1
  change x ∈ interior (cyl (ball 1) e.a e.b) at ht
  rw [interior_cyl] at ht
  obtain ⟨t, ht', hlt⟩ := exists_between ht.1.1
  exact ⟨_, ⟨ht', (hlt.trans ht.1.2).le⟩, fun _ hy => hlt.trans_le (hm hy)⟩

/-- Bad-zone test forces cannot contribute to the outer spectrum:
after enough returns, they give zero. -/
lemma dead (q : QuasiCompact e.w.A 1) (φ) (h : Test e.bad φ) :
    Stage.P q (e.w.drive φ) = 0 := by
  -- Fix a guard avoiding the forcing, then a block n+1
  -- wholly covered by that guard.
  have hs : tsupport φ ⊆ e.w.D := fun _ hx => interior_subset (h.supp hx).1
  obtain ⟨r, hr, s⟩ := e.score_sep h.compact h.supp
  obtain ⟨n, guard⟩ := e.guard_inner hr
  -- Run classical solution; block n+1 measures Uⁿ applied to the drive.
  let W := e.long n
  obtain ⟨u, reg, h0, hf⟩ := W.forced {h with supp := hs.trans (e.sub_long n)}
  have p := e.w.sends (e.reg_short reg) h0
    ((lift_ae e.w.comp h.smooth.continuous.continuousOn).trans
      (e.w.aeD.mono fun _ hx => (hf (e.sub_long n hx)).symm))
  have hz x (hx : x ∈ W.D) (hn : x ∉ tsupport φ) : e.w.res u x = 0 :=
    (hf hx).trans (image_eq_zero_of_notMem_tsupport hn)
  have hh x (hx : x ∈ W.D) (xt : e.b ≤ x 0) : e.w.res u x = 0 := by
    refine hz x hx (fun hm => ?_)
    have t := (h.supp hm).1
    change x ∈ interior (cyl (ball 1) e.a e.b) at t
    rw [interior_cyl] at t
    exact xt.not_gt t.1.2
  have sol := e.orbit reg hh (e.w.drive φ) p

  -- Clearing applies with bottom cut lo just inside block 0.
  obtain ⟨t, ht, ht'⟩ := e.bottom h.compact h.supp
  obtain ⟨lo, hl, lt⟩ := exists_between ht.1
  have vanish (x) (hx : x ∈ e.w.D) : e.move (n+1) x ∉ fail u := by
    refine e.cleared_move hl (lt.le.trans ht.2) hr reg ?_ ?_ hx (guard x hx)
    · intro z _ zt _
      refine no_fail ?_
      filter_upwards [(continuous_apply 0).continuousAt.eventually
        (Ioo_mem_nhds (hl.trans_eq zt.symm) (zt.trans_lt lt))] with y yt ym
      exact W.zero_before reg h0 t
        (fun _ md mt => hz _ md (fun h => mt.not_gt (ht' _ h)))
        (e.sub_long n ⟨⟨yt.1.le, yt.2.le.trans ht.2⟩, ym⟩) yt.2.le
    · intro z zg
      rw [e.score_guard, Side.sign, neg_one_mul, neg_one_mul, neg_le_neg_iff] at zg
      have zn : z ∉ tsupport φ := fun h => zg.not_gt (s z h)
      exact ((isClosed_tsupport φ).isOpen_compl.eventually_mem zn).mono fun _ yn ym => hz _ ym yn

  -- Zero terminal data; use invertibility on outer spectrum.
  apply Stage.P_nil q (n := n+1)
  rw [Function.iterate_succ_apply']
  refine Subtype.ext (HScale.Space.ext ((e.w.free_last sol).symm.trans ?_))
  have re := sol.reg.trace_eq_iff e.w.dom e.w.lt e.w.right e.w.zero_reg e.w.right
  refine (re.mpr ?_).trans (e.w.tr_zero e.w.right)
  have h (y) (hy : y ∈ e.w.Ω) : X.cons e.w.b y ∈ e.w.D :=
    ⟨e.w.right, by rw [X.tail_cons]; exact hy⟩
  have hv (y) (hy : y ∈ e.w.Ω) := not_fail
    (e.move_cyl (n+1) (h y hy)).2 (vanish _ (h y hy))
  refine ⟨fun _ hy => (hv _ hy).1, fun _ hy => ?_⟩
  rw [move_pd]
  exact (hv _ hy).2.trans (pd_const _ _).symm

end Interior

section Exterior
variable (e : Echo ι .outer)

private lemma guard_outer {K} (hk : IsCompact K) (hs : K ⊆ e.bad) (r : ℝ) :
    ∃ n, ∀ x ∈ K, e.guard r (e.move (n+1) x) := by
  obtain ⟨R, hR, h⟩ := e.score_sep hk hs
  have hp : -Side.outer.sign * (e.c / 2) < 0 := by
    simpa [Side.sign] using (half_pos e.cert.pos)
  have lim : Tendsto (fun n => r * e.weight (e.d (n+1))) atTop (𝓝 0) := by
    simpa [weight] using (Real.tendsto_exp_atBot.comp
      (e.d_large.const_mul_atTop_of_neg hp)).const_mul r
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hR)).exists
  refine ⟨n, fun x hx => ?_⟩
  rw [score_guard, score_move, Side.sign, one_mul, one_mul]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (hn.trans (h x hx)).le

/-- Outer spectral data give no signal in the bad zone:
on each test, the reading is killed by pullback under enough returns. -/
lemma blind (q : QuasiCompact e.w.A 1) (y) :
    ∀ᵐ x ∂μ e.w.D, x ∈ e.bad → e.w.watch (Stage.P q y) x = 0 := by
  refine test_ae dotJ_pos e.w.comp e.open_bad _ ?_
  intro φ h
  have hs : tsupport φ ⊆ interior e.w.D := fun _ hx => (h.supp hx).1
  -- Start the guard beyond the cylinder; wait until
  -- it covers the shifted test.
  obtain ⟨r, hr, s⟩ := e.score_upper
  obtain ⟨n, guard⟩ := e.guard_outer h.compact h.supp r
  -- Outer datum has a preimage from block 0.
  obtain ⟨z, hz⟩ := Stage.ancestor q (n+1) y
  rw [← hz]
  -- Show the test gives zero on *all* data evolved from block 0.
  -- By continuity, enough to evolve fast data by a classical solution.
  let W := e.long n
  refine Stage.dense_fast.induction (P := fun z => e.w.observe φ (e.w.U^[n+1] z) = 0) ?_
    (isClosed_eq ((e.w.observe φ).continuous.comp (e.w.U.continuous.iterate _))
      continuous_const) z
  intro v hv
  obtain ⟨u, hu⟩ := W.run W.valid hv
  have first : e.w.Free v u :=
    ⟨e.reg_short hu.reg, fun _ hx => hu.src _ (e.sub_long _ hx), hu.init⟩
  have sol := e.orbit hu.reg (fun _ hx _ => hu.src _ hx)
    (e.w.U v) (e.w.free_last first)
  refine (e.w.observes h.smooth.continuous.continuousOn (hs.trans interior_subset) sol).trans ?_
  -- Clearing with bottom cut at the end of block 0; thus
  -- shifted test misses the solution.
  have vanish (x) (hx : x ∈ tsupport φ) : e.move (n+1) x ∉ fail u := by
    refine e.cleared_move e.ab le_rfl hr hu.reg ?_ (fun _ _ => .of_forall hu.src)
      (interior_subset (hs hx)) (guard x hx)
    intro z zd zt zg
    rw [score_guard, Side.sign, one_mul, one_mul] at zg
    exact (zg.not_gt (s z ⟨⟨e.ab.le.trans zt.ge, zt.le⟩, zd⟩)).elim
  refine (read_congr ?_).trans (read_zero φ)
  intro x hx
  have c : Continuous (e.move (n+1)) := continuous_id.add continuous_const
  have op : IsOpen (fail u)ᶜ := isClosed_closure.isOpen_compl
  filter_upwards [mem_interior_iff_mem_nhds.mp (hs hx),
    c.continuousAt.eventually (op.mem_nhds (vanish x hx))]
    with y yd yn
  exact (not_fail (e.move_cyl (n+1) yd).2 yn).1

end Exterior

end Echo

/-! ## Profiles -/

variable {ι : Type} [Fintype ι]

abbrev Samples (U : Set (X 4)) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  {φ : X 4 → F // Test U φ}

/-- Displacement sensor. -/
def disp (φ : X 4 → V ι) : X 4 → J ι :=
  fun x => Pi.single none (φ x)

lemma disp_read (φ u : X 4 → V ι) :
    read (disp φ) u = ∫ x, dotCLM ι (φ x) (u x) := by
  simp [read, dotJ_eq, Fintype.sum_option, disp, j]

lemma disp_test {U} {φ : X 4 → V ι} (h : Test U φ) :
    Test U (disp φ) :=
  h.clm (ContinuousLinearMap.single ℝ (fun _ : K => V ι) none)

namespace Stage

lemma displacement (w : Stage ι) (U) :
    w.Sensors U (fun m : Samples U (V ι) => disp m.val) :=
  ⟨fun m => (disp_test m.property).smooth.continuous.continuousOn,
    fun m => (disp_test m.property).supp, by
      intro φ hφ
      exact ⟨_, (disp_test hφ).smooth.continuous.continuousOn, (disp_test hφ).supp,
        subset_closure ⟨⟨φ, hφ⟩, rfl⟩, fun _ _ => disp_read ..⟩⟩

lemma forces (w : Stage ι) (U) : w.Acts U (fun m : Samples U (V ι) => m.val) :=
  ⟨fun m => m.property.smooth.continuous.continuousOn, fun m => m.property.supp,
    fun φ hφ => subset_closure ⟨⟨φ, hφ⟩, rfl⟩⟩

end Stage

namespace Echo
variable {s : Side} (e : Echo ι s)

/-- Real stabilization gains by two windows in the good zone. -/
lemma gains [DecidableEq ι] (hd : UpperRate e.L 1 0)
    {r t} (hr : e.a < r) (ht : t < e.b) (hrt : r < t)
    {α β : Type} {sensor : α → X 4 → J ι} {act : β → X 4 → V ι}
    (hs : e.w.Sensors (zone e.h e.a r) sensor)
    (ha : e.w.Acts (zone e.h t e.b) act) :
    ∃ cs, e.w.Gains sensor act cs := by
  have f := e.zone_cover le_rfl hr (hrt.trans ht).le
  have g := e.zone_cover (hr.trans hrt).le ht le_rfl
  have d : e.w.Layout sensor act e.bad (zone e.h e.a r) (zone e.h t e.b) :=
    ⟨f, g, ⟨r, fun _ hx => hx.1.2, fun _ hx => hrt.trans hx.1.1⟩, hs, ha⟩
  have q := e.quasi hd
  cases s with
  | inner => exact d.gains_of_dead q e.open_bad (e.dead q)
  | outer => exact d.gains_of_blind q (e.blind q)

end Echo

/-! ## Plain channels -/

open Stage

/-- Direct installation by wave feedback channels with the prescribed
readings (including gains) and amplitudes. -/
lemma installs {w : Stage ι} {B : LinearBlock ι}
    (hv : B.CylValid (200 : ℕ) w.bc w.Ω w.a w.b)
    (he : EqOn B.eqn w.L w.D)
    {α β : Type} {sensor : α → X 4 → J ι} {act : β → X 4 → V ι} {cs : Mix α β}
    (f : α × β × ℝ → LF ι)
    (hl : B.channels = cs.map f)
    (hr : ∀ p u, (f p).read u (pd 0 u) = p.2.2 * read (sensor p.1) u)
    (ha : ∀ p, (f p).act = act p.2.1) :
    w.Installs sensor act cs B := by
  refine ⟨hv, fun u _ x hx => ?_⟩
  have hf : B.force u (pd 0 u) x = loadForce sensor act cs u x := by
    rw [LinearBlock.force, hl, loadForce]
    clear hl
    induction cs with
    | nil => rfl
    | cons p cs ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, Pi.add_apply, ih, blend_cons]
      congr 1
      funext i
      rw [LF.force, ha, hr]
      exact mul_comm _ _
  rw [LinearBlock.resid, Pi.sub_apply, LinearBlock.acc, LinearBlock.vel, hf, he hx, res,
    free_resid, sub_add_eq_sub_sub]
  rfl

lemma disp_gain (c : ℝ) (φ u : X 4 → V ι) :
    read (disp (c • φ)) u = c * read (disp φ) u := by
  rw [disp_read, disp_read, ← integral_const_mul]
  congr 1
  funext x
  exact smul_dotProduct c (φ x) (u x)

private lemma seam {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a p k} {f : X 4 → F}
    (h : Periodic f p ∨ tsupport f ⊆ {x | x 0 ∈ Ioo a (a+p)}) :
    JetsSeam k (ball 1) a (a+p) f := by
  intro w _ y _
  have he : f =ᶠ[𝓝 (X.cons a y)] fun x => f (x + X.cons p 0) := by
    rcases h with h|h
    · exact .of_forall (fun x => (h x).symm)
    · have hv {x} (hx : x 0 ∉ Ioo a (a+p)) : f =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hn => hx (h hn))
      refine (hv (by simp)).trans ?_
      exact ((hv (x := X.cons a y + X.cons p 0) (by simp)).comp_tendsto
        (continuous_id.add continuous_const).continuousAt).symm
  rw [pds_congr _ he, pds_comp_add_right]
  simp [← X.cons_add]

/-- Plain stabilization: install as-is (use displacement sensors
and test actuators directly as coefficients of feedback).
In Calibration the installation can be more complicated. -/
lemma Echo.plain {s} (e : Echo ι s) [DecidableEq ι] {k : ℕ∞}
    (hl : COn k e.L (Cyl.tube 1)) (hd : UpperRate e.L 1 0) :
    ∃ B : LinearBlock ι, B.eqn = e.L ∧
      (∀ χ ∈ B.channels, tsupport χ.act ⊆ tailRoom e.a e.p e.h ∧
        tsupport χ.sensor ⊆ tailRoom e.a e.p e.h) ∧
      B.CylValid k s.boundary (ball 1) e.a e.b ∧
      B.Seam k (ball 1) e.a e.b ∧
      B.Stable 1 s.boundary (ball 1) e.a e.b := by
  obtain ⟨r, hr, hb⟩ := exists_between e.ab
  obtain ⟨t, hrt, ht⟩ := exists_between hb
  have se := e.zone_interior le_rfl hb.le
  have st := e.zone_interior (hr.trans hrt).le le_rfl
  obtain ⟨cs, hcs⟩ := e.gains hd hr ht hrt
    (e.w.displacement _) (e.w.forces _)
  let α := Samples (zone e.h e.a r) (V ι)
  let β := Samples (zone e.h t e.b) (V ι)
  let wire : α × β × ℝ → LF ι := fun p => ⟨disp (p.2.2 • p.1.val), p.2.1.val⟩
  let B : LinearBlock ι := ⟨e.L, cs.map wire⟩
  have ch : ∀ χ ∈ B.channels, Test (zone e.h e.a r) χ.sensor ∧
      Test (zone e.h t e.b) χ.act := by
    intro χ hχ
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hχ
    exact ⟨disp_test (p.1.property.const_smul _), p.2.1.property⟩
  have valid {l : ℕ∞} (h : COn l e.L (Cyl.tube 1)) :
      B.CylValid l s.boundary (ball 1) e.a e.b := by
    refine ⟨⟨fun _ hx => h _ hx.2, e.w.valid.good, ?_⟩, e.w.dom, e.ab, e.w.valid.barrier, ?_⟩
    · intro χ hχ
      obtain ⟨hs, ha⟩ := ch χ hχ
      exact ⟨hs.smooth.of_le (by exact_mod_cast (show l ≤ ⊤ from le_top)), hs.compact, hs.supp.trans se,
        fun _ _ => CAt.lower ha.smooth.contDiffAt le_top,
        fun _ hx _ _ hy => (hs.supp hx).1.2.trans (hrt.trans (ha.supp (subset_tsupport _ hy)).1.1)⟩
    · intro _ χ hχ
      refine subset_trans (closure_mono ?_) ((ch χ hχ).2.supp.trans st)
      exact fun _ hx => hx.1
  have sub : room e.a e.p e.h ⊆ tailRoom e.a e.p e.h := fun _ hx => ⟨hx.1, hx.2.1⟩
  have supp χ (hχ : χ ∈ B.channels) :=
    ((ch χ hχ).2.supp.trans (zone_room (hr.trans hrt).le le_rfl)).trans sub
  exact ⟨B, rfl, fun χ hχ => ⟨supp χ hχ,
      ((ch χ hχ).1.supp.trans (zone_room le_rfl hb.le)).trans sub⟩,
    valid hl,
    ⟨seam (.inl e.lp), fun χ hχ => seam (.inr fun _ hx => (supp χ hχ hx).1)⟩,
    hcs B (installs (valid e.reg) (fun _ _ => rfl) wire rfl
      (fun _ _ => disp_gain ..) (fun _ => rfl))⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone
