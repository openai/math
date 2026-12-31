module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Tune
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Boost
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Ideal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Beam
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Switch
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Cuts

/-!
# Fixing the bridge

Two-chart interface at the starting cut. All constructions are on real
solutions, including regularity up through the face; no limit
identification in the perturbation parameters is necessary:

* Matching on a ribbon identifies the geometric insignia after changing
  units and coordinates (`insignia`), hence identifies AP shear there via geared
  extraction.
* To get started, in the ideal solution there is also a late-time AP chart.
  By its static form we get a second round marking there (`weak`); after
  applying the frame-switch theorem to the two markings (`calibrate`)
  and remarking to prescribe the boost, we obtain our bridge (`ideal`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Tuned

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

open Set Filter SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open AP AP.Scri
open Physical

open SmoothBranching

variable {B : Bridge} {M ε : ℝ} {r : Rig} {a : V 4 → V 4} {fill : Filling}
variable {U : Set ℝ}

/-! ## Identifications in the two sets of charts -/

variable {b : Slab} {g : Fields} {p : V 4}

public lemma face_regular (hf : fill.Good r a) (hp : p ∈ scri) :
    Coord.IsMetricAt ∞ fill.g p ∧ ContDiffAt ℝ ∞ fill.Ω p :=
  hf.regular (hf.valid.sub hp)

lemma past (hf : fill.Good r a) (hp : p ∈ cyl) :
    News.Insignia fill.g fill.Ω a fill.shear p := by
  obtain ⟨_, _, r, s⟩ := hf.frame
  exact ⟨_, _, r p hp, s p hp⟩

open SmoothBranching.News.Insignia (old)

variable {Y : V 4 → V 4} {R : V 4 → ℝ} {G : V 4 → Mat 4 4}

lemma seam_marked (h : Tuned B M ε a fill Y R G U)
    (hp : p ∈ cyl) (hU : B.mark straight p 0 ∈ U) :
    ∀ᶠ q in 𝓝[cyl] p, Y (B.mark straight q) = a (old M q) := by
  have m := (h.seam hU (h.good.scri_mark straight (sky_ne hp))).2
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(h.good.cd_mark sweep_straight (sky_ne hp)).continuousAt.eventually m] with q e hq
  rw [e (h.good.scri_mark straight (sky_ne hq))]
  congr 2
  simpa [Bridge.unmark, straight, aim] using! h.good.unmark_mark sweep_straight hq

lemma crossmark {T L : Tilt} (hM : 0 < M) (hf : fill.Good r a)
    (ht : Tuned B M ε a fill b.past.χ R G U) (hvU : b.v ∈ U)
    (sw : Sweep T L) (straighten : T =ᶠ[𝓝 b.v] straight) :
    Crossmark b (a ∘ old M) (B.mark T) := by
  have hl : LeftInvOn (B.unmark T) (B.mark T) cyl := fun _ hp => ht.good.unmark_mark sw hp
  refine ⟨hf.valid.parametrizes.zoom hM,
    ⟨fun _ hp => ht.good.scri_mark T (sky_ne hp), hl.injOn, fun _ hz =>
      ⟨_, ht.good.cyl_unmark T (lt_of_eq_of_lt hz zero_lt_two), ht.good.mark_unmark sw hz⟩⟩,
    fun _ hp => ht.good.cd_mark sw (sky_ne hp),
    ⟨_, hl, fun _ hz => ht.good.cd_unmark sw (lt_of_eq_of_lt hz zero_lt_two)⟩, ?_⟩
  intro p hp hv
  have he := ht.good.mark_agree sw (sky_ne hp) sweep_straight (hv.symm ▸ straighten)
  rw [he.eq_of_nhds] at hv
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, ht.seam_marked hp (hv.symm ▸ hvU)]
    with q he e
  rw [Function.comp_apply, Function.comp_apply, he, e]

public lemma reads [News.Insignia.API] {T L : Tilt} {h : Hearth}
    {σ n : News} {G : V 4 → Mat 4 4}
    (hM : 0 < h.M) (hf : fill.Good h.r a)
    (hg : h.f.g = fill.g) (ho : h.f.Ω = fill.Ω)
    (ht : Tuned B h.M h.ε a fill h.b.past.χ R h.f.a U) (hv : h.b.v ∈ U)
    (sw : Sweep T L)
    (straighten : T =ᶠ[𝓝 h.b.v] straight)
    (smooth : σ.Smooth)
    (news : News.Primitive σ n)
    (early : ∀ p ∈ cyl, B.mark T p 0 ≤ h.b.v →
      σ p = News.zoomShear h.M fill.shear p)
    (late : ∀ p ∈ cyl, h.b.v ≤ B.mark T p 0 →
      News.Insignia G B.scale (B.mark T) σ p) :
    h.Reads G n := by
  refine ⟨_, _, _, crossmark hM hf ht hv sw straighten, news, ?_, ?_⟩
  · intro p hp he
    have hp' : old h.M p ∈ cyl := News.old_mem.mpr hp
    have hz := (hf.valid.parametrizes.bij.mapsTo hp').1
    obtain ⟨m, c⟩ := face_regular hf hz
    have e : h.oldΩ = fun q => fill.Ω q / h.M := by rw [← ho]; rfl
    rw [hg, e]
    exact ((past hf hp').zoom hM hp (m.of_le (by decide)) (c.of_le (by decide))
      (hf.valid.zero _ hz) ((hf.valid.parametrizes.cd _ hp').of_le (by decide))).value
        (smooth.angular _ hp) (early _ hp he).symm
  · have e : B.R = h.R := ht.scale
    rw [← e]
    exact late

/-! ## The geometric matching alone pins down the shear -/

lemma closure_side {s : Set (V 4)} (hW : W p = 0)
    (h : ∀ᶠ q in 𝓝 p, 0 ≤ W q → q ∈ s) :
    p ∈ closure (interior s) := by
  have hn := rad_N (hW.trans_lt zero_lt_two)
  have hc := (ap_hasDerivAt (p 0) zero_lt_two hn).continuousAt
  have ht : Tendsto (fun w => ap (p 0) w (N p)) (𝓝[>] 0) (𝓝 p) := by
    have e : ap (p 0) 0 (N p) = p := by rw [← hW, ap_WN]
    simpa only [e] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi _))
  apply mem_closure_of_tendsto ht
  filter_upwards [ht.eventually h.eventually_nhds, Ioo_mem_nhdsGT zero_lt_two] with w hw hw'
  have pos := (W_ap (p 0) hw'.2 hn).symm ▸ hw'.1
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hw, (isOpen_lt continuous_const continuous_W).mem_nhds pos] with z hz hz'
    using hz (le_of_lt hz')

open NullInfinity.Radiation.Frames in
public lemma scale_fderiv {X : V 4 → V 4} {R : V 4 → ℝ}
    (hW : W p = 0) (hf : fill.Good r a) (hs : X p ∈ scri)
    (cX : ContDiffAt ℝ ∞ X p) (cR : ContDiffAt ℝ ∞ R p)
    (h : ∀ᶠ q in 𝓝[Collar.side] p, R q * fill.Ω (X q) = W q)
    (ξ) :
    fderiv ℝ W p ξ = R p * fderiv ℝ fill.Ω (X p) (fderiv ℝ X p ξ) := by
  have cΩ := (face_regular hf hs).2
  have e : fderiv ℝ (R * (fill.Ω ∘ X)) p = fderiv ℝ W p :=
    Collar.side_deriv hW.ge ((cR.mul (cΩ.comp p cX)).differentiableAt infinity)
      ((cd_W (hW.trans_lt zero_lt_two)).differentiableAt infinity) h
  have d := cΩ.differentiableAt infinity
  have dX := cX.differentiableAt infinity
  rw [← e, fderiv_mul (cR.differentiableAt infinity) (d.comp p dX), Function.comp_apply,
    show fill.Ω (X p) = 0 from hf.valid.zero _ hs, zero_smul, add_zero, fderiv_comp p d dX]
  rfl

public lemma insignia [News.Insignia.API] (ht : Tuned B M ε a fill Y R G U)
    (hM : 0 < M) (he : 0 < ε) (hf : fill.Good r a) (hp : p ∈ cyl)
    (hU : B.mark straight p 0 ∈ U) :
    News.Insignia G B.scale (B.mark straight) (News.zoomShear M fill.shear) p := by
  have hz := ht.good.cd_mark sweep_straight (sky_ne hp)
  have hW := ht.good.scri_mark straight (sky_ne hp)
  have hp' : old M p ∈ cyl := News.old_mem.mpr hp
  obtain ⟨m, c⟩ := face_regular hf (hf.valid.parametrizes.bij.mapsTo hp').1
  have hs := ht.seam_marked hp hU
  obtain ⟨hreg, hi⟩ := (ht.seam hU hW).1
  have l := hi.self_of_nhdsWithin hW.ge
  obtain ⟨cχ, cR⟩ := (l.sm hW).self_of_nhds
  have pos := l.pos
  refine (News.Insignia.gauge (a := fun q => (ε * R q)⁻¹)
    hM hp hreg (m.of_le (by decide))
    ((Kerr.contDiffAt_x (hW.trans_lt zero_lt_two)).div_const B.R)
    (c.of_le (by decide)) (hz.of_le (by decide))
    ((hf.valid.parametrizes.cd _ hp').of_le (by decide))
    (cχ.of_le (by decide)) l.det
    (((contDiffAt_const.mul cR).inv (mul_pos he pos).ne').of_le (by decide))
    (inv_pos.mpr (mul_pos he pos))
    (by simp [hW]) ?_ hs ((hf.smooth_shear.zoomShear hM).angular _ hp)
    (hf.smooth_shear.angular _ hp') rfl).mpr (past hf hp')
  apply closure_side hW
  filter_upwards [eventually_nhdsWithin_iff.mp hi] with q hq hw
  have e := hq hw
  have pos := e.pos
  constructor
  · rw [e.metric, inv_pow, inv_smul_smul₀ (by positivity)]
  · change _ = _ * (W q / B.R)
    rw [← show R q * fill.Ω (Y q) = W q from e.scale, ht.scale]
    field_simp

/-! ## Building a bridge in the ideal solution

Use the static AP metric at the remote end of scri. Its cuts give
a second round marking, defined there. At this stage we work purely
in old units, so the AP unit is `1/ε`. -/

open NullInfinity.Radiation.Frames

/-- The end marking, in AP coordinates. -/
def D (ε : ℝ) (p : V 4) := ap (-ε * p 0) 0 (sp p)

lemma cdD (ε : ℝ) : ContDiff ℝ ∞ (D ε) :=
  cd_ap.comp ((contDiff_const.mul (contDiff_apply _ _ 0)).prodMk
    (contDiff_const.prodMk contDiff_sp))

lemma D_cross (hp : p ∈ cyl) {g : V 4 → Mat 4 4}
    (hg : Ideal.SchwarzAt ε g (D ε p)) :
    (∀ ξ, bil (g (D ε p)) (pd 0 (D ε) p) ξ = ε * fderiv ℝ W (D ε p) ξ) ∧
    (∀ i j, bil (g (D ε p)) (da i (D ε) p) (da j (D ε) p) = q p i j) := by
  have hd := ((cdD ε).contDiffAt (x := p)).differentiableAt infinity
  have hW : W (D ε p) = 0 := W_ap _ zero_lt_two hp
  have lt := hW.trans_lt zero_lt_two
  have ew : W ∘ D ε =ᶠ[𝓝[cyl] p] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy using W_ap _ zero_lt_two hy
  have en : N ∘ D ε =ᶠ[𝓝[cyl] p] sp := by
    filter_upwards [self_mem_nhdsWithin] with y hy using N_ap _ zero_lt_two hy
  have dw := (cd_W lt).differentiableAt infinity
  have dn := (cd_N lt).differentiableAt infinity
  have dc : DifferentiableAt ℝ _ _ := differentiableAt_const (0 : ℝ) (x := p)
  have ds := differentiable_sp p
  constructor
  · intro ξ
    have hw := pd0_congr hp ew (dw.comp p hd) dc
    have hn := pd0_congr hp en (dn.comp p hd) ds
    rw [pd_comp dw hd, pd_const] at hw
    rw [pd_comp dn hd, pd0_sp] at hn
    have ht : pd 0 (D ε) p 0 = -ε := by
      rw [← pd_apply hd]
      change pd 0 (fun x => -ε * x 0) p = _
      rw [pd_const_mul, pd_proj, ite_eq_left rfl, mul_one]
    rw [hg, hW, ht, hw, hn, zero_dotProduct]
    ring
  · have hw i : fderiv ℝ W (D ε p) (da i (D ε) p) = 0 := by
      have h := da_congr hp ew (dw.comp p hd) dc i
      rw [da, fderiv_comp p dw hd, da, fderiv_fun_const] at h
      exact h
    have hn i : fderiv ℝ N (D ε p) (da i (D ε) p) = da i sp p := by
      have h := da_congr hp en (dn.comp p hd) ds i
      rw [da, fderiv_comp p dn hd] at h
      exact h
    intro i j
    have e : da i sp p ⬝ᵥ da j sp p = q p i j := by
      rw [← q_mul hp i j]
      exact Finset.sum_congr rfl fun k _ => by rw [da_sp, da_sp, q_symm p k i]
    simp [hg _ _, hW, hw, hn, e]

variable {t : ℝ}

lemma weak (he : 0 < ε) (hf : fill.Good r a)
    (hg : g.g = fill.g) (ho : g.Ω = fill.Ω)
    (tail : Ideal.Tail ε t b g)
    (hp : p ∈ cyl) (ht : t < -ε * p 0) :
    WeakAt fill.g fill.Ω (b.past.χ ∘ D ε) (fun q => ε * g.R (D ε q)) p := by
  let z := D ε p
  have hW : W z = 0 := W_ap _ zero_lt_two hp
  have hs := tail.scri ht hW
  have e := tail.beam (fill := fill) hg ho ht hW
  have l := e.self_of_nhds.link hW.ge
  have hpos := mul_pos he l.pos
  obtain ⟨cross, cut⟩ := D_cross hp e.self_of_nhds.static
  have hc : ContDiffAt ℝ ∞ b.past.χ z := l.chart
  let A := fderiv ℝ b.past.χ z
  have hc' := hc.differentiableAt infinity
  have dW : ∀ ξ, fderiv ℝ W z ξ = g.R z * fderiv ℝ fill.Ω (b.past.χ z) (A ξ) := by
    apply scale_fderiv hW hf hs hc l.factor
    exact eventually_nhdsWithin_iff.mpr (e.mono fun _ h w => (h.link w).scale)
  have pb ξ η : bil (g.a z) ξ η =
      (ε * g.R z) ^ 2 * bil (fill.g (b.past.χ z)) (A ξ) (A η) := by
    rw [l.metric, smul_bil, Coord.pullback, bil_pull, jacmat_mulVec, jacmat_mulVec]
  have dD := (cdD ε).contDiffAt (x := p)
  have dD' := dD.differentiableAt infinity
  refine ⟨⟨hs, ?_⟩, hc.comp p dD, hpos, ?_, ?_⟩
  · intro (e : b.past.χ z = 0)
    have crit : fderiv ℝ fill.Ω (b.past.χ z) = 0 := e.symm ▸ hf.valid.critical
    have wh : fderiv ℝ W z (inward z) = 1 := Collar.x_depthVec (hW.trans_lt zero_lt_two)
    rw [dW, crit, zero_apply, mul_zero] at wh
    exact zero_ne_one wh
  · intro i j
    rw [da, da, fderiv_comp p hc' dD', ← cut]
    exact (pb _ _).symm
  · have surj : Function.Surjective A := by
      intro v
      refine ⟨(jacmat b.past.χ z)⁻¹ *ᵥ v, ?_⟩
      unfold A
      rw [← jacmat_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr l.det), Matrix.one_mulVec]
    intro ξ
    obtain ⟨ξ, rfl⟩ := surj ξ
    have h := cross ξ
    rw [dW ξ, pb] at h
    rw [pd_comp hc' dD']
    apply mul_left_cancel₀ hpos.ne'
    rw [← mul_assoc, ← sq]
    rw [← mul_assoc ε (g.R z)] at h
    exact h.symm

def bridge (M ε : ℝ) (l : NullInfinity.Radiation.Frames.Label) : Bridge :=
  ⟨M / ε, l.ψ, l.b, fun n => M * l.c n⟩

lemma bridge_good (hM : 0 < M) (he : 0 < ε) {l : NullInfinity.Radiation.Frames.Label} (hl : l.Conformal) :
    (bridge M ε l).Good := by
  refine ⟨div_pos hM he, l.sky_ψ, l.pos, l.cd_b, fun hn => contDiffAt_const.mul (l.cd_c hn), ?_⟩
  intro n hn
  have e : (bridge M ε l).jac n = (l.J n)ᵀ := by
    ext i j
    change (jacmat l.ψ n *ᵥ (fun k => AP.Scri.screen n k j)) i =
      da j (l.ψ ∘ sp) (tx 0 n) i
    have hψ : DifferentiableAt ℝ l.ψ (sp (tx 0 n)) := by
      rw [sp_tx]
      exact (l.cd_ψ hn).differentiableAt infinity
    rw [jacmat_mulVec, da, fderiv_comp _ hψ (differentiable_sp _), sp_tx,
      ContinuousLinearMap.comp_apply, ← da]
    have h := funext (da_sp (tx 0 n) j)
    rw [h, q, sp_tx]
    rfl
  rw [e, Matrix.transpose_transpose]
  have h := hl (p := tx 0 n) (tx_mem_cyl.mpr hn)
  rw [q, sp_tx] at h
  exact h

lemma calibrate (he : 0 < ε) (hf : fill.Good r a)
    (hg : g.g = fill.g) (ho : g.Ω = fill.Ω)
    (tail : Ideal.Tail ε t b g) :
    ∃ l : NullInfinity.Radiation.Frames.Label, l.Conformal ∧
      ∀ p ∈ cyl, t < -ε * p 0 → b.past.χ (D ε p) = a (l.map p) := by
  have eq {u : ℝ} : u ∈ Iio (-t / ε) ↔ t < -ε * u := by
    rw [mem_Iio, lt_div_iff₀ he]
    constructor <;> intro h <;> linarith
  have face : OnFace fill.g fill.Ω :=
    ⟨fun _ hz => (face_regular hf hz.1).1.isSymm,
      fun _ hz => (face_regular hf hz.1).2.differentiableAt infinity,
      fun _ hz => hf.valid.zero _ hz.1⟩
  obtain ⟨_, _, round, _⟩ := hf.frame
  obtain ⟨l, hl, match_eq⟩ := switchAPI.switch isOpen_Iio (convex_Iio _) nonempty_Iio
    face hf.valid.parametrizes round (fun p hp ht => weak he hf hg ho tail hp (eq.mp ht))
  exact ⟨l, hl, fun p hp hv => (match_eq p hp (eq.mpr hv)).1⟩

lemma from_label (hM : 0 < M) (he : 0 < ε)
    (hg : g.g = fill.g) (ho : g.Ω = fill.Ω)
    (tail : Ideal.Tail ε t b g)
    {l : NullInfinity.Radiation.Frames.Label} (hl : l.Conformal)
    (hz : ∀ p ∈ cyl, t < -ε * p 0 → b.past.χ (D ε p) = a (l.map p)) :
    Tuned (bridge M ε l) M ε a fill b.past.χ g.R g.a (Ioi t) := by
  refine ⟨bridge_good hM he hl, rfl, ?_⟩
  intro p ht hw
  have beam := tail.beam (fill := fill) hg ho ht hw
  constructor
  · exact ⟨beam.self_of_nhds.valid.metric.of_le (by decide), eventually_nhdsWithin_iff.mpr
      (beam.mono fun _ h w => (h.link w).mono bot_le)⟩
  · filter_upwards [(continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds ht)] with q hv hq
    let v := q 0
    let n := N q
    have hn := rad_N (hq.trans_lt zero_lt_two)
    have e : -ε * (-v / ε) = v := by field_simp
    have h := hz (tx (-v / ε) n) (tx_mem_cyl.mpr hn) (by rw [tx_zero, e]; exact hv)
    rw [D, tx_zero, e, sp_tx, l.map_tx] at h
    rw [show ap v 0 n = q from by rw [← hq]; exact ap_WN q] at h
    rw [h, Bridge.send, News.old_tx]
    congr 2
    change _ = (M * l.c n - M / ε * l.b n * v) / M
    field_simp
    ring

public theorem ideal [ReadAPI] [News.Insignia.API]
    [Cartan.GeometryAPI] [Cartan.YMAPI] [NP.G.GAPI] [FillsAPI]
    {A : Mat 4 4} (hA : Alt.Sphere.Frame A)
    (hM : 0 < M) (he : 0 < ε) (hr : r.Good)
    (hg : g.g = r.g0) (ho : g.Ω = r.Ω0)
    (tail : Ideal.Tail ε t b g) :
    ∃ (u : Fills) (B : Bridge), u.Good r ∧
      Tuned B M ε u.z u.center b.past.χ g.R g.a (Ioi t) ∧
      B.Balanced (News.zoomShear M u.center.shear) t ∧
      ∀ n ∈ News.sky, A *ᵥ Alt.Sphere.ray n = (B.ratio n)⁻¹ • Alt.Sphere.ray (B.turn n) := by
  obtain ⟨u₀, hu₀⟩ := FillsAPI.make hr
  obtain ⟨l₀, hl₀, hz⟩ := Tuned.calibrate he hu₀.center
    (hg.trans hu₀.centered.1.symm) (ho.trans hu₀.centered.2.symm) tail
  obtain ⟨u, l, hu, hl, acts, eq⟩ := Boost.prescribe hA hu₀ hl₀
  have hf := hu.center
  have ht := from_label (fill := u.center) hM he (hg.trans hu.centered.1.symm)
    (ho.trans hu.centered.2.symm) tail hl (fun p hp hv => (hz p hp hv).trans (eq hp).symm)
  refine ⟨u, _, hu, ht, ?_, acts⟩
  intro p hv hp
  have ins := ht.insignia hM he hf (ht.good.cyl_cast straight hp)
    (by rw [ht.good.mark_cast sweep_straight hp]; exact hv)
  have hw : W (event (here p)) = 0 := Kerr.x_polar _ zero_lt_two (rad_n hp)
  have c := tail.beam (fill := u.center) (hg.trans hu.centered.1.symm)
    (ho.trans hu.centered.2.symm) hv hw
  exact (ReadAPI.schwarz ε hp ht.good
    (c.self_of_nhds.valid.metric.of_le (by decide)) (c.mono fun _ h => h.static)
    ((hf.smooth_shear.zoomShear hM).angular _ (ht.good.cyl_cast straight hp))).mp ins

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Tuned
