module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.TransitProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Boat
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalExtractAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.SlabMono
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Corner
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkConv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsCut
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace.Constraints

/-!
# Establishing energy balance on the old incoming cut

A bridge calibrated on a quiet tail already has the needed inertial
normalization: its inhomogeneous shear term does not depend on cut time.

To compute the mass aspect on an actual old incoming cut, continue the affine
polar gauge backwards along past null infinity. For compact news the early part
is flat. Thus the integration constant for mass is just the correction determined
by the inhomogeneous shear term.

Close this property using stability under increments of the news. This avoids
needing to calculate limits in a single solution at the vertex for noncompact
news.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

-- In station units

@[expose] public def Filling.notice (f : Filling) (M : ℝ) : Notice :=
  ⟨News.zoom M f.f, News.zoomShear M f.shear⟩

public lemma Filling.Good.notice {f : Filling} {rig mark} (h : f.Good rig mark)
    {M : ℝ} (hM : 0 < M) : (f.notice M).Good :=
  ⟨h.smooth_news.zoom hM, h.smooth_shear.zoomShear hM, h.primitive.zoom hM⟩

open AP AP.Scri

namespace Balance

/-!
## Quiet tails
-/

variable {x : Notice}

lemma constant (hx : x.Good) {I : Set ℝ} (ho : IsOpen I) (hI : IsPreconnected I)
    (h : ∀ t ∈ I, ∀ N, x.f (tx t N) = 0)
    {N} (hN : N ∈ News.sky) {t u : ℝ} (ht : t ∈ I) (hu : u ∈ I) :
    x.σ (tx t N) = x.σ (tx u N) := by
  have hd (s) (hs : s ∈ I) : HasDerivAt (fun t => x.σ (tx t N)) 0 s := by
    have hp : tx s N ∈ NP.cyl := by simpa only [News.sky, NP.cyl, mem_ofPred, sp_tx] using hN
    have hz := (hx.primitive.2 _ hp).symm.trans (h s hs N)
    rw [← (smul_eq_zero.mp hz).resolve_left (by norm_num)]
    exact hasDerivAt_tx_left ((hx.shear.angular _ hp).cd.differentiableAt (by decide))
  exact ho.is_const_of_deriv_eq_zero hI
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht hu

lemma early (hx : x.Good) (hc : x.f.CompactTime) :
    ∃ T, ∀ t > T, ∀ N ∈ News.sky, x.σ (tx t N) = 0 := by
  obtain ⟨T, hT⟩ := hc
  refine ⟨T, fun t ht N hN => ?_⟩
  refine tendsto_nhds_unique ?_ (hx.primitive.1 N hN)
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop T).mono fun u hu =>
    constant hx isOpen_Ioi isPreconnected_Ioi
      (fun s hs N => hT _ ((show T < s from hs).le.trans (le_abs_self _))) hN ht hu)

variable {B : Bridge}

lemma cast (B : Bridge) (v : ℝ) (q : Q) :
    B.cast straight (v, q) = B.send v (n q) := by
  simp [Bridge.cast, tilt, straight, aim]

/-- If calibrated at the late end of a compact-time source, a bridge
has time-independent inhomogeneous shear. We use constancy of the
prescribed shear in a quiet tail and affinity of the Hessian expression;
there is no need for a classification of conformal maps. -/
public lemma inertial (hB : B.Good) (hx : x.Good) (hc : x.f.CompactTime)
    {a} (hb : B.Balanced x.σ a) : B.Inertial := by
  intro t q hq
  let N := n q
  have hN : N ∈ News.sky := rad_n hq
  have hR : 0 < B.R * B.ratio N := mul_pos hB.unit (hB.pos hN)
  obtain ⟨T, hT⟩ := hc
  let u := min (-T) (B.off N - B.R * B.ratio N * a)
  let f (s) := pack q (ahess (B.decode s) N)
  have he (s) (hs : s < u) :
      f s =
        pack q ((B.jac N)ᵀ * x.σ (tx s (B.turn N)) * B.jac N) / (B.R * B.ratio N : ℝ) := by
    let v := B.decode s N
    have hv : a < v := (lt_div_iff₀' hR).mpr (by linarith [(lt_min_iff.mp hs).2])
    have h := hb (v, q) hv hq
    have hv' : B.cast straight (v, q) = tx s (B.turn N) := by
      rw [cast, Bridge.send]
      exact congrArg (tx · (B.turn N)) (by
        show B.off N - B.R * B.ratio N * ((B.off N-s)/_) = s
        rw [mul_div_cancel₀ _ hR.ne', sub_sub_cancel])
    rw [Bridge.aimed, sub_eq_zero, Bridge.via, hv'] at h
    exact h.symm

  obtain ⟨r, hr⟩ := exists_lt (min u (u - t))
  have hr₀ := (lt_min_iff.mp hr).1
  have hr₁ := lt_sub_iff_add_lt.mp (lt_min_iff.mp hr).2
  have hstep : f (r+t) = f r := by
    rw [he _ hr₁, he _ hr₀, constant hx isOpen_Iio isPreconnected_Iio
      (fun s hs N => hT _ ((le_neg.mpr (show s < -T from hs).le).trans (neg_le_abs _)))
      (hB.diffeo.1 hN) (lt_min_iff.mp hr₁).1 (lt_min_iff.mp hr₀).1]
  have hd (s) : ContDiffAt ℝ 2 (B.decode s) N :=
    (((hB.cd_off hN).sub contDiffAt_const).div
      (contDiffAt_const.mul (hB.cd_ratio hN)) hR.ne').of_le (by decide)
  have hsub (s t) : f s - f t = pack q (ahess (B.decode s - B.decode t) N) := by
    rw [show _ = pack q _ from (pack_sub _ _ _).symm]
    congr 1
    ext i j
    exact (pds_sub (l := [i, j]) (hd s) (hd t)).symm
  rw [Bridge.baseShear, neg_neg]
  show f t = f 0
  have hdelta : B.decode t - B.decode 0 = B.decode (r+t) - B.decode r := by
    funext N
    simp only [Pi.sub_apply, Bridge.decode, ← sub_div]
    congr 1
    ring
  rw [← sub_eq_zero, hsub, hdelta, ← hsub, hstep, sub_self]

lemma early_frame (hB : B.Good) (hi : B.Inertial) (hx : x.Good) (hc : x.f.CompactTime)
    {q} (hq : q ≠ 0) :
    ∀ᶠ v in atBot, B.aimed x.σ straight =ᶠ[𝓝 (v, q)] (fun p => B.baseShear p.2) := by
  obtain ⟨T, hT⟩ := early hx hc
  filter_upwards [eventually_lt_atBot (B.decode T (n q))] with v hv
  have h : T < B.cast straight (v, q) 0 := by
    rw [cast]
    show T < B.off (n q) - B.R * B.ratio (n q) * v
    exact lt_sub_comm.mp ((lt_div_iff₀' (mul_pos hB.unit (hB.pos (rad_n hq)))).mp hv)
  have cont := (hB.cd_cast sweep_straight (q := (v, q)) hq).continuousAt
  filter_upwards [(continuousAt_pi.mp cont 0).eventually (lt_mem_nhds h),
    continuousAt_snd.eventually_ne hq] with ⟨w, y⟩ hw hy
  rw [cast] at hw
  change T < B.off (n y) - B.R * B.ratio (n y) * w at hw
  rw [Bridge.aimed, hi _ _ hy, Bridge.via, cast, Bridge.send,
    hT _ hw _ (hB.diffeo.1 (rad_n hy)), mul_zero, zero_mul, pack_zero,
    zero_div, sub_neg_eq_add, zero_add]

open Board

variable [PhysicalAPI] [CurvatureAPI] [ExtractAPI]

/-!
## Mass law along each generator, in the frame of the cut

We extract at every scri point. Near the cut the old ribbon fields
coincide with this extraction: it suffices that the metrics agree
within the depth-positive side.
-/

variable [ReadAPI]

lemma ancient {c : Cartan.Cap} {b} {a}
    (hB : B.Good) (hi : B.Inertial) (hx : x.Good) (hpulse : x.f.CompactTime)
    (hc : Shore c univ)
    (hσ : ∀ p ∈ NP.cyl, News.Insignia c.g B.scale (B.mark straight) x.σ p)
    (hz : ∀ N, rad N = 1 → ∀ᶠ v in atBot, c.d (ap v 0 N) = 0)
    (hb : ∀ q, q ≠ 0 → b q = bill c a q) :
    B.Ancient x a b := by
  have he {p : Sky} (hp : p.2 ≠ 0) : signal c p = B.aimed x.σ straight p :=
    (hc (mem_univ _) hp).anchor hB hx.shear (fun _ h _ => hσ _ h)
  intro q hq
  let paid := pay 1 level (signal c) a (bill c a)
  refine ⟨fun v => (paid (v, q)).mass, ?_, ?_, ?_⟩
  · -- In the early flat part this mass equals the offset.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz _ (rad_n hq), early_frame hB hi hx hpulse hq] with v hz hv
    let p := (v, q)
    let S : Beam := fun y => B.baseShear y.2
    have hs : signal c =ᶠ[𝓝 p] S :=
      (show signal c =ᶠ[𝓝 p] _ from
        (continuousAt_snd.eventually_ne hq).mono fun _ h => he h).trans hv
    have hdot : dot level S p = 0 := by simp [dot_level, dvS, S]
    have hem : u c (here p) = emit 1 level S p (paid p) := by
      rw [← Trace.emit_congr _ EventuallyEq.rfl hs]
      exact hc.trace (a := a) (subset_univ _) hq (fun _ _ => rfl)
    have hz' : (u c (here p)).ψ = 0 := zero_extract hz
    show B.baseMass q = (paid p).mass
    rw [← unemit_emit 1 level S p (paid p), ← hem]
    change _ = ((u c (here p)).ψ 2 - _).re
    rw [hz', Pi.zero_apply, zero_sub, weyl2, hdot]
    simp only [map_zero, mul_zero, sub_zero, Complex.ofReal_zero, add_zero,
      Complex.ofReal_one, one_pow, one_mul, Complex.neg_re, Complex.conj_re]
    rfl
  · intro v _
    have hdot : dot level (signal c) (v, q) = dot level (B.aimed x.σ straight) (v, q) :=
      congrArg (fun f => deriv f v / _) (funext (fun t => he (p := (t, q)) hq))
    have hl := Trace.sound 1 (a := a) (p := (v, q))
      (hc.live.mono (subset_univ _)) (hc.cash (mem_univ a)) hq
    have hd : ContDiffAt ℝ ∞ (fun v => (paid (v, q)).mass) v :=
      (show ContDiffAt ℝ ∞ (fun v => paid (v, q)) v from
        hl.cdPay.comp v (contDiffAt_id.prodMk contDiffAt_const)).fst
    rw [flux, ← hdot, ← flux, ← hl.laws.mass]
    exact (hd.differentiableAt (by decide)).hasDerivAt
  · simp only [paid, pay_self, hb _ hq]

public theorem compact [ConformalAPI] [NP.UAPI] [Seeley.Theory] [News.Insignia.API]
    {j k : ℕ} {rig : NP.Rig} (hg : rig.Good)
    {row : ADS.Star.Row} (hm : 0 < row.mass)
    {f : Filling} {z} (hf : f.Good rig z)
    {b : Sol} {ε a r : ℝ} (hs : b.Good j row ε rig f)
    {i} (hb : Boarded k ε a r b i)
    (ht : b.Rigged B row.mass ε z f (Embark.band a r)) (hi : B.Inertial)
    (hpulse : (News.zoom row.mass f.f).CompactTime) :
    B.Ancient (f.notice row.mass) a i.bill := by
  have hmem := Embark.band_mem (a := a) hb.embark.width.le
  have h := hpulse.zoom (inv_pos.mpr hm)
  rw [News.zoom_mul, inv_mul_cancel₀ hm.ne', News.zoom_one] at h
  obtain ⟨c, hc, hσ, hg', hz⟩ := transit hg hm hf hs ht (by rw [hb.v]; exact hmem) h
  have hx := hf.notice hm
  have hshore : Board.Shore c univ := by
    intro q _ hq
    exact ⟨hq, (hc _ (x_event (p := here q) hq zero_lt_two)).mono fun _ h => h.mono (by decide)⟩
  refine Balance.ancient ht.good hi hx hpulse hshore hσ hz (fun q hq => ?_)
  -- The transit extraction agrees with the old extraction near this corner.
  have he : b.cap.g =ᶠ[𝓝[Collar.side] (event (here (a, q)))] c.g := by
    rw [← hb.v]
    exact EventuallyEq.symm (hg' _ (rad_n hq))
  have hy : ∀ᶠ y in 𝓝 (a, q), (b.embark ε i).u (here y) = Board.u c (here y) :=
    (hb.shore hmem hq).trace_unique (hshore (mem_univ _) hq) he
  have hs : (b.embark ε i).S =ᶠ[𝓝 (a, q)] Board.signal c :=
    hy.mono fun _ hy => congrArg (fun s : State => s.t 2) hy
  rw [Board.bill, ← hy.self_of_nhds, here, hb.embark.bottom hmem hq,
    broadcast_self, Trace.emit_congr _ EventuallyEq.rfl hs, unemit_emit]
  rfl

end Balance

public theorem Balance.closure [ADM.OffsetAPI]
    {B : Bridge} (hB : B.Good) (hi : B.Inertial) {b : Booking}
    (hx : b.x.Good) (hf : b.x.f.Schwartz) {a r : ℝ} (he : b.e.Good 42 a r)
    (approx : ∀ t : ℕ → News, Tendsto t atTop newsSmall →
      (∀ i, News.CompactTime (b.x.f + t i)) →
      ∃ r', ∃ u : ℕ → Booking, Embark.Conv 42 a (fun i => (u i).e) b.e ∧
        ∀ᶠ i in atTop,
          (u i).x.Good ∧ (u i).x.f = b.x.f + t i ∧
          (u i).e.Good 42 a r' ∧ B.Ancient (u i).x a (u i).e.inlet.bill) :
    B.Ancient b.x a b.e.inlet.bill := by
  have ho : News.OpenAtOrder 0 {f | f.Schwartz} :=
    ⟨fun _ => id, fun _ _ => ⟨1, zero_lt_one, fun _ h _ => h⟩⟩
  obtain ⟨f, hcp, hconv⟩ := ho.dense b.x.f hf
  have ht := tendsto_newsSmall.mpr
    ⟨Eventually.of_forall (fun i => News.Schwartz.sub (hcp i).1 hf), hconv⟩
  obtain ⟨r', u, he', hu⟩ := approx _ ht (fun i => by
    rw [add_sub_cancel]
    exact (hcp i).2)
  refine ADM.OffsetAPI.limit hB hi (y := fun i => (u i).x)
    (c := fun i => (u i).e.inlet.bill) hx hf (ht.congr' ?_) ?_
    (hu.mono fun _ h => ⟨h.1, h.2.2.2⟩)
  · filter_upwards [hu] with i hi
    rw [hi.2.1, add_sub_cancel]
  · intro q hq
    exact continuousAt_fst.tendsto.comp ((he'.bill he (hu.mono fun _ h => h.2.2.1)
      (l := 0) (by decide) hq).tendsto_apply tendsto_const_nhds)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
