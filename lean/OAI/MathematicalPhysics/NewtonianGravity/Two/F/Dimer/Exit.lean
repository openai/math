module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Goals

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Ribbon
import OAI.MathematicalPhysics.NewtonianGravity.Two.Path
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Exiting the ribbon

Fix a (standard) passage from center zero to within the ball, at zero
exterior bindings. Over the final ribbon the last wind sweeps phase
and hence one can match this passage to its output. This gives access from
the disk to a crossing, as required for a wet token.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Metric Set Filter Triple
open scoped ContDiff Real Topology

/-! ## The last passage -/

abbrev Label := ℝ × Dock

structure Exit where
  patch : Set Label
  ask : Label → ℝ
  dst : Label → Dock
  fee : Label → Pair

namespace Exit

def src (E : Exit) (p : Label) : Dock := (p.2.1, p.2.2.1, E.ask p)

structure Valid (E : Exit) (T : Setup) : Prop where
  isOpen : IsOpen E.patch
  mem : (1, 0) ∈ E.patch
  ask {p} : p ∈ E.patch → ContDiffAt ℝ ∞ E.ask p
  dst {p} : p ∈ E.patch → ContinuousAt E.dst p
  fee {p} : p ∈ E.patch → ContinuousAt E.fee p
  hit {p} : p ∈ E.patch → p.2.1.2 = 0 →
    Sail T p.1 .past .future (E.src p) (E.dst p) (E.fee p) ∧
    ‖(E.dst p).1‖ < T.r ∧ (E.dst p).1.2 = 0 ∧ (E.dst p).2.1 = p.2.2.2

variable {T : Setup}

theorem obtain_realization (hT : T.Good) (steer : Frame.CanSteer T) :
    ∃ F : ℝ → Cross 3, T.Realizes F (𝓝 (1, 0)) ∧ ‖(F 1 0).1.1‖ < T.r := by
  let p : Frm := (0, .id ℝ _, .id ℝ _)
  have hp : p ∈ Frm.ballSet T.r ‖p.2‖ :=
    ⟨⟨by simp [p, ContinuousLinearMap.det], by simp [p, ContinuousLinearMap.det]⟩,
      by simpa [p] using hT.r_pos.le, le_rfl⟩
  obtain ⟨_, hs, h⟩ := steer
  obtain ⟨L, hL, hpos, herr⟩ := ((h 1 ‖p.2‖ 1 one_pos).and ((eventually_gt_atTop 0).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hT.r_pos)))).exists
  obtain ⟨F, hF⟩ := hL 1 (mem_of_mem_nhds hs) p hp p hp
  refine ⟨F, hF.realizes.mono (nhds_le_nhdsSet (mem_closedBall_self (by positivity))), ?_⟩
  have hd : dist (F 1 0).1.1 0 < T.r :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left ..) (hF.error.trans_lt herr)
  rwa [dist_zero_right] at hd

theorem obtain_exit (hT : T.Good) (steer : Frame.CanSteer T) :
    ∃ E : Exit, E.Valid T := by
  obtain ⟨F, hf, h0⟩ := obtain_realization hT steer
  have hlt := hf.smooth.self_of_nhds.continuousAt.fst.fst.norm.eventually (gt_mem_nhds h0)
  obtain ⟨fee, hfee⟩ := hf.path.fees
  simp only [portScale, one_smul, Prod.mk.eta] at hfee
  obtain ⟨patch, sub, hopen, hmem⟩ := _root_.mem_nhds_iff.mp ((hf.smooth.and hfee).and hlt)
  refine ⟨⟨patch, fun p => (F p.1 p.2).2.1, fun p => (F p.1).dst p.2, fee⟩,
    hopen, hmem, fun hp => (sub hp).1.1.snd.fst, ?_, fun hp => (sub hp).1.2.1, ?_⟩
  · intro p hp
    have hc := (sub hp).1.1.continuousAt
    exact hc.fst.prodMk (continuousAt_id.snd.snd.snd.prodMk hc.snd.snd)
  · intro p hp he
    obtain ⟨⟨-, -, h⟩, hlt⟩ := sub hp
    have hn := h.planar_iff.mp he
    refine ⟨⟨h.left, h.right, h.hop, h.time⟩, ?_, hn, rfl⟩
    change ‖((F p.1).dst p.2).1‖ < _
    rw [Prod.norm_def, hn, norm_zero]
    exact max_lt hlt hT.r_pos

/-! ## Matching the phase -/

theorem multiple {a b : ℝ} (h : 2 * π < b - a) :
    ∃ n : ℤ, 2 * π * n ∈ Ioo a b := by
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ioc (show 0 < 2 * π by positivity) 0 a
  obtain ⟨h1, h2⟩ := hm
  simp only [zsmul_eq_mul] at h1 h2
  refine ⟨-m, ?_⟩
  rw [Int.cast_neg]
  constructor <;> linarith

theorem match_scalar {f : Pair → ℝ} {l r : ℝ}
    (lr : l ≤ r) (hf : ∀ t ∈ Icc l r, ContDiffAt ℝ 1 f (0, t))
    (reg : ∀ t ∈ Icc l r, deriv (fun t => f (0, t)) t ≠ 0)
    (spread : 2 * π < |f (0, r) - f (0, l)|) :
    ∃ (n : ℤ) (g : ℝ → ℝ), ContDiffAt ℝ 1 g 0 ∧
      ∀ᶠ s in 𝓝 0, g s ∈ Icc l r ∧ f (s, g s) = 2 * π * n := by
  have hc : ContinuousOn (fun t => f (0, t)) (Icc l r) :=
    fun t ht => ((hf t ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
      |>.continuousWithinAt
  obtain ⟨n, x, hx, hval⟩ : ∃ n : ℤ, 2 * π * n ∈ (fun t => f (0, t)) '' Ioo l r := by
    rcases lt_abs.mp spread with h|h
    · obtain ⟨n, hn⟩ := multiple h
      exact ⟨n, intermediate_value_Ioo lr hc hn⟩
    · obtain ⟨n, hn⟩ := multiple (show 2 * π < f (0, l) - f (0, r) by linarith)
      exact ⟨n, intermediate_value_Ioo' lr hc hn⟩
  have h := hf x (Ioo_subset_Icc_self hx)
  let L := fderiv ℝ f (0, x) ∘L .inr ℝ ℝ ℝ
  have hd : HasDerivAt (fun t => f (0, t)) (L 1) x :=
    (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_id x))
  have hinv : L.IsInvertible := by
    have hne : L 1 ≠ 0 := hd.deriv ▸ reg x (Ioo_subset_Icc_self hx)
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hne), ?_⟩
    ext
    simp
  let g := h.implicitFunction one_ne_zero hinv
  have hg : ContDiffAt ℝ 1 g 0 := h.contDiffAt_implicitFunction one_ne_zero hinv
  have ht : Tendsto g (𝓝 0) (𝓝 x) := by
    have : g 0 = x := h.implicitFunction_apply_self ..
    exact this ▸ hg.continuousAt
  refine ⟨n, g, hg, ?_⟩
  filter_upwards [ht (Icc_mem_nhds hx.1 hx.2),
    h.eventually_apply_implicitFunction one_ne_zero hinv]
  exact fun _ ha hb => ⟨ha, hb.trans hval⟩

def tag (u : ℝ) (y : Dock) (s : ℝ) : Label :=
  (u, y.1, y.2.1, s)

def phase (E : Exit) (u s : ℝ) (y : Dock) :=
  y.2.2 - E.ask (tag u y s)

variable {E : Exit} {u : ℝ}

/-- Can sail to the outlet when phases match. -/
theorem exit_on_match (hT : T.Good) (h : E.Valid T) {y s}
    (hy : OpenDock T u y) (hp : tag u y s ∈ E.patch) (hn : y.1.2 = 0)
    {n : ℤ} (hm : E.phase u s y = 2 * π * n) :
    let z := E.dst (tag u y s)
    Sail T u .past .future y z (E.fee (tag u y s)) ∧
      ‖z.1‖ < T.r ∧ z.1.2 = 0 ∧ z.2.1 = s := by
  obtain ⟨⟨hs, hz, hf⟩, hgoal⟩ := h.hit hp hn
  refine ⟨⟨hy, hz, ?_⟩, hgoal⟩
  have eq : moor T u .past y = moor T u .past (E.src (tag u y s)) := by
    have hp' := hT.seam.periodic hs .past n
    unfold phase at hm
    rwa [← hm, add_sub_cancel] at hp'
  rw [eq]
  exact hf

theorem crosses {b : Bool} {x : ℝ → RPt 3} {z : ℝ → Dock} {fee : ℝ → Pair}
    (hz : ContinuousAt z 0) (hf : ContinuousAt fee 0)
    (h : ∀ᶠ s in 𝓝 0,
      Receipt T u b (x s) .future (z s) (fee s) ∧ OpenDock T u (z s) ∧
      ‖(z s).1‖ < T.r ∧ (z s).1.2 = 0 ∧ (z s).2.1 = s) :
    T.Crosses u b x := by
  cases b with
  | false =>
    refine ⟨z, fee, hz, hf, h.mono ?_⟩
    rintro s ⟨⟨ha, ht⟩, ho, hr, hn, hs⟩
    exact ⟨ho, hr, hn, hs, ht, ha⟩
  | true =>
    refine ⟨fun s => backDock (z s), fee, backDock.continuous.continuousAt.comp hz, hf, h.mono ?_⟩
    rintro s ⟨⟨ha, ht⟩, ho, hr, hn, hs⟩
    refine ⟨ho.back, ?_, ?_, hs, ht, ha⟩
    · simp only [backDock_apply]
      rw [Prod.norm_def, Prod.norm_def, Prod.norm_def] at hr ⊢
      simpa using hr
    · simp [backDock_apply, hn]

def Arrive (T : Setup) (b : Bool) (u : ℝ) (p : Plate) (e : Disk) : Prop :=
  ∃ k : ℝ → Rn 2, ContDiffAt ℝ 1 k 0 ∧ k 0 ∈ ball 0 p.t.δ ∧
    (∀ᶠ s in 𝓝 0, Plate.target b p (e (k s)) ∈ p.t.cut) ∧
    T.Crosses u b (fun s => Plate.here T b u p (e (k s)))

def gap (E : Exit) (u : ℝ) (last : State → Dock) (x : State) :=
  E.phase u 0 (last x)

theorem arrive {b : Bool} {p : Plate} {e : Disk} {l r : ℝ} {g : Curve}
    {cast last : State → Dock} {fee : State → Pair}
    (hT : T.Good) (h : E.Valid T) (lr : l ≤ r) (c : Carries T b u p e cast l r g)
    (hfinal : ∀ t ∈ Icc l r,
      Sail T u .past .past (cast (g t)) (last (g t)) (fee (g t)) ∧
      ContDiffAt ℝ 1 last (g t) ∧ ContinuousAt fee (g t) ∧
      tag u (last (g t)) 0 ∈ E.patch ∧ (last (g t)).1.2 = 0 ∧
      fderiv ℝ (E.gap u last) (g t) (deriv g t) ≠ 0)
    (spread : 2 * π < |E.gap u last (g r) - E.gap u last (g l)|) :
    Arrive T b u p e := by
  let f (p : Pair) := E.phase u p.1 (last (g p.2))
  have hf t (ht : t ∈ Icc l r) : ContDiffAt ℝ 1 f (0, t) := by
    obtain ⟨-, hl, -, hp, -⟩ := hfinal t ht
    have ha := (h.ask hp).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)
    unfold f phase tag
    cd [ha, hl, c.smooth t ht]
    rfl
  have reg t (ht : t ∈ Icc l r) : deriv (fun t => f (0, t)) t ≠ 0 := by
    have hn := (hfinal t ht).2.2.2.2.2
    have hd : DifferentiableAt ℝ (E.gap u last) (g t) := by
      by_contra hn'
      exact hn (by rw [fderiv_zero_of_not_differentiableAt hn']; rfl)
    have hg := (c.smooth t ht).differentiableAt one_ne_zero
    change deriv (E.gap u last ∘ g) t ≠ 0
    rwa [(hd.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).deriv]
  obtain ⟨n, w, hw, he⟩ := match_scalar lr hf reg spread
  obtain ⟨k, fee', hk⟩ := c.paid
  have h0 := he.self_of_nhds.1
  refine ⟨k ∘ w, (hk _ h0).1.comp 0 hw, (hk _ h0).2.1,
    he.mono (fun s hs => (hk _ hs.1).2.2.1), ?_⟩
  let q (s : ℝ) := tag u (last (g (w s))) s
  have wc := hw.continuousAt
  have gc := (c.smooth _ h0).continuousAt.comp wc
  obtain ⟨-, hl, hfee, hq0, -⟩ := hfinal _ h0
  have hq : ContinuousAt q 0 := by
    have lc := hl.continuousAt.comp (f := g ∘ w) gc
    exact continuousAt_const.prodMk (lc.fst.prodMk (lc.snd.fst.prodMk continuousAt_id))
  change q 0 ∈ E.patch at hq0
  apply crosses ((h.dst hq0).comp hq)
    ((((hk _ h0).2.2.2.1.comp wc).add (hfee.comp (f := g ∘ w) gc)).add ((h.fee hq0).comp hq))
  filter_upwards [he, hq (h.isOpen.mem_nhds hq0)]
  rintro s ⟨hs, hm⟩ hp
  obtain ⟨hsail, -, -, -, hn, -⟩ := hfinal _ hs
  obtain ⟨hz, hgoal⟩ := exit_on_match hT h hsail.2.1 hp hn hm
  exact ⟨((hk _ hs).2.2.2.2.trans hsail hT).trans hz hT, hz.2.1, hgoal⟩

end Exit

open Ul
open scoped Gauge Pair
local notation "std" => Ul.std

variable [World]

namespace Scene

/-- Input to exit, omitting the swept phase. -/
@[ultra] def tag (S : Scene) (y : Ul Dock) : Ul Label :=
  pair S.t.u (pair y.fst (pair y.snd.fst 0))

structure Ending where
  exit : Exit
  last : Ul (State → Dock)
  fee : Ul (State → Pair)
  amp : Ul ℝ

structure Reached (S : Scene) (P : Ending) (z : Ul State) : Prop where
  sail : Sails S.T S.t.u .past .past (S.send true z) (P.last z) (P.fee z)
  smooth : COne P.last z
  fee : std (ContinuousAt (X := State) (Y := Pair)) P.fee z
  normal : (P.last z).fst.snd = 0
  near : un (S.tag (P.last z) - std ((1, 0) : Label)) ≺⟦⊥⟧ 1
  sweep : (P.last z).snd.snd - P.amp * S.topRatio z ^ (12:ℕ)
    ≼⟦S.g⟧ P.amp * S.s 0.001

structure Final (S : Scene) (P : Ending) : Prop extends S.Valid where
  exit : P.exit.Valid S.T
  amp : P.amp ≍⟦S.g⟧ S.s peakPhase
  reached {z} : S.Summit z → S.Reached P z
  plot {z : Ul ℝ → Ul State} : Moderate S.s z 0 →
    (∀ t, un (t-0) ≺⟦S.g⟧ 1 → S.Summit (z t)) →
    Moderate S.s (fun t => P.last (z t)) 0

variable {S : Scene} {z : Ul State}

theorem Valid.summit_bound (h : S.Valid) (hz : S.Summit z) :
    un z ≼⟦S.g⟧ S.s (-6) := by
  have han : z.snd.fst ≼⟦S.g⟧ S.s (-peak) := by
    tide [h.small.tiny, hz.ratio] unfolding [topRatio]
  pgrade h.small [han, hz.Z, hz.P, hz.Q]

theorem tag_near {y} (h : S.Valid)
    (hy : un y.fst ≺⟦⊥⟧ 1) (hf : S.Fits S.long y.snd.fst) :
    un (S.tag ((S.gust S.long).f y) - std ((1, 0) : Label)) ≺⟦⊥⟧ 1 := by
  have hb : y.snd.fst ≺⟦⊥⟧ 1 := by tide [h.spool_long.tiny, hf.size]
  rw [show std ((1, 0) : Label) = pair 1 0 by transfer; rfl]
  pgrade [h.near_spin, hy, hb] unfolding [tag, gust]

/-- Compose the tail with the actual last wind. -/
theorem Valid.final (h : S.Valid)
    (steer : Frame.CanSteer S.T) (tail : TailSpec) :
    ∃ P, S.Final P := by
  obtain ⟨E, hE⟩ := Exit.obtain_exit h.setup steer
  obtain ⟨amp, a, c, hamp, ha, hout⟩ := tail S h
  obtain ⟨fee, hfee⟩ := ha.fare
  let cast := S.castOff true
  let w := S.gust S.long
  let b := a.trans w
  let last z := b.f (cast z)
  let cost z := fee (cast z) + S.windPayment (a.f (cast z))
  have hb := ha.safe.trans (h.safe_gust h.spool_long) h.small
  have hd z (hz : S.Summit z) :
      b.dom (cast z) ∧ S.Lookout amp z (a.f (cast z)) := by
    obtain ⟨_, ⟨ha, rfl⟩, hy⟩ := hout z hz
    exact ⟨⟨ha, hy.fits⟩, hy⟩
  have dif z (hz : S.Summit z) : UCont 1 cast z :=
    h.cast_diff true (h.summit_bound hz)
  have dif' z (hz : S.Summit z) : UCont 1 last z :=
    (hb.diff (hd z hz).1).comp (dif z hz)
  refine ⟨⟨E, pack last, pack cost, amp⟩, h, hE, hamp, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨had, hwd⟩, hy⟩ := hd z hz
    obtain ⟨sa, ca⟩ := hfee _ had
    obtain ⟨sw, cw⟩ := h.sail_gust h.spool_long hwd sa.2.1
    have cc : Cts cost z := (ca.add (cw.comp (ha.safe.diff had).cts)).comp (dif z hz).cts
    refine ⟨?_, COne.pack (dif' z hz), cc.cont, ?_, ?_, ?_⟩ <;>
      dsimp only <;> rw [(dif' z hz).internal.pack_apply]
    · rw [h.send_eq, cc.internal.pack_apply]
      exact sa.trans sw h.setup
    · simp only [last, b, Step.trans, w, gust, fst_pair]
      exact hy.normal
    · exact tag_near h hy.small hy.fits
    · exact hy.sweep
  · intro z hz hzm
    dsimp only
    rw [(dif' _ (hzm 0 (by tide []))).internal.app_pack]
    have hc : Moderate S.s (fun t => cast (z t)) 0 := by
      refine (h.safe_launch true).plot (p := fun t => pair (z t) 0) ?_ ?_
      · obtain ⟨c, hc⟩ := hz
        refine ⟨c, ?_⟩
        ujet [hc]
        tide []
      · intro t ht
        refine h.launch_dom true ?_
        pgrade h.small [h.summit_bound (hzm t ht)]
    exact hb.plot hc fun t ht => (hd _ (hzm t ht)).1

@[ultra] def gap (S : Scene) (P : Ending) : Ul (State → ℝ) :=
  std P.exit.gap S.t.u P.last

theorem gap_eq (S : Scene) (P : Ending) :
    (S.gap P).app = (fun z => (P.last z).snd.snd -
      std P.exit.ask (S.tag (P.last z))) := by
  funext z
  transfer
  rfl

namespace Final

variable {P : Ending} (h : S.Final P)
include h

theorem good_ask (hz : S.Summit z) :
    Good S.g ⊤ (std P.exit.ask) (S.tag (P.last z)) 1 :=
  ((Good.std (h.exit.ask h.exit.mem)).shift (h.reached hz).near).gauge bot_le

theorem diff_gap (hz : S.Summit z) :
    UCont 1 (S.gap P) z := by
  rw [gap_eq]
  unfold tag
  ujet [(h.reached hz).smooth.cont, h.good_ask hz]
  pgrade [] unfolding [tag]

theorem wave (hz : S.Summit z) :
    S.gap P z - P.amp * S.topRatio z ^ (12:ℕ) ≼⟦S.g⟧ P.amp * S.s 0.001 := by
  have he := (h.reached hz).sweep
  have ha := (h.good_ask hz).val
  rw [gap_eq]
  pgrade h.small [h.amp, he, ha]

theorem gap_plot {p : Ul ℝ → Ul State} (hp : Moderate S.s p 0)
    (hp' : ∀ t, un (t-0) ≺⟦S.g⟧ 1 → S.Summit (p t)) :
    Moderate S.s (fun t => S.gap P (p t)) 0 := by
  obtain ⟨c, hc⟩ := h.plot hp hp'
  have htag : Good S.g ⊤ (fun t => S.tag (P.last (p t))) 0 1 := by
    have hs : Moderate S.s (fun t => S.tag (P.last (p t))) 0 := by
      unfold tag
      refine ⟨min 0 c, ?_⟩
      ujet [hc]
      have h0 := h.small.le (min_le_left 0 c)
      have h1 := h.small.le (min_le_right 0 c)
      tide [h0, h1, h.spin_u]
    refine hs.one h.small ?_
    intro t ht
    tide [(h.reached (hp' t ht)).near]
  rw [gap_eq]
  refine Moderate.sub ⟨c, ?_⟩ ⟨0, ?_⟩
  · exact hc.snd.snd
  · ujet [htag, h.good_ask (hp' 0 (by tide []))]
    tide []

/-! ## Phase slope -/

variable {v : Ul State}

omit h in
theorem ratio_probe (z v : Ul State) (t : Ul ℝ) :
    S.topRatio (probe z v t) = S.topRatio z + t * S.topRatio v := by
  unfold topRatio
  transfer
  simp
  ring

theorem summit_probe (hz : S.Summit z) (hv : S.Summit v)
    {t} (ht : t ≺⟦S.g⟧ 1) :
    S.Summit (probe z v t) := by
  have hr : S.topRatio (probe z v t) ≍⟦S.g⟧ 1 := by
    rw [ratio_probe]
    tide [hz.ratio, hv.ratio, ht]
  refine ⟨hr, ?_, ?_, ?_⟩ <;>
    pgrade h.small [hz.Z, hz.P, hz.Q, hv.Z, hv.P, hv.Q, ht] unfolding [probe]

theorem slope_ne (hz : S.Summit z) (hv : S.Summit v) :
    ud (S.gap P) z v ≠ 0 := by
  have hp : Moderate S.s (probe z v) 0 := by
    refine ⟨-6, ?_⟩
    unfold probe
    ujet
    tide [h.summit_bound hz, h.summit_bound hv]
  let f t := S.gap P (probe z v t)
  have hf : Moderate S.s f 0 :=
    h.gap_plot hp fun t ht => h.summit_probe hz hv (by tide [ht])
  let g (t : Ul ℝ) := P.amp * (S.topRatio z + t * S.topRatio v) ^ (12:ℕ)
  have hg : Moderate S.s g 0 := by
    refine ⟨peakPhase, ?_⟩
    unfold g
    ujet
    grade h.small [hz.ratio, hv.ratio, h.amp]
  have he : un (ud (fun t => f t - g t) 0 1) ≼⟦S.g⟧ P.amp * S.s 0.001 := by
    refine (hf.sub hg).slope h.small 0 (by grade h.small [h.amp]) ?_
    intro t ht
    have e := h.wave (h.summit_probe hz hv ht)
    rw [ratio_probe] at e
    unfold f g
    tide [e]
  have dg : ud g 0 1 = P.amp * (12 * S.topRatio z ^ (11:ℕ) * S.topRatio v) := by
    unfold g
    udiff
    norm_num
  have cf : UCont 1 f 0 := by obtain ⟨_, a⟩ := hf; ujet [a]
  have cg : UCont 1 g 0 := by obtain ⟨_, a⟩ := hg; ujet [a]
  rw [ud_sub cf cg, dg, ud_probe (h.diff_gap hz)] at he
  tide [he, h.amp, hz.ratio, hv.ratio, h.small.tiny]

omit h in
theorem ratio_one :
    S.s peak * S.s (-peak) = 1 := by
  rw [← S.s.add, add_neg_cancel, S.s.zero]

theorem spread (hz : S.Summit z) (hv : S.Summit v)
    (lo : high z = S.s (-peak) / 2) (hi : high v = 2 * S.s (-peak)) :
    std (2 * π) < |S.gap P v - S.gap P z| := by
  have rz : S.topRatio z = 1 / 2 := by
    rw [topRatio, ← high_eq, lo, ← mul_div_assoc, ratio_one]
  have rv : S.topRatio v = 2 := by
    rw [topRatio, ← high_eq, hi, mul_left_comm, ratio_one, mul_one]
  have ez := h.wave hz
  have ev := h.wave hv
  rw [rz] at ez; rw [rv] at ev
  have size : S.gap P v - S.gap P z ≍⟦S.g⟧ S.s peakPhase := by
    grade h.small [ez, ev, h.amp]
  tide [size, h.small.tiny]

/-! ## Final ribbon -/

omit h in
theorem summit_of_deep
    {l : Ul ℝ} (hl : 0 < l) (hl' : l ≍⟦S.g⟧ S.s (-peak))
    (d : std Deep l v) {m} (hm : m * high v ≍⟦S.g⟧ S.s (-peak)) :
    S.Summit (m • v) := by
  obtain ⟨hc, hZ, hQ⟩ :
      std cone v ∧
      v.fst.fst ^ (2:ℕ) * l ≤ 64 * high v ^ (2:ℕ) ∧
      v.snd.snd ^ (2:ℕ) * l ≤ 64 * high v ^ (2:ℕ) := by
    transfer [d]
    exact id
  have hb : v.fst.snd ≼⟦S.g⟧ high v := by
    have := high_bound hc S.g
    simp only [split_le, un_le] at this
    exact this.1.2
  constructor <;> simp only [topRatio, ufst_smul, usnd_smul, usmul]
  · rw [high_eq] at hm
    tide [hm]
  · tide [hZ, hl, hl', hm]
  · tide [hb, hm]
  · tide [hQ, hl, hl', hm]

theorem final_point {l r g} (rib : std (Ribbon true) (S.s (-peak)) l r g)
    {t} (ht : t ∈ Icc l r) :
    S.Summit (g t) ∧ ud (S.gap P) (g t) (vel g t) ≠ 0 := by
  obtain ⟨⟨lo, hi⟩, cv, dz, dv⟩ :
      high (g t) ∈ Icc (S.s (-peak) / 2) (2*S.s (-peak)) ∧
      std cone (vel g t) ∧ std Deep (high (g t)) (g t) ∧
      std Deep (high (g t)) (vel g t) := by
    transfer [rib, ht]
    exact fun r t => ⟨r.range _ t, (r.cone _ t).2, r.deep rfl _ t⟩
  have hl : 0 < high (g t) := by tide [lo]
  have hl' : high (g t) ≍⟦S.g⟧ S.s (-peak) := by tide [lo, hi]
  have hz := summit_of_deep hl hl' dz (m := 1) (by rwa [one_mul])
  rw [one_smul] at hz
  let m := S.s (-peak) / high (vel g t)
  have hv := summit_of_deep hl hl' dv (m := m) (by unfold m; tide [high_pos cv])
  refine ⟨hz, fun e => h.slope_ne hz hv ?_⟩
  rw [ud_smul_input, e, smul_zero]

theorem arrive {b p e} (reach : S.reaches b p e (S.s (-peak)) true) :
    std (Exit.Arrive S.T b) S.t.u p e := by
  obtain ⟨l, r, g, c, rib⟩ := reach.get
  obtain ⟨lr, lo, hi⟩ : l ≤ r ∧ high (g l) = S.s (-peak) / 2 ∧ high (g r) = 2*S.s (-peak) := by
    transfer [rib]; exact fun r => ⟨r.lt.le, r.low, r.high⟩
  have spread := h.spread (h.final_point rib (left_mem_Icc.mpr lr)).1
    (h.final_point rib (right_mem_Icc.mpr lr)).1 lo hi
  have final : ∀ t ∈ Icc l r,
      Sails S.T S.t.u .past .past (S.send true (g t)) (P.last (g t)) (P.fee (g t)) ∧
      COne P.last (g t) ∧ std (ContinuousAt (X := State) (Y := Pair)) P.fee (g t) ∧
      S.tag (P.last (g t)) ∈ std P.exit.patch ∧ (P.last (g t)).fst.snd = 0 ∧
      ud (S.gap P) (g t) (vel g t) ≠ 0 := by
    intro t ht
    obtain ⟨hz, d⟩ := h.final_point rib ht
    have r := h.reached hz
    exact ⟨r.sail, r.smooth, r.fee,
      near_mem (h.exit.isOpen.mem_nhds h.exit.mem) r.near, r.normal, d⟩
  transfer [lr, c, final, spread]
  intro lr c final spread
  exact Exit.arrive h.setup h.exit lr c final spread

end Final
end Scene
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Assembly of the return specification

Conditional on `DeckSpec`, `CoatSpec`, `CompactSpec`, `TailSpec`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul Filter Triple
open scoped Gauge Topology Real
local notation "std" => Ul.std

def Supplies (T : Setup) (V : Set ℝ) (q : D.Job) (low : ℕ) (K θ₀ : ℝ) : Prop :=
  ∃ w : D.Impl, (∃ u ∈ V, (∃ j : ℚ, T.spin u = j) ∧ ∃ c : EpochCut, w.token.Wet T u c) ∧
    w.Witness q (rate low) K θ₀

theorem rate_ok (low : ℕ) : (rate low).Ok := by
  constructor
  · norm_num [rate, hRate]
  · norm_num [rate]
  · simp only [rate, rateC]; positivity

structure Data (T : Setup) : Prop where
  good : T.Good
  mass : T.m.total = 1
  energy : T.h = -1 / 2
  para : T.main.IsPara
  steer : Frame.CanSteer T
  focus : CanFocus T

structure Hyp : Prop where
  epoch : EpochAPI
  action : Action.Spec
  conj : ConjugacySpec
  deck : DeckSpec
  coat : CoatSpec
  compact : CompactSpec
  tail : TailSpec

variable {T : Setup} {V : Set ℝ} {q : D.Job} {A : ℝ} {low : ℕ}

section
variable [World] {S : Scene} {K θ : Ul ℝ}

theorem Scene.Prepared.supplies (h : S.Prepared q K) (hyp : Hyp)
    (hV : V ∈ 𝓝 1) (steer : Frame.CanSteer S.T)
    (ha : 200000 ≤ A) (seed : ∀ b, Entry.Seed q.model S.e b A)
    {n : Ul ℕ} (hn : K = std (scaleHeight A) n) (low : ℕ) :
    std (Supplies S.T V q low) K S.θ := by
  obtain ⟨p, hp⟩ := hyp.compact hyp.epoch hyp.deck hyp.coat _ _ _ h h.onBoard low
  obtain ⟨_, hf⟩ := h.final steer hyp.tail
  have access (b : Bool) (e : Ul Disk) (test : std (fun p : Plate => p.t.Test) p e) :
      std (Exit.Arrive S.T b) S.t.u p e :=
    hf.arrive (h.ascent ha (h.enter hp (by linarith) (seed b) test) n (hn ▸ h.height))
  have mem : S.t.u ∈ std V := by
    apply near_mem hV
    rw [show std (1 : ℝ) = 1 by transfer; rfl]
    tide [h.near_spin]
  obtain ⟨j, hj⟩ := h.tuned.rat
  rw [h.focus.spin] at hj
  transfer [hp.valid, mem, hj, access false, access true]
  intro hv hm hj af at'
  refine ⟨_, ⟨_, hm, ⟨_, hj⟩, _, hv.section_at, hv.step, ?_⟩, hv.witness⟩
  intro b
  cases b
  · exact af
  · exact at'

theorem param_pos {m b : ℝ} (hp : U.Soft.Params m b) :
    0 < std (m + 2*m*b + 2) := by
  transfer
  obtain ⟨a, c⟩ := abs_lt.mp hp.abs_m
  obtain ⟨d, e⟩ := abs_lt.mp hp.abs_b
  nlinarith

theorem realize (hyp : Hyp) (hT : Data T)
    (hV : V ∈ 𝓝 1) (hq : q.Ok)
    {E : PC 2 ≃ State} (hc : Conjugacy q.model.m q.model.b E)
    (ha : 200000 ≤ A) (seed : ∀ b, Entry.Seed q.model E b A)
    {n : Ul ℕ} (hn : K = std (scaleHeight A) n) (hK : 0 < K) (big : 1 ≺⟦⊥⟧ K)
    (ang : θ ∈ std (rate low).angles K) :
    std (Supplies T V q low) K θ := by
  obtain ⟨c, hc', hs⟩ := hT.focus K (θ/8) hK big
  have pos := param_pos hq.valid.params
  obtain ⟨t, ht⟩ := hyp.action c.toCal hc'.toValid _
    (std (q.model.m * q.model.b / 2)) pos (by tide [pos]) (by tide [])
  let S : Scene := ⟨T, q.model.m, q.model.b, E, θ, c, t⟩
  obtain ⟨angle, sin⟩ : (std (π/2) ≤ θ ∧ θ ≤ std (3*π/2)) ∧
      c.s hRate ≤ |std Real.sin θ| := by
    rw [hs, Gauge.Scale.ofHeight_apply]
    transfer [ang]
    rintro ⟨a, b⟩
    exact ⟨a, by rwa [neg_mul, mul_comm, ← neg_mul]⟩
  have v : S.Valid := ⟨hT.good, hq.valid.params, hc, angle, sin, hc', ht⟩
  have h : S.Prepared q K :=
    ⟨v, hq, rfl, rfl, hs, hT.mass, hT.energy, hT.para⟩
  exact h.supplies hyp hV hT.steer ha seed hn low

end

theorem demand (hyp : Hyp) (hT : Data T) (hV : V ∈ 𝓝 1) (hq : q.Ok) (low : ℕ) :
    ∃ᶠ K in atTop, ∀ θ ∈ (rate low).angles K, Supplies T V q low K θ := by
  obtain ⟨E, hc⟩ := hyp.conj _ _ hq.valid.params
  obtain ⟨A, ha, seed⟩ := Entry.seeds hq.valid hc
  let := World.standard
  obtain ⟨n, hn⟩ := World.countIncomp
  let K := std (scaleHeight A) (Ul.seq n)
  have high (b : ℝ) : std b < K :=
    Germ.coe_lt.mpr (((scaleHeight_tendsto ha).comp hn).eventually (eventually_gt_atTop b))
  have hK : 0 < K := high 0
  have big : 1 ≺⟦⊥⟧ K := by
    intro h
    obtain ⟨m, hm⟩ := Gauge.bot_le_iff.mp h
    rw [abs_of_pos hK, abs_one, mul_one] at hm
    have gt : (m : Ul ℝ) < K := by transfer [high m]; exact id
    exact gt.not_ge hm
  have answer : ∀ θ ∈ std (rate low).angles K, std (Supplies T V q low) K θ :=
    fun _ => realize hyp hT hV hq hc ha seed rfl hK big
  rw [frequently_atTop]
  intro b
  apply (holds_std _).mp
  transfer [high b, answer]
  exact fun h ans => ⟨_, h.le, ans⟩

/-- Dimer return result. -/
public theorem assemble (deck : DeckSpec) (coat : CoatSpec) (compact : CompactSpec)
    (tail : TailSpec) : Spec := by
  intro epoch action conj T good mass energy para steer focus V hV low
  exact ⟨rate low, rate_ok low, rfl, fun _ hq =>
    demand ⟨epoch, action, conj, deck, coat, compact, tail⟩
      ⟨good, mass, energy, para, steer, focus⟩ hV hq low⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
