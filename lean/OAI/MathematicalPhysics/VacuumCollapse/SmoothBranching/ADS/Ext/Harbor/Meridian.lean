module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Fathom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Hold
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The off-shell equation for the active transplant

For ADS roptic. We work near a foot in the legacy aperture. Its
physical position is in the shelter bay and its old mixed point is
in the donor band. Use the *real* donor equation there and read
the resulting null law in the model. Unlike transferring a small
error bound, this step retains exact equality through restaging.
Thus we can still use the null defect criterion of Fathom.

We conclude the jet and Hessian conditions on the persistent legacy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix KArith
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Filter Set G
open scoped FastInstances Gear Stores Quick Bridge

sb_fix_matrix
open Soundings Helm
open scoped FastInstances.Elementwise
attribute [local instance] Voyage.install
attribute [local irreducible] difZ HasDifZ

variable [Request] [Design] [Block] [Bridge]

omit [Request] [Design] [Block] [Bridge] in
theorem symm_chart {R : Type} [CommSemiring R] {g : Matrix (Fin 4) (Fin 4) R}
    (s : g.IsSymm) (J : Matrix (Fin 4) (Fin 4) R) : (Jᵀ * g * J).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      s.eq, Matrix.mul_assoc]

namespace Meridian
variable [UIdx]

structure Weather : Prop where
  tack : Tack.RealSpec
  donor : Donor.Good Donor.raw
  boost (y) : |y| ≤ 2 → |Donor.raw.boost y-Tack.boost y| ≤ 0.0001 * photonWidth
  small : 0 < m ∧ m < 0.01
  scale : 0 < photonWidth
  gap : 0 < Outer.clearance

/-- In compact chamber coordinates (`x`) and donor variables (`y`). -/
structure Window (x : V 4) (y : TS ℝ) : Prop where
  bay : Ax.polar x ∈ Shed.bay
  band : ry x ∈ Tack.band
  send : y.locR = Tack.send watch.a watch.b x
  lat : |y.2.1 2| < 1.538
  west : |y.2.2 0+1| < 0.1
  incl : 0.15 < y.cR
  radial : |x 2-3-photonWidth*y.cR| < 0.001*photonWidth
  lane : 3 + 12*Outer.clearance < y.2.1 1
  limit : y.2.1 1 < 5
  pr : |y.2.2 1| < 0.001*photonWidth*y.IR

def pane := Coord.pullback Ax.polar Shed.g
def j := jacmat (Tack.send watch.a watch.b)
def diag (y) := gradTSR Donor.raw.AR y
def flip (y : TS ℝ) : TS ℝ := (y.1, y.2.1+(diag y).2.2, y.2.2)
def v (y : TS ℝ) := tx ((diag y).1 - (flip y).IR*Donor.raw.freq (y.1, (flip y).cR))
                          (y.2.2 + (diag y).2.1)
def q (y) := Donor.raw.QR (flip y)
def wall (y) := SmoothBranching.pull (Outer.g (Donor.raw.seatR y)) (Ax.polarJac y.locR)
def veil (y : TS ℝ) := (Real.cos (m * Ax.srad (Ax.polar y.locR)) ^ 2)⁻¹

namespace Window
variable (h : Weather) {x y} (w : Window x y)
include h w

theorem valid : y ∈ Donor.raw.BandR 1 := by
  rw [Booth.BandR, h.donor.scale]
  refine ⟨⟨?_, ?_⟩, by karith [w.lat], by karith [w.incl], ?_, ?_⟩
  · karith [(abs_lt.mp w.west).2]
  · karith [(abs_lt.mp w.west).1]
  · have i : y.2.1 1 = x 2 - Tack.boost (y.2.1 2) := by
      change y.locR 2 = x 2 - Tack.boost (y.locR 3)
      rw [w.send]; rfl
    have b := abs_le.mp (h.boost (y.2.1 2) (by karith [w.lat]))
    have a := abs_lt.mp w.radial
    exact abs_le.mpr ⟨by karith [i, a.1, b.1, h.scale], by karith [i, a.2, b.2, h.scale]⟩
  · karith [w.pr, abs_nonneg (y.2.2 1)]

theorem rad : Ax.srad (Ax.polar y.locR) = y.2.1 1 :=
  Ax.srad_polar ⟨show 0 < y.2.1 1 by karith [w.lane, h.gap],
    show |y.2.1 2| < _ by karith [w.lat, Real.pi_gt_d2]⟩

theorem compact : m*Ax.srad (Ax.polar y.locR) < Real.pi/2 := by
  rw [w.rad h]
  karith [mul_lt_mul_of_pos_left w.limit h.small.1, h.small.2, Real.pi_gt_d2]

theorem access : Donor.raw.seatR y ∈ Donor.raw.LaneR 1 := by
  rw [Ticks.LaneR, Ticks.seatR, h.donor.size, h.donor.gap, mem_ofPred]
  have r : Ax.srad (m • Ax.polar y.locR) = m*Ax.srad (Ax.polar y.locR) := by
    rw [Ax.srad, sp_smul, rad_smul, abs_of_pos h.small.1]
  rw [r]
  exact ⟨mul_le_mul_of_nonneg_left (by rw [w.rad h]; karith [w.lane, h.gap]) h.small.1.le,
    (w.compact h).le⟩

theorem root (s : ∀ u v, pair (wall y) u v = pair (wall y) v u)
    (a : pair (wall y) du du ≠ 0) : residual Real.sqrt (wall y) (v y) = q y := by
  rw [residual_real _ s a, v, sp_tx]
  have e := h.donor.kl y (w.valid h) (w.access h)
  change OpticK.rootR (wall y) (y.2.2+(diag y).2.1)+(diag y).1-
    ((flip y).IR*Donor.raw.freq (y.1, (flip y).cR) + q y) = 0 at e
  rw [tx_zero]
  karith [e]

theorem lower : 0 < veil y :=
  inv_pos.mpr (pow_pos (Real.cos_pos_of_mem_Ioo ⟨by
    karith [mul_nonneg h.small.1.le (Ax.srad_nonneg (Ax.polar y.locR)), Real.pi_pos],
    w.compact h⟩) _)

theorem overlap : pane x = (j x)ᵀ * (veil y • wall y) * j x := by
  have e : Coord.pullback Ax.polar Tack.core y.locR = veil y • wall y := by
    rw [Coord.pullback, Tack.core, Ax.jacmat_polar, wall, Ticks.seatR, h.donor.size,
        SmoothBranching.pull, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [pane, h.tack.shed x w.band w.bay, Coord.pullback, ← w.send, e]
  rfl

theorem null {c : ℝ} (p : 0 < c) :
    let t := (j x)ᵀ *ᵥ du
    let b := c • ((j x)ᵀ *ᵥ v y)
    SafePull (pane x) t b (c*q y) → Null (pane x) (b - (c*q y) • t) :=
  pull_null (w.overlap h) (w.lower h) (fun _ l => Real.sq_sqrt (Real.sqrt_pos.mp l).le)
    (w.root h) p

end Window
end Meridian

namespace Voyage
open scoped ZSignal ZoomCalc.KGrow
open Meridian

theorem weather : Ev Weather := by
  have b : Ev (m < 0.01) := standard_scale.reads_m.ev_lt (readsScientific ..)
    (by rw [standard_m]; kgrow [])
  suffices e : Ev (∀ y, |y| ≤ 2 → |Donor.raw.boost y-Tack.boost y| ≤ 0.0001*photonWidth) by
    exact (((Tack.Tied.raw.and Donor.OK.good).and b).and e).mono
      fun ⟨⟨⟨t, d⟩, s⟩, i⟩ => ⟨t, d, i, ⟨m_pos, s⟩, photonWidth_pos, Real.rpow_pos_of_pos d_pos _⟩
  refine ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
  have g : Moderate y := (Reads.ofNat (A:=K) 2).moderate.of_bound (.of_abs_le
    (h.mono fun a => a.trans (le_abs_self _)))
  have n := g.reads.abs.le (Reads.ofNat 2) h
  have i : Reads (Trip.dawn.b.boost (K.of y)) (Donor.raw.boost y) :=
    Donor.OK.boost.models (mem_univ _) g.reads
  have j : Reads (standard.boost (K.of y)) (Tack.boost y) :=
    (Trip.dawn.kit.drawη _).reads g.reads
  exact ((i.sub j).abs.ev_lt ((readsScientific ..).mul standard_scale.reads_s) (by
    rw [Trip.dawn.boost n, sub_self, abs_zero]
    karith [standard_scale.s_pos])).mono le_of_lt

/-! ## Aperture and retreat margins -/

def summit [Zoom] (p : Port) := (0.24-1.9*p.pow (s 270))*p.s

structure Ocean [Zoom] (p : Port) (k : Helm K) : Prop extends InTow p k where
  ready : p.ReadyShed
  weather : Ev (p.atWorld Weather)
  edge : 0.2 < p.edge
  room_above : summit p+20*p.gap < p.edge*p.s

theorem ocean [Shed.Commission] : Across Ocean := by
  suffices e : Persists (fun p => 0.2 < p.edge ∧ summit p + 20*p.gap < p.edge*p.s) by
    have h := Shed.Commission.persistent inferInstance
    exact (inTow.and (across ((h.and (Persists.ev weather)).and e))).mono
      fun _ _ ⟨a, ⟨b, c⟩, d, g⟩ => ⟨a, b, c, d, g⟩
  unfold Port.edge summit
  apply Persists.of_flashes
  · rw [standard_pow, standard_s, standard_gap]
    have r : mon (s 270) < (0.01:K) := by kgrow []
    have g : 20*mon width < (0.9:K)*mon (s 270)*T.sZ := by unfold width; kgrow []
    exact ⟨by karith [r], by karith [g]⟩
  apply Persists.scale.mono
  intro _ p h
  zsignal [readsScientific, h.reads_pow, h.reads_s, h.reads_gap]

section
variable [Zoom]

structure Vista (p : Port) (k : Helm K) (z) : Prop where
  deep : p.Deep z
  openIncl : 0.2 < z.c
  angle : |(k.old z).c-z.c| < 0.0001
  high : 3+summit p+14*p.gap < k.seat z 2
  pr : |(k.old z).2.2 1| < 0.001*p.s*(k.old z).I

variable {p : Port} {k : Helm K} {z : TS K}

omit [Bridge] in
theorem Vista.incl (g : Vista p k z) : 0.15 < (k.old z).c := by
  karith [g.openIncl, (abs_lt.mp g.angle).1]

private theorem stays {f g : TS K → K} (a : HolAt f z) (b : HolAt g z) (e : f z < g z) :
    ∀ᶠ y in nhdsZ z, f y < g y :=
  (near_pos (b.sub a) (sub_pos.mpr e)).mono fun _ => sub_pos.mp

private theorem stays_abs {f g : TS K → K} (a : HolAt f z) (b : HolAt g z)
    (e : |f z| < g z) : ∀ᶠ y in nhdsZ z, |f y| < g y :=
  have i := abs_lt.mp e
  ((stays b.neg a i.1).and (stays a b i.2)).mono fun _ => abs_lt.mpr

namespace Ocean
variable (H : Ocean p k)
include H

theorem vista (g : z ∈ p.tube) (e : p.edge ≤ z.c) (f : z.foot=z) : Vista p k z := by
  have d := H.deep g
  have r := TS.foot_eq.mp f
  refine ⟨d, H.edge.trans_le e, (H.peace.2 _ g).2.1, ?_, ?_⟩
  · have b : |k.fix z 1| ≤ 2*p.gap := (abs_le_size _ _).trans (H.seat d.deck).size
    change 3 + _ + _ < z.2.1 1+(k.scale*z.c)+k.fix z 1
    rw [r.1, H.scale]
    karith [H.room_above, H.gap_pos, (abs_le.mp b).1,
      mul_le_mul_of_nonneg_left e H.s_pos.le]
  · change |(k.target z).2.2 1| < _
    rw [target_radial, r.2, mul_zero, abs_zero]
    exact mul_pos (by karith [H.s_pos]) (H.cabin_old d.deck).chest.crown.I_pos

theorem surrounding (g : Vista p k z) : ∀ᶠ y in nhdsZ z, Vista p k y := by
  let o := H.at_old g.deep
  let c := g.deep.deck.crown.holAt_c
  let l := (H.cabin_old g.deep.deck).chest.crown
  filter_upwards [g.deep.eventually H.toScale, stays (.const _) c g.openIncl,
    stays_abs ((l.holAt_c.comp o).sub c) (.const _) g.angle,
    stays (.const _) ((H.hol_seat g.deep).apply 2) g.high,
    stays_abs (o.snd.snd.apply 1) ((HolAt.const _).mul (l.holAt_I.comp o)) g.pr]
  exact fun _ a b c d e => ⟨a, b, c, d, e⟩

section
variable (g : Vista p k z)
include g

theorem lat : |k.seat z 3| < 1.538 :=
  ((H.seat g.deep.deck).lat H.toSound).trans_lt (by karith)

theorem radius : 0 < k.seat z 2 ∧ k.seat z 2 < 4.35 := by
  have i : 3+0.06*p.s ≤ k.seat z 2 ∧ k.seat z 2 ≤ 3+1.01*p.s :=
    (H.seat g.deep.deck).window H.toKit
  exact ⟨by karith [i.1, H.s_pos], by karith [i.2, H.small]⟩

theorem bay : polar (k.seat z) ∈ p.bay := by
  have b := H.radius g
  have d : k.seat z ∈ polarDom := ⟨b.1, by karith [H.lat g, TS.pi_bounds.1]⟩
  rw [Port.bay, mem_ofPred, srad_polar d, Shoal.polar_dir d]
  refine ⟨b.1, ?_, b.2.le⟩
  exact le_trans (add_le_add (add_le_add_right (H.height_mem _ (dot_unit ..)).2 3) le_rfl)
    (show 3+summit p+_ ≤ k.seat z 2 by karith [g.high, H.gap_pos])

theorem radial : |k.seat z 2-3-p.s*(k.old z).c| < 0.001*p.s := by
  have b : |k.seat z 2-3-p.s*z.c| ≤ 0.00021*p.s :=
    (H.seat g.deep.deck).rad H.toKit
  have t := abs_le.mp b
  have i := abs_lt.mp g.angle
  exact abs_lt.mpr ⟨by karith [H.s_pos, t.1, mul_lt_mul_of_pos_left i.2 H.s_pos],
    by karith [H.s_pos, t.2, mul_lt_mul_of_pos_left i.1 H.s_pos]⟩

theorem lane : 3 + 12*p.gap < (k.old z).2.1 1 := by
  change _ < k.seat z 2 - k.η (k.seat z 3)
  have t : p.boost (k.seat z 3) ≤ summit p := (H.height_mem _ (dot_unit ..)).2
  rw [H.bump]
  karith [g.high, H.gap_pos, t]

end

/-- In the real donor range with the old mixed point. -/
theorem window (g : Vista p k z) {x : Hy (V 4)} {y : Hy (TS ℝ)}
    (a : Reads (k.seat z) x) (b : Reads (k.old z) y)
    (e : Ev (y.locR = p.atWorld (Tack.send watch.a watch.b) x)) :
    Ev (p.atWorld Window x y) := by
  have d := g.deep.deck
  have seat := H.seat d
  have old := H.cabin_old d
  have i := (draw_I old.chest.crown).reads b
  have c := (draw_c old.chest.crown).reads b
  have ban : Ev (ry x ∈ p.atWorld Tack.band) := by
    have r := ((a 2).sub (Reads.ofNat 3)).div H.reads_s H.s_pos.ne'
    have j : (k.seat z 2-3)/p.s ∈ Icc 0.05 1.05 := (seat.shallow H.toKit).2
    have l : (0.048:K) < _ := lt_of_lt_of_le (by karith) j.1
    have t := ((a 3).abs.ev_lt (readsScientific ..) (H.lat g))
    have hi : (k.seat z 2-3)/p.s < 1.06 := by karith [j.2]
    exact ((t.and ((readsScientific ..).ev_lt r l)).and (r.ev_lt (readsScientific ..) hi)).mono
      fun ⟨⟨n, a⟩, b⟩ => ⟨n.le.trans (by karith), a.le, b.le⟩
  have l : |(k.old z).2.1 2| < 1.538 := H.lat g
  have w : |(k.old z).2.2 0 + 1| < 0.1 := by rw [old.west, neg_add_cancel, abs_zero]; karith
  have r : (k.old z).2.1 1 < 5 := ((seat.mixed_r H.toKit).2.trans_lt (by karith))
  filter_upwards [H.ready.takes (H.bay g) (model_polar (mem_univ _) a), ban, e,
    (b.snd.fst 2).abs.ev_lt (readsScientific ..) l,
    ((b.snd.snd 0).add .one).abs.ev_lt (readsScientific ..) w,
    (readsScientific ..).ev_lt c g.incl,
    (((a 2).sub (.ofNat 3)).sub (H.reads_s.mul c)).abs.ev_lt
      ((readsScientific ..).mul H.reads_s) (H.radial g),
    ((Reads.ofNat 3).add ((Reads.ofNat 12).mul H.reads_gap)).ev_lt
      (b.snd.fst 1) (H.lane g),
    (b.snd.fst 1).ev_lt (.ofNat 5) r,
    (b.snd.snd 1).abs.ev_lt (((readsScientific ..).mul H.reads_s).mul i) g.pr]
  exact fun _ a b c d e f g h i j => @Window.mk _ _ _ _ p.world _ _ a b c d e f g h i j

end Ocean

/-! ## Reading the off-shell equation -/

section
omit [Request] [Design] [Block] [Bridge]
variable {M : KMat 4 4} {N : Hy (Mat 4 4)} {x y : KV 4} {u v : Hy (V 4)}

theorem reads_det (h : Reads M N) : Reads M.det N.det :=
  ((DrawsAt.const (a:=(0:K)) h).det.reads .zero)

theorem reads_pair (h : Reads M N) (d : M.det ≠ 0) (a : Reads x u) (b : Reads y v) :
    Reads (pair M x y) (pair N u v) :=
  let i := (DrawsAt.const (a:=(0:K)) h).matrix_inv d
  readsDot a ((i.mulVec (.const b)).reads .zero)

theorem reads_col (h : Reads M N) (a : Reads x u) :
    Reads (Mᵀ *ᵥ x) (Nᵀ *ᵥ u) :=
  ((DrawsAt.const (a:=(0:K)) h).transpose.mulVec (.const a)).reads .zero

theorem reads_du : Reads (du : KV 4) du := by
  unfold du
  intro j
  by_cases e : j=0
  · simp only [e, Pi.single_eq_same]; exact .one
  · simp only [Pi.single_eq_of_ne e]; exact .zero

theorem clears {a : K} {b : Hy ℝ} (r : Reads a b) (h : a ≠ 0) : Ev (b ≠ 0) :=
  (Reads.zero.ev_lt r.abs (abs_pos.mpr h)).mono abs_pos.mp

theorem reads_null (m : Reads M N) (a : Reads x u) (b : Reads y v) {c} {r : Hy ℝ} (t : Reads c r)
    (n : Ev (N.IsSymm ∧ (SafePull N u v r → Null N (v-r • u))))
    (s : SafePull M x y c) : Null M (y-c • x) := by
  have d := s.det
  have i := b.sub (t.smul a)
  apply (reads_pair m d i i).eq .zero
  filter_upwards [n, clears (reads_det m) d, clears (reads_pair m d a a) s.tilt,
    Reads.zero.ev_lt (reads_pair m d a i) s.forward] with _ t d b f
  exact t.2 ⟨t.1, d, b, f⟩
end

theorem grad_high (k : Helm K) (a : z.Crown) (b : 0.15 < z.c) :
    gradTS k.A z = gradTS k.A₀ z := by
  have e : k.A =ᶠ[nhdsZ z] k.A₀ :=
    (stays (.const _) a.holAt_c b).mono fun _ c => k.A_high (by karith [c])
  simp only [gradTS, difZ_congr e]

def sheet (p : Port) := chart polar p.shed

namespace Ocean

variable (H : Ocean p k)
include H

theorem sheet_draw (g : Vista p k z) :
    DrawsAt (sheet p) (p.atWorld pane) (k.seat z) :=
  Paint.drawChart DrawsAt.id.castPolar ⟨_, hol_polar _⟩ (H.ready.draws _ (H.bay g))

theorem read_cast (g : Vista p k z) {y : Hy (TS ℝ)} (b : Reads (k.old z) y) :
    Reads (k.cov (k.sit z)) (p.atWorld v y) ∧ Reads (k.Q (k.target z)) (p.atWorld q y) := by
  have d := g.deep.deck
  have a := (H.cabin_old d).chest
  have r : Reads (gradTS k.A (k.old z)) (p.atWorld diag y) := by
    rw [grad_high k a.crown g.incl]
    exact (drawGrad (H.drawA _ a)).reads b
  have t : Reads (k.target z) (p.atWorld Meridian.flip y) :=
    H.cast d ▸ b.fst.pair ((b.snd.fst.add r.snd.snd).pair b.snd.snd)
  have o := H.target_crown d
  have n : |(k.target z).c| ≤ 2 := by rw [abs_of_pos o.c_pos]; karith [o.c_le]
  let f := ((k.old z).1, (k.target z).c)
  have u : Reads (k.f f) (p.atWorld Donor.raw.freq (y.1, (p.atWorld Meridian.flip y).cR)) := by
    have e : 0.14 ≤ f.2 := by
      dsimp only [f]
      rw [H.target_c d]
      karith [g.openIncl]
    rw [k.f_high e]
    exact (H.drawF f n).reads (b.fst.pair ((draw_c o).reads t))
  have m := r.fst.sub (((draw_I o).reads t).mul u)
  exact ⟨((DrawsAt.const (a:=(0:K)) m).castTx (.const (b.snd.snd.add r.snd.fst))).reads .zero,
    (H.drawQ _ (H.chest d)).reads t⟩

theorem verify (g : Vista p k z) : k.Check (sheet p) z := by
  refine ⟨symm_chart (H.ready.symm (H.bay g)) _, ?_⟩
  let s := k.sit z
  have rs := Reads.rep s
  let u : Hy (Seat ℝ) := rep s
  let x : Hy (V 4) := p.atWorld raw.entryR u
  let y : Hy (TS ℝ) := p.atWorld raw.mixedR u
  have d := H.seat g.deep.deck
  have a : Reads (k.seat z) x := (H.draw_entry d).reads rs
  have b : Reads (k.old z) y := (H.draw_mixed d).reads rs
  have l : Reads (k.J s) (p.atWorld j x) := (H.draw_J d).reads rs
  have c : Reads (C z) (C u.1) := (rs.fst.snd.snd 0).neg
  obtain ⟨v, q⟩ := H.read_cast g b
  have w := H.window g a b (Eventually.of_forall fun _ => tx_sp (p.atWorld raw.destR u))
  apply reads_null ((H.sheet_draw g).reads a) (reads_col l reads_du)
    (c.smul (reads_col l v)) (c.mul q)
  filter_upwards [H.weather, w, H.ready.raw, Reads.zero.ev_lt c g.deep.deck.Cpos]
    with _ h win ready pos
  let : UIdx := p.world
  exact ⟨symm_chart (ready.metric _ win.bay).isSymm _, win.null h pos⟩

theorem sheet_hol (g : Vista p k z) : HolAt (sheet p) (k.seat z) :=
  have j : HolAt (Cal.Jac polar) (k.seat z) := ⟨_, holJac (hol_polar _)⟩
  have i : HolAt p.shed (polar (k.seat z)) := ⟨_, H.ready.shed_hol (H.bay g)⟩
  (j.transposeZ.mul (i.comp ⟨_, hol_polar _⟩)).mul j

theorem test (g : Vista p k z) (f : z.foot=z)
    (a : k.Buoyant p (sheet p (k.seat z)) z) : Leaf p (k.lens.defect (sheet p)) z :=
  H.leaf g.deep f (H.sheet_hol g) ((H.surrounding g).mono fun _ => H.verify) a

/-! ## From a bounded test to the full aperture -/

variable {a b : K}

theorem ham_slide (d : p.Deck z) (l : p.lattice a b) :
    k.lens.ham (z+TS.slide a b) = k.lens.ham z := by
  have t := TS.slide_drift a b
  unfold Lens.ham
  rw [t.I_add, t.c_add]
  have h : |z.c| ≤ 2 := by rw [abs_of_pos d.crown.c_pos]; karith [d.crown.c_le]
  exact congrArg (z.I * ·) (lull_freq (x:=(z.1, z.c)) (.inl (H.lattice l)) h)

theorem base_slide (d : p.Deck z) (l : p.lattice a b) :
    k.lens.base (z+TS.slide a b) = k.lens.base z + TS.slide 0 b := by
  have e := H.shift_slide d (calm (H.lattice l))
  unfold Lens.shift at e
  rw [sub_eq_iff_eq_add.mp e, show ((0:K), (z+TS.slide a b).2)=((0:K), z.2)+TS.slide 0 b
    from Prod.ext (add_zero _).symm rfl, ← add_assoc, sub_add_cancel]

theorem x_slide (d : p.Deck z) (l : p.lattice a b) :
    k.lens.x (z+TS.slide a b) = k.lens.x z + vec3 b 0 0 := by
  rw [Lens.x, H.base_slide d l]; rfl

theorem sheet_slide (l : p.lattice a b) {u : K} {x : KV 3} (h : polar (ktx u x) ∈ p.bay) :
    sheet p (ktx (u+a) (x+vec3 b 0 0)) = sheet p (ktx u x) := by
  let y := ktx (u+a) (x+vec3 b 0 0)
  let v := ktx u x
  obtain ⟨i, n, e⟩ := l.2
  rw [mul_comm] at e
  have f : y 1 = v 1 + i*(2*K.pi) := e ▸ rfl
  have r : y 2 = v 2 := add_zero _
  have s : y 3 = v 3 := add_zero _
  have j : polarJac y = polarJac v := by
    simp only [polarJac, r, s, f, K.sin_add_int_mul_two_pi _ n, K.cos_add_int_mul_two_pi _ n]
  have m : polar y = shiftT a (polar v) := by
    rw [polar_eq, polar_eq, r, s, f, K.sin_add_int_mul_two_pi _ n, K.cos_add_int_mul_two_pi _ n]
    ext i; fin_cases i <;> rfl
  change sheet p y = sheet p v
  rw [sheet, chart, chart, jac_polar, jac_polar, j, m, H.ready.periodic h l.time]

theorem defect_slide (g : Vista p k z) (l : p.lattice a b) :
    k.lens.defect (sheet p) (z+TS.slide a b) = k.lens.defect (sheet p) z := by
  have d := g.deep.deck
  unfold Lens.defect Lens.sigma Lens.mom
  rw [H.ham_slide d l, H.x_slide d l, H.base_slide d l,
      show (z+TS.slide a b).1=z.1+a from rfl, H.sheet_slide l (u:=z.1) (x:=k.lens.x z) (H.bay g)]
  simp only [Prod.fst_add, Prod.snd_add, TS.slide, add_zero]

end Ocean

def Surveyed (p : Port) (k : Helm K) :=
  ∀ z ∈ p.tube, Cart.size z ≤ p.limit → p.edge ≤ z.c → z.foot=z →
    k.Buoyant p (sheet p (k.seat z)) z

theorem Ocean.charted (H : Ocean p k) (h : Surveyed p k) :
    p.lens.Charted p (sheet p) p.edge := by
  apply OnKeel.charted
  apply H.sound.onKeel
  intro z g e f
  obtain ⟨a, b, l, t⟩ := H.fold_TS (H.deck g)
  have d := TS.slide_drift a b
  have i := Port.tube_slide g d
  have j : p.edge ≤ TS.c (z+TS.slide a b) := by rwa [d.c_add]
  have n : TS.foot (z+TS.slide a b) = z+TS.slide a b := by
    rw [TS.foot_eq, d.add_r, d.add_p]
    exact TS.foot_eq.mp f
  exact (H.test (H.vista i j n) n (h _ i t j n)).slide (d.I_add z)
    ((H.surrounding (H.vista g e f)).mono fun _ v => H.defect_slide v l)

end

/-! ## Transfer of open signs and Hessian -/

section

open ZoomCalc.Cart
variable [Zoom] {p : Port} {k : Helm K} {z : TS K}

theorem box_iff {P : K → K → K → K → Prop} :
    (∀ a c b d, |a| ≤ 1 → |c| ≤ 1 → |b| ≤ 1 → |d| ≤ 1 → P a c b d) ↔
    ∀ x : KV 4, size x ≤ 1 → P (x 0) (x 1) (x 2) (x 3) := by
  constructor
  · exact fun h x g =>
      let e := fun j => (abs_le_size x j).trans g
      h _ _ _ _ (e 0) (e 1) (e 2) (e 3)
  intro h a c b d i j l m
  refine h (vec4 a c b d) (size_le_iff.mpr ⟨zero_le_one, ?_⟩)
  rintro ⟨u, _⟩
  fin_cases u
  · exact i
  · exact j
  · exact l
  · exact m

def tailR [UIdx] (x : TS ℝ) := C x * raw.Q (raw.outR (raw.sitR x))

theorem Ocean.tail_draw (H : Ocean p k) (d : p.Deep z) :
    DrawsAt k.tail (p.atWorld tailR) z :=
  (DrawsAt.id.snd.snd.apply 0).neg.mul ((H.drawQ _ (H.chest d.deck)).comp
    ((H.draw_out (H.seat d.deck)).comp (H.draw_sit d)))

omit [Request] [Design] [Block] [Bridge] in
theorem normal_read {a b : K} {x y : Hy ℝ} (i : Reads a x) (j : Reads b y) :
    Reads (normal a b) (0, vec3 0 x 0, vec3 0 y 0) :=
  Reads.zero.pair (.pair (TS.three .zero i .zero) (TS.three .zero j .zero))

omit [Request] [Design] [Block] [Bridge] in
theorem taut_iff (g : KMat 4 4) (w v) :
    Taut g w v ↔
      ¬ g.det = 0 ∧ ¬ pair g w w = 0 ∧ ¬ pair g du du = 0 ∧
      0 < pair g du v ∧ 0 < pair g w v :=
  ⟨fun t => ⟨t.det, t.tilt, t.clock, t.course, t.heading⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

end

open ZoomCalc.Cart

theorem shines : ∃ s : Signal (TS ℝ), ∀ [Zoom] {p : Port} {k}, Ocean p k →
    ∀ {z}, Vista p k z → ∀ {x : Hy (TS ℝ)}, Reads z x →
      Flashes p (k.Buoyant p (sheet p (k.seat z)) z) x s := by
  apply Exists.intro
  intro _ p k H z g x r
  have hp := H.toScale
  have S := H.seat g.deep.deck
  have seat := (H.draw_sit g.deep).reads r
  have e := (H.draw_entry S).reads seat
  have m := (H.sheet_draw g).reads e
  have w : Reads (k.tip z) _ := reads_col ((H.draw_J S).reads seat) reads_du
  have v : Reads (k.head z) _ := (r.snd.snd 0).neg.smul ((H.draw_pull S).reads seat)
  apply Flashes.both
  · rw [taut_iff]
    apply Flashes.both
    · zsignal [reads_det m]
    intro d
    zsignal [reads_pair m d w w, reads_pair m d reads_du reads_du,
      reads_pair m d reads_du v, reads_pair m d w v]
  intro a
  rw [box_iff]
  apply Flashes.window H.toSound
  · exact fun b x i => b x (i.trans (by karith [H.limit_lo])) i
  intro u y b
  have q := (reads_pair m a.det w v).div (reads_pair m a.det reads_du v) a.course.ne'
  have i := g.deep.deck.crown
  have t := ((H.tail_draw g.deep).difZ (normal_read (b 0) (b 1))).reads_difZ r
    (normal_read (b 2) (b 3))
  unfold principal ratio quadratic
  zsignal [b.size, t, q, (draw_I i).reads r, b, reads_weight, hp.reads_pow] <;> karith [i.I_pos]

open Trip

theorem first_survey (H : Ocean standard Trip.dawn.k) : Surveyed standard Trip.dawn.k := by
  intro z hz _ e f
  have g := H.vista hz e f
  apply dawn.buoyant g.deep
  apply chart_cost (Shoal.polar_jac (Shoal.yard_price (Fore.day_yard (dawn.day_seat g.deep.deck))))
  have i := H.ready.close (H.bay g) 0 (by decide) 0 (by rw [size_zero]; exact zero_le_one)
  rw [standard_pow, iterZ_zero] at i
  exact (price_size.mp ((show Price (s 280) (mon (s 280)) by kgrow []).of_le (size_nonneg _) i)).mono (by eprice [])

variable [Shed.Commission]

theorem survey : Across Surveyed := by
  apply sustain (first_survey ocean.first)
  apply ocean.mono
  intro _ p k H
  have hp := H.toScale
  apply Flashes.window H.toSound
  · exact fun i z g a => i z a g a
  intro z x r
  apply Flashes.imp (Flashes.along Prod.snd (Flash.tube.choose_spec hp r))
  intro g
  apply Flashes.imp
  · unfold Port.limit
    zsignal [r.size, H.reads_period]
  intro _
  apply Flashes.imp
  · unfold Port.edge
    zsignal [hp.reads_pow, (draw_c (H.deck g).crown).reads r, readsScientific]
  intro e
  apply Flashes.imp
  · rw [TS.foot_eq]
    zsignal [r]
  intro f
  exact Flashes.along Prod.snd (shines.choose_spec H (H.vista g e f) r)

theorem charted : Across (fun p _ => p.lens.Charted p (sheet p) p.edge) :=
  (ocean.and survey).mono fun _ _ i => i.1.charted i.2

end Voyage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
