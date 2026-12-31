module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Flights

/-!
# Physical realization of the dimer step

From half-links through links and the gate to whole dimers. The dimer step
is defined by the physical flights and wind changes, also off-plane.
Whenever two consecutive raw bonds (strong then weak) are supplied in the
plane and the two outer ends fit in the allowed range, this direct map carries
one end exactly to the other, with a known normal matrix and tickets realizing
the trip.
-/

/-!
## The physical half-link

An excursion for one half-link, obtained by flying backward, winding
and flying forward. Actually we can read this one excursion in both
directions: reversing interchanges the two flights (and changes their
direction), and the intermediate wind matches in either reading.

On the plane, short and long bases determine the two flights. We show the excursion
indeed connects the corresponding endpoints ("tips") with expected
normal matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

open Ul
open scoped Gauge Pair

variable [World]

variable (S : Scene)

def middle : Bias := ⟨S.c.k, S.c.i⟩
def short : Bias := ⟨S.t.short.k, S.t.J * S.t.short.b⟩
def long : Bias := ⟨S.t.long.k, S.t.J * S.t.long.b⟩

def half : Excursion := S.join S.backward S.middle S.forward

def refShort : Ul ℝ := S.c.Wz (S.t.back 0)
def refLong : Ul ℝ := S.c.Wz (S.t.fwd 0)

def halfTurn (w : Bias) : Ul ℝ := S.c.turn w.k w.b / 2

/-- Short end label **after** its wind. -/
def sTip (x : Ul Patch) : Ul Dock :=
  dock (S.t.base S.t.short x.fst) (pair
    (S.refShort - S.t.act / S.t.Z * S.t.Gs S.c.toCal x)
    (S.halfTurn S.short - S.t.act / S.t.J * S.t.Gl S.c.toCal x)) 0

/-- Long end label **before** its wind. -/
def lTip (x : Ul Patch) : Ul Dock :=
  dock (S.t.base S.t.long x.snd) (pair
    (S.refLong + S.t.act / S.t.Z * S.t.Gu S.c.toCal x)
    (-S.halfTurn S.long + S.t.act / S.t.J * S.t.Gm S.c.toCal x)) 0

theorem short_b : S.short.b = S.t.J * S.t.short.b := rfl
theorem long_b : S.long.b = S.t.J * S.t.long.b := rfl
theorem middle_b : S.middle.b = S.c.i := rfl

variable {S} {x : Ul Patch}

namespace Valid

variable (h : S.Valid)
include h

theorem tick_i (hx : un x ≺⟦S.g⟧ 1) :
    S.t.i x - S.c.i ≼⟦S.g⟧ S.s 2 := by
  have := (h.tuned.i.shift (y := x) (by rwa [sub_zero])).val
  exact un_le.mp this

theorem windows (hx : un x ≺⟦S.g⟧ 1) :
    un (S.t.back x - S.c.base) ≺⟦S.g⟧ S.s Exp.r ∧
    un (S.t.fwd x - S.c.base) ≺⟦S.g⟧ S.s Exp.r := by
  have hy := (h.tuned.y.shift (y := x) (by rwa [sub_zero])).val
  pgrade h.small [hx, h.tuned.u, h.tick_i hx, hy, h.tuned.Z, h.tuned.J,
    h.tuned.short, h.tuned.long]
    unfolding [Cal.base, Half.back, Half.fwd, Half.tick, Half.base, flect]

theorem refShort_bound : S.refShort ≼⟦S.g⟧ 1 :=
  un_le.mp (h.Wz.shift
    ((h.windows (by tide)).1.trans h.r_tiny)).val

theorem refLong_bound : S.refLong ≼⟦S.g⟧ 1 :=
  un_le.mp (h.Wz.shift
    ((h.windows (by tide)).2.trans h.r_tiny)).val

theorem short_wind : S.halfTurn S.short = -S.c.Wj (S.t.back 0) := by
  have := h.tuned.windShort
  change S.c.turn S.t.short.k (S.t.J * S.t.short.b) / 2 = _
  linarith

theorem long_wind : S.halfTurn S.long = -S.c.Wj (S.t.fwd 0) := by
  have := h.tuned.windLong
  change S.c.turn S.t.long.k (S.t.J * S.t.long.b) / 2 = _
  linarith

private theorem turn_bounded {a : Ul Window}
    (ha : un (a-S.c.base) ≺⟦S.g⟧ S.s Exp.r)
    {w} (he : S.halfTurn w = -S.c.Wj a) :
    S.c.turn w.k w.b ≼⟦S.g⟧ 1 := by
  tide [he, (h.Wj.shift (ha.trans h.r_tiny)).val] unfolding [halfTurn]

theorem spool_short : S.Spool S.short where
  pos := mul_pos h.tuned.J_pos h.tuned.short_pos
  tiny := by grade h.small [h.tuned.J, h.tuned.short, S.short_b]
  size := by grade h.small [h.tuned.J, h.tuned.short, S.short_b]
  turn := h.turn_bounded (h.windows (by tide)).1 h.short_wind

theorem spool_long : S.Spool S.long where
  pos := mul_pos h.tuned.J_pos h.tuned.long_pos
  tiny := by grade h.small [h.tuned.J, h.tuned.long, S.long_b]
  size := by grade h.small [h.tuned.J, h.tuned.long, S.long_b]
  turn := h.turn_bounded (h.windows (by tide)).2 h.long_wind

theorem spool_middle : S.Spool S.middle where
  pos := h.focus.i_pos
  tiny := by grade h.small [h.focus.i, S.middle_b]
  size := by grade h.small [h.focus.i, S.middle_b]
  turn := by
    change S.c.turn S.c.k S.c.i ≼⟦S.g⟧ 1
    tide [h.focus.wind, h.Wi.val]

theorem fits_short {a} (ha : a ≺⟦S.g⟧ 1) :
    S.Fits S.short (S.t.J * (S.t.short.b + a)) := by
  unfold Fits
  grade h.small [ha, h.tuned.J, h.tuned.short, S.short_b]

theorem fits_long {a} (ha : a ≺⟦S.g⟧ S.t.long.b) :
    S.Fits S.long (S.t.J * (S.t.long.b + a)) := by
  unfold Fits
  grade h.small [ha, h.tuned.J, h.tuned.long, S.long_b]

theorem fits_middle (hx : un x ≺⟦S.g⟧ 1) :
    S.Fits S.middle (S.t.i x) := by
  unfold Fits
  grade h.small [h.tick_i hx, h.focus.i, S.middle_b]

theorem sTip_eq (hx : un x ≺⟦S.g⟧ 1) :
    S.sTip x = uback (S.c.dst (pair (S.t.back x) 0)) := by
  rw [(h.focus.planar ((h.windows hx).1.trans h.r_tiny)).2, uback_apply,
    sTip, h.short_wind]
  pgrade h.small [h.tuned.Z, h.tuned.J, h.tuned.act] unfolding
    [Half.Gs, Half.Gl, dock, Cal.outGrad, refShort, Half.back, flect]

theorem lTip_eq (hx : un x ≺⟦S.g⟧ 1) :
    S.lTip x = S.c.dst (pair (S.t.fwd x) 0) := by
  rw [(h.focus.planar ((h.windows hx).2.trans h.r_tiny)).2, lTip, h.long_wind]
  pgrade h.small [h.tuned.Z, h.tuned.J, h.tuned.act] unfolding
    [Half.Gu, Half.Gm, dock, Cal.outGrad, refLong, Half.fwd]

end Valid

theorem gust_runs {w x y}
    (hk : S.Fits w x.snd.fst)
    (he : pair x.fst (pair x.snd.fst (x.snd.snd + S.c.turn w.k x.snd.fst)) = y) :
    (S.gust w).Runs x y := ⟨hk, he⟩

theorem gust_reverse {w x y} (hw : (S.gust w).Runs x y) :
    (S.gust w).Runs (uback y) (uback x) := by
  obtain ⟨hk, rfl⟩ := hw
  change (S.gust w).Runs
    (uback (pair x.fst (pair x.snd.fst (x.snd.snd + S.c.turn w.k x.snd.fst)))) _
  rw [uback_apply, uback_apply]
  apply gust_runs
  · simpa only [snd_pair, fst_pair] using! hk
  pgrade []

private theorem Valid.join_middle (h : S.Valid) (hx : un x ≺⟦S.g⟧ 1) :
    (S.gust S.middle).Runs (uback (S.c.src (pair (S.t.back x) 0)))
      (S.c.src (pair (S.t.fwd x) 0)) := by
  obtain ⟨hb, hf⟩ := h.windows hx
  rw [(h.focus.planar (hb.trans h.r_tiny)).1, (h.focus.planar (hf.trans h.r_tiny)).1, uback_apply]
  apply gust_runs
  · simpa only [snd_pair, fst_pair, dock, Half.back, flect, Half.tick] using h.fits_middle hx
  · have hy : S.c.Wy (S.t.back x) = S.c.Wy (S.t.fwd x) := by
      linarith only [h.tuned.joinY hx]
    have hi : S.c.turn S.middle.k (S.t.i x) =
        -S.c.Wi (S.t.back x) - S.c.Wi (S.t.fwd x) := by
      change S.c.turn S.c.k _ = _
      linarith only [h.tuned.joinI hx]
    pgrade [hy, hi] unfolding [Cal.inGrad, dock, Half.back, Half.fwd, Half.tick, flect]

namespace Valid

variable (h : S.Valid)
include h

theorem checked_half : S.Checked S.half 20 :=
  (h.backward.1.join h.spool_middle h.forward.1 h).mono h.small (by norm_num)

/-- Half-link traveling short to long. -/
theorem outbound (hx : un x ≺⟦S.g⟧ 1) :
    S.half.WithMatrix (S.sTip x) (S.lTip x) (S.outMat x) := by
  obtain ⟨hb, hf⟩ := h.windows hx
  rw [h.sTip_eq hx, h.lTip_eq hx]
  exact (h.backward.2 _ hb (by rw [Half.back, fst_pair])).join (h.join_middle hx)
    (h.forward.2 _ hf (by rw [Half.fwd, fst_pair])) h h.spool_middle

/-- Half-link traveling long to short. -/
theorem inbound (hx : un x ≺⟦S.g⟧ 1) :
    S.half.WithMatrix (uback (S.lTip x)) (uback (S.sTip x)) (S.inMat x) := by
  obtain ⟨hb, hf⟩ := h.windows hx
  rw [h.sTip_eq hx, h.lTip_eq hx, uback_uback]
  have hw := gust_reverse (h.join_middle hx)
  rw [uback_uback] at hw
  exact (h.backward.2 _ hf (by rw [Half.fwd, fst_pair])).join hw
    (h.forward.2 _ hb (by rw [Half.back, fst_pair])) h h.spool_middle

end Valid

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

/-!
## Joining half-links

Gradient equations and wind match at a station. The link is obtained by
joining at a long station; elimination of this station gives the formula
in terms of short bases.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

open Ul
open scoped Gauge Pair

variable [World] (S : Scene)

def link : Excursion := S.join S.half S.long S.half

/-- Short-to-long half-link in a link; `x` is both ends. -/
def outPatch (x : Ul Patch) := pair x.fst (S.t.elim x)

/-- Long-to-short half-link in a link, labeled in reverse. -/
def inPatch (x : Ul Patch) := pair (flect x.snd) (flect (S.t.elim x))

variable {S} {x a b : Ul Patch}

namespace Valid

variable (h : S.Valid)
include h

theorem turn_short (l) :
    S.c.turn S.short.k (S.t.J * (S.t.short.b + l)) =
      2 * S.halfTurn S.short + S.t.act / S.t.J * S.t.wind S.c.toCal S.t.short l := by
  unfold halfTurn Half.wind Cal.turn
  rw [S.short_b]
  grade h.small [h.tuned.act, h.tuned.J]

theorem turn_long (m) :
    S.c.turn S.long.k (S.t.J * (S.t.long.b + m)) =
      2 * S.halfTurn S.long + S.t.act / S.t.J * S.t.wind S.c.toCal S.t.long m := by
  unfold halfTurn Half.wind Cal.turn
  rw [S.long_b]
  grade h.small [h.tuned.act, h.tuned.J]

theorem join_short
    (he : b.fst = flect a.fst) (ha : a.fst.snd ≺⟦S.g⟧ 1)
    (hy : S.t.Gs S.c.toCal a = S.t.Gs S.c.toCal b)
    (hl : S.t.Gl S.c.toCal a + S.t.Gl S.c.toCal b +
      S.t.wind S.c.toCal S.t.short a.fst.snd = 0) :
    (S.gust S.short).Runs (uback (S.sTip a)) (S.sTip b) := by
  rw [uback_apply]
  apply gust_runs
  · simpa only [sTip, dock, Half.base, snd_pair, fst_pair] using h.fits_short ha
  pgrade h.small [h.tuned.Z, h.tuned.J, h.turn_short a.fst.snd, he, hy,
    eq_neg_of_add_eq_zero_right hl] unfolding [sTip, dock, Half.base, flect]

theorem join_long
    (he : b.snd = flect a.snd) (ha : a.snd.snd ≺⟦S.g⟧ S.t.long.b)
    (hy : S.t.Gu S.c.toCal a = S.t.Gu S.c.toCal b)
    (hm : S.t.Gm S.c.toCal a + S.t.Gm S.c.toCal b +
      S.t.wind S.c.toCal S.t.long a.snd.snd = 0) :
    (S.gust S.long).Runs (S.lTip a) (uback (S.lTip b)) := by
  rw [uback_apply]
  apply gust_runs
  · simpa only [lTip, dock, Half.base, snd_pair, fst_pair] using h.fits_long ha
  pgrade h.small [h.tuned.Z, h.tuned.J, h.turn_long a.snd.snd, he, hy,
    eq_neg_of_add_eq_zero_right hm] unfolding [lTip, dock, Half.base, flect]

theorem elim_good : Good S.g ⊤ S.t.elim 0 1 :=
  h.tuned.v.pair (h.tuned.m.mono (by grade h.small []))

theorem patches (hx : un x ≺⟦S.g⟧ 1) :
    un (S.outPatch x) ≺⟦S.g⟧ 1 ∧ un (S.inPatch x) ≺⟦S.g⟧ 1 := by
  have he := h.elim_good.close le_top one_ne_zero (y := x) (by rwa [sub_zero])
  rw [h.tuned.elim_zero, sub_zero] at he
  pgrade [he, hx] unfolding [outPatch, inPatch, flect]

theorem join_patches (hx : un x ≺⟦S.g⟧ 1) :
    (S.gust S.long).Runs (S.lTip (S.outPatch x)) (uback (S.lTip (S.inPatch x))) := by
  obtain ⟨hu, hm⟩ := h.tuned.long_eq hx
  apply h.join_long
  · rw [inPatch, outPatch, snd_pair, snd_pair]
  · rw [outPatch, snd_pair, Tuned.elim, snd_pair]
    pgrade h.small [h.tuned.long, (h.tuned.m.shift (y := x) (by rwa [sub_zero])).val]
  · exact sub_eq_zero.mp hu
  · rw [inPatch, outPatch, snd_pair]
    exact hm

theorem checked_link : S.Checked S.link 55 :=
  (h.checked_half.join h.spool_long h.checked_half h).mono h.small (by norm_num)

theorem link_path (hx : un x ≺⟦S.g⟧ 1) :
    S.link.WithMatrix
      (S.sTip (S.outPatch x))
      (uback (S.sTip (S.inPatch x)))
      (S.inMat (S.inPatch x) * S.outMat (S.outPatch x)) :=
  (h.outbound (h.patches hx).1).join (h.join_patches hx)
    (h.inbound (h.patches hx).2) h h.spool_long

end Valid
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

/-!
## Gate at the short station

Here we change coordinates between dimer variables and dock labels.
At the planar level, pass through the raw sites and their action momenta,
subtracting a gauge and distributing the short wind. Add the normal pair
at a scale making the symplectic factor the same in-plane and out-of-plane.

`gate` yields the label **before** winding. We also give formulas for
decoding. Reversal applies across this wind.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

open Ul
open scoped Gauge Pair

variable [World] (S : Scene)

/-- Raw readout to dimer, inverse of `enc`. -/
@[ultra] def read (q : Bool) (r : Ul Raw) : Ul State :=
  let x := r.fst.fst
  let f := r.fst.snd
  let u := r.snd.fst
  let v := r.snd.snd
  let t := S.t.ρ
  let τ := signQ q
  pair
    (pair ((x-v)/(2*τ*t)) ((f+u)/(τ*t^(2:ℕ))))
    (pair ((x+v)/(2*t^(2:ℕ))) ((u-f)/t))

def sx := S.t.Z * S.t.X
def sy := S.t.J * S.t.Y
def mass := S.t.act * S.t.E

def factor := -(S.mass * S.t.ρ ^ (3:ℕ))
def bulb := sqrt S.factor

@[ultra] def seat (q : Bool) (x : Ul Bed) :=
  S.t.base S.t.short (S.t.decode q x)

@[ultra] def unseat (q : Bool) (y : Ul Bed) :=
  pair (y.fst / S.sx - signQ q * S.t.A)
    ((y.snd - S.short.b) / S.sy - S.t.f)

/-- Port label before winding; input normal already in physical units. -/
@[ultra] def rim (q : Bool) (r : Ul Raw) (n : Ul Pair) :=
  let y := S.seat q r.fst
  let m := r.snd - S.t.shift.val q r.fst
  dock y
    (pair (S.refShort - S.mass / S.sx * m.fst)
      (-S.mass / S.sy * m.snd - S.c.turn S.short.k y.snd / 2))
    n

@[ultra] def gate (q : Bool) (x : Ul StateN) :=
  S.rim q (S.enc q x.fst) (S.bulb • x.snd)

@[ultra] def unroll (q : Bool) (d : Ul Dock) : Ul Raw :=
  let y := pair d.fst.fst.fst d.snd.fst
  let x := S.unseat q y
  let m :=
    pair (S.sx / S.mass * (S.refShort - d.fst.fst.snd))
      (-S.sy / S.mass * (d.snd.snd + S.c.turn S.short.k y.snd / 2))
  pair x (S.t.shift.val q x + m)

@[ultra] def ungate (q : Bool) (d : Ul Dock) : Ul StateN :=
  pair (S.read q (S.unroll q d)) (S.bulb⁻¹ • d.fst.snd)

/-- Reversal of raw momentum. -/
@[ultra] def swapP (p : Ul Bed) := pair p.fst (-p.snd)

@[ultra] def swapR (r : Ul Raw) := pair (flect r.fst) (swapP r.snd)

variable {S}

theorem sign_not (q : Bool) : signQ (!q) = -signQ q := by
  cases q <;> simp [signQ]

theorem sign_size (S : Scene) (q : Bool) : signQ q ≍⟦S.g⟧ 1 := by
  cases q
  · change (-1 : Ul ℝ) ≍⟦_⟧ _
    grade []
  · exact Gauge.Eqv.refl ..

namespace Valid

variable (h : S.Valid)
include h

theorem sx : S.sx ≍⟦S.g⟧ S.s (2 + Exp.n/2 + Exp.p) := by
  grade h.small [h.tuned.Z, h.tuned.X] unfolding [Scene.sx]

theorem sy : S.sy ≍⟦S.g⟧ S.s (Exp.w + Exp.n + 2*Exp.p - 1) := by
  grade h.small [h.tuned.J, h.tuned.Y] unfolding [Scene.sy]

abbrev massExp : ℚ := 4 + 2*Exp.n + 3*Exp.p
abbrev bulbExp : ℚ := (massExp + 3*Exp.χ) / 2

theorem mass : S.mass ≍⟦S.g⟧ S.s massExp := by
  grade h.small [h.tuned.act, h.tuned.E] unfolding [Scene.mass]

theorem factor_pos : 0 < S.factor := by
  unfold factor
  have hm : 0 < S.mass := mul_pos h.tuned.act_pos h.tuned.E_pos
  tide [hm, h.tuned.ρ_neg]

theorem bulb_sq : S.bulb ^ (2:ℕ) = S.factor := by
  unfold bulb
  transfer [h.factor_pos]
  exact fun hp => Real.sq_sqrt hp.le

theorem bulb : S.bulb ≍⟦S.g⟧ S.s bulbExp := by
  have hm : S.factor ≍⟦S.g⟧ S.s bulbExp ^ (2:ℕ) := by
    grade h.small [h.mass, h.tuned.ρ] unfolding [factor]
  tide [hm, h.bulb_sq]

theorem read_enc (q x) : S.read q (S.enc q x) = x := by
  pgrade h.small [S.sign_size q, h.tuned.ρ] unfolding [read, enc]

theorem enc_read (q r) : S.enc q (S.read q r) = r := by
  pgrade h.small [S.sign_size q, h.tuned.ρ] unfolding [read, enc]

theorem unseat_seat (q x) : S.unseat q (S.seat q x) = x := by
  pgrade h.small [S.short_b, h.tuned.Z, h.tuned.X, h.tuned.J, h.tuned.Y]
    unfolding [seat, unseat, Tuned.decode, Half.base, Scene.sx, Scene.sy]

theorem seat_unseat (q y) : S.seat q (S.unseat q y) = y := by
  pgrade h.small [S.short_b, h.tuned.Z, h.tuned.X, h.tuned.J, h.tuned.Y]
    unfolding [seat, unseat, Tuned.decode, Half.base, Scene.sx, Scene.sy]

theorem unroll_rim (q r n) : S.unroll q (S.rim q r n) = r := by
  simp only [unroll, rim, dock, fst_pair, snd_pair, pair_fst_snd, h.unseat_seat]
  pgrade h.small [h.sx, h.sy, h.mass]

theorem rim_unroll (q d) : S.rim q (S.unroll q d) d.fst.snd = d := by
  simp only [rim, unroll, fst_pair, snd_pair, h.seat_unseat]
  pgrade h.small [h.sx, h.sy, h.mass] unfolding [dock]

theorem ungate_gate (q x) : S.ungate q (S.gate q x) = x := by
  rw [ungate, gate, h.unroll_rim, h.read_enc]
  pgrade h.small [h.bulb] unfolding [rim, dock]

theorem gate_ungate (q d) : S.gate q (S.ungate q d) = d := by
  have hb : S.bulb ≠ 0 := by grade h.small [h.bulb]
  rw [gate, ungate, fst_pair, snd_pair, h.enc_read, smul_smul, mul_inv_cancel₀ hb,
    one_smul, h.rim_unroll]

end Valid

/-! ### Reversal -/

theorem seat_flect (S : Scene) (q x) :
    S.seat (!q) (flect x) = flect (S.seat q x) := by
  pgrade [sign_not q] unfolding [seat, Tuned.decode, flect, Half.base]

theorem shift_flect (S : Scene) (q x) :
    S.t.shift.val (!q) (flect x) = swapP (S.t.shift.val q x) := by
  pgrade [sign_not q] unfolding [Shift.val, swapP, flect]

@[ultra] def swapState (z : Ul State) : Ul State :=
  pair (pair z.fst.fst (-z.fst.snd)) (pair (-z.snd.fst) z.snd.snd)

theorem swapState_eq (z) : swapState z = Ul.std Dimer.turn z := by transfer; rfl

theorem swap_enc (S : Scene) (q z) :
    S.enc (!q) (swapState z) = swapR (S.enc q z) := by
  pgrade [sign_not q] unfolding [swapR, flect, swapP, enc, swapState]

theorem flect_flect (x) : flect (flect x) = x := by pgrade [] unfolding [flect]

theorem swapR_swapR (x) : swapR (swapR x) = x := by pgrade [] unfolding [swapR, flect, swapP]

variable (S)

/-- Label after winding, planar raw. -/
def post (q : Bool) (r : Ul Raw) := (S.gust S.short).f (S.rim q r 0)

/-- Label before winding, planar raw. -/
@[ultra] def pre (q : Bool) (r : Ul Raw) := S.rim q r 0

variable {S}

theorem Valid.reverse_post (h : S.Valid) (q r) :
    uback (S.post q r) = S.pre (!q) (swapR r) := by
  rw [uback_apply, post, pre, swapR]
  simp only [gust, rim, dock, fst_pair, snd_pair, S.seat_flect, S.shift_flect]
  pgrade h.small [h.sx, h.sy] unfolding [flect, swapP]

theorem Valid.post_reversed (h : S.Valid) (q r) :
    S.post (!q) (swapR r) = uback (S.pre q r) := by
  rw [← uback_uback (S.post ..), h.reverse_post, Bool.not_not, swapR_swapR]

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

/-!
## Launching and landing at short stations

Encode dimer states at the gate to launch a trip; the gate opens for
states up to size [-6]. Decode by the same gate upon landing.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

open Ul
open scoped Gauge Pair

variable [World] (S : Scene) (q : Bool)

def board : Step StateN Dock :=
  ⟨S.gate q, fun x => un x ≼⟦S.g⟧ S.s (-6)⟩

def launch : Step StateN Dock := (S.board q).trans (S.gust S.short)

def land : Step Dock StateN :=
  ⟨S.ungate q, fun d => un d ≼⟦S.g⟧ 1 ∧ S.Fits S.short d.snd.fst⟩

variable {S}

namespace Valid

variable (h : S.Valid)
include h

theorem enc_bound {x} (hx : un x ≼⟦S.g⟧ S.s (-6)) :
    un (S.enc q x) ≼⟦S.g⟧ S.s (-6) := by
  pgrade h.small [hx, S.sign_size q, h.tuned.ρ] unfolding [enc]

theorem decode_tiny {x} (hx : un x ≼⟦S.g⟧ S.s (-9)) :
    un (S.t.decode q x) ≺⟦S.g⟧ 1 := by
  pgrade h.small [hx, S.sign_size q, h.tuned.X, h.tuned.A, h.tuned.Y, h.tuned.f]
    unfolding [Tuned.decode]

theorem seat_fits {x} (hx : un x ≼⟦S.g⟧ S.s (-9)) :
    S.Fits S.short (S.seat q x).snd := by
  rw [seat, Half.base, snd_pair]
  exact h.fits_short (by pgrade [h.decode_tiny q hx])

theorem gate_fits {x} (hx : un x ≼⟦S.g⟧ S.s (-6)) :
    S.Fits S.short (S.gate q x).snd.fst := by
  rw [gate, rim, dock, snd_pair, fst_pair]
  apply h.seat_fits
  pgrade h.small [h.enc_bound q (x := x.fst) (by pgrade h.small [hx])]

theorem launch_dom {x} (hx : un x ≼⟦S.g⟧ S.s (-6)) :
    (S.launch q).dom x := ⟨hx, h.gate_fits q hx⟩

/-! ### Crude estimates up to arbitrary order: gate -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : Ul P}

private theorem shift_plot {p : Ul P → Ul Bed} (hp : Good S.g ⊤ p x (S.s (-100))) :
    Good S.g ⊤ (fun y => S.t.shift.val q (p y)) x (S.s (-1500)) := by
  unfold Shift.val
  ujet [hp]
  grade h.small [h.tuned.shift, S.sign_size q]

private theorem seat_plot {p : Ul P → Ul Bed} (hp : Good S.g ⊤ p x (S.s (-6))) :
    Good S.g ⊤ (fun y => S.seat q (p y)) x 1 := by
  unfold seat Half.base Tuned.decode
  ujet [hp]
  grade h.small [S.sign_size q, h.tuned.X, h.tuned.A, h.tuned.Y, h.tuned.f,
    h.tuned.Z, h.tuned.J, h.tuned.short]

private theorem rim_plot {r : Ul P → Ul Raw} {n : Ul P → Ul Pair}
    (hr : Good S.g ⊤ r x (S.s (-6))) (hn : Good S.g ⊤ n x (S.s (-6))) :
    Good S.g ⊤ (fun y => S.rim q (r y) (n y)) x (S.s (-2000)) := by
  have hy := h.seat_plot q hr.fst
  have ht := h.plot_turn h.spool_short (x := x)
    (p := fun y => (S.seat q (r y).fst).snd)
    ⟨0, by simpa only [S.s.zero] using hy.snd⟩
    (fun _ hnear => h.seat_fits q ((hr.fst.shift hnear).val.trans (by grade h.small [])))
  unfold rim dock
  ujet [hr, hn, id hy, id ht, h.shift_plot q (hr.fst.mono (by grade h.small []))]
  all_goals grade h.small [h.refShort_bound, h.sx, h.sy, h.mass]

theorem gate_plot {p : Ul P → Ul StateN} (hp : Good S.g ⊤ p x (S.s (-6))) :
    Good S.g ⊤ (fun y => S.gate q (p y)) x (S.s (-2000)) := by
  apply h.rim_plot
  · unfold enc
    ujet [hp] <;> grade h.small [S.sign_size q, h.tuned.ρ]
  · ujet [hp]
    grade h.small [h.bulb]

theorem safe_board : (S.board q).Safe S.s 2000 := by
  rw [← zero_add (2000 : ℚ)]
  apply Step.safe_of_plots h.small (-6) 0 2000 (by norm_num) (by norm_num) (by norm_num)
  · exact fun _ hx => hx
  · intro x y hx hy
    change un x ≼⟦S.g⟧ S.s (-6) at hx
    change un y ≼⟦S.g⟧ S.s (-6)
    tide [h.small.tiny, hx, hy]
  · exact fun hp _ => h.gate_plot q hp

theorem safe_launch : (S.launch q).Safe S.s 2100 :=
  ((h.safe_board q).trans (h.safe_gust h.spool_short) h.small).mono h.small (by norm_num)

/-! ### Decoding -/

private theorem unseat_plot {p : Ul P → Ul Bed} (hp : Good S.g ⊤ p x 1) :
    Good S.g ⊤ (fun y => S.unseat q (p y)) x (S.s (-100)) := by
  unfold unseat
  ujet [hp]
  all_goals grade h.small [h.sx, h.sy, S.sign_size q, h.tuned.A, h.tuned.f,
    h.spool_short.tiny]

private theorem unroll_plot {p : Ul P → Ul Dock} (hp : Good S.g ⊤ p x 1)
    (hd : ∀ y, un (y-x) ≺⟦S.g⟧ 1 → S.Fits S.short (p y).snd.fst) :
    Good S.g ⊤ (fun y => S.unroll q (p y)) x (S.s (-1800)) := by
  have hx := h.unseat_plot q (hp.fst.fst.fst.pair hp.snd.fst)
  have ht := h.plot_turn h.spool_short ⟨0, by rw [S.s.zero]; exact hp.snd.fst⟩ hd
  simp only [unroll, snd_pair]
  ujet [hp, id hx, id ht, h.shift_plot q hx]
  all_goals grade h.small [h.sx, h.sy, h.mass, h.refShort_bound]

private theorem ungate_plot {p : Ul P → Ul Dock} (hp : Good S.g ⊤ p x 1)
    (hd : ∀ y, un (y-x) ≺⟦S.g⟧ 1 → S.Fits S.short (p y).snd.fst) :
    Good S.g ⊤ (fun y => S.ungate q (p y)) x (S.s (-2000)) := by
  unfold ungate read
  ujet [hp, h.unroll_plot q hp hd]
  all_goals grade h.small [h.tuned.ρ, S.sign_size q, h.bulb]

theorem safe_land : (S.land q).Safe S.s 2100 := by
  refine Step.Safe.mono ?_ h.small (show (6:ℚ)+2000 ≤ 2100 by norm_num)
  apply Step.safe_of_plots h.small 0 _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [S.s.zero]; exact fun _ hd => hd.1
  · intro x y hx hy
    refine ⟨?_, hx.2.stable h.spool_short (by pgrade h.small [hy])⟩
    tide [hx.1, hy, h.small.tiny]
  · rw [S.s.zero]
    exact fun hp hd => h.ungate_plot q hp (fun y hy => (hd y hy).2)

/-! ### Normal on each side -/

theorem normal_launch {x} (hx : (S.launch q).dom x) v :
    (ud (S.launch q).f x v).fst.snd = S.bulb • v.snd := by
  have hd := (h.safe_launch q).diff hx
  rw [← ud_fst hd, ← ud_snd hd.fst]
  have e : (fun y => ((S.launch q).f y).fst.snd) = (fun y => S.bulb • y.snd) := by
    funext y
    simp only [launch, Step.trans, board, gust, gate, rim, dock, fst_pair, snd_pair]
  rw [e]
  udiff
  rw [zero_smul, zero_add]

theorem normal_land {x} (hx : (S.land q).dom x) v :
    (ud (S.land q).f x v).snd = S.bulb⁻¹ • v.fst.snd := by
  rw [← ud_snd ((h.safe_land q).diff hx)]
  simp only [land, ungate, snd_pair]
  udiff
  rw [zero_smul, zero_add]

end Valid

/-! ### Runs at planar states -/

theorem gate_plane (S : Scene) (q : Bool) (x) :
    S.gate q (pair x 0) = S.pre q (S.enc q x) := by
  rw [gate, fst_pair, snd_pair, smul_zero]; rfl

theorem launch_eq (S : Scene) (q : Bool) (x) :
    (S.launch q).f (pair x 0) = S.post q (S.enc q x) := by
  change (S.gust S.short).f (S.gate q _) = _
  rw [gate_plane]
  rfl

theorem Valid.launch_plane (h : S.Valid) {x} (hx : un x ≼⟦S.g⟧ S.s (-6)) :
    (S.launch q).Runs (pair x 0) (S.post q (S.enc q x)) :=
  ⟨h.launch_dom q (by pgrade h.small [hx]), S.launch_eq ..⟩

theorem Valid.land_plane (h : S.Valid) {x} (hx : un x ≼⟦S.g⟧ S.s (-6))
    (hp : un (S.pre q (S.enc q x)) ≼⟦S.g⟧ 1) :
    (S.land q).Runs (S.pre q (S.enc q x)) (pair x 0) := by
  rw [← gate_plane] at hp ⊢
  exact ⟨⟨hp, h.gate_fits q (by pgrade h.small [hx])⟩, h.ungate_gate ..⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

/-!
## Raw bond law

A bond is specified by two endpoint positions and the momenta dictated by
the link action gradients. This is the key exact implication for a **direct**
step: the link will run from the left state and hit the right state.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

open Ul
open scoped Gauge Pair

variable [World] (S : Scene)

def SmallRaw (r : Ul Raw) : Prop := un r.fst ≼⟦S.g⟧ S.s (-9)

/-- Two-site bond at a pair of raw states. -/
structure Bond (q : Bool) (r w : Ul Raw) : Prop where
  small : S.SmallRaw r
  small' : S.SmallRaw w
  left : r.snd = S.t.grad S.c.toCal q r.fst w.fst
  right : swapP w.snd = S.t.grad S.c.toCal q (flect w.fst) (flect r.fst)

def ends (q : Bool) (r w : Ul Raw) := S.t.ends q r.fst w.fst

variable {S} {q : Bool} {r w : Ul Raw}

theorem swapP_swapP (p) : swapP (swapP p) = p := by pgrade [] unfolding [swapP]

theorem SmallRaw.swap (hr : S.SmallRaw r) : S.SmallRaw (swapR r) := by
  unfold SmallRaw at *
  have he : un (swapR r).fst = un r.fst := by
    rw [swapR, fst_pair, flect, Ul.un_pair, Ul.un_neg, ← Ul.un_prod]
  rwa [he]

theorem Bond.swap (b : S.Bond q r w) :
    S.Bond q (swapR w) (swapR r) where
  small := b.small'.swap
  small' := b.small.swap
  left := by simpa only [swapR, snd_pair, fst_pair] using b.right
  right := by simpa only [swapR, snd_pair, fst_pair, swapP_swapP, flect_flect] using b.left

theorem ends_swap (S : Scene) (q r w) :
    S.ends q (swapR w) (swapR r) =
      pair (flect (S.ends q r w).snd) (flect (S.ends q r w).fst) := by
  pgrade [sign_not q] unfolding [ends, Tuned.ends, Tuned.decode, swapR, flect]

theorem Bond.tiny (b : S.Bond q r w) (h : S.Valid) :
    un (S.ends q r w) ≺⟦S.g⟧ 1 := by
  pgrade [h.decode_tiny q b.small, h.decode_tiny (!q) b.small'] unfolding [ends, Tuned.ends]

theorem Bond.patch_swap (b : S.Bond q r w) (h : S.Valid) :
    S.outPatch (S.ends q (swapR w) (swapR r)) = S.inPatch (S.ends q r w) := by
  rw [ends_swap, outPatch, fst_pair, h.tuned.elim_flect (b.tiny h), inPatch]

theorem Bond.post_eq (b : S.Bond q r w) (h : S.Valid) :
    S.post q r = S.sTip (S.outPatch (S.ends q r w)) := by
  simp only [post, gust, rim, b.left, Tuned.grad, dock, sTip,
    outPatch, ends, seat, Tuned.ends, fst_pair, snd_pair, Half.base]
  rw [h.turn_short]
  pgrade h.small [h.tuned.Z, h.tuned.J, h.tuned.X, h.tuned.Y, h.tuned.act, h.tuned.E]
    unfolding [sx, sy, mass]

theorem Bond.pre_eq (b : S.Bond q r w) (h : S.Valid) :
    S.pre (!q) w = uback (S.sTip (S.inPatch (S.ends q r w))) := by
  rw [← b.patch_swap h, ← b.swap.post_eq h, h.reverse_post, swapR_swapR]

theorem Bond.link (b : S.Bond q r w) (h : S.Valid) :
    S.link.WithMatrix (S.post q r) (S.pre (!q) w) (S.linkMat q r.fst w.fst) := by
  rw [b.post_eq h, b.pre_eq h]
  exact h.link_path (b.tiny h)

theorem Bond.pre_near (b : S.Bond q r w) (h : S.Valid) :
    un (S.pre (!q) w - S.c.dst S.c.point) ≺⟦S.g⟧ 1 := by
  have ha := (h.patches (b.tiny h)).2
  rw [b.pre_eq h, h.sTip_eq ha, uback_uback]
  exact h.focus.dst.close le_top one_ne_zero
    (Valid.point_plane ((h.windows ha).1.trans h.r_tiny))

theorem Bond.pre_bounded (b : S.Bond q r w) (h : S.Valid) :
    un (S.pre (!q) w) ≼⟦S.g⟧ 1 := by
  pgrade [b.pre_near h, h.focus.dst.val]

theorem SmallRaw.gust (hr : S.SmallRaw r) (h : S.Valid) (q : Bool) :
    (S.gust S.short).Runs (S.pre q r) (S.post q r) := by
  apply Step.runs
  change S.Fits S.short (S.pre q r).snd.fst
  simpa only [pre, rim, dock, snd_pair, fst_pair] using h.seat_fits q hr

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

/-!
## Dimer step

A dimer is two links, strong then weak, with wind between. Sometimes we
start midway, and go just through the weak link. We define the direct state
step in each case. Show it is safe (plot and tube control), that physical
travel is realized between its bookends (with variants needed later), and
how planar bond laws give the value and normal matrix.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

open Ul
open scoped Gauge Pair

variable [World] (S : Scene)

/-- Actual trip after launching (`true` for full dimer). -/
def voyage : Bool → Excursion
  | true => S.join S.link S.short S.link
  | false => S.link

/-- Direct step on dimer states. -/
def tack (q : Bool) : Step StateN StateN :=
  ((S.launch q).trans (S.voyage q)).trans (S.land true)

variable {S}

namespace Valid

variable (h : S.Valid)
include h

theorem checked_voyage : ∀ q, S.Checked (S.voyage q) 125
  | true => (h.checked_link.join h.spool_short h.checked_link h).mono
      h.small (by norm_num)
  | false => h.checked_link.mono h.small (by norm_num)

theorem safe_tack (q) : (S.tack q).Safe S.s 5000 :=
  (((h.safe_launch q).trans (h.checked_voyage q).safe h.small).trans
    (h.safe_land true) h.small).mono h.small (by norm_num)

/-- Tickets between launches. One option stops at the last station
before winding; the other includes this wind. -/
theorem tickets (q) :
    ∃ fee more : Ul StateN → Ul Pair, ∀ x, (S.tack q).dom x →
      let y := (S.tack q).f x
      let d := (S.launch q).f x
      (S.launch q).dom x ∧
        Sails S.T S.t.u .past .future d (S.gate true y) (fee x) ∧
        Sails S.T S.t.u .past .past d ((S.launch true).f y) (more x) ∧
        Cts fee x ∧ Cts more x := by
  obtain ⟨fare, hfare⟩ := (h.checked_voyage q).fare
  let fee x := fare ((S.launch q).f x)
  let endpt x := (S.voyage q).f ((S.launch q).f x)
  refine ⟨fee, fun x => fee x + S.windPayment (endpt x), ?_⟩
  intro x hx y d
  have ha := hx.1.1
  have hb := hx.1.2
  obtain ⟨hsail, hct⟩ := hfare ((S.launch q).f x) hb
  have he : S.gate true y = endpt x := h.gate_ungate ..
  change _ ∧ _ ∧ Sails _ _ _ _ _ ((S.gust S.short).f (S.gate true y)) _ ∧ _
  rw [he]
  have hw := h.sail_gust h.spool_short (x := endpt x) hx.2.2 hsail.2.1
  have hi := UCont.cts ((h.safe_launch q).diff ha)
  have he' := UCont.cts ((h.checked_voyage q).safe.diff hb)
  exact ⟨ha, hsail, hsail.trans hw.1 h.setup, hct.comp hi,
    (hct.comp hi).add (hw.2.comp (he'.comp hi))⟩

end Valid

structure Transfer (S : Scene) (q : Bool) (x y : Ul State) (A : Ul Pair.End) :
    Prop extends (S.tack q).Runs (pair x 0) (pair y 0) where
  normal v : (ud (S.tack q).f (pair x 0) v).snd = uclm A v.snd

/-- Bond in dimer coordinates. -/
def Edge (S : Scene) (q : Bool) (x y : Ul State) :=
  S.Bond q (S.enc q x) (S.enc (!q) y)

namespace Valid

variable (h : S.Valid) {q : Bool} {x y z : Ul State}
include h

private theorem via_voyage
    (hx : un x ≼⟦S.g⟧ S.s (-6))
    (hz : un z ≼⟦S.g⟧ S.s (-6))
    (hp : un (S.pre true (S.enc true z)) ≼⟦S.g⟧ 1)
    {A} (hv : (S.voyage q).WithMatrix
      (S.post q (S.enc q x)) (S.pre true (S.enc true z)) A) : S.Transfer q x z A := by
  have hl := h.launch_plane q hx
  have he := h.land_plane true hz hp
  have hm := hl.trans hv.toRuns
  refine ⟨hm.trans he, fun v => ?_⟩
  have hs := h.safe_launch q
  have ht := (h.checked_voyage q).safe
  rw [tack, (hs.trans ht h.small).ud_trans (h.safe_land true) hm he.dom,
    hs.ud_trans ht hl hv.dom, h.normal_land true he.dom, hv.normal,
    h.normal_launch q hl.dom, uclm_smul_input, smul_smul, inv_mul_cancel₀, one_smul]
  exact (h.bulb.2.ne_zero (S.s.pos _).ne')

theorem from_weak
    (hx : un x ≼⟦S.g⟧ S.s (-6))
    (hz : un z ≼⟦S.g⟧ S.s (-6))
    (b : S.Edge false x z) :
    S.Transfer false x z (S.edgeMat false x z) := by
  have hp := Bond.pre_bounded b h
  have hb := Bond.link b h
  exact h.via_voyage hx hz hp hb

theorem from_dimer
    (hx : un x ≼⟦S.g⟧ S.s (-6))
    (hz : un z ≼⟦S.g⟧ S.s (-6))
    (a : S.Edge true x y) (b : S.Edge false y z) :
    S.Transfer true x z (S.edgeMat false y z * S.edgeMat true x y) := by
  have hp := Bond.pre_bounded b h
  have hb := Bond.link b h
  have ha := Bond.link a h
  have hw := (Bond.small b).gust h false
  have hv := ha.join hw hb h h.spool_short
  exact h.via_voyage hx hz hp hv

end Valid
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene
