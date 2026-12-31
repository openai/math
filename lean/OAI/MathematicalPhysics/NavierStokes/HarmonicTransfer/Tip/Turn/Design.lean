module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Stretch.Gear
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BoxCoordinateEstimates

/-!
# The stretch design

Here we choose horizontal and vertical stretch mechanisms (`H`, `V`)
from turn parameters alone. The segment design will also include
a choice of stage schedule and a terminal radius profile.

## Choosing two drives

* Horizontal drive. Panel near each area center gets the spike,
  support width `w / 2`, no jump. Paired against a collar-band at
  each guide (linear near the guide).
* Vertical drive. Height near each guide gets the spike, and we
  also make the final gap adjustment using the jump; the chord
  width is `.9`. Paired against a single collar in the area
  coordinate (linear around the whole data region).

Here "support width" refers to the stretch cutoff radius `W`.
In horizontal the collar has short flanks of this width; vertical
can afford generous flanks.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip
open Analysis.AsymptoticField ScalarLine Set
open scoped FastCol
variable [Scale]

namespace Turn
open Stretch

variable (T : Turn)

/-- Spike scale. -/
def mu := T.w ^ 4 / clogN ^ 2

def band : Collar := ⟨T.h, T.w / 2⟩
def cuff : Collar := ⟨T.radius ^ 2, 9 * T.radius ^ 2⟩

/-- Support bound on the meridian plane. -/
def span := 100 * T.radius ^ 2

namespace Good

variable {T : Turn} (h : T.Good)
include h

theorem w_small : T.w < 1 / 100 := by ctrop [h.w_arch]
theorem span_big : T.R + 10 ≤ T.span := by
  have := h.radius_sq
  unfold radius at this
  unfold span radius
  linarith only [this, h.one_le]
theorem span_one : 1 ≤ T.span := by linarith [h.span_big, h.one_le]
theorem span_n : ‖T.span‖ = 1 := by unfold span; trop [h.radius_n]

theorem center_pos (i) : 0 < T.center i := (inv_pos.mpr h.rp).trans_le (h.lower i)
theorem w_center (i) : T.w ≺ₐ T.center i := by
  ctrop [h.w_arch, h.lower i, h.rp, h.limited]
theorem apart : T.w < |T.center true - T.center false| := by ctrop [h.sep, h.w_arch]

theorem mp : 0 < T.mu := div_pos (pow_pos h.w_pos _) (pow_pos clogN_pos _)
theorem mn : ‖T.mu‖ = 1 := by unfold mu; trop [h.w_norm, norm_clogN]
theorem cusp_small : T.cusp < T.mu := by
  unfold cusp mu
  ctrop [h.w_pos, h.w_arch, clogN_pos]

theorem band_ok : T.band.OK := by
  change Collar.OK ⟨_, _⟩
  exact ⟨⟨h.h_pos.le, div_pos h.w_pos (by norm_num)⟩, h.hn.le,
    by change ‖T.w / 2‖ = 1; trop [h.w_norm]⟩

theorem cuff_ok : T.cuff.OK := by
  have p := pow_pos h.radius_pos 2
  exact ⟨⟨p.le, mul_pos (by norm_num) p⟩, by change ‖T.radius ^ 2‖ ≤ 1; trop [h.radius_n],
    by change ‖9 * T.radius ^ 2‖ = 1; trop [h.radius_n]⟩

theorem band_width : T.band.a + T.band.b < topZ := by
  change T.h + T.w / 2 < _
  unfold topZ
  linarith [h.h_le, h.w_small]

end Good

variable [Params]

def maxExp : 𝓡 := ds 120
@[trop_rule] theorem norm_maxExp : ‖maxExp‖ = de 120 := norm_cpowN _
theorem maxExp_pos : 0 < maxExp := cpowN_pos _
theorem maxExp_large [FarApart] : 1 < ‖maxExp‖ := by trop
theorem maxExp_big [FarApart] : 1 ≤ maxExp := by
  ctrop (mode := fine) [maxExp_large, maxExp_pos]

def H : Drive where
  p := ⟨⟨T.w / 2, T.mu, maxExp, 0⟩, T.center⟩
  c := T.band.pair guideZ

def V : Drive where
  p := ⟨⟨9 / 10, T.mu, maxExp, 9 / 50⟩, guideZ⟩
  c := T.cuff.reed

namespace Good

variable {T : Turn} (h : T.Good)
include h

theorem horiz [FarApart] : T.H.Good where
  duet := by
    refine ⟨?_, ?_⟩
    · show Recipe.Good ⟨T.w / 2, T.mu, maxExp, 0⟩
      have wp := h.w_pos
      refine ⟨div_pos wp (by norm_num), ?_, ?_, h.mp, h.mn, ?_,
        maxExp_big, maxExp_large, le_rfl, by change 0 ≤ 2 * (T.w / 2) ^ 2 / 9; positivity⟩
      · change ‖T.w / 2‖ = 1; trop [h.w_norm]
      · change T.w / 2 ≤ 1; linarith [h.w_small]
      change T.mu * clogN ≺ₐ (T.w / 2) ^ 2
      unfold mu; ctrop [wp, h.w_arch]
    · change 2 * (T.w / 2) < _
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact h.apart
  collar := h.band_ok.good_pair _
  slope y := by
    obtain ⟨b, hb⟩ := choose_side y
    have e := (h.band_ok.pair_eq b (h.band_width.le.trans (far_dist hb))).2
    change -(3 / 4) ≤ T.w / 2 / 2 * (T.band.pair guideZ).d y ∧ (T.band.pair guideZ).d y ≤ 1
    rw [e]
    apply h.band_ok.slope (half_pos h.w_pos).le
    change T.w / 2 * (T.h + T.w / 2) ≤ T.w / 2
    exact mul_le_of_le_one_right (half_pos h.w_pos).le (by linarith only [h.h_le, h.w_small])

theorem vert [FarApart] : T.V.Good where
  duet := by
    refine ⟨?_, ?_⟩
    · show Recipe.Good ⟨9 / 10, T.mu, maxExp, 9 / 50⟩
      refine ⟨?_, ?_, ?_, h.mp, h.mn, ?_, maxExp_big, maxExp_large, ?_, ?_⟩
      · norm_num
      · change ‖(9 / 10 : 𝓡)‖ = 1; trop
      · norm_num
      · change T.mu * clogN ≺ₐ (9 / 10) ^ 2
        unfold mu; ctrop [h.w_arch]
      · norm_num
      · norm_num
    · change 2 * (9 / 10) < |topZ - -topZ|
      norm_num [topZ]
  collar := h.cuff_ok.good
  slope y := by
    apply h.cuff_ok.slope (by change 0 ≤ (9 : 𝓡) / 10; norm_num)
    change 9 / 10 * (T.radius ^ 2 + 9 * T.radius ^ 2) ≤ 9 * T.radius ^ 2
    exact le_of_eq (by ring)

theorem h_core {z b} (hz : |z - guideZ b| ≤ T.h) :
    T.H.c.f z = z - guideZ b ∧ T.H.c.d z = 1 := by
  have hz' : |z - guideZ b| ≤ topZ :=
    hz.trans ((le_add_of_nonneg_right h.band_ok.pos.le).trans h.band_width.le)
  obtain ⟨e, e'⟩ := h.band_ok.pair_eq b (h.band_width.le.trans (far_dist (side_of_dist hz')))
  obtain ⟨a, a'⟩ := h.band_ok.core hz
  exact ⟨e.trans a, e'.trans a'⟩

theorem h_guide (b) : T.H.c.f (guideZ b) = 0 ∧ T.H.c.d (guideZ b) = 1 := by
  simpa using h.h_core (z := guideZ b) (b := b) (by simpa using h.h_pos.le)

theorem h_out {z} (hz : ∀ b, T.h + T.w / 2 ≤ |z - guideZ b|) :
    T.H.c.f z = 0 ∧ T.H.c.d z = 0 := by
  obtain ⟨e, e'⟩ := h.band_ok.pair_eq true (hz _)
  obtain ⟨a, a'⟩ := h.band_ok.out (hz true)
  exact ⟨e.trans a, e'.trans a'⟩

theorem h_axis (i) : T.H.p.r.W ≤ |0 - T.H.p.c i| := by
  change T.w / 2 ≤ |0 - T.center i|
  rw [zero_sub, abs_neg]
  ctrop [h.w_center i]

theorem v_core {a} (ha : |a| ≤ T.radius ^ 2) : T.V.c.f a = a ∧ T.V.c.d a = 1 :=
  h.cuff_ok.core ha

theorem v_axis : T.V.c.f 0 = 0 := (h.v_core (by rw [abs_zero]; exact sq_nonneg _)).1

end Good

/-! ## Vertical scalar map in gap coordinates -/

section Vertical

def rise := T.V.p.φ
def ratio := T.V.p.ρ

omit [Params] in
theorem z_space : (9 / 10 : 𝓡) < topZ := by norm_num [topZ]

theorem uses_side {b z} (s : side b z) : T.V.p.uses b z :=
  z_space.trans_le (far_dist s)

theorem uses_guide (b) : T.V.p.uses b (guideZ b) :=
  T.uses_side (by simpa [side, gap_guide] using topZ_pos.le)

namespace Good
variable [FarApart] {T : Turn} (h : T.Good) {E : 𝓡} (hE : 1 ≤ E)
include h hE

theorem gap_rise {b z} (hu : T.V.p.uses b z) :
    gap b (T.rise E z) = T.V.p.r.f E (gap b z) := by
  have e : T.rise E z = guideZ b + T.V.p.r.f E (z - guideZ b) :=
    h.vert.duet.φ_eq hE hu
  rw [e, gap_eq, add_sub_cancel_left, gap_eq]
  cases b
  · simp [inward]
  · simp [-neg_sub, inward, h.vert.duet.toGood.f_neg hE]

omit hE in
theorem ratio_eq {b z} (hu : T.V.p.uses b z) :
    T.ratio E z = T.V.p.r.d E (gap b z) := by
  have e : T.ratio E z = T.V.p.r.d E (z - guideZ b) :=
    h.vert.duet.ρ_eq _ hu
  rw [e, gap_eq]
  cases b <;> simp [-neg_sub, inward]

theorem rise_guide (b) : T.rise E (guideZ b) = guideZ b := by
  have e : T.rise E (guideZ b) = guideZ b + T.V.p.r.f E (guideZ b - guideZ b) :=
    h.vert.duet.φ_eq hE (T.uses_guide b)
  simpa using e

theorem ratio_guide (b) : T.ratio E (guideZ b) = E := by
  rw [h.ratio_eq (T.uses_guide b), gap_guide, h.vert.duet.toGood.d_zero hE]

theorem v_road : Road (T.rise E) (T.ratio E) := h.vert.duet.road hE

theorem rise_zero : T.rise E 0 = 0 :=
  h.vert.duet.φ_out hE (fun b => by
    change (9 / 10 : 𝓡) ≤ |0 - guideZ b|
    simpa [abs_guide] using z_space.le)

theorem rise_inside {z} (hz : |z| < topZ) : |T.rise E z| < topZ := by
  have l := (h.v_road hE).strict
  have a := h.rise_guide hE false
  have b := h.rise_guide hE true
  change T.rise E (-topZ) = -topZ at a
  change T.rise E topZ = topZ at b
  exact abs_lt.mpr ⟨a.ge.trans_lt (l (abs_lt.mp hz).1), (l (abs_lt.mp hz).2).trans_le b.le⟩

end Good
end Vertical
end Turn

/-!
## Oriented stretch gears

`Turn.roll` and `Turn.unroll` are the generating-function maps on the
area-height meridian, using horizontal or vertical orientation as
specified by a Boolean. We give global analytic bounds as well as
the important pointwise identities, in preparation for revolving
the maps.
-/

namespace Turn
open Stretch Function

variable [Params]

def roll (T : Turn) (v : Bool) (E F : 𝓡) : 𝓡 → 𝓡 × 𝓡 → 𝓡 × 𝓡 :=
  if v then (T.V.gear E F).rev.back else (T.H.gear E F).run

def unroll (T : Turn) (v : Bool) (E F : 𝓡) : 𝓡 → 𝓡 × 𝓡 → 𝓡 × 𝓡 :=
  if v then (T.V.gear E F).rev.run else (T.H.gear E F).back

namespace Good

variable [FarApart] {T : Turn} (h : T.Good)
include h

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  {e f t : X → 𝓡} {p : X → 𝓡 × 𝓡}

theorem regular_roll (v : Bool) (re : Regular e) (rf : Regular f) (rt : Regular t) (rp : Regular p)
    (ge : ∀ x, 1 ≤ e x) (gf : ∀ x, e x ≤ f x) :
    Regular (fun x => T.roll v (e x) (f x) (t x) (p x)) ∧
    Regular (fun x => T.unroll v (e x) (f x) (t x) (p x)) := by
  cases v
  · have g := h.horiz.family re rf ge gf
    exact ⟨g.regular_run rt rp, g.regular_back rt rp⟩
  · have g := (h.vert.family re rf ge gf).reverse
    exact ⟨g.regular_back rt rp, g.regular_run rt rp⟩

end

variable {E F : 𝓡} (hE : 1 ≤ E) (hF : E ≤ F)
include hE hF

theorem left (v t) : LeftInverse (T.unroll v E F t) (T.roll v E F t) := by
  cases v
  · exact (h.horiz.good hE hF).left t
  · exact (h.vert.good hE hF).reverse.right t

theorem right (v t) : RightInverse (T.unroll v E F t) (T.roll v E F t) := by
  cases v
  · exact (h.horiz.good hE hF).right t
  · exact (h.vert.good hE hF).reverse.left t

theorem jac_roll (v t p) : Meridian.jac (T.roll v E F t) p = 1 := by
  cases v
  · exact (h.horiz.good hE hF).jac_run t p
  · exact (h.vert.good hE hF).reverse.jac_back t p

theorem jet_roll (v p) :
    PositiveOrderJetBound (dirs (‖E / F‖ ^ 2)) (uncurry (T.roll v E F)) p (dirs 1) ∧
    PositiveOrderJetBound (dirs (‖E / F‖ ^ 2)) (uncurry (T.unroll v E F)) p (dirs 1) := by
  have pos : 0 < ‖E / F‖ := by ctrop (mode := fine) [hE, hF]
  have le : ‖E / F‖ ≤ 1 := by ctrop (mode := fine) [hE, hF]
  cases v
  · have g := h.horiz.good hE hF
    have m := h.horiz.mixed hE hF
    exact ⟨(g.jet_run pos le m p).toMap, (g.jet_back pos le m p).toMap⟩
  · have g := (h.vert.good hE hF).reverse
    have m t x y : ‖E / F‖ ≤ ‖(T.V.gear E F).rev.mixed t x y‖ := by
      rw [Gear.mixed_rev]; apply h.vert.mixed hE hF
    exact ⟨(g.jet_back pos le m p).toMap, (g.jet_run pos le m p).toMap⟩

omit h hE hF [FarApart] in
private theorem roll_v (T : Turn) (E F t) (p) :
    T.roll true E F t p = ((T.V.gear E F).run t p.swap).swap := rfl

theorem roll_start (v) {t} (ht : t ≤ 1 / 10) (p) : T.roll v E F t p = p := by
  have e : throttle t = 0 := cstep_zero_of_nonpos (by linarith)
  cases v
  · exact (h.horiz.good hE hF).still e p
  · rw [roll_v, (h.vert.good hE hF).still e, Prod.swap_swap]

omit h hE hF [FarApart] in
theorem roll_end (T : Turn) (v E F) {t} (ht : 9 / 10 ≤ t) :
    T.roll v E F t = T.roll v E F 1 := by
  have e : throttle t = throttle 1 := by
    unfold throttle
    rw [cstep_one_of_one_le (by linarith), cstep_one_of_one_le (by norm_num)]
  cases v
  · exact (T.H.gear E F).plateau e
  · funext p
    rw [roll_v, roll_v, (T.V.gear E F).plateau e]

omit hF in
theorem roll_same (v t p) : T.roll v E E t p = p := by
  cases v
  · exact h.horiz.run_same hE t p
  · rw [roll_v, h.vert.run_same hE, Prod.swap_swap]

theorem roll_support (v t) {p : 𝓡 × 𝓡} (hp : T.span ≤ |p.1| ∨ T.span ≤ |p.2|) :
    T.roll v E F t p = p := by
  have top : (topZ : 𝓡) ≤ 1 := by norm_num [topZ]
  have far {a b : 𝓡} (ha : T.span ≤ |a|) (hb : |b| ≤ T.R) :
      1 ≤ |a - b| := by
    have r := abs_sub_le a b 0
    rw [sub_zero, sub_zero] at r
    linarith only [r, ha, hb, h.span_big]
  have z {a : 𝓡} (ha : T.span ≤ |a|) (b) :=
    far ha ((abs_guide b).trans_le (top.trans h.one_le))
  cases v
  · refine h.horiz.run_out hE hF t p.1 p.2 (hp.imp ?_ (fun l => h.h_out
      (fun b => h.band_width.le.trans (top.trans (z l b)))))
    exact fun l i => h.horiz.duet.w_le.trans
      (far l ((abs_of_pos (h.center_pos i)).trans_le (h.upper i)))
  · rw [roll_v]
    refine congrArg Prod.swap (h.vert.run_out hE hF t p.2 p.1
      (hp.symm.imp (fun l i => h.vert.duet.w_le.trans (z l i)) ?_))
    intro l
    apply h.cuff_ok.out (le_trans _ l)
    change T.radius ^ 2 + 9 * T.radius ^ 2 ≤ 100 * T.radius ^ 2
    linarith only [h.radius_sq_one]

theorem roll_axis (v t p) : (T.roll v E F t p).1 = 0 ↔ p.1 = 0 := by
  cases v
  · exact (h.horiz.good hE hF).vertical_line
      (sub_eq_zero.mpr (h.horiz.duet.back_out hE (hE.trans hF) h.h_axis)) t p
  · exact (h.vert.good hE hF).horizontal_line h.v_axis t p.swap

theorem roll_guide (v t p b) : (T.roll v E F t p).2 = guideZ b ↔ p.2 = guideZ b := by
  cases v
  · exact (h.horiz.good hE hF).horizontal_line (h.h_guide b).1 t p
  · have bg : T.V.p.back E F (guideZ b) = guideZ b := by
      have e : T.V.p.back E F (T.rise F (guideZ b)) = T.rise E (guideZ b) :=
        h.vert.duet.back_φ (hE.trans hF) _ _
      rwa [h.rise_guide (hE.trans hF), h.rise_guide hE] at e
    exact (h.vert.good hE hF).vertical_line (sub_eq_zero.mpr bg) t p.swap

theorem roll_h_out (a z)
    (off : (∀ i, T.w / 2 ≤ |a - T.center i|) ∨ (∀ b, T.h + T.w / 2 ≤ |z - guideZ b|)) :
    T.roll false E F 1 (a, z) = (a, z) :=
  h.horiz.run_out hE hF 1 a z (off.imp id h.h_out)

theorem roll_h (a) {z b} (hz : |z - guideZ b| ≤ T.h) :
    T.roll false E F 1 (T.H.p.back E F a, z) =
      (a, guideZ b + T.H.p.rate E F a * (z - guideZ b)) := by
  have e := h.horiz.run_core hE hF a (h.h_core hz).2
  rw [(h.h_core hz).1] at e
  exact e.trans (congrArg (fun y => (a, y)) (by ring))

theorem roll_v_core (z) {a} (ha : |a| ≤ T.radius ^ 2) :
    T.roll true E F 1 (a, T.V.p.back E F z) =
      (T.V.p.rate E F z * a, z) := by
  have e := h.vert.run_core hE hF z (h.v_core ha).2
  rw [(h.v_core ha).1] at e
  exact congrArg Prod.swap (e.trans (congrArg (fun y => (z, y)) (by ring)))

theorem roll_v_rise (z) {a} (ha : |a| ≤ T.radius ^ 2) :
    T.roll true E F 1 (a, T.rise E z) =
      (T.ratio E z / T.ratio F z * a, T.rise F z) := by
  have e := h.roll_v_core hE hF (T.V.p.φ F z) ha
  rw [h.vert.duet.back_φ (hE.trans hF), h.vert.duet.rate_φ (hE.trans hF)] at e
  exact e

end Good
end Turn
end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
