module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Harmonic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPi
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.One.Symbol

/-!
# Charging the interaction coefficients

Final steps for `SpectralAPI` (arbitrary profiles in the core).
Compare ADS Xflat.6–8.

First, estimates on individual interaction coefficients. We
*charge* the coefficients against the harmonic estimates,
using the pair charges (which allow losses based on frequencies,
modulations and angles). The organization:

* Both the trilinear and quartic estimates use a `Duet`
  (two highs and an exchange frequency). Its geometry (`Leaf`)
  and symbol structure (`Symbol`) are the key inputs.
* In both cases there's a raw bound (based on symbol sizes).
  In case of a small budget we must improve the bound; we
  deduce enough structure to get the desired improvement.
  See sections on trilinear and quartic charges below for details.
* We also check a resonance criterion on trilinear interactions
  here, using null-triangle geometry.

Finally, we apply this to the actual coefficients in the expansions
of the forms:

* Reduce weights by Fourier shifts; check cubic mismatch.
* Establish duets for contributing coefficients.
* With the help of the harmonic estimates (`HarmonicAPI`),
  obtain all bounds on the displays and forms.
  For resonance we track a single non-negligible interaction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.One

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix Ultra.Auction Ultra.Grow Ultra.VPrice

open Action Micro Ultra RM
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Setup -/

section

lemma vote_cost (k p q : Hy ℝ) : vote k p q ≲ 1 := by
  have h : Ev (0 ≤ vote k p q ∧ vote k p q ≤ 1) :=
    Ev.of_forall (by intro; unfold vote; split_ifs <;> norm_num)
  ugrow [h]

section
variable [Request] [Design] [Scene]

lemma gate_cost (e : Hy Event) (ξ : Hy (V 4)) (a b : Hy Leaf) :
    gate e ξ a b ≲ 1 := by
  have h : Ev (0 ≤ gate e ξ a b ∧ gate e ξ a b ≤ 1) := Ev.of_forall (gate_mem ..)
  ugrow [h]

lemma span_cost [CutAPI] (e : Hy Event) (ξ : Hy (V 4)) (a b : Hy Leaf) :
    span e ξ a b ≲ 1 := by
  have h : Ev (0 ≤ bandFactor e.k ξ ∧ bandFactor e.k ξ ≤ 1) := Ev.of_forall (bumpBand_mem _)
  unfold span
  ugrow [h, gate_cost e ξ a b]

structure Focus (C : Hy Cell) (k α : Hy ℝ) : Prop where
  opening : Opening α
  bound : α ^ 3 ≲[faint] C.R⁻¹ / k

lemma focus {C : Hy Cell} {e : Hy Event} {w : Hy Shade}
    (h : Source C e w) {k : Hy ℝ} (hk : k ≐ e.k) :
    Focus C k (aperture e) := by
  unfold aperture Tile.aperture
  constructor
  · filter_upwards [h.k.one_le, h.pos] with i he hr
    have h : 1 ≤ 1 + e.k * e.tile.R := by nlinarith
    exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)⟩
  · aprice [h.k.one_le, h.pos, hk, h.radius]

end

variable [Request] [Design] [Scene] [KitSym]
  {C : Hy Cell} {H : Hy Head}
  {x a b c d : Hy Leaf} {ξ : Hy (V 4)} {k α δ : Hy ℝ} {e f : Hy Event}

/-! ## Pair charge -/

/-- The pair charge in leaf notation. -/
def fee (C : Cell) (k : ℝ) (a b : Leaf) :=
  √(k / a.p + k / b.p + a.modn C / k + b.modn C / k + ‖a.vel - b.vel‖)

lemma pair_bill (ha : Live C H a) (hb : Live C H b) (hk : Ev (0 < k)) :
    Ev (0 < fee C k a b) ∧
    (k ≲ fee C k a b ^ 2 * a.p) ∧
    (k ≲ fee C k a b ^ 2 * b.p) ∧
    (a.modn C ≲ fee C k a b ^ 2 * k) ∧
    (b.modn C ≲ fee C k a b ^ 2 * k) ∧
    (‖a.vel - b.vel‖ ≲ fee C k a b ^ 2) := by
  unfold fee
  aprice [ha.charges, hb.charges, hk]

lemma Live.wave_gain (ha : Live C H a) (hs : δ ≺[faint] 1)
    (h : a.modn C ≲[faint] δ * a.p) : Wave C H a :=
  ha.isWave (by ugrow [hs, h, ha.pos])

/-- Both highs low-modulation, and exchange well-separated in scale. -/
structure Discount (C : Hy Cell) (H : Hy Head) (k : Hy ℝ)
    (ξ : Hy (V 4)) (a b : Hy Leaf) (δ : Hy ℝ) : Prop extends Duet C H k ξ a b where
  small : δ ≺[faint] 1
  sep : k ≲[faint] δ * a.p
  mod_a : a.modn C ≲[faint] δ * a.p
  mod_b : b.modn C ≲[faint] δ * b.p

namespace Discount
variable (D : Discount C H k ξ a b δ)
include D

lemma wave : Wave C H a := D.fst.wave_gain D.small D.mod_a

lemma flip : Discount C H k ξ b a δ :=
  ⟨D.swap, D.small, by ugrow [D.sep, D.comparable], D.mod_b, D.mod_a⟩

lemma tune {v : Hy (V 3)} (hv : UnitDir v) (h : ‖v - a.dir H‖ ≲[faint] δ) :
    InTune C H k δ v a :=
  ⟨D.wave, D.sep, D.mod_a, hv, h⟩

lemma close : ‖a.dir H - b.dir H‖ ≲[faint] δ := by
  ugrow [D.angle D.wave D.flip.wave, D.mod_a, D.mod_b, D.sep, D.comparable, D.fst.pos]

lemma beat_gain (ha : a.modn C ≲[faint] δ * k) (hb : b.modn C ≲[faint] δ * k) :
    ξ ⬝ᵥ a.ray H ≲[faint] δ * k := by
  ugrow [D.beat D.wave D.flip.wave, ha, hb, D.sep, D.fst.pos]

end Discount

/-!
## Trilinear charge

The interaction consists of the cubic plus the correction.
Normalize the charge by dividing it by √k so that it stands for
the factor we have to gain over the raw bounds.

If that's small, we get:

* Both highs are waves close to characteristic.
* If the charge pays k/p (low/high), we apply the correction:
  the singular low leg is balanced against the kinetic pairing
  involving the response.
* Otherwise the low is a wave at sufficiently low modulation, and
  we use null-triangle geometry and collinear vanishing.
-/

structure Triad (C : Hy Cell) (H : Hy Head) (e : Hy Event) (x a b : Hy Leaf) : Prop where
  low : Live C H x
  high : Duet C H x.p (-x.z H) a b
  focus : Focus C x.p (aperture e)
  freq : Ev (x.p = e.k)
  pair : Pairing e a.p b.p

namespace Triad
variable (T : Triad C H e x a b)
include T

lemma gap : ‖a.z H + b.z H + x.z H‖ ≲[faint] C.R⁻¹ := by
  simpa only [sub_neg_eq_add] using T.high.gap

/-- When the low is sufficiently low, the two switches are 1.
Uses quantitative comparability of the highs. -/
lemma switches [CutAPI] (h : x.p ≺ a.p) :
    Ev (vote e.k a.p b.p = 1 ∧ gate e (-x.z H) a b = 1) := by
  have hm : Ev (2 ^ 20 * x.p < min a.p b.p ∧
      rad (a.z H + b.z H) ≤ min a.p b.p) := by
    aprice [h, T.high.sum, T.high.comparable, T.high.fst.pos, T.high.snd.pos]
  have hs := T.high.swap.sides
  filter_upwards [hm, T.freq, T.high.sides, hs, T.pair.rule, T.low.pos, T.low.live]
    with i m hk ha hb hp hx hn
  rw [add_comm (b.z H)] at hb
  have ht : x.p < min a.p b.p := lt_of_le_of_lt (by linarith) m.1
  have cmp : max a.p b.p ≤ 2 ^ 16 * min a.p b.p := by
    rcases le_total a.p b.p with h | h
    · rw [max_eq_right h, min_eq_left h]
      linarith [min_le_left a.p b.p]
    · rw [max_eq_left h, min_eq_right h]
      linarith [min_le_right a.p b.p]
  have tied : e.tile.Ties e.k a.p b.p :=
    ⟨hp.1, hk ▸ m.1.le, hp.2.2, cmp⟩
  obtain ⟨ha, hb⟩ := lt_min_iff.mp ht
  constructor
  · rw [vote, ← hk, ite_eq_left ⟨ha.le, hb.le⟩, ite_eq_right ha.ne, ite_eq_right hb.ne]; norm_num
  · rw [gate, ite_eq_left tied, ← hk]
    exact band_wide hx (by rw [band_neg]; exact Leaf.band_ne hn)

lemma pays (h : triple C.R x.p x.A a.A b.A x.n a.n b.n ≲[faint] δ * √x.p) :
    x.modn C ≲[faint] δ ^ 2 * a.p ∧
    a.modn C ≲[faint] δ ^ 2 * x.p ∧
    b.modn C ≲[faint] δ ^ 2 * x.p := by
  change (√(x.modn C) * fee C x.p a b + √(a.modn C) * fee C x.p x b +
    √(b.modn C) * fee C x.p x a) ≲[faint] _ at h
  ugrow [h, pair_bill T.high.fst T.high.snd T.low.pos,
    pair_bill T.low T.high.fst T.low.pos, pair_bill T.low T.high.snd T.low.pos,
    T.low.charges, T.high.fst.charges, T.high.snd.charges]

/-- Improved estimate in the low/high separated regime. -/
lemma separated [TieSym] [CutAPI] [KitSymOK] [TieSymOK] [Pencil.API] [TensorAPI]
    (hs : δ ≺[faint] 1)
    (ha : a.modn C ≲[faint] δ ^ 2 * x.p) (hb : b.modn C ≲[faint] δ ^ 2 * x.p)
    (h : x.p ≲[faint] δ * a.p) :
    ‖tri H e (-x.z H) x a b‖ ≲[faint] δ * x.p⁻¹ * (a.amp * b.amp) * x.amp := by
  have ma : a.modn C ≲[faint] δ * x.p := by ugrow [hs, ha]
  have mb : b.modn C ≲[faint] δ * x.p := by ugrow [hs, hb]
  have cap : aperture e ^ 2 ≲[faint] δ := by
    ugrow [T.focus.bound, ha, hs, T.low.cell.radius, T.high.fst.charges, T.low.pos]
  have D : Discount C H x.p (-x.z H) a b δ :=
    ⟨T.high, hs, h, by ugrow [ma, T.high.le_fst], by ugrow [mb, T.high.le_snd]⟩
  have ca : Clears C H x.p δ (a.dir H) (-x.z H) (aperture e) a :=
    ⟨D.tune D.wave.dir_unit (by simp only [sub_self, norm_zero]; ugrow []),
     D.beat_gain ma mb, fun _ => cap⟩
  have cb : Clears C H x.p δ (a.dir H) (-x.z H) (aperture e) b :=
    ⟨D.flip.tune D.wave.dir_unit D.close, D.flip.beat_gain mb ma, fun _ => cap⟩

  have sw := T.switches (by ugrow [hs, h, D.fst.pos])
  have cancel : Ev (tri H e (-x.z H) x a b =
      (row H (-x.z H) a b (x.u H) -
        (current H (-x.z H) (a.dir H) ⬝ᵥ x.u H) * meanDensity H a b) +
      (x.u H ⬝ᵥ (symK H.q H.e (-x.z H) *ᵥ corr H (aperture e) (-x.z H) a b) +
        (current H (-x.z H) (a.dir H) ⬝ᵥ x.u H) * meanDensity H a b)) := by
    filter_upwards [sw, k_flip D.fst.head D.scale.ne] with i w hk
    rw [tri, w.1, w.2, one_smul, one_smul, hk, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, dotProduct_comm]
    abel
  vgrow [cancel, D.row_err ca.toInTune cb.toInTune T.low.state_bound,
    D.corr_err T.focus.opening ca cb T.low.state_bound]

variable [TieSym] [CutAPI] [KitSymOK] [TieSymOK]

/-- Raw or improved estimate when the two terms are treated separately.
Takes as hypotheses respective gains in row, kinetic symbol. -/
lemma direct
    (hr : ‖row H (-x.z H) a b (x.u H)‖ ≲[faint] δ * x.p⁻¹ * (a.amp * b.amp) * x.amp)
    (hk : ‖symK H.q H.e (x.z H) *ᵥ x.u H‖ ≲[faint] δ * x.amp) :
    ‖tri H e (-x.z H) x a b‖ ≲[faint] δ * x.p⁻¹ * (a.amp * b.amp) * x.amp := by
  simp only [tri, neg_neg]
  mvgrow [hr, hk, vote_cost e.k a.p b.p, gate_cost e (-x.z H) a b,
    T.high.corr_bound T.focus.opening]

variable [Pencil.API]

lemma crude :
    ‖tri H e (-x.z H) x a b‖ ≲[faint] x.p⁻¹ * (a.amp * b.amp) * x.amp := by
  simpa only [one_mul] using T.direct (δ := 1)
    (by ugrow [T.high.row_bound T.low.state_bound])
    (by mvgrow [T.low.scale.k T.low.head, T.low.state_bound])

variable [DispersionAPI]

/-- Improved estimate using collinearity. -/
lemma close (hs : δ ≺[faint] 1)
    (ha : a.modn C ≲[faint] δ * x.p) (hb : b.modn C ≲[faint] δ * x.p)
    (hx : x.modn C ≲[faint] δ * x.p) :
    ‖tri H e (-x.z H) x a b‖ ≲[faint] δ * x.p⁻¹ * (a.amp * b.amp) * x.amp := by
  have ma : a.modn C ≲[faint] δ * a.p := by ugrow [ha, T.high.le_fst]
  have mb : b.modn C ≲[faint] δ * b.p := by ugrow [hb, T.high.le_snd]
  have wa := T.high.fst.wave_gain hs ma
  have wb := T.high.snd.wave_gain hs mb
  have wx := T.low.wave_gain hs hx

  have g : ‖a.z H + b.z H + x.z H‖ ≲[faint] δ * x.p := by
    ugrow [T.gap, hx, T.low.charges, T.low.cell.radius]
  have ax : ‖a.dir H - x.dir H‖ ^ 2 ≲[faint] δ := by
    have h := triangle_angle wa wx wb
      (by simpa only [add_comm, add_left_comm, add_assoc] using g) ha hx hb
    ugrow [h, wx.pos, T.high.le_fst, T.high.comparable]
  have bx : ‖b.dir H - x.dir H‖ ^ 2 ≲[faint] δ := by
    have h := triangle_angle wb wx wa
      (by simpa only [add_comm, add_left_comm, add_assoc] using g) hb hx ha
    ugrow [h, wx.pos, T.high.le_snd, T.high.comparable]
  have ab : ‖a.dir H - b.dir H‖ ^ 2 ≲[faint] δ := by
    ugrow [triangle_angle wa wb wx g ha hb hx, wx.pos, T.high.le_fst, T.high.comparable]

  refine T.direct ?_ (wx.k_paid hx)
  have sym {y z : Hy (V 3)} (h : ‖y - z‖ ^ 2 ≲[faint] δ) : ‖z - y‖ ^ 2 ≲[faint] δ := by
    simpa only [norm_sub_rev] using h
  simp only [row, neg_neg, div_eq_mul_inv]
  vgrow [aligned wx wa wb hx ma mb (sym ax) (sym bx),
    aligned wa wb wx ma mb hx ab ax, aligned wb wx wa mb hx ma bx (sym ab),
    T.high.le_fst, T.high.le_snd, wx.pos]

variable [TensorAPI]

lemma normalized (h : triple C.R x.p x.A a.A b.A x.n a.n b.n ≲[faint] δ * √x.p) :
    ‖tri H e (-x.z H) x a b‖ ≲[faint] δ * x.p⁻¹ * (a.amp * b.amp) * x.amp := by
  by_cases hs : δ ≺[faint] 1
  · obtain ⟨hx, ha, hb⟩ := T.pays h
    by_cases hp : x.p ≲[faint] δ * a.p
    · exact T.separated hs ha hb hp
    · exact T.close hs (by ugrow [ha, hs]) (by ugrow [hb, hs]) (by ugrow [hx, hp])
  · ugrow [T.crude, hs]

lemma bound : ‖tri H e (-x.z H) x a b‖ ≲[faint]
    C.P / x.p * triple C.R x.p x.A a.A b.A x.n a.n b.n *
      (x.A.b x.n * a.A.b a.n * b.A.b b.n) := by
  have h := T.normalized (δ := triple C.R x.p x.A a.A b.A x.n a.n b.n / √x.p)
    (by ugrow [T.low.pos])
  unfold Leaf.amp at h
  ugrow [h, T.low.pos, T.high.fst.top, T.high.snd.top]

end Triad

/-! ### Null-triangle condition -/

section

lemma Live.coarse_p (ha : Live C H a) : a.p ≐[coarse] 1 := by
  ugrow [ha.high.one_le, ha.top, ha.cell.fast, faint_coarse]

lemma Live.amp (ha : Live C H a) : a.amp ≲[coarse] ‖a.x‖ := by
  by_cases h : Ev a.Wave
  · have e : Ev (a.amp = √a.p * ‖a.x‖) := h.mono fun w => w.amp_eq
    ugrow [ha.coarse_p, e]
  · have e : Ev (a.amp = ‖a.x‖) :=
      (ha.pos.and (ev_not.mpr h)).mono fun h => Leaf.amp_eq h.1 h.2
    ugrow [e]

/-- On a velocity cap and of bounded cost. -/
structure Pitched (C : Hy Cell) (A : Hy Ledger) (v : Hy (V 3)) : Prop where
  cap : Cap A.p A.x v
  cost : A.cost C ≲[faint] 1

variable {u v w : Hy (V 3)}

lemma Live.coef (ha : Live C H a) (h : Pitched C a.A v) :
    ‖a.x‖ ≲[coarse] 1 := by
  have e : Ev (‖a.x‖ ≤ a.A.cost C) :=
    (ha.good.and ha.cell.radius).mono fun h => norm_le_fare h.2.1 h.2.2 _ h.1.mem
  ugrow [e, h.cost, faint_coarse]

lemma Live.pitch_gap (ha : Live C H a) : C.R⁻¹ ≲ pitch * a.p := by
  ugrow [ha.high.pitch_sep, pitch_scale]

lemma Live.loud (ha : Live C H a) (h : Pitched C a.A v)
    (hn : ¬ ‖a.x‖ ≺[coarse] 1) :
    Wave C H a ∧ (a.modn C ≲ pitch * a.p) ∧ Ev (dist a.vel v ≤ pitch) := by
  have e : Ev (a.Wave ∧ a.modn C ≤ C.R⁻¹ + a.p * pitch ∧ dist a.vel v ≤ pitch) := by
    filter_upwards [h.cap a.n (ha.good.mono fun g => g.mem) hn] with i h
    obtain ⟨s, hs, hm, hv⟩ := h
    have hw : a.Wave := by
      by_contra hh
      obtain ⟨k, he⟩ := Leaf.not_wave hh
      rw [he] at hs
      cases hs
    have : a.sign = s := Option.some.inj (hw.waveSign.symm.trans hs)
    subst s
    rw [hw.vel_eq, hw.modn_eq]
    exact ⟨hw, add_le_add le_rfl hm, hv⟩
  exact ⟨⟨ha, e.mono fun h => h.1⟩, by ugrow [e.mono (fun h => h.2.1), ha.pitch_gap, ha.charges],
    e.mono fun h => h.2.2⟩

open scoped Years.TimePrice RM.BudgetPrice SessionPrice in
omit [KitSym] in
lemma resonance_of (h : dist v w ^ 2 ≲[faint] pitch) :
    resonant u v w := by
  have e : Ev (dist v w ≤ Years.N ^ (-dFlat / 1000)) := by price [h]
  exact e.mono fun h => min_le_of_right_le (min_le_of_right_le h)

variable [TieSym] [CutAPI] [KitSymOK] [TieSymOK] [Pencil.API]

lemma Triad.resonance (T : Triad C H e x a b)
    (hx : Pitched C x.A u) (ha : Pitched C a.A v) (hb : Pitched C b.A w)
    (hn : ¬ ‖tri H e (-x.z H) x a b‖ ≺[coarse] 1) :
    resonant u v w := by
  have prod : 1 ≲[coarse] ‖x.x‖ * ‖a.x‖ * ‖b.x‖ := by
    ugrow [hn, T.crude, T.low.amp, T.high.fst.amp, T.high.snd.amp, T.low.coarse_p, faint_coarse]
  have loud : (¬ ‖x.x‖ ≺[coarse] 1) ∧ (¬ ‖a.x‖ ≺[coarse] 1) ∧ (¬ ‖b.x‖ ≺[coarse] 1) := by
    ugrow [prod, T.low.coef hx, T.high.fst.coef ha, T.high.snd.coef hb]
  obtain ⟨wx, mx, _⟩ := T.low.loud hx loud.1
  obtain ⟨wa, ma, va⟩ := T.high.fst.loud ha loud.2.1
  obtain ⟨wb, mb, vb⟩ := T.high.snd.loud hb loud.2.2
  have ang := triangle_angle wa wb wx (Ω := pitch * a.p)
    (by ugrow [T.gap, wa.pitch_gap]) (by ugrow [ma])
    (by ugrow [mb, T.high.comparable]) (by ugrow [mx, T.high.le_fst])
  have near : dist a.vel b.vel ^ 2 ≲[faint] pitch := by
    simp only [dist_eq_norm]
    ugrow [ang, wa.angle wb, wx.pos, T.high.le_fst, T.high.comparable]
  have bound : Ev (0 ≤ dist v w ∧ dist v w ≤ pitch + dist a.vel b.vel + pitch) :=
    (va.and vb).mono fun h => ⟨dist_nonneg, (dist_triangle4 ..).trans
      (add_le_add (add_le_add (le_trans (dist_comm ..).le h.1) le_rfl) h.2)⟩
  exact resonance_of (by ugrow [bound, near, pitch_scale])

end

/-!
## Quartic charge

Again the charge stands for the factor we seek to gain.
In either quartic, one pair of leaves `c,d` supplies
a correction which is tested against a row from the other pair
`a,b` — either cubic row or kinetic pairing with a correction.
We have to gain with **either** choice (we do not balance one
against the other).

Suppose the charge is small. We organize the proof by showing that
all four waves are nearly aligned and other savings are available,
using only the different terms of the charge and geometry already
proved. Then using the structure of the symbols:

* In the correction from `c,d` the scalar beat estimate kills the
  pairing with an aligned current.
* In the row of either kind the leading term is just such a current
  times signed density.
-/

/-- Pairing of two duets. `j` is the torus exchange and `η` the
test vector in the charge. -/
structure Quartet (C : Hy Cell) (H : Hy Head) (k : Hy ℝ) (ξ : Hy (V 4))
    (a b c d : Hy Leaf) (j : Hy (Λ 4)) (η : Hy (V 3)) : Prop where
  D : Duet C H k ξ a b
  E : Duet C H k (-ξ) c d
  image : Ev (ξ = H.zeta j)
  test : ‖η‖ ≲ 1

def charge (C : Cell) (k : ℝ) (a b c d : Leaf) (j : Λ 4) (η : V 3) : ℝ :=
  quad C.R k a.A b.A c.A d.A a.n b.n c.n d.n j η

/-- Small charge (paid by small `δ`). -/
structure CheapQuad (C : Hy Cell) (H : Hy Head) (k : Hy ℝ) (ξ : Hy (V 4))
    (a b c d : Hy Leaf) (j : Hy (Λ 4)) (η : Hy (V 3)) (δ : Hy ℝ) : Prop
    extends Quartet C H k ξ a b c d j η where
  small : δ ≺[faint] 1
  direct : fee C k a b * fee C k c d ≲[faint] δ
  cross : fee C k a c * fee C k b d ≲[faint] δ
  normal : η ⬝ᵥ a.vel ≲[faint] δ
  slab : C.R⁻¹ / (1 + |η ⬝ᵥ space (freq j)|) ≲[faint] δ

variable {j : Hy (Λ 4)} {η : Hy (V 3)}

lemma Quartet.cheap (Q : Quartet C H k ξ a b c d j η)
    (hs : δ ≺[faint] 1) (h : charge C k a b c d j η ≲[faint] δ) :
    CheapQuad C H k ξ a b c d j η δ := by
  change fee C k a b * fee C k c d + fee C k a c * fee C k b d +
    |η ⬝ᵥ a.vel| + C.R⁻¹ / (1 + |η ⬝ᵥ space (freq j)|) ≲[faint] δ at h
  have p (x y : Hy Leaf) : Ev (0 ≤ fee C k x y) := .of_forall (Real.sqrt_nonneg _)
  refine ⟨Q, hs, ?_, ?_, ?_, ?_⟩ <;>
    ugrow [h, p a b, p c d, p a c, p b d, Q.D.fst.cell.radius]

lemma Duet.cross_discount (D : Duet C H k ξ a b)
    (hc : Live C H c) (hd : Live C H d) (hs : δ ≺[faint] 1)
    (h : fee C k a c * fee C k b d ≲[faint] δ) :
    Discount C H k ξ a b δ := by
  -- Multiplying fees: we get k/p from both frequency terms.
  -- For the modulation/p payments use one frequency term
  -- against the modulation term of the other fee.
  have g : k ≲[faint] δ * a.p ∧
      a.modn C ≲[faint] δ * a.p ∧ b.modn C ≲[faint] δ * b.p := by
    ugrow [h, hs, pair_bill D.fst hc D.scale.pos, pair_bill D.snd hd D.scale.pos,
      D.comparable, D.scale.pos]
  exact ⟨D, hs, g.1, g.2.1, g.2.2⟩

omit [Request] [Design] [Scene] [KitSym] in
lemma fee_comm (C : Cell) (k : ℝ) (a b : Leaf) : fee C k a b = fee C k b a := by
  simp only [fee, add_comm, add_left_comm, add_assoc, norm_sub_rev]

omit [KitSym] in
lemma split_payment {m n : Hy ℝ} (h : m * n ≲[faint] δ) :
    m ^ 2 ≲[faint] δ ∨ n ^ 2 ≲[faint] δ := by
  by_cases g : m ^ 2 ≲[faint] δ
  · exact .inl g
  · exact .inr (by ugrow [h, g])

lemma wave_cross (ha : Wave C H a) (hb : Wave C H b)
    (hk : Ev (0 < k)) (h : fee C k a b ^ 2 ≲[faint] δ) :
    ‖a.dir H - b.dir H‖ ≲[faint] δ := by
  ugrow [ha.angle hb, pair_bill ha.toLive hb.toLive hk, h]

lemma Discount.beat_fee (D : Discount C H k ξ a b δ)
    (h : fee C k a b ^ 2 ≲[faint] δ) : ξ ⬝ᵥ a.ray H ≲[faint] δ * k := by
  apply D.beat_gain <;> ugrow [pair_bill D.fst D.snd D.scale.pos, h]

omit [KitSym] in
lemma beat_shift (hx : Scale k ξ)
    (ha : ξ ⬝ᵥ a.ray H ≲[faint] δ * k) (h : ‖a.dir H - b.dir H‖ ≲[faint] δ) :
    ξ ⬝ᵥ b.ray H ≲[faint] δ * k := by
  have e : Ev (ξ ⬝ᵥ (a.ray H - b.ray H) = ξ ⬝ᵥ a.ray H - ξ ⬝ᵥ b.ray H) :=
    .of_forall (dotProduct_sub ..)
  have d : Ev (rad (a.ray H - b.ray H) = rad (a.dir H - b.dir H)) := .of_forall (rt_diff ..)
  avprice [hx.size, h, d, e, ha]

omit [Request] [Design] [Scene] [KitSym] in
lemma axis_neg (ξ z : V 4) : axisGap (-ξ) z = axisGap ξ z := by
  rw [axisGap, neg_dotProduct, neg_div, neg_smul, neg_sub_neg, norm_sub_rev, axisGap]

lemma Clears.neg {v : Hy (V 3)} (h : Clears C H k δ v ξ α a) :
    Clears C H k δ v (-ξ) α a := by
  refine ⟨h.toInTune, ?_, fun g => h.cap (by simpa only [axis_neg, rad_neg] using g)⟩
  simp only [neg_dotProduct]; ugrow [h.beat]

/-! ### Consequences of small charge -/

namespace CheapQuad
variable (Q : CheapQuad C H k ξ a b c d j η δ)
include Q

lemma first : Discount C H k ξ a b δ :=
  Q.D.cross_discount Q.E.fst Q.E.snd Q.small Q.cross

lemma second : Discount C H k (-ξ) c d δ :=
  Q.E.cross_discount Q.D.fst Q.D.snd Q.small (by simpa only [fee_comm] using Q.cross)

/-- The crossed payment also buys the angle across the two duets. -/
lemma angle : ‖a.dir H - c.dir H‖ ≲[faint] δ := by
  rcases split_payment Q.cross with h | h
  · exact wave_cross Q.first.wave Q.second.wave Q.D.scale.pos h
  · have e : Ev (a.dir H - c.dir H = (a.dir H - b.dir H) +
        (b.dir H - d.dir H) - (c.dir H - d.dir H)) :=
      Ev.of_forall (by intro; abel)
    vgrow [e, Q.first.close, Q.second.close,
      wave_cross Q.first.flip.wave Q.second.flip.wave Q.D.scale.pos h]

lemma tunedA : InTune C H k δ (a.dir H) a :=
  Q.first.tune Q.first.wave.dir_unit (by simp only [sub_self, norm_zero]; ugrow [])

lemma tunedB : InTune C H k δ (a.dir H) b :=
  Q.first.flip.tune Q.first.wave.dir_unit Q.first.close

lemma tunedC : InTune C H k δ (a.dir H) c :=
  Q.second.tune Q.first.wave.dir_unit Q.angle

lemma tunedD : InTune C H k δ (a.dir H) d := by
  apply Q.second.flip.tune Q.first.wave.dir_unit
  have e : Ev (a.dir H - d.dir H = a.dir H - c.dir H + (c.dir H - d.dir H)) :=
    Ev.of_forall (by intro; abel)
  vgrow [e, Q.angle, Q.second.close]

/-- One duet will be able to afford the beat defect from its own
duet geometry; all directions are close so that suffices. -/
lemma beat : ξ ⬝ᵥ a.ray H ≲[faint] δ * k := by
  rcases split_payment Q.direct with h | h
  · exact Q.first.beat_fee h
  · have hc := Q.second.beat_fee h
    simp only [neg_dotProduct] at hc
    exact beat_shift (a := c) Q.D.scale (by ugrow [hc]) (by simpa only [norm_sub_rev] using Q.angle)

lemma vel (h : InTune C H k δ (a.dir H) x) :
    η ⬝ᵥ x.vel ≲[faint] δ := by
  have e : Ev (η ⬝ᵥ (a.vel - x.vel) = η ⬝ᵥ a.vel - η ⬝ᵥ x.vel) :=
    .of_forall (dotProduct_sub ..)
  avprice [Q.normal, Q.first.wave.angle h.toWave, h.angle, Q.test, e]

lemma clear (h : InTune C H k δ (a.dir H) x) (hf : Focus C k α) :
    Clears C H k δ (a.dir H) ξ α x := by
  refine ⟨h, beat_shift Q.D.scale Q.beat h.angle, ?_⟩
  intro hax
  -- Exchange near axis: component along η at most O(k(α + |δ|)).
  have im : Ev (H.M *ᵥ space (freq j) = space ξ) :=
    Q.image.mono fun he => by rw [he, Head.zeta_space]
  have hα : Ev (0 < α ∧ α ≤ 1) := hf.opening
  have proj : η ⬝ᵥ space (freq j) ≲[faint] k * (α + |δ|) := by
    have non : Ev (0 ≤ axisGap ξ (x.z H)) := .of_forall (norm_nonneg _)
    ugrow [h.axis Q.D.scale im Q.test, Q.vel h, non, hax, hα, Q.D.scale.radial]
  -- Test against the slab term and use α³ ≲ R⁻¹/k.
  ugrow [Q.slab, Q.small, h.cell.radius, Q.D.scale.pos, proj, hf.bound, hα]

lemma orth [TieSym] [KitSymOK] [TieSymOK] [CutAPI] [Pencil.API] (hf : Focus C k α) :
    ‖current H ξ (a.dir H) ⬝ᵥ corr H α (-ξ) c d‖ ≲[faint]
      δ * k⁻¹ ^ 2 * (c.amp * d.amp) := by
  simpa only [neg_neg] using Q.E.corr_current hf.opening
    (Q.clear Q.tunedC hf).neg (Q.clear Q.tunedD hf).neg

end CheapQuad

/-! ### Estimates -/

def bill (C : Cell) (k : ℝ) (a b c d : Leaf) (j : Λ 4) (η : V 3) :=
  C.P ^ 2 / k ^ 2 * charge C k a b c d j η *
    (a.A.b a.n * b.A.b b.n * c.A.b c.n * d.A.b d.n)

namespace Quartet
variable (Q : Quartet C H k ξ a b c d j η)
include Q

lemma cost :
    charge C k a b c d j η * k⁻¹ ^ 2 * (a.amp * b.amp * c.amp * d.amp) ≲[faint]
      bill C k a b c d j η := by
  unfold Leaf.amp bill
  ugrow [Q.D.fst.top, Q.D.snd.top, Q.E.fst.top, Q.E.snd.top]

variable [TieSym] [KitSymOK] [TieSymOK] [CutAPI] [Pencil.API]

lemma boundB [TensorAPI] (hf : Focus C k (aperture f)) :
    ‖quartB H f ξ a b c d‖ ≲[faint] bill C k a b c d j η := by
  unfold quartB
  have hz := Q.E.corr_bound hf.opening
  by_cases h : charge C k a b c d j η ≺[faint] 1
  · have R := Q.cheap h (by ugrow [])
    have err := Q.D.row_err R.tunedA R.tunedB hz
    vgrow! [Q.cost, span_cost f (-ξ) c d, err, R.orth hf, Q.D.mean_bound]
  · vgrow [Q.cost, span_cost f (-ξ) c d, Q.D.row_bound hz, h]

lemma boundC (he : Focus C k (aperture e)) (hf : Focus C k (aperture f)) :
    ‖quartC H e f ξ a b c d‖ ≲[faint] bill C k a b c d j η := by
  unfold quartC
  have hz := Q.E.corr_bound hf.opening
  have sf := span_cost f (-ξ) c d
  have se := span_cost e ξ a b
  by_cases h : charge C k a b c d j η ≺[faint] 1
  · have R := Q.cheap h (by ugrow [])
    have err := Q.D.corr_err he.opening (R.clear R.tunedA he) (R.clear R.tunedB he) hz
    vgrow! [Q.cost, sf, se, err, R.orth hf, Q.D.mean_bound]
  · mvgrow [Q.cost, sf, se, hz, Q.D.scale.k Q.D.fst.head, Q.D.corr_bound he.opening, h]

end Quartet
end

/-!
## Weight shifts

Returning to sums over notes. We use the charge bounds for a fixed
weight shift (torus frequency), on monomials with conservation
including that shift. By the spectral hypothesis on a weight we
can always pick an admissible shift dominating in cost.
-/

lemma shift_sum {s : Finset (Λ 4)} {w : Shade} {a : Λ 4 → ℂ}
    (hw : ∀ X, w X = ∑ l ∈ s, a l * osc l X) :
    w = ∑ l ∈ s, a l • osc l := by
  funext X; rw [hw, Finset.sum_apply]; rfl

lemma shift_max {s : Finset (Λ 4)} {w : Shade} {a : Λ 4 → ℂ}
    (hw : ∀ X, w X = ∑ l ∈ s, a l * osc l X) {g : Shade → ℂ} (hg : Lin g) :
    g w = 0 ∨ ∃ l ∈ s, ‖g w‖ ≤ (∑ m ∈ s, ‖a m‖) * ‖g (osc l)‖ := by
  rw [shift_sum hw, hg.map_sum]
  rcases s.eq_empty_or_nonempty with h | h
  · left; simp [h]
  right
  obtain ⟨l, hl, hm⟩ := s.exists_max_image (fun m => ‖g (osc m)‖) h
  refine ⟨l, hl, (norm_sum_le ..).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m h => ?_
  rw [hg.map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hm m h) (norm_nonneg _)

variable [Request] [Design] [Scene] {C : Hy Cell} {H : Hy Head}
  {k : Hy ℝ} {l n : Hy (Λ 4)} {ξ : Hy (V 4)} {e f : Hy Event} {w u : Hy Shade}
  {x a b c d : Hy Leaf} {A : Hy Ledger}

abbrev Shift (C : Hy Cell) (l : Hy (Λ 4)) := C.R * ‖freq l‖ ≲[faint] 1

lemma pick_shift (hw : Window C w) {g : Hy (Shade → ℂ)} (hg : Ev (Lin g)) :
    ∃ l : Hy (Λ 4), Shift C l ∧ ‖g w‖ ≲[faint] ‖g (osc l)‖ := by
  obtain ⟨s, a, h, ha, hs⟩ := hw
  rcases ev_or.mp ((h.and hg).mono fun h => shift_max h.1 h.2) with hz | hm
  · refine ⟨0, ?_, by vgrow [hz]⟩
    unfold Shift; simp only [freq_zero, norm_zero]; ugrow []
  obtain ⟨l, hl⟩ := ev_exists.mp hm
  exact ⟨l, hs l (hl.mono fun h => h.1), by ugrow [hl.mono (fun h => h.2), ha]⟩

lemma reduce_shift (hw : Window C w) {g : Hy (Shade → ℂ)} (hg : Ev (Lin g))
    {r : Hy ℝ} (h : ∀ l : Hy (Λ 4), Shift C l → ‖g (osc l)‖ ≲[faint] r) :
    ‖g w‖ ≲[faint] r := by
  obtain ⟨l, hl, hg⟩ := pick_shift hw hg
  ugrow [hg, h l hl]

lemma Shift.small (hl : Shift C l) (hk : High C k) : ‖freq l‖ ≺ k := by
  unfold Shift at hl
  ugrow [hl, hk.fast]

lemma Shift.bound (hl : Shift C l) (hk : High C k) : ‖freq l‖ ≲ k := by
  ugrow [hl.small hk]

omit [Request] [Design] [Scene] in
lemma zeta_size (hh : Round H) (l : Hy (Λ 4)) : ‖H.zeta l‖ ≐ ‖freq l‖ := by
  aprice [hh.spherical.mono (fun h => h.zeta_rad_le l),
    hh.spherical.mono (fun h => h.le_zeta_rad l)]

lemma mismatch (hh : Round H) {p q r : Hy ℝ} (hw : Window C w) (hr : High C r)
    (hp : p ≺ r) (hq : q ≺ r) {x y z : Hy PaneView}
    (hc : Ev (Color H p x ∧ Color H q y ∧ Color H r z)) :
    Ev (cubic H w p q r x y z = 0) := by
  obtain ⟨l, hl, h⟩ := pick_shift hw (.of_forall (cubic_linw H p q r x y z))
  have s : Ev (r / 2 > 2 * p + 2 * q + rad (H.zeta l)) := by
    aprice [hp, hq, hl.small hr, zeta_size hh l, hr.one_le]
  have e : Ev (cubic H (osc l) p q r x y z = 0) :=
    (s.and hc).mono fun h => cubic_zero _ h.1 h.2.1 h.2.2.1 h.2.2.2
  have ez : Ev (‖cubic H w p q r x y z‖ = 0) := by vgrow [e, h]
  simpa only [norm_eq_zero] using ez

/-! ## Instantiating duets -/

structure Setup (C : Hy Cell) (H : Hy Head) : Prop where
  cell : BasicScale C
  head : Round H

structure Ready (C : Hy Cell) (a : Hy Leaf) : Prop where
  high : High C a.p
  good : Ev a.Good

lemma pos_freq (hk : High C k) : Ev (0 < k) := by ugrow [hk.one_le]

lemma ready (h : High C A.p) {i : Hy Note} (hi : Ev (i ∈ A.page)) :
    Ready C ⟨A, i⟩ :=
  ⟨h, ((pos_freq h).and hi).mono fun h => ⟨h.1, h.2⟩⟩

omit [Request] [Design] [Scene] in
lemma exchange_size (hh : Round H) (h : Ev (ξ = freqX H l a b)) (hs : Scale k ξ) :
    ‖freq (exchange l a b)‖ ≲ k := by
  unfold freqX at h
  vgrow [h, zeta_size hh (exchange l a b), hs.size]

variable [KitSym] [CutAPI]

namespace Setup
variable (Γ : Setup C H)
include Γ

lemma live (ha : Ready C a) (h : Ev (a.u H ≠ 0)) : Live C H a :=
  live_of Γ.cell Γ.head ha.high ha.good h

lemma duet (hl : Shift C l) (ha : Ready C a) (hb : Ready C b)
    (hk : High C k) (hs : Scale k ξ) (he : Ev (ξ = freqX H l a b))
    (hn : Ev (a.u H ≠ 0 ∧ b.u H ≠ 0))
    (hp : k ≲ a.p ∧ k ≲ b.p) :
    Duet C H k ξ a b := by
  refine ⟨Γ.live ha (hn.mono fun h => h.1), Γ.live hb (hn.mono fun h => h.2),
    hk, hp.1, hp.2, hs, ?_⟩
  have e : Ev (a.z H + b.z H - ξ = -H.zeta l) :=
    he.mono fun h => by rw [h, freqX, exchange, zeta_add, zeta_add, Leaf.z, Leaf.z]; abel
  unfold Shift at hl
  vgrow [e, zeta_size Γ.head l, hl, Γ.cell.radius]

lemma emitting_duet (hl : Shift C l) (ha : Ready C a) (hb : Ready C b)
    (he : High C e.k) (hk : High C k) (hk' : k ≐ e.k)
    (hf : Ev (ξ = freqX H l a b)) (hn : Ev (Emitting H e ξ a b)) :
    Duet C H k ξ a b := by
  have hr : Annular e.k ξ :=
    ((pos_freq he).and hn).mono fun h => band_size h.1 h.2.band
  have hs : Scale k ξ :=
    ⟨pos_freq hk, by ugrow [hk', (hr.scale (pos_freq he)).size]⟩
  refine Γ.duet hl ha hb hk hs hf (hn.mono fun h => ⟨h.first, h.second⟩) ?_
  have hp := hn.mono fun h => le_min_iff.mp h.ties.2.1
  ugrow [hp, hk', pos_freq he]

end Setup

/-! ## Display estimates -/

section

variable [KitSymOK]

omit [Request] [Design] [Scene] [CutAPI] in
lemma shine_bound (hh : Round H) (hs : Scale k ξ) (u : Hy Body) :
    ‖shine H k ξ u‖ ≲ ‖u‖ := by
  have e : Ev (‖shine H k ξ u‖ ≤ max ‖u‖ ‖k • (symConn H.q H.e ξ *ᵥ u)‖) := by
    apply Ev.of_forall; intro
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg u))).mpr ?_
    rintro (i | i)
    · exact le_max_of_le_left (norm_le_pi_norm u i)
    · exact le_max_of_le_right (norm_le_pi_norm (k • (symConn H.q H.e ξ *ᵥ u)) i)
  avprice [e, hs.conn hh, hs.pos]

namespace Setup
variable (Γ : Setup C H)
include Γ

lemma plain_tone_bound (ha : Ready C a) : ‖gleam H a‖ ≲[faint] a.amp := by
  unfold gleam
  by_cases h : Ev (a.u H = 0)
  · have e : Ev (shine H a.p (a.z H) (a.u H) = 0) :=
      h.mono fun e => by rw [e, shine_zero]
    vgrow [e]
  have g := Γ.live ha (ev_not.mpr h)
  ugrow [shine_bound Γ.head g.scale (a.u H), g.state_bound]

lemma single [HarmonicAPI] (A : Hy Ledger) (ha : High C A.p) :
    Level C H A.p (plain H A.p A.x) false (A.cost C) :=
  (HarmonicAPI.harmonic Γ.cell).single A ha
    ((pos_freq ha).mono fun h => plain_color H A h)
    (fun i => gleam H ⟨A, i⟩)
    ((pos_freq ha).mono fun h => plain_expansion H A h)
    (fun _ hi => Γ.plain_tone_bound (ready ha hi))

variable [TieSym] [TieSymOK]

lemma echo_charge (he : Source C e w) (hl : Shift C l)
    (ha : Ready C a) (hb : Ready C b) (hf : Ev (ξ = freqX H l a b))
    (hn : Ev (C.P⁻¹ • echo H e ξ a b ≠ 0)) :
    Charge2 e.k a.A b.A l a.n b.n (C.P⁻¹ • echo H e ξ a b) := by
  have D := Γ.emitting_duet hl ha hb he.k he.k (by ugrow []) hf
    (hn.mono fun h => echo_ne (fun hz => h (by rw [hz, smul_zero])))
  refine ⟨⟨D.le_fst, D.le_snd⟩, exchange_size Γ.head hf D.scale, ?_⟩
  have ho := (focus he (k := e.k) (by ugrow [])).opening
  have bound := D.corr_bound ho
  unfold Leaf.amp at bound
  unfold echo
  vgrow [span_cost e ξ a b, shine_bound Γ.head D.scale (corr H (aperture e) ξ a b),
    bound, D.fst.top, D.snd.top, Γ.cell.pos]

lemma correction [HarmonicAPI] (he : Source C e w)
    (A B : Hy Ledger) (ha : High C A.p) (hb : High C B.p) :
    Level C H e.k (C.P⁻¹ • tied H e w A.p B.p A.x B.x) true (A.cost C * B.cost C) := by
  obtain ⟨s, v, hw, hv, hs⟩ := he.window
  refine (HarmonicAPI.harmonic Γ.cell).mixture A B ha hb he.k
    ((pos_freq he.k).mono fun h => tied_color H h ..) s v hv
    (fun l hl => Shift.bound (hs l hl) he.k)
    (fun l i j => C.P⁻¹ • echo H e (H.zeta (l + i.1 + j.1)) ⟨A, i⟩ ⟨B, j⟩) ?_ ?_
  · filter_upwards [hw, Γ.head.spherical, pos_freq he.k, pos_freq ha, pos_freq hb]
      with i hw hh hk ha hb
    intro X
    rw [shift_sum hw, (tied_linw ..).map_sum, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(tied_linw ..).map_smul, Pi.smul_apply, smul_comm, tied_expansion H hh hk A B ha hb]
    congr 1
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  · exact fun l _ _ hl hi hj => Γ.echo_charge he (hs l hl) (ready ha hi) (ready hb hj)
      (.of_forall rfl)

end Setup
end

omit [Request] [Design] [Scene] [KitSym] [CutAPI] in
lemma active {m : Hy (Λ 4)} {F G : Hy ℂ} (hn : Ev (F ≠ 0))
    (h : Ev (F = if m = 0 then G else 0)) :
    Ev (m = 0) ∧ Ev (F = G) ∧ Ev (G ≠ 0) := by
  rw [← ev_and, ← ev_and]
  filter_upwards [hn, h] with i hn h
  split at h
  · exact ⟨by assumption, h, h ▸ hn⟩
  · exact (hn h).elim

omit [KitSym] [CutAPI] in
lemma transfer {F G : Hy ℂ} {r : Hy ℝ} (he : Ev (F = G)) (h : ‖G‖ ≲[faint] r) :
    ‖F‖ ≲[faint] r := by vgrow [he, h]

variable [TieSym]

/-! ## Trilinear bound -/

namespace Setup
variable (Γ : Setup C H)
include Γ

lemma triad (he : Source C e w) (hl : Shift C l)
    (hx : Ready C x) (ha : Ready C a) (hb : Ready C b)
    (hk : Ev (x.p = e.k)) (hp : Pairing e a.p b.p)
    (hn : Ev (noteA H e l x a b ≠ 0)) :
    Triad C H e x a b ∧
    Ev (x.j + exchange l a b = 0) ∧
    Ev (noteA H e l x a b = tri H e (-x.z H) x a b) := by
  have h : Ev (noteA H e l x a b = if x.j + exchange l a b = 0
      then tri H e (freqX H l a b) x a b else 0) := by
    filter_upwards [Γ.head.spherical, hk, hx.good, ha.good, hb.good] with i g hk hx ha hb
    exact noteA_eq g hk hx ha hb l
  obtain ⟨hc, hs, ht⟩ := active hn h
  have eq : Ev (-x.z H = freqX H l a b) :=
    hc.mono fun h => by rw [freqX, eq_neg_of_add_eq_zero_right h, zeta_neg, Leaf.z]
  refine ⟨?_, hc, (hs.and eq).mono fun h => by rw [h.2]; exact h.1⟩
  have low := Γ.live hx (ht.mono fun h => (tri_ne h).1)
  refine ⟨low, Γ.duet hl ha hb hx.high low.scale.neg eq (ht.mono fun h => (tri_ne h).2) ?_,
    focus he (by ugrow [hk]), hk, hp⟩
  ugrow [hp.rule.mono (fun h => le_min_iff.mp h.2.1), hk, low.pos]

variable [KitSymOK] [TieSymOK] [Pencil.API]

section
variable [TensorAPI] [DispersionAPI]

lemma chargeA (he : Source C e w) (hl : Shift C l)
    (hx : Ready C x) (ha : Ready C a) (hb : Ready C b)
    (hk : Ev (x.p = e.k)) (hp : Pairing e a.p b.p)
    (hn : Ev (noteA H e l x a b ≠ 0)) :
    Charge3 C x.A a.A b.A l x.n a.n b.n (noteA H e l x a b) := by
  obtain ⟨T, hc, eq⟩ := Γ.triad he hl hx ha hb hk hp hn
  exact ⟨⟨T.high.le_fst, T.high.le_snd⟩, hc, transfer eq T.bound⟩

lemma boundA [HarmonicAPI] (he : Source C e w) (X A B : Hy Ledger)
    (hx : High C X.p) (ha : High C A.p) (hb : High C B.p)
    (hk : Ev (X.p = e.k)) (hp : Pairing e A.p B.p) :
    ‖formA H e w A.p B.p X.x A.x B.x‖ ≲[faint] C.P * X.cost C * A.cost C * B.cost C := by
  refine reduce_shift he.window (.of_forall (formA_linw ..)) ?_
  intro l hl
  refine transfer (hk.mono fun h => expansionA H e X A B h l)
    ((HarmonicAPI.harmonic Γ.cell).three X A B hx ha hb l (hl.bound hx) _ ?_)
  intro i j m hi hj hm
  exact Γ.chargeA he hl (ready hx hi) (ready ha hj) (ready hb hm) hk hp

end
end Setup

/-! ## Resonance -/

/-- Non-negligible. -/
abbrev Heard (z : Hy ℂ) := ¬ ‖z‖ ≺[coarse] 1

section
omit [KitSym] [CutAPI] [TieSym]

lemma Heard.ne {z : Hy ℂ} (h : Heard z) : Ev (z ≠ 0) := by
  have e : Ev (‖z‖ ≠ 0) := by unfold Heard at h; ugrow [h]
  simpa only [norm_ne_zero_iff] using e

lemma Heard.congr {y z : Hy ℂ} (h : Heard y) (e : Ev (y = z)) : Heard z := by
  unfold Heard at *
  vgrow [h, e]

lemma Heard.pick (hc : BasicScale C) (ha : High C A.p) {f : Hy (Note → ℂ)}
    (h : Heard (∑ i ∈ A.page, f i)) :
    ∃ i : Hy Note, Ev (i ∈ A.page) ∧ Heard (f i) := by
  have e : Ev (∃ i ∈ A.page, ‖∑ i ∈ A.page, f i‖ ≤ A.page.card * ‖f i‖) := by
    filter_upwards [h.ne] with j hn
    have hp : A.page.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hn (by rw [h, Finset.sum_empty]))
    obtain ⟨i, hi, hm⟩ := A.page.exists_max_image (fun i => ‖f i‖) hp
    exact ⟨i, hi, by simpa only [Finset.sum_const, nsmul_eq_mul] using norm_sum_le_of_le A.page hm⟩
  obtain ⟨i, hi⟩ := ev_exists.mp e
  refine ⟨i, hi.mono (fun h => h.1), ?_⟩
  unfold Heard at *
  have p : ↑A.page.card ≲ A.p ^ 4 := ha.card_notes
  ugrow [hi.mono (fun h => h.2), h, p, ha.high, hc.fast, faint_coarse]

end

lemma Setup.resonance [KitSymOK] [TieSymOK] [Pencil.API]
    (Γ : Setup C H) (he : Source C e w) (X A B : Hy Ledger)
    (hx : High C X.p) (ha : High C A.p) (hb : High C B.p)
    (hk : Ev (X.p = e.k)) (hp : Pairing e A.p B.p)
    {u v r : Hy (V 3)}
    (cx : Pitched C X u) (ca : Pitched C A v) (cb : Pitched C B r)
    (hn : Heard (formA H e w A.p B.p X.x A.x B.x)) :
    resonant u v r := by
  obtain ⟨l, hl, hl'⟩ := pick_shift he.window (.of_forall (formA_linw H e A.p B.p X.x A.x B.x))
  have h : Heard (formA H e (osc l) A.p B.p X.x A.x B.x) := by
    unfold Heard at *
    ugrow [hn, hl', faint_coarse]
  have h := h.congr (hk.mono fun h => expansionA H e X A B h l)
  obtain ⟨i, hi, h⟩ := h.pick Γ.cell hx
  obtain ⟨j, hj, h⟩ := h.pick Γ.cell ha
  obtain ⟨m, hm, h⟩ := h.pick Γ.cell hb
  obtain ⟨T, _, eq⟩ := Γ.triad he hl (ready hx hi) (ready ha hj) (ready hb hm) hk hp h.ne
  exact T.resonance cx ca cb (h.congr eq)

/-! ## Quartic bounds -/

omit [Request] [Design] [Scene] [KitSym] [TieSym] [CutAPI] in
lemma reversed (H : Hy Head) (h : Ev (exchange l a b + exchange n c d = 0)) :
    Ev (-freqX H l a b = freqX H n c d) :=
  h.mono fun h => by rw [freqX, freqX, eq_neg_of_add_eq_zero_right h, zeta_neg]

omit [TieSym] [CutAPI] in
lemma charge_of_quartet (h : Ev (exchange l a b + exchange n c d = 0))
    {F G : Hy ℂ} (eq : Ev (F = G))
    (D : Duet C H k (freqX H l a b) a b) (E : Duet C H k (-freqX H l a b) c d)
    (bound : ∀ η : Hy (V 3),
      Quartet C H k (freqX H l a b) a b c d (exchange l a b) η →
      ‖G‖ ≲[faint] bill C k a b c d (exchange l a b) η) :
    Charge4 C k a.A b.A c.A d.A l n a.n b.n c.n d.n F :=
  ⟨⟨D.le_fst, D.le_snd, E.le_fst, E.le_snd⟩, D.comparable, h,
   exchange_size D.fst.head (.of_forall rfl) D.scale,
   fun η hη => transfer eq (bound η ⟨D, E, .of_forall rfl, by ugrow [hη]⟩)⟩

variable [KitSymOK] [TieSymOK] [Pencil.API]

namespace Setup
variable (Γ : Setup C H)
include Γ

lemma chargeB [TensorAPI] (hf : Source C f u) (hl : Shift C l) (hn : Shift C n)
    (ha : Ready C a) (hb : Ready C b) (hc : Ready C c) (hd : Ready C d)
    (hp : Ev (f.k ≤ min a.p b.p)) (hne : Ev (noteB H f l n a b c d ≠ 0)) :
    Charge4 C f.k a.A b.A c.A d.A l n a.n b.n c.n d.n (noteB H f l n a b c d) := by
  have t : Ev (noteB H f l n a b c d = if exchange l a b + exchange n c d = 0
      then quartB H f (freqX H l a b) a b c d else 0) := by
    filter_upwards [Γ.head.spherical, pos_freq hf.k, ha.good, hb.good, hc.good, hd.good]
      with i hh hk ga gb gc gd
    exact noteB_eq hh hk ga gb gc gd l n
  obtain ⟨h, eq, nz⟩ := active hne t
  have E := Γ.emitting_duet hn hc hd hf.k hf.k (by ugrow []) (reversed H h)
    (nz.mono fun h => (quartB_ne h).2)
  have D := Γ.duet hl ha hb hf.k
    (show Scale f.k (freqX H l a b) by simpa only [neg_neg] using E.scale.neg)
    (.of_forall rfl) (nz.mono fun h => (quartB_ne h).1)
    (by ugrow [hp.mono (fun h => le_min_iff.mp h), pos_freq hf.k])
  exact charge_of_quartet h eq D E fun _ Q => Q.boundB (focus hf (by ugrow []))

lemma chargeC (he : Source C e w) (hf : Source C f u) (hl : Shift C l) (hn : Shift C n)
    (ha : Ready C a) (hb : Ready C b) (hc : Ready C c) (hd : Ready C d)
    (hp : f.k ≐ e.k) (hne : Ev (noteC H e f l n a b c d ≠ 0)) :
    Charge4 C f.k a.A b.A c.A d.A l n a.n b.n c.n d.n (noteC H e f l n a b c d) := by
  have t : Ev (noteC H e f l n a b c d = if exchange l a b + exchange n c d = 0
      then quartC H e f (freqX H l a b) a b c d else 0) := by
    filter_upwards [Γ.head.spherical, pos_freq he.k, pos_freq hf.k,
      ha.good, hb.good, hc.good, hd.good] with i hh ek fk ga gb gc gd
    exact noteC_eq hh ek fk ga gb gc gd l n
  obtain ⟨h, eq, nz⟩ := active hne t
  have E := Γ.emitting_duet hn hc hd hf.k hf.k (by ugrow []) (reversed H h)
    (nz.mono fun h => (quartC_ne h).2)
  have D := Γ.emitting_duet hl ha hb he.k hf.k hp (.of_forall rfl)
    (nz.mono fun h => (quartC_ne h).1)
  exact charge_of_quartet h eq D E fun _ Q => Q.boundC (focus he hp) (focus hf (by ugrow []))

variable [HarmonicAPI]

lemma boundB [TensorAPI] (hw : Window C w) (hf : Source C f u) (A B D E : Hy Ledger)
    (ha : High C A.p) (hb : High C B.p) (hc : High C D.p) (hd : High C E.p)
    (hp : Ev (f.k ≤ min A.p B.p)) :
    ‖formB H w A.p B.p f u D.p E.p A.x B.x D.x E.x‖ ≲[faint]
      C.P ^ 2 * A.cost C * B.cost C * D.cost C * E.cost C := by
  refine reduce_shift hw (.of_forall (formB_linw ..)) fun l hl =>
    reduce_shift hf.window (.of_forall (formB_linu ..)) fun n hn =>
    transfer (.of_forall (expansionB ..))
      ((HarmonicAPI.harmonic Γ.cell).four A B D E ha hb hc hd f.k hf.k l n
        (hl.bound hf.k) (hn.bound hf.k) _ ?_)
  intro i j k m hi hj hk hm
  exact Γ.chargeB hf hl hn (ready ha hi) (ready hb hj) (ready hc hk) (ready hd hm) hp

lemma boundC (he : Source C e w) (hf : Source C f u) (A B D E : Hy Ledger)
    (ha : High C A.p) (hb : High C B.p) (hc : High C D.p) (hd : High C E.p)
    (hp : f.k ≐ e.k) :
    ‖formC H e w A.p B.p f u D.p E.p A.x B.x D.x E.x‖ ≲[faint]
      C.P ^ 2 * A.cost C * B.cost C * D.cost C * E.cost C := by
  refine reduce_shift he.window (.of_forall (formC_linw ..)) fun l hl =>
    reduce_shift hf.window (.of_forall (formC_linu ..)) fun n hn =>
    transfer (.of_forall (expansionC ..))
      ((HarmonicAPI.harmonic Γ.cell).four A B D E ha hb hc hd f.k hf.k l n
        (hl.bound hf.k) (hn.bound hf.k) _ ?_)
  intro i j k m hi hj hk hm
  exact Γ.chargeC he hf hl hn (ready ha hi) (ready hb hj) (ready hc hk) (ready hd hm) hp

end Setup

/-! ## Conclusion -/

variable [HarmonicAPI] [TensorAPI] [DispersionAPI]

lemma spectral (Γ : Setup C H) : Spectral C H where
  single {p} hp x := Γ.single ⟨p, x⟩ hp
  correction {p q} _ _ he hp hq x y := Γ.correction he ⟨p, x⟩ ⟨q, y⟩ hp hq
  mismatch hw _ _ hr hp hq _ _ _ hc := mismatch Γ.head hw hr hp hq hc
  trilinear {p q e} _ he hp hq h x y z :=
    Γ.boundA he ⟨e.k, x⟩ ⟨p, y⟩ ⟨q, z⟩ he.k hp hq (.of_forall rfl) h
  resonance {p q e} _ he hp hq h {x y z} _ _ _ cx cy cz hx hy hz :=
    Γ.resonance he ⟨e.k, x⟩ ⟨p, y⟩ ⟨q, z⟩ he.k hp hq (.of_forall rfl) h
      ⟨cx, hx⟩ ⟨cy, hy⟩ ⟨cz, hz⟩
  quarticB {p q r s} _ _ _ hw hf hp hq hr hs h x y z t :=
    Γ.boundB hw hf ⟨p, x⟩ ⟨q, y⟩ ⟨r, z⟩ ⟨s, t⟩ hp hq hr hs h
  quarticC {p q r s} _ _ _ _ he hf hp hq hr hs h x y z t :=
    Γ.boundC he hf ⟨p, x⟩ ⟨q, y⟩ ⟨r, z⟩ ⟨s, t⟩ hp hq hr hs (by ugrow [h])

public theorem provide : SpectralAPI where
  spectral hc hh := spectral ⟨hc, hh⟩
  plain_add H p x y := (plain_lin H p).map_add x y
  tied_add_left _ _ _ _ _ x x' _ := (tied_lin₁ ..).map_add x x'
  tied_add_right _ _ _ _ _ _ y y' := (tied_lin₂ ..).map_add y y'
  formA_add H := add_formA H
  formB_add H := add_formB H
  formC_add H := add_formC H

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Core.Flat.One.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.One
