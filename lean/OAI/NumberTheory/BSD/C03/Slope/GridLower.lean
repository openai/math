module
public import OAI.NumberTheory.BSD.C03.Slope.RectHN
public import OAI.NumberTheory.BSD.C03.Slope.Tilt
import OAI.NumberTheory.BSD.C03.Slope.StairValue
import OAI.NumberTheory.BSD.C03.Slope.TiltBasic
import OAI.NumberTheory.BSD.Cat.Grid.Slice
import OAI.NumberTheory.BSD.Prob.Degree.Ops

/-!
# Lower bound and strict prefix on a grid

On closed degrees with the product-grid rule, test the output call at
the staircase formed from strict prefixes. `Staircase.ValueData` gives
the lower bound (by convolution of the two laws). If convolution holds
exactly, the staircase is the strict prefix.

We then upgrade one-sided bounds to convolution equalities, with
penalties or on grid cells. We include basic compatibility with
translation and scaling.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD
namespace Rect
variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}

namespace Grid

variable (g : R.Grid D E F) (d : D.Closed) (e : E.Closed)
include g d e

private theorem data :
    Staircase.ValueData F D.law E.law
      (fun s => R.left (D.strict s)) (fun s => R.right (E.strict s)) where
  anti_a := R.left_mono.comp_antitone d.antitone_strict
  anti_b := R.right_mono.comp_antitone e.antitone_strict
  reg s t := by
    rw [← box_eq_inf]
    exact g.reg_box (d.opt_strict s).reg (e.opt_strict t).reg
  rank s t := by
    rw [← box_eq_inf, len_box, d.tail_law, e.tail_law]

  deg s t := by
    rw [← box_eq_inf, g.d_box (d.opt_strict s).reg (e.opt_strict t).reg, d.tail_law, e.tail_law,
      d.call_law, e.call_law, ← (d.opt_strict s).eq, ← (e.opt_strict t).eq, sub_add_cancel,
      sub_add_cancel]

variable (f : F.Closed)
include f

theorem call_lower : (D.law * E.law).call ≤ F.call :=
  (g.data d e).call_le f

theorem put_lower : (D.law * E.law).put ≤ F.put := by
  have ht : total P = total L * total M := R.len_top
  intro t
  rw [Law.put_eq, F.put_eq, Law.mean_mul, Law.mass_mul, d.mass_law, e.mass_law,
    d.mean_law, e.mean_law, g.d_top, ht]
  exact add_le_add (sub_le_sub (g.call_lower d e f t) le_rfl) le_rfl

theorem law_of_call_upper (u : F.call ≤ (D.law * E.law).call) :
    F.law = D.law * E.law :=
  Law.ext_call (congrFun (f.call_law.trans (u.antisymm (g.call_lower d e f))))

theorem strict_of_law (h : F.law = D.law * E.law)
    {ι : Type*} {q : ι → ℝ} (hd : DenseRange q) (t : ℝ) :
    F.strict t = ⨆ i, R.box (D.strict (q i)) (E.strict (t - q i)) := by
  let z := ⨆ i, R.box (D.strict (q i)) (E.strict (t - q i))
  have hz : F.reg z ∧ len z = len (F.strict t) ∧ F.call t ≤ F.d z - t * len z := by
    simp only [z, box_eq_inf]
    rw [← f.tail_law, ← f.call_law, h]
    exact (g.data d e).lower f hd t

  have opt : F.Opt t z := F.opt_iff.mpr ⟨hz.1, (F.le_call hz.1 t).antisymm hz.2.2⟩
  exact eq_of_len_eq opt.strict_le hz.2.1.symm

theorem hn (h : F.law = D.law * E.law) : R.HN D E F where
  left := d
  right := e
  out := f
  strict t := g.strict_of_law d e f h denseRange_id t

theorem cell_lower {a x b y} (hx : a ≤ x) (hy : b ≤ y)
    (ra : D.reg a) (rx : D.reg x) (rb : E.reg b) (ry : E.reg y) :
    (D.lawBetween a x * E.lawBetween b y).call ≤
      F.callBetween (R.corner a x b y) (R.box x y) := by
  have : Fact (a ≤ x) := ⟨hx⟩
  have : Fact (b ≤ y) := ⟨hy⟩
  have h := (g.slice ra rx rb ry).call_lower (d.interval ..) (e.interval ..) (f.interval ..)
  rwa [D.law_interval, E.law_interval, F.call_interval] at h

end Grid

theorem Tilted.upper (t : R.Tilted D E F) (f : F.Closed) : R.TiltedUpper D E F := by
  intro p q
  rw [← t p q, (f.penalize _).call_law]

theorem TiltedUpper.tilted_of_grid (u : R.TiltedUpper D E F)
    (d : D.Closed) (e : E.Closed) (f : F.Closed) (g : R.Grid D E F) :
    R.Tilted D E F :=
  fun p q => (g.penalize p q).law_of_call_upper
    (d.penalize p) (e.penalize q) (f.penalize _) (u p q)

theorem CellUpper.cellConv_of_grid (u : R.CellUpper D E F)
    (d : D.Closed) (e : E.Closed) (f : F.Closed) (g : R.Grid D E F) :
    R.CellConv D E F := by
  intro a x b y hx hy ra rx rb ry
  refine Law.ext_call (congrFun ?_)
  rw [f.call_lawBetween (g.reg_corner ra rx rb ry) (R.corner_le_box hx hy) (g.reg_box rx ry)]
  exact (u hx hy ra rx rb ry).antisymm (g.cell_lower d e f hx hy ra rx rb ry)

end Rect

/-! ## Translations and scaling -/

theorem Law.shift_mul_shift (m n : Law) (s t : ℝ) :
    m.shift s * n.shift t = (m * n).shift (s + t) := by
  rw [shift, shift, shift, dirac_add, mul_mul_mul_comm]

theorem Law.scale_mul (m n : Law) (c : ℝ) :
    (m * n).scale c = m.scale c * n.scale c := by
  apply μ_injective
  exact MeasureTheory.Measure.map_conv_continuousLinearMap
    (c • ContinuousLinearMap.id ℝ ℝ)

namespace Rect
variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}

theorem Tilted.shift (h : R.Tilted D E F)
    (d : D.Closed) (e : E.Closed) (f : F.Closed) (s t : ℝ) :
    R.Tilted (D.shift s) (E.shift t) (F.shift (s + t)) := by
  intro p q
  rw [F.penalize_shift, D.penalize_shift, E.penalize_shift, (f.penalize _).law_shift,
    (d.penalize _).law_shift, (e.penalize _).law_shift, Law.shift_mul_shift, h]

theorem Tilted.scale (h : R.Tilted D E F)
    (d : D.Closed) (e : E.Closed) (f : F.Closed) {c : ℝ} (hc : 0 < c) :
    R.Tilted (D.scale c) (E.scale c) (F.scale c) := by
  intro p q
  rw [F.scale_penalize hc, D.scale_penalize hc, E.scale_penalize hc, penalty_scale,
    (f.penalize _).law_scale hc.le, (d.penalize _).law_scale hc.le, (e.penalize _).law_scale hc.le,
    h, Law.scale_mul]

theorem TiltedUpper.shift (h : R.TiltedUpper D E F)
    (d : D.Closed) (e : E.Closed) (s t : ℝ) :
    R.TiltedUpper (D.shift s) (E.shift t) (F.shift (s + t)) := by
  intro p q v
  rw [F.penalize_shift, D.penalize_shift, E.penalize_shift, Degree.call_shift,
    (d.penalize _).law_shift, (e.penalize _).law_shift, Law.shift_mul_shift, Law.call_shift]
  exact h p q _

theorem TiltedUpper.scale (h : R.TiltedUpper D E F)
    (d : D.Closed) (e : E.Closed) {c : ℝ} (hc : 0 < c) :
    R.TiltedUpper (D.scale c) (E.scale c) (F.scale c) := by
  intro p q v
  rw [F.scale_penalize hc, D.scale_penalize hc, E.scale_penalize hc, penalty_scale,
    Degree.call_scale _ hc, (d.penalize _).law_scale hc.le, (e.penalize _).law_scale hc.le,
    ← Law.scale_mul, Law.call_scale _ hc]
  exact mul_le_mul_of_nonneg_left (h _ _ _) hc.le

end Rect
end OAI.NumberTheory.BSD
