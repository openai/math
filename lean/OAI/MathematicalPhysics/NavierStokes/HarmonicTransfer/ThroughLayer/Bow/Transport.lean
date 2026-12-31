module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Return
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConeMass
import OAI.Analysis.AsymptoticField.Taylor
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.Transport
import OAI.Analysis.AsymptoticField.ElemReg
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Frequency

/-!
# Propagation tools: backward cones, interpolation, area estimate

## Backward cones

Scalar propagation on the face. Throughout the cone, directions may
depend arbitrarily on the point, as long as they have a small finite
speed. Since the transport estimates often use an inverse-time weight
we incorporate a log barrier into the comparison.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack FastEnds
variable [Scale]

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]
-- Shared background assumptions for this estimate.

variable {s : Segment}

section

/-- More than needed speed. -/
abbrev speedLimit := cost 70

def Stream (y : Face) (f : s.Ground) (M : ℝ) : Prop :=
  ∃ u v : 𝓡, ‖u‖ ≤ speedLimit ∧ ‖v‖ ≤ speedLimit ∧
    ‖TrigonometricField.pd (Face.et + u • Face.ex + v • Face.ea) f y‖ ≤ M

variable {x y : Face}

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem back_of {t : 𝓡} (hx : x ∈ s.flimsy.dom) (ht : t ∈ uIcc FocusingFixedPoint.start x.1.1)
    {u v} (hu : ‖u - x.1.2‖ ≤ buffer) : Back s x ((t, u), v) := by
  refine ⟨s.flimsy_mem.mpr ?_, ht, hu⟩
  exact (wheel_base s).segment hx (by rwa [s.lo])

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem stay (hx : x ∈ s.flimsy.dom) : Back s x x :=
  ⟨hx, right_mem_uIcc, by rw [sub_self]; trop []⟩

/-- Cone dynamics. -/
structure Flowing (x : Face) (f : s.Ground) (A : ℝ) : Prop where
  mem : x ∈ s.flimsy.dom
  early (y : Face) : Back s x y → y ∈ s.overlap → ‖f y‖ ≤ A
  flux (y : Face) : Back s x y → Stream y f (A / tide y)

namespace Flowing

private abbrev dur (x : Face) := FocusingFixedPoint.start - x.1.1

private abbrev point (x : Face) (t u v : 𝓡) : Face :=
  x + t • (dur x • Face.et + u • Face.ex + v • Face.ea)

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem when (t u v) : (point x t u v).1.1 = x.1.1 + t * dur x := by
  simp [point, Face.et, Face.ex, Face.ea]

private abbrev gap (x : Face) (t : 𝓡) := emissionTimescale - t * dur x

variable {f : s.Ground} {A : ℝ} (h : Flowing x f A)
include h

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem cone {t u v} (ht : t ∈ Icc (0 : 𝓡) 1)
    (hu : ‖u‖ ≤ buffer) : Back s x (point x t u v) := by
  refine back_of h.mem (u := (point x t u v).1.2) (t := (point x t u v).1.1) ?_ ?_
  · rw [when]
    exact (convex_uIcc (𝕜 := 𝓡) _ _).add_smul_sub_mem right_mem_uIcc left_mem_uIcc ht
  · simpa [point, Face.et, Face.ex, Face.ea] using
      um_mul_left ((norm_mono ht.1 ht.2).trans norm_one.le) hu

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem slow {w : 𝓡} (hw : ‖w‖ ≤ speedLimit) : ‖dur x * w‖ < buffer := by
  have r : ‖dur x‖ ≤ ‖Dawn‖ := Bow.dur h.mem left_mem_uIcc
  rw [norm_mul]; trop [r, hw]

omit [Layout] [LayoutBounds] in
private theorem gap_le {t u v} (k : Back s x (point x t u v)) :
    ‖gap x t‖ ≤ tide (point x t u v) := by
  refine um_sub (le_max_right ..) ?_
  have e : t * dur x = (point x t u v).1.1 - x.1.1 := by rw [when, add_sub_cancel_left]
  rw [e]
  exact um_sub (le_max_left ..) ((le_max_left ..).trans (k.tide_le h.mem))

omit [Layout] [LayoutBounds] in
theorem bound : ‖f x‖ ≤ A := by
  rcases le_or_gt x.1.1 FocusingFixedPoint.start with w | w
  · exact h.early x (stay h.mem) ⟨h.mem, Overlap.start.mono w⟩
  have n : dur x < 0 := sub_neg.mpr w
  have g (t) (ht : t ∈ Icc (0 : 𝓡) 1) : 0 < gap x t :=
    sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.1 n.le).trans_lt (cpowN_pos _))
  -- Use a bounded increasing clock, logarithm of the gap to the tip
  -- of the cone plus a floor. Its derivative can pay for the 1/tide loss.
  refine WaveCone.transport (h := dur x) (e := Face.et) (p := Face.ex) (q := Face.ea)
    (g := fun t => clog (gap x t)) (g' := fun t => (gap x t)⁻¹ * -dur x)
    f.reg.ni (fun _ hy => (f.reg.diff _ hy).differentiableAt (s.flimsy.isOpen.mem_nhds hy))
    (R := buffer) (by trop [])
    (fun _ ht _ _ hu _ => (h.cone ht hu).mem) ?_
    (((NearlyInternalOn.const _).sub (NearlyInternalOn.id.mul (.const _))).clog
      (fun _ ht => (g _ ht).ne')) ?_ ?_
  · intro u v hu _
    have k := h.cone (v := v) (right_mem_Icc.mpr zero_le_one) hu
    have e : point x 1 u v = x + (dur x • Face.et + u • Face.ex + v • Face.ea) :=
      congrArg _ (one_smul ..)
    rw [← e]
    apply h.early _ k
    refine ⟨k.mem, ?_⟩
    rw [when, one_mul, dur, add_sub_cancel]
    exact Overlap.start
  · intro t ht
    refine ⟨norm_clog_le _, mul_pos (inv_pos.mpr (g t ht)) (neg_pos.mpr n),
      (hasDerivAt_clog (g t ht).ne').comp t ?_⟩
    simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (dur x)).const_sub emissionTimescale
  · intro t ht u v hu _
    have k := h.cone (v := v) ht hu
    obtain ⟨i, j, a, b, d⟩ := h.flux _ k
    refine ⟨i, j, h.slow a, h.slow b, ?_⟩
    have p := norm_pos_iff.mpr (g t ht).ne'
    have l := h.gap_le k
    rw [norm_mul, norm_neg, norm_inv, mul_comm _ ‖dur x‖, mul_assoc,
      ← TrigonometricField.pd_apply _ _ k.mem]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ p).mpr ((mul_le_mul_of_nonneg_left l (norm_nonneg _)).trans
      ((le_div_iff₀ (p.trans_le l)).mp d))

end Flowing

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem stream_dt {f : s.Ground} {M}
    (h : ‖s.page.dt f y‖ ≤ M) : Stream y f M :=
  ⟨0, 0, by trop [], by trop [], by rw [zero_smul, zero_smul, add_zero, add_zero]; exact h⟩

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem stream_of (f : s.Ground) (u v : 𝓡)
    (hu : ‖u‖ ≤ speedLimit) (hv : ‖v‖ ≤ speedLimit) {M}
    (h : ‖s.page.dt f y + u * s.page.dx f y + v * s.page.da f y‖ ≤ M) :
    Stream y f M := by
  refine ⟨u, v, hu, hv, ?_⟩
  rw [TrigonometricField.pd_add_dir, TrigonometricField.pd_add_dir,
    TrigonometricField.pd_smul_dir, TrigonometricField.pd_smul_dir,
    TrigonometricField.add_apply, TrigonometricField.add_apply,
      TrigonometricField.smul_apply, TrigonometricField.smul_apply,
    Algebra.smul_def, Algebra.smul_def]
  exact h

/-- A fixed vertical label. -/
structure Reed where
  b : Block
  i : Strip
  j : 𝓡
  q : 𝓡
  hj : j ∈ yBand.dom
  hq : q ∈ qBand.dom

namespace Reed
variable (r : Reed)

def pull (f : s.Bulk) : s.Ground :=
  TrigonometricField.slice r.j (TrigonometricField.slice r.q (f r.b r.i))

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem pull_apply (f : s.Bulk) (hx : x ∈ s.flimsy.dom) :
    r.pull f x = f r.b r.i ((x, r.j), r.q) := by
  rw [pull, TrigonometricField.slice_apply _ r.hj hx]
  exact TrigonometricField.slice_apply _ r.hq ⟨hx, r.hj⟩

variable (f g : s.Bulk)

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem add : r.pull (f + g) = r.pull f + r.pull g :=
  rfl

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem mul : r.pull (f * g) = r.pull f * r.pull g :=
  rfl

variable {f g}

section

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem real (h : ∀ b i, star (f b i) = f b i) : star (r.pull f) = r.pull f :=
  TrigonometricField.ext fun _ hx => by rw [TrigonometricField.star_apply,
    r.pull_apply _ hx, ← TrigonometricField.star_apply, h]

private theorem deriv (f : s.Bulk) (v : Face) :
    r.pull (stripMap (TrigonometricField.pd ((v, 0), 0)) f) = TrigonometricField.pd v (r.pull f) := by
  simp only [pull, stripMap_apply, TrigonometricField.pd_slice]

theorem dt : r.pull (s.page.dtL f) = s.page.dt (r.pull f) := deriv ..

theorem dx : r.pull (s.page.dxL f) = s.page.dx (r.pull f) := deriv ..

theorem da : r.pull (s.page.daL f) = s.page.da (r.pull f) := deriv ..

end

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem bill {p : Pin s} {M} (h : Bill p f M) : ‖r.pull f p.x‖ ≤ M := by
  rw [r.pull_apply _ p.hx]
  exact (h.lane _ _ r.hj r.hq).norm

end Reed
end

/-!
## Sharpening by interpolation

Through a zone (e.g. Valley or Belt), we can
* infer fast rates from pointwise bounds;
* for weak (coarse) rates, sharpen a preliminary estimate using
better pointwise bounds.

To use time-dependent values we interpolate on a single level
of the valuation time. Time directions may require one-sided steps.
-/

section
open Segment

variable {z : 𝓡 → Prop}

private abbrev tier (s : Segment) (x : Face) (z : 𝓡 → Prop) :=
  {y ∈ s.zone z | tide y = tide x}

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem weak_eq {x y} (e : tide y = tide x) : coarseDirs y = coarseDirs x := by
  unfold coarseDirs coarseFee
  rw [e]

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem step (x : Face) (hz : Broad z) :
    JetStep (tier s x z) (coarseDirs x) := by
  rintro y ⟨⟨hy, m⟩, e⟩ v hv r hr hr'
  rw [← weak_eq e] at hv
  have w := coarse_in_far hy hv
  have q : ‖v.1.1‖ < tide y := w.1.trans_lt (t_span hy.1.1)
  have b : ‖v.1.2‖ ≤ buffer :=
    w.2.1.trans ((far_max hy.1.1).trans (by trop []))
  obtain ⟨t, n, h⟩ := s.jetStep _ hy.1.1 v.1.1 (q.le.trans (floor_le hy.1.1)) r hr hr'
  refine ⟨t, n, fun a ha => ?_⟩
  have l := (dc_norm_step ha).trans (n.trans_le hr'.le)
  refine ⟨⟨s.skin_mem.mpr (h a ha), hz ?_ m⟩, (floor_shift ?_).trans e⟩
  · change ‖y.1.2 + a * v.1.2 - y.1.2‖ ≤ _
    rw [add_sub_cancel_left]
    exact um_mul_left l b
  · change ‖y.1.1 + a * v.1.1 - y.1.1‖ < _
    rw [add_sub_cancel_left, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) l).trans_lt q

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem step_prod {X Y : Type} {Y₀ : ℕ → Type}
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {S D : Set X} (h : JetStep S D) (b : Tile Y) :
    JetStep (S ×ˢ b.dom) (D ×ˢ b.cap) := by
  intro x hx v hv r hr hr'
  obtain ⟨t, n, e⟩ := h _ hx.1 _ hv.1 r hr hr'
  exact ⟨t, n, fun a ha => ⟨e a ha, b.step hx.2 hv.2 ((dc_norm_step ha).trans (n.trans_le hr'.le))⟩⟩

variable {x : Face} {M A : ℝ}

abbrev peg (hx : x ∈ s.zone z) : Pin s := ⟨x, hx.1, .weak⟩
abbrev quick (hx : x ∈ s.zone z) : Pin s := ⟨x, hx.1, .fast⟩

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem sharpen {f : s.Ground} (hx : x ∈ s.zone z) (hz : Broad z)
    (old : ∀ y (hy : y ∈ s.zone z), tide y = tide x → Bill (peg hy) f M)
    (fresh : ∀ y, y ∈ s.zone z → tide y = tide x → ‖f y‖ ≤ A) :
    Bill (peg hx) f A :=
  f.reg.interp s.flimsy.isOpen (T := tier s x z) (fun _ h => h.1.1) (step x hz)
    (B := M) (fun y h => by rw [← weak_eq h.2]; exact old y h.1 h.2)
    (fun y h => fresh y h.1 h.2) x ⟨hx, rfl⟩

theorem sharpen_lanes {f : s.Bulk} (hx : x ∈ s.zone z) (hz : Broad z)
    (old : ∀ y (hy : y ∈ s.zone z), tide y = tide x → Bill (peg hy) f M)
    (fresh : ∀ y, y ∈ s.zone z → tide y = tide x → ∀ r : Reed, ‖r.pull f y‖ ≤ A) :
    Bill (peg hx) f A := by
  have st := step_prod (step_prod (step (s := s) x hz) yBand.tile) s.flimsy.qBand.tile
  intro b i j hj q hq
  refine (f b i).reg.interp s.flimsy.qSlab.isOpen ?_ st (B := M) ?_ ?_ _ ⟨⟨⟨hx, rfl⟩, hj⟩, hq⟩
  · exact fun _ h => ⟨⟨h.1.1.1.1, h.1.2⟩, h.2⟩
  · intro _ h
    rw [← weak_eq h.1.1.2]
    exact (old _ h.1.1.1 h.1.1.2).lane _ _ h.1.2 h.2
  · intro z h
    have w := fresh _ h.1.1.1 h.1.1.2 ⟨b, i, _, _, h.1.2, h.2⟩
    rwa [Reed.pull_apply _ _ h.1.1.1.1] at w

theorem flash {f : s.Ground} (hx : x ∈ s.zone z) (hz : Broad z)
    (fresh : ∀ y, y ∈ s.zone z → ‖f y‖ ≤ A) : Bill (quick hx) f A :=
  f.reg.interp s.flimsy.isOpen (T := tier s x z) (fun _ h => h.1.1)
    (fun _ hy _ hv => step x hz _ hy _ (coarse_cap hv))
    (fun _ h => f.jet h.1.1) (fun y h => fresh y h.1) x ⟨hx, rfl⟩

theorem flash_sky {f : Cloud s} (hx : x ∈ s.zone z) (hz : Broad z)
    (fresh : ∀ y, y ∈ s.zone z → ∀ u, u ∈ Column.heightTile.dom → ‖f (y, u)‖ ≤ A) :
    Bill (quick hx) f A := by
  have k : JetStep (tier s x z) s.flimsy.cap :=
    fun _ hy _ hv => step x hz _ hy _ (coarse_cap hv)
  intro u hu
  exact f.reg.interp s.flimsy.sky.isOpen
    (fun _ h => ⟨h.1.1.1, h.2⟩) (step_prod k Column.heightTile)
    (fun _ h => f.jet ⟨h.1.1.1, h.2⟩) (fun _ h => fresh _ h.1.1 _ h.2) _ ⟨⟨hx, rfl⟩, hu⟩

end

end

/-!
## Small mass in the valley

Apply the area bound for conservation on cones to a very small final
box. If final point has substantial density then, by a crude derivative
bound, the final box would carry too much mass.
-/

/-- Continuity equation with crude bounds on a backward patch. -/
structure Cargo (x : Face) (m u v : s.Ground) : Prop where
  mem : x ∈ s.flimsy.dom
  real : star m = m
  speed (y) (hy : Back s x y) : ‖u y‖ ≤ cost 10 ∧ ‖v y‖ ≤ cost 10
  early (y) (hy : Back s x y) (he : y ∈ s.overlap) : ‖m y‖ ≤ scalePowerNorm (-100)
  rough (y) (hy : Back s x y) : ‖s.page.dx m y‖ ≤
    scalePowerNorm 1 ∧ ‖s.page.da m y‖ ≤ scalePowerNorm 1
  div (y) (hy : Back s x y) :
    s.page.dt m y + s.page.dx (u * m) y + s.page.da (v * m) y = 0

namespace Cargo
open ConeMass

private abbrev span (x : Face) := x.1.1 - FocusingFixedPoint.start
private abbrev t (x : Face) (u : 𝓡) := FocusingFixedPoint.start + u * span x

private def linear (x : Face) : Space →L[𝓡] Face :=
  ((ContinuousLinearMap.toSpanSingleton 𝓡 (span x)).prodMap (.id ..)).prodMap (.id ..)

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem linear_eq (x : Face) (v : Space) :
    linear x v = ((v.1.1 * span x, v.1.2), v.2) := by simp [linear, Prod.map]

private abbrev path (x : Face) (p : Space) :=
  ((FocusingFixedPoint.start, x.1.2), x.2) + linear x p

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem path_eq (x : Face) (p : Space) :
    path x p = ((t x p.1.1, x.1.2 + p.1.2), x.2 + p.2) := by rw [path, linear_eq]; rfl

variable {x : Face}

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem range_t {u} (h : u ∈ Icc (0 : 𝓡) 1) : t x u ∈ uIcc FocusingFixedPoint.start x.1.1 :=
  (convex_uIcc (𝕜 := 𝓡) _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc h

private def cone (hx : x ∈ s.flimsy.dom) : Cone where
  S := (t x) ⁻¹' s.tile.dom
  isOpen := s.tile.isOpen.preimage (continuous_const.add (continuous_id.mul continuous_const))
  sub := fun _ h => (wheel_base s).segment hx (by rw [s.lo]; exact range_t h)
  speed := ns 0.05
  width := ns (-10)
  sn := (cpowN_pos _).le
  wn := cpowN_pos _

variable {hx : x ∈ s.flimsy.dom} {p : Space}

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem narrow {z r : 𝓡} (hz : z ∈ band r) : ‖z‖ ≤ ‖r‖ :=
  norm_le_norm_of_abs_le_abs ((abs_le.mpr hz).trans (le_abs_self _))

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem back (hp : (cone hx).region p) : Back s x (path x p) := by
  rw [path_eq]
  refine back_of hx (range_t hp.1) ?_
  rw [add_sub_cancel_left]
  refine (narrow hp.2.1).trans ?_
  have b := norm_mono (sub_nonneg.mpr hp.1.2) (sub_le_self (1 : 𝓡) hp.1.1)
  unfold Cone.r
  exact um_add (show ‖ns (-10)‖ ≤ _ by trop [])
    (um_mul_left (b.trans norm_one.le) (show ‖ns 0.05‖ ≤ _ by trop []))

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem regular : RegularOn (path x) univ :=
  .add (.const _) (RegularOn.id.clm (linear x))

private abbrev atFace (x : Face) (f : s.Ground) (p) := cre (f (path x p))
private abbrev scaled (x : Face) (f : s.Ground) (p) := span x * atFace x f p

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

private theorem base (f : s.Ground) : (cone hx).Reg (atFace x f) :=
  (f.reg.comp regular.onSet (fun _ h => by
    rw [path_eq]
    exact s.flimsy_mem.mpr h.1.1)).cre

private theorem rate (f : s.Ground) (hp : (cone hx).region p) (v) :
    d v (atFace x f) p = cre (TrigonometricField.pd (linear x v) f (path x p)) := by
  have j := f.reg.regAt (s.flimsy.isOpen.mem_nhds (back hp).mem)
  have i : RegularAt (path x) p := regular.atPoint
  unfold d atFace
  rw [(j.comp i).cdr.dirDerivWithin_clm]
  exact congrArg cre (f.pd_along ((linear x).hasFDerivAt.const_add _) (back hp).mem v)

private theorem clock (f : s.Ground) (hp : (cone hx).region p) :
    dt (atFace x f) p = span x * cre (s.page.dt f (path x p)) := by
  have e : linear x ((1, 0), 0) = span x • Face.et := by simp [linear_eq, Face.et]
  rw [dt, rate _ hp, e, TrigonometricField.pd_smul_dir, TrigonometricField.smul_apply, map_smul]
  rfl

end

variable {m u v : s.Ground}

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem flux (hm : star m = m) (hp : (cone hx).region p) (f : s.Ground) (v) :
    d v (fun z => scaled x f z * atFace x m z) p =
      span x * cre (TrigonometricField.pd (linear x v) (f * m) (path x p)) := by
  have e : (fun z => scaled x f z * atFace x m z) =
      (fun z => span x * atFace x (f * m) z) := by
    funext z
    have h : cim (m (path x z)) = 0 := by rw [← TrigonometricField.ofReal_cre_apply hm, cim_ofReal]
    rw [scaled, mul_assoc]
    unfold atFace
    rw [TrigonometricField.mul_apply, cre_mul, h, mul_zero, sub_zero]
  have k := (base (hx := hx) (f * m)).regAt ((cone hx).open_dom.mem_nhds (x := p)
    ⟨⟨(cone hx).sub hp.1, trivial⟩, trivial⟩)
  rw [e, ← rate _ hp, d, (RegularAt.const _).cdr.dirDerivWithin_mul k.cdr,
    dirDerivWithin_const, zero_mul, zero_add]

variable (h : Cargo x m u v)
include h

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

private theorem conservation :
    (cone h.mem).Conservation (atFace x m) (scaled x u) (scaled x v) where
  mass := base _
  x := .mul (.const _) (base _)
  y := .mul (.const _) (base _)
  div p hp := by
    have e : linear x ((0, 1), 0) = Face.ex := by simp [linear_eq, Face.ex]
    have e' : linear x (0, 1) = Face.ea := by simp [linear_eq, Face.ea]
    rw [clock _ hp, dx, ConeMass.dy, flux h.real hp, flux h.real hp, e, e',
      ← mul_add, ← mul_add, ← map_add, ← map_add]
    have w : _ + TrigonometricField.pd Face.ex (u * m)
      (path x p) + TrigonometricField.pd Face.ea (v * m) (path x p) = 0 :=
      h.div _ (back hp)
    rw [w, map_zero, mul_zero]
  speed p hp := by
    have a : ‖span x‖ ≤ ‖Dawn‖ := by
      rw [span, norm_sub_rev]; exact dur h.mem left_mem_uIcc
    have k (f : s.Ground) (b : ‖f (path x p)‖ ≤ cost 10) :
        |scaled x f p| ≤ ns 0.05 := by
      refine (col_abs_lt (cpowN_pos _).le ?_).le
      rw [scaled, atFace, norm_mul]
      trop [a, (norm_cre_le _).trans b]
    exact ⟨k u (h.speed _ (back hp)).1, k v (h.speed _ (back hp)).2⟩

private theorem narrow_box {a b : 𝓡} (ha : ‖a‖ ≤ scalePowerNorm (-10))
    (hb : ‖b‖ ≤ scalePowerNorm (-10)) :
    ‖m ((x.1.1, x.1.2 + a), x.2 + b) - m x‖ ≤ scalePowerNorm (-9) := by
  let v := a • Face.ex + b • Face.ea
  have w : v = ((0, a), b) := by simp [v, Face.ex, Face.ea]
  have e : ((x.1.1, x.1.2 + a), x.2 + b) = x + v := by
    rw [w]; rcases x with ⟨⟨_, _⟩, _⟩; simp
  have back (r) (hr : r ∈ Icc (0 : 𝓡) 1) : Back s x (x + r • v) := by
    rw [w]
    change Back s x ((x.1.1 + r * 0, x.1.2 + r * a), x.2 + r * b)
    rw [mul_zero, add_zero]
    refine back_of h.mem right_mem_uIcc ?_
    rw [add_sub_cancel_left, norm_mul]
    trop [ha, norm_mono hr.1 hr.2]
  rw [e]
  refine m.reg.step s.flimsy.isOpen (fun r hr => (back r hr).mem) (fun r hr => ?_)
  have p := back r hr
  rw [← TrigonometricField.pd_apply _ _ p.mem]
  unfold v
  rw [TrigonometricField.pd_add_dir, TrigonometricField.pd_smul_dir,
    TrigonometricField.pd_smul_dir, TrigonometricField.add_apply, TrigonometricField.smul_apply,
    TrigonometricField.smul_apply]
  change ‖a • s.page.dx m (x + r • v) + b • s.page.da m (x + r • v)‖ ≤ _
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_smul, norm_smul]
  trop [ha, hb, (h.rough _ p).1, (h.rough _ p).2]

private theorem lower (g : scalePowerNorm (-8) < ‖m x‖)
    (hp : (cone h.mem).region p) (t1 : p.1.1 = 1) :
    ns (-8) ≤ |atFace x m p| := by
  have e : ‖atFace x m p‖ = ‖m (path x p)‖ := by
    rw [← TrigonometricField.ofReal_cre_apply h.real (path x p), norm_algebraMap']
  have r : ‖(cone h.mem).r p.1.1‖ ≤ scalePowerNorm (-10) := by
    rw [Cone.r, t1, sub_self, zero_mul, add_zero]
    change ‖ns (-10)‖ ≤ _
    trop []
  have w : ‖m (path x p) - m x‖ ≤ scalePowerNorm (-9) := by
    rw [path_eq, t, t1, one_mul, span, add_sub_cancel]
    exact h.narrow_box ((narrow hp.2.1).trans r) ((narrow hp.2.2).trans r)
  by_contra! q
  have z := norm_mono (abs_nonneg _) q.le
  rw [norm_abs_eq_norm, e] at z
  rw [norm_sub_rev] at w
  exact g.not_ge (um_pass (w.trans (by trop [])) (z.trans (by trop [])))

private theorem upper (hp : (cone h.mem).region p) (t0 : p.1.1 = 0) :
    |atFace x m p| ≤ ns (-90) := by
  have j := back hp
  refine (col_abs_lt (cpowN_pos _).le (((norm_cre_le _).trans
    (h.early _ j ⟨j.mem, ?_⟩)).trans_lt (by trop []))).le
  rw [path_eq]
  change Overlap (t x p.1.1)
  rw [t, t0, zero_mul, add_zero]
  exact Overlap.start

theorem bound : ‖m x‖ ≤ scalePowerNorm (-8) := by
  by_contra! g
  have r := norm_mono (mul_nonneg (sq_nonneg _) (cpowN_pos _).le)
    (h.conservation.sum (fun _ => h.lower g) (fun _ => h.upper))
  rw [norm_mul, norm_pow, norm_mul, norm_pow] at r
  change ‖ns (-10)‖ ^ 2 * _ ≤ ‖ns (-10) + ns 0.05‖ ^ 2 * _ at r
  exact r.not_gt (by trop [IsUltrametricDist.norm_add_le_max (ns (-10)) (ns 0.05)])

end

end Cargo
end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
