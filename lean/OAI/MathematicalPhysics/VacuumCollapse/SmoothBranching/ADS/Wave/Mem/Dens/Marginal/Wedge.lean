module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Stress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# The stress polynomial on a wedge

Reflecting proof, ADS hcell. The longitudinal stress bracket uses
the signed marginal at order one in inverse frequency, the total
at order two. This combines the occupation expansions. We distinguish:

* true marginals on the actual field (`treble`, `bass`);
* their leading terms on the actual field;
* `swift`, `heavy` — analogous on a single smoothed wedge,
  with power-accurate field replacement (`heavy_diff`).

Thus we extract a polynomial with coefficients independent
of angle of inclination and energy. Along parameter discs in
the belt the remainder and its derivative are infinitesimal.
This closes `Sonata`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

section
open ZoomCalc Ultra Hart Reel Pack Finset Hessian WGeo Tone

variable [Request] [Design] [Block]

theorem beat_add (f g k : Wire) : beat (f+g) k = beat f k + beat g k :=
  congrArg (fun m : Wire →ₗ[K] K => m k) (beatLinear.map_add f g)

theorem beat_smul (x : K) (f g : Wire) : beat (x • f) g = x*beat f g :=
  congrArg (fun m : Wire →ₗ[K] K => m g) (beatLinear.map_smul x f)

theorem beat_add' (f g k : Wire) : beat f (g+k) = beat f g + beat f k :=
  (beatLinear f).map_add ..

theorem beat_smul' (x : K) (f g : Wire) : beat f (x • g) = x*beat f g :=
  (beatLinear f).map_smul ..

theorem beat_sub (u v b : Wire) : beat (u-v) b = beat u b-beat v b :=
  congrArg (fun m : Wire →ₗ[K] K => m b) (map_sub beatLinear u v)

section
variable [Book] [Loom] [Prime]

/-- Fixed wedge at unit argument. -/
def wedge : Wire := nc (Tone.E 1)

def base : K := beat wedge wedge
def cubic : K := beat wedge (partQ wedge)

theorem tip : wedge (K.pi/2)-wedge 0 = Pstar := by
  unfold wedge nc
  rw [sub_sub_sub_cancel_right, Tone.E, Tone.E, K.cos_pi_div_two, K.cos_zero, mul_zero, mul_one]
  rfl

variable [Cusp]

theorem cv_one : CV (Tone.E 1) :=
  ⟨Cusp.ribbon (by simp), fun x => by
      rw [Tone.E, Tone.E, one_mul, one_mul, K.cos_add_pi]
      exact Cusp.rim.even (K.abs_cos_le_one _),
    fun x => by kgrow [Cusp.value (show |(1:K)| ≤ 1 by simp) x]⟩

variable [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem wedge_roll : Roll (2*hush) wedge := (e_roll (by simp)).nc'

variable [KCartDiff] [RibbonTheory]

theorem wedge_clip : Clip (2*(2*hush)) wedge := wedge_roll.clip

theorem wedge_quad : Clip (200*hush^2) (partQ wedge) := (e_roll (by simp)).quad

theorem wedge_size : span wedge ≐ₖ 1 := by
  have w := wedge_clip
  have a : span wedge ≲ₖ 1 := by kgrow [w.size, span_nonneg wedge, hush_le, hush_nonneg]
  have b : span (slope wedge) ≲ₖ 1 := by
    kgrow [w.deriv, span_nonneg (slope wedge), hush_le, hush_nonneg]
  refine ⟨a, ?_⟩
  have z (x) : wedge x ^2 ≲ₖ span wedge := by
    kgrow [interpolate w.edge x, a, b, sq_nonneg (wedge x)]
  have v : Pstar^2 ≤ 2*(wedge (K.pi/2)^2+wedge 0^2) := by
    rw [← tip]; karith [sq_nonneg (wedge (K.pi/2)+wedge 0)]
  kgrow [v, z 0, z (K.pi/2), sq_nonneg Pstar, Cusp.P_same]

omit [RibbonTheory] in
theorem quad_pitch :
    span (slope (partQ wedge)) ≤ (12*hush)*span wedge := by
  have h := wedge_roll.edge
  have e : slope (partQ wedge) = (6:K) • (slope wedge * wedge) := by
    funext x
    unfold partQ nc; simp only [sq]
    exact (((((h.has x).mul (h.has x)).sub (.const _)).const_smul (3:K)).difZ).trans
      (by simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; karith)
  rw [e, span_smul, show |(6:K)| = 6 by norm_num]
  karith [span_mul h.deriv.lifts h.lifts wedge_roll.deriv]

variable [FourierTheory]

omit [KCartDiff] [RibbonTheory] in
theorem base_low : span wedge ^ 2 ≤ base := poincare wedge_roll.edge (nc_avg _)

theorem base_pos : 0 < base :=
  lt_of_lt_of_le (sq_pos_of_ne_zero (by kgrow [wedge_size])) base_low

theorem base_same : base ≐ₖ 1 := by
  have b : |base| ≤ span wedge * span (slope wedge) := beat_le wedge_roll.edge wedge_roll.edge
  kgrow [base_low, b, wedge_size, wedge_clip.deriv, span_nonneg (slope wedge), hush_nonneg, hush_le, sq_nonneg (span wedge)]

theorem cubic_small : |cubic/(4*base)| ≤ 1/10^40 := by
  have t := mul_pos (show (0:K) < 4 by norm_num) base_pos
  rw [abs_div, abs_of_pos t, div_le_iff₀ t]
  have b : |cubic| ≤ span wedge * (12*hush*span wedge) :=
    (beat_le wedge_roll.edge wedge_quad.edge).trans
      (mul_le_mul_of_nonneg_left quad_pitch (span_nonneg _))
  karith [b, mul_le_mul hush_bound base_low (sq_nonneg _) (by positivity), base_pos]

end

/-! ## Pointwise and RMS bounds -/

section
variable [GenericTheory] [IntegrationTheory]
  {f g : Wire}

theorem span_bound {b : Budget} [Wispy b] {M}
    (l : Lifts f) (h : ∀ x, f x ≲ₖ[b] M) : span f ≲ₖ[b] M := by
  have e : span f ^ 2 ≲ₖ[b] M ^ 2 := by
    rw [span_sq l]
    exact glow (l.pow _) (fun x => (h x).pow _)
  kgrow [e]

theorem nc_price {c q} (a : Lifts f) (b : Lifts g)
    (l : ∀ x, Price q (f x - g x - c)) (x) : Price q (nc f x - nc g x) := by
  have t := glow ((a.sub b).sub (.const c)) (fun y => price_iff_kbound.mp (l y))
  rw [integralZ_sub, integralZ_sub, circleZ_const] at t
  convert (l x).sub (price_iff_kbound.mpr t) using 1
  unfold nc avg; karith

end

/-- Bound on first derivatives only. -/
structure Press (f : Wire) : Prop where
  edge : Edge f
  deriv : span (slope f) ≲ₖ[haze] 1

theorem Clip.press {M f} (c : Clip M f) (h : M ≲ₖ[haze] 1) : Press f :=
  ⟨c.edge, (KBound.of_le (span_nonneg _) c.deriv).trans h⟩

namespace Press
variable {f g : Wire} [ArcTheory]

theorem smul (h : Press f) {a} (u : a ≲ₖ[haze] 1) : Press (a • f) := by
  refine ⟨h.edge.smul a, ?_⟩
  rw [show slope (a • f) = a • slope f from funext fun t =>
      ((h.edge.has t).const_smul a).difZ, span_smul]
  kgrow [u, h.deriv]

variable [GenericTheory] [IntegrationTheory] [KCartDiff]

theorem add (h : Press f) (k : Press g) : Press (f+g) := by
  refine ⟨h.edge.add k.edge, ?_⟩
  rw [show slope (f+g) = slope f+slope g from funext fun t =>
      ((h.edge.has t).add (k.edge.has t)).difZ]
  exact (KBound.of_le (span_nonneg _) (span_add h.edge.deriv.lifts k.edge.deriv.lifts)).trans
    (h.deriv.add k.deriv)

theorem sub (h : Press f) (k : Press g) : Press (f-g) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (a := -1) (by kgrow []))

end Press

/-! ## Ideal marginal shapes and their stress -/

def height (p : Reel) := p.s/p.σ

variable [Book] [Loom] [Prime] [Selection] [Limit] [Hart.Theory]

def twill (q : Reel) := gap q wedge
def bias (q : Reel) := beat wedge (twill q)

/-- Ideal (scaled) signed and total marginals. -/
def swift (p : Reel) := (2*height p) • wedge

def heavy (q p : Reel) :=
  (4*gain p*height p) • wedge + (-4*height p) • twill q + height p^2 • partQ wedge

theorem swift_heavy (q p : Reel) :
    beat (swift p) (heavy q p) =
    8*height p^2*(gain p*base-bias q) + 2*height p^3*cubic := by
  simp only [swift, heavy, beat_smul, beat_add', beat_smul', base, bias, cubic]
  karith

variable [Cusp] [GenericTheory] [IntegrationTheory] [ArcTheory]
  [KCartDiff] [RibbonTheory] [FourierTheory]

omit [Selection] [Limit] [Hart.Theory] [FourierTheory] in
theorem wedge_press : Press wedge := wedge_clip.press (by kgrow [hush_le, hush_nonneg])

omit [Selection] [Limit] [Hart.Theory] [FourierTheory] in
theorem quad_press : Press (partQ wedge) := wedge_quad.press (by kgrow [hush_le, hush_nonneg])

theorem Stable.press {q} (s : Stable q) : Press (twill q) :=
  (wedge_clip.map (s.cv cv_one)).press (by kgrow [hush_le, hush_nonneg])

theorem Stable.bias_range {q} (s : Stable q) :
    bias q/base ∈ Set.Icc 0.001 100 := by
  have b : bias q ∈ Set.Icc (0.01*base) (2*base) := (s.cv cv_one).bracket
  rw [Set.mem_Icc, le_div_iff₀ base_pos, div_le_iff₀ base_pos]
  constructor <;> karith [base_pos, b.1, b.2]

end

/-! ## Power accuracy in the leading shapes -/

section
open ZoomCalc Ultra Hart Reel Pack Finset Hessian WGeo Tone

variable [Request] [Design] [Block] [Selection] [Limit] [Hart.Theory]

abbrev Hit := Belt

namespace Hit
variable {p : Reel} (h : Hit p)
include h

theorem good : Good p := h.reach

theorem height_ok : height p ≐ₖ 1 := by unfold height; kgrow [h.sine, h.good.sig_ok]

theorem gain_ok : gain p ≲ₖ[haze] 1 := by
  rw [gain_alt]; kgrow [h.jk, h.good.Λ_pos, h.good.imbal]

variable [Book] [Loom] [Prime] [Through] [Deck]

theorem canvas : CV p.hue := (h.good.here 0).canvas

variable [Cusp]
variable [GenericTheory] [IntegrationTheory]

theorem wedge_diff (x) :
    Price (1/10) (nc p.hue x - height p*wedge x) := by
  change Price _ (nc p.hue x - (height p • nc (Tone.E 1)) x)
  rw [← nc_smul]
  refine nc_price (c := p.σ⁻¹*Tone.F 0-height p*Tone.F 0) h.canvas.ribbon.lifts
    (g := height p • Tone.E 1) ((LiftsOn.const (height p)).smul cv_one.ribbon.lifts) (fun y => ?_) x
  have a := Cusp.wedge_E h.good.s_abs y
  have b := Cusp.wedge_E (show |(1:K)| ≤ 1 by simp) y
  rw [abs_mul, abs_of_pos h.pos] at a
  rw [one_mul] at b
  rw [h.good.hue_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  convert (((h.good.sig_price.mul a).sub ((show Price 0 (height p) by kgrow [h.height_ok]).mul b)).mono
    (zero_add _).ge) using 1
  unfold height; karith

variable [ArcTheory] [RibbonTheory]

theorem quad_diff (x) :
    Price (1/10) (partQ (nc p.hue) x - height p^2*partQ wedge x) := by
  rw [← smul_eq_mul, ← Pi.smul_apply, ← quad_smul, partQ, partQ, ← mul_sub]
  have u := (hue_roll h.good).nc'
  apply (Price.ofNat 3 |>.mul (p := 0) (q := 1/10) _).mono (by rw [zero_add])
  refine nc_price (c := 0) (u.edge.lifts.pow 2)
    (((LiftsOn.const (height p)).smul wedge_roll.edge.lifts).pow 2) (fun y => ?_) x
  rw [sub_zero, sq_sub_sq, smul_eq_mul]
  kgrow [u.value y, wedge_roll.value y, hush_le, hush_nonneg, h.height_ok, h.wedge_diff y]

variable [FourierTheory] [KCartDiff]

theorem gap_diff {q} (s : Stable q) (x) :
    Price (1/20) (gap q (nc p.hue) x - height p*twill q x) := by
  let f := nc p.hue - height p • wedge
  let g := gap q (nc p.hue) - height p • twill q
  have k : RangeMap (gapMap q) f g :=
    (s.cv h.canvas).sub ((s.cv cv_one).smul _)
  have u : Press f :=
    (((hue_roll h.good).nc'.clip).press (by kgrow [hush_nonneg, hush_le])).sub
      (wedge_press.smul h.height_ok.1.up)
  have a : Price (1/10) (span f) :=
    price_iff_kbound.mpr (span_bound k.src.lifts (fun y => price_iff_kbound.mp (h.wedge_diff y)))
  have b : Price (1/10) (span g) := by kgrow [k.span', span_nonneg g, a]
  have c : Price 0 (span (slope g)) := by kgrow [k.slope'.span', span_nonneg (slope g), u.deriv]
  change Price _ (g x)
  kgrow [interpolate k.tgt x, sq_nonneg (g x), b, c]

theorem heavy_diff (s : Stable (anchor p)) (x) :
    Price (1/20) (lead p p.hue x-heavy (anchor p) p x) := by
  rw [lead, L_eq, heavy]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  convert (show Price (1/20) (4*(gain p*(nc p.hue x-height p*wedge x) -
    (gap (anchor p) (nc p.hue) x-height p*twill (anchor p) x))+
      (partQ (nc p.hue) x-height p^2*partQ wedge x)) by
        kgrow [h.gain_ok, h.wedge_diff x, h.gap_diff s x, h.quad_diff x]) using 1
  karith

theorem lead_press (s : Stable (anchor p)) : Press (lead p p.hue) :=
  (Clip.lead' s h.canvas (hue_roll h.good)).press (by kgrow [h.gain_ok, hush_le, hush_nonneg])

end Hit
end

/-!
## Beat errors to first order

The error in each marginal will have small jets in value, with only
a crude estimate on angular derivatives. To control the error in
the beat, we use symmetry to put the varying factor in the lower
norm.
-/

section
open ZoomCalc Ultra Hart Reel Pack Finset Hessian WGeo Tone

variable [Request] [Design] [Block]

/-- Small jets pointwise; RMS slope only bounded, and no jet
_information_ needed on the slope. -/
structure Noise (f : K → Wire) : Prop where
  press {t} : t ∈ delta → Press (f t)
  fog (x) : Fog haze 1 nu (fun t => f t x)

/-- Regular family. Instead of bounds we'd need on its secant
we simply record the beat estimate itself as a field. -/
structure Melody (f : K → Wire) : Prop where
  press {t} : t ∈ delta → Press (f t)
  arc (x) : Arc (fun t => f t x)
  test {g} : Noise g → Fog haze 1 nu (fun t => beat (g t) (f t))

theorem nu_price : ExactPrice 0 nu := by unfold nu; kgrow [haze_logSize, K.logSize_pos]

variable [GenericTheory] [ArcTheory]

theorem first_beat {f : Wire} (a : Arc f)
    (v : ∀ t ∈ delta, f t ≲ₖ[haze] nu)
    (d : ∀ t ∈ delta, f t-f 0 ≲ₖ[haze] t*nu) :
    Fog haze 1 nu f := by
  refine fog_scalar_iff.mpr ⟨a, ?_, ?_⟩
  · exact fun t c => v t c
  intro i l
  rcases i with _|_|i
  · rw [coeffZ_zero]; exact v _ zero_mem_delta
  · have p (t) (c : t ∈ delta) : Price 0 (f t) := by kgrow [v t c, nu_price]
    have c : mon 1 ∈ delta := mem_delta.mpr ((Price.mon _).high zero_lt_one)
    have b : shiftZ f 0-shiftZ f (mon 1) ≲ₖ[haze] nu := by
      kgrow [a.shift.high_sub (a.price_shift p) zero_mem_delta c, nu_price]
    have k : shiftZ f (mon 1) ≲ₖ[haze] nu := by
      rw [shiftZ, slopeZ_of_ne _ _ _ (mon_pos _).ne']
      simp only [smul_eq_mul, mul_one, zero_add]
      kgrow [d _ c]
    have t := b.add k
    rw [sub_add_cancel, shiftZ, slopeZ_zero] at t
    rw [coeffZ_one]
    exact t
  · omega

theorem power {f : Wire} {q} (a : Arc f) (l : 0 < q) (v : ∀ t ∈ delta, Price q (f t)) :
    Fog haze 1 nu f :=
  fog_scalar_iff.mpr ⟨a, fun t c => by kgrow [v t c, l, nu_price],
    fun i _ => by kgrow [a.price_coeffZ v i, l, nu_price]⟩

variable [IntegrationTheory] [FourierTheory] [KCartDiff]
  {f g : K → Wire}

theorem weak_bound {u v : Wire} {M}
    (h : Edge u) (k : Press v) (a : ∀ x, u x ≲ₖ[haze] M) :
    beat u v ≲ₖ[haze] M := by
  kgrow [beat_le h k.edge, span_bound h.lifts a, k.deriv]

theorem Noise.tap {v t} (h : Noise f) (k : Press v) (c : t ∈ delta) :
    beat (f t) v ≲ₖ[haze] nu :=
  weak_bound (h.press c).edge k (fun x => (h.fog x).val c)

theorem Noise.step {v t} (h : Noise f) (k : Press v) (c : t ∈ delta) :
    beat (f t) v-beat (f 0) v ≲ₖ[haze] t*nu := by
  rw [← beat_sub]
  refine weak_bound ((h.press c).edge.sub (h.press zero_mem_delta).edge) k (fun x => ?_)
  have a := (KBound.refl (x := t)).mul ((h.fog x).shift.val c)
  rw [← smul_eq_mul, smul_shiftZ] at a
  simpa using a

namespace Melody

theorem fixed {u} (h : Press u) : Melody (fun _ => u) where
  press _ := h
  arc _ := .const _
  test k := first_beat (arc_beat (fun _ c => (k.press c).edge) (fun _ _ => h.edge)
    (fun x => (k.fog x).arc) (fun _ => Arc.const _)) (fun _ => k.tap h) (fun _ => k.step h)

omit [IntegrationTheory] [FourierTheory] [KCartDiff] in
theorem smul (h : Melody f) {r : Wire} (a : Fog haze 1 1 r) :
    Melody (fun t => r t • f t) where
  press c := (h.press c).smul (a.val c)
  arc x := a.arc.mul (h.arc x)
  test k := by simp only [beat_smul']; exact a.mul_left (h.test k)

omit [FourierTheory] in
theorem add (h : Melody f) (k : Melody g) : Melody (fun t => f t+g t) where
  press c := (h.press c).add (k.press c)
  arc x := (h.arc x).add (k.arc x)
  test v := by simp only [beat_add']; exact (h.test v).add (k.test v)

theorem noise (h : Noise f) : Melody f where
  press := h.press
  arc x := (h.fog x).arc
  test {g} k := by
    refine first_beat (arc_beat (fun _ c => (k.press c).edge) (fun _ c => (h.press c).edge)
      (fun x => (k.fog x).arc) (fun x => (h.fog x).arc))
      (fun _ c => k.tap (h.press c) c) (fun t c => ?_)
    have b := h.step (k.press zero_mem_delta) c
    rw [(h.press c).edge.beat_comm (k.press zero_mem_delta).edge,
      (h.press zero_mem_delta).edge.beat_comm (k.press zero_mem_delta).edge] at b
    simpa using (k.step (h.press c) c).add b

theorem replace {u} (h : Melody f) (a : Noise (fun t => u t-f t)) : Melody u := by
  simpa using (noise a).add h

theorem residual {u v : K → Wire} (h : Melody f) (k : Melody g)
    (a : Noise (fun t => u t-f t)) (b : Noise (fun t => v t-g t)) :
    Fog haze 1 nu (fun t => beat (u t) (v t) - beat (f t) (g t)) := by
  have l := k.replace b
  refine ((l.test a).add (h.test b)).congr (fun t c => ?_)
  dsimp
  rw [beat_sub, beat_sub, (l.press c).edge.beat_comm (h.press c).edge,
    (k.press c).edge.beat_comm (h.press c).edge]
  karith

end Melody

omit [FourierTheory] in
theorem Noise.add (h : Noise f) (k : Noise g) : Noise (fun t => f t+g t) :=
  ⟨fun c => (h.press c).add (k.press c), fun x => (h.fog x).add (k.fog x)⟩

variable [RibbonTheory] [ElemTheory]

omit [FourierTheory] in
theorem press_scent {m F V} (s : Scent m 2 nu F) (v : Soft V) : Press (F V) := by
  have r := scented s v
  have k := of_ribbon r
  exact ⟨k, (span_bound k.deriv.lifts ((s.fret le_rfl v r).speed' r (by decide))).trans tiny.bound⟩

end

/-! ## Comparing during a sweep -/

section
open ZoomCalc Ultra Hart Reel Pack Finset Hessian WGeo Tone

variable [Request] [Design] [Block] [Selection] [Limit] [Hart.Theory]

section
variable [Loom] [Stages] [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem slip_scent {p} (h : Hit p) : Scent 2 2 nu (slipSide p) where
  slide v t x := by
    simp only [slipSide, side, X, h.good.rolled_slide v, nc_slide v.ribbon.lifts v.ribbon.periodic]
    rfl
  joint v l x := ((LiftsOn.const _).mul (LiftsOn.sum
      (fun i _ => (LiftsOn.const _).mul (h.good.layer v l i x).fst))).sub
      ((LiftsOn.const _).mul ((nc_joint l).comp (LiftsOn.id.pair (.const x))
        (fun _ c => ⟨c, trivial⟩)))
  fog v x := StageSet.side_err ⟨h.good.const_sweep _, .constK h.zeta.up, v⟩ x

end

structure Passage (q : Reel) (p : K → Reel) : Prop where
  stable : Stable q
  sweep : Sweep 3 p
  hit {t} : t ∈ delta → Hit (p t)
  jk : Fog haze 3 1 (fun t => (p t).j*(p t).k)
  z : Fog haze 3 1 (fun t => (p t).ζ)
  anchor0 : anchor (p 0) = q

section
variable [Loom]
variable [Book] [Prime]

def treble (p : Reel) := p.k • side p p.hue
def bass (p : Reel) := p.k^2 • singing p p.hue

def aftertone (q p : Reel) :=
  (beat (treble p) (bass p)-beat (swift p) (heavy q p))/(8*height p^2*base)

end

namespace Passage
variable {q : Reel} {p : K → Reel} (h : Passage q p)
include h

theorem zero : Hit (p 0) := h.hit zero_mem_delta

section
variable [GenericTheory] [ArcTheory]

theorem height_fog : Fog haze 1 1 (fun t => height (p t)) :=
  ((h.sweep.s.div h.sweep.σ h.zero.good.sig_ok.2.up).mono
    (by rw [div_one]; exact h.zero.good.size_bound.up)).down (by decide)

theorem height_sq : Fog haze 1 1 (fun t => height (p t)^2) := by
  simp only [sq]; exact h.height_fog.mul_left h.height_fog

end

variable [Book] [Loom] [Prime] [Through] [Deck]

theorem stage : StageSet 3 p (fun t => (p t).hue) :=
  ⟨h.sweep, h.z, fun c => (h.hit c).canvas, (Deck.path h.sweep 0).hue⟩

theorem anchor_eq {t} (c : t ∈ delta) : anchor (p t) = q :=
  (h.stage.anchor_eq c).trans h.anchor0

theorem stable' {t} (c : t ∈ delta) : Stable (anchor (p t)) := (h.anchor_eq c).symm ▸ h.stable

variable [GenericTheory] [ArcTheory]

theorem gain_fog : Fog haze 1 1 (fun t => gain (p t)) := by
  have a := h.stage.j_ratio
  refine (((h.jk.mul_right (.constK (show (2:K)⁻¹ ≲ₖ[haze] 1 by kgrow []))).add
    ((a.mul_left a).mul_right (.constK (show (4:K)⁻¹ ≲ₖ[haze] 1 by kgrow [])))).down
      (by decide)).congr (fun t c => ?_)
  rw [gain_alt]
  simp only [ratioJ, cost, inv_inv, ← sq, mul_pow, K.sq_sqrt (h.hit c).good.Λ_pos.le, div_eq_mul_inv]

variable [IntegrationTheory] [FourierTheory] [KCartDiff] [RibbonTheory]
variable [Cusp]

omit [Through] [Deck] in
theorem swift_song : Melody (fun t => swift (p t)) :=
  (Melody.fixed wedge_press).smul (Instead.two.mul_left h.height_fog)

theorem heavy_song : Melody (fun t => heavy q (p t)) :=
  (((Melody.fixed wedge_press).smul ((Instead.four.mul_left h.gain_fog).mul_left h.height_fog)).add
    ((Melody.fixed h.stable.press).smul (Instead.four.neg.mul_left h.height_fog))).add
      ((Melody.fixed quad_press).smul h.height_sq)

theorem second_swift :
    Noise (fun t => (2:K) • nc (p t).hue - swift (p t)) where
  press c :=
    ((((hue_roll (h.hit c).good).nc'.clip).press (by kgrow [hush_le, hush_nonneg])).smul
      (by kgrow [])).sub (h.swift_song.press c)
  fog x := by
    refine power ((Arc.const (2:K)).mul (stream_nc h.stage.stream x).arc |>.sub
      (h.swift_song.arc x)) (show (0:ℝ) < 1/10 by norm_num) (fun t c => ?_)
    rw [swift, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, ← mul_sub]
    kgrow [(h.hit c).wedge_diff x]

variable [Stages]

omit [IntegrationTheory] [KCartDiff] [RibbonTheory] [FourierTheory] [Cusp] in
theorem bass_arc (x) : Arc (fun t => bass (p t) x) := by
  simp only [bass, Pi.smul_apply, smul_eq_mul, sq]
  exact (h.stage.k.arc.mul h.stage.k.arc).mul (Fog.sum (fun i a =>
    (h.stage.piece a).left.mul_left (h.stage.x i x))).arc

variable [TransferTheory] [FilterTheory]

theorem second_heavy : Noise (fun t => lead (p t) (p t).hue-heavy q (p t)) where
  press c := ((h.hit c).lead_press (h.stable' c)).sub (h.heavy_song.press c)
  fog x := by
    have a : Arc (fun t => lead (p t) (p t).hue x) := by
      simpa only [rest, bass, Pi.smul_apply, smul_eq_mul, sub_sub_cancel] using
        (h.bass_arc x).sub (h.stage.remainder x).arc
    refine power (a.sub (h.heavy_song.arc x)) (show (0:ℝ) < 1/20 by norm_num) (fun t c => ?_)
    rw [← h.anchor_eq c]
    exact (h.hit c).heavy_diff (h.stable' c) x

variable [ElemTheory]

omit [FilterTheory] [TransferTheory] in
theorem treble_noise : Noise (fun t => treble (p t)-swift (p t)) := by
  have a : Noise (fun t => treble (p t) - (2:K) • nc (p t).hue) :=
    ⟨fun c => (press_scent (slip_scent (h.hit c)) (h.hit c).good.soft :),
      fun x => (h.stage.side_err x).down (by decide)⟩
  simpa using a.add h.second_swift

theorem bass_noise : Noise (fun t => bass (p t)-heavy q (p t)) := by
  have a : Noise (fun t => bass (p t)-lead (p t) (p t).hue) :=
    ⟨fun c => (press_scent (scent (h.hit c).good (h.hit c).zeta.up 2) (h.hit c).good.soft :),
      h.stage.remainder⟩
  simpa using a.add h.second_heavy

theorem speck : Speck (fun t => aftertone q (p t)) := by
  have a := h.swift_song.residual h.heavy_song h.treble_noise h.bass_noise
  have b : Fog haze 1 1 (fun t => 8*height (p t)^2*base) :=
    ((Fog.constK (by kgrow [])).mul_left h.height_sq).mul_right (.constK base_same.1.up)
  exact Speck.of_fog (a.div b (by kgrow [h.zero.height_ok, base_same]))
    (by rw [div_one]; exact tiny)

end Passage

end

/-! ## Return to the chords of the painted profiles -/

open ZoomCalc Ultra Hart Reel Pack Finset Hessian WGeo Tone

variable [Request] [Design] [Block] [Book] [Loom] [Prime] [Selection] [Limit] [Hart.Theory]

open Classical in
def opus (q : Reel) : Recipe where
  D := 8*base
  d := if Stable q then bias q/base else 1
  C := cubic/(4*base)
  late := aftertone q
  tilt := fun _ => 0

namespace Hit
variable {p} (h : Hit p) [Cusp] [Through] [Deck] [Stages]
  [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] [FilterTheory] [TransferTheory]
  [RibbonTheory]
include h

theorem total :
    chord ((p.front 0).paint 0 0) = (fun _ => p.σ) + p.σ • singing p p.hue := by
  funext x
  rw [h.good.painted]
  change collect (broad p _) x = _ + _*_
  rw [broad, collect_sum, ← sum_token]
  refine sum_congr rfl fun i a => ?_
  rw [collect_sum]
  exact sum_congr rfl fun _ _ => (h.good.leaf a).collected _

theorem signed :
    chord ((p.front 0).paintU 0 0) =
    (fun _ => p.σ*p.j) + p.σ • side p p.hue := by
  funext x
  change collect _ x = _+_*_
  rw [(h.good.cast 0).paintU, collect_sum, side, ← sum_signed p,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i a => ?_
  simp only [collect_sum, fb (used p a), shine_eq a, collect_smul, (h.good.leaf a).collected]
  rw [Fin.sum_univ_two, token, mass_eq a, film, X]
  karith

variable [KCartDiff] [FourierTheory] (s : Stable (anchor p))
include s

theorem song_edge : Edge (singing p p.hue) := by
  have r : Press (bass p-lead p p.hue) :=
    (press_scent (scent h.good h.zeta.up 2) h.good.soft :)
  have u := r.add (h.lead_press s)
  rw [sub_add_cancel, bass] at u
  rw [← inv_smul_smul₀ (pow_ne_zero 2 h.good.k_ne) (singing p p.hue)]
  exact u.edge.smul _

theorem chording :
    p.k^3 * beat (chord ((p.front 0).paintU 0 0)) (chord ((p.front 0).paint 0 0)) =
      p.σ^2 * beat (treble p) (bass p) := by
  have z (u : Wire) c : beat u (fun _ => c) = 0 := by simp [beat, drum_const]
  rw [h.signed, h.total, beat_add', z, zero_add, beat_smul', beat_add,
    (Edge.const _).beat_comm (h.song_edge s), z, zero_add, beat_smul,
    treble, bass, beat_smul, beat_smul']
  karith

omit [Through] [Deck] [Stages] [ElemTheory] [FilterTheory] [TransferTheory] in
theorem stress_poly :
    8*height p^2*base*(gain p-(opus (anchor p)).d+
      (opus (anchor p)).C*height p +(opus (anchor p)).late p) =
      beat (treble p) (bass p) := by
  have a : height p ≠ 0 := div_ne_zero h.pos.ne' h.good.sig_ne
  have b := base_pos.ne'
  simp only [opus, ite_eq_left s, aftertone]
  rw [mul_add, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ a)) b),
    swift_heavy]
  field_simp
  karith

theorem long :
    beat (chord ((p.front 0).paintU 0 0)) (chord ((p.front 0).paint 0 0)) =
      p.σ^2*p.s^2 * (opus (anchor p)).long p := by
  apply mul_left_cancel₀ (pow_ne_zero 3 h.good.k_ne)
  rw [h.chording s, ← h.stress_poly s, Recipe.long, ← gain,
    mul_div_assoc (opus _).C, ← height, mul_left_comm (p.k^3), ← mul_assoc (p.k^3),
    mul_div_cancel₀ _ (pow_ne_zero 3 h.good.k_ne),
    show (opus (anchor p)).D = 8*base from rfl]
  rw [height, div_pow]
  karith

end Hit

variable [Cusp] [Through] [Deck] [Stages]
  [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] [FilterTheory] [TransferTheory]
  [RibbonTheory] [KCartDiff] [FourierTheory]
  [QuadTheory] [KIPTheory] [SobTheory] [ForceTheory] [Point.Spectral] [Point.Kernel] [CLogTheory]

theorem sonata (ell ts : K) : ∃ r, Sonata r ell ts := by
  refine ⟨opus (rootBare ell ts 1), mul_pos (by norm_num) base_pos, ?_, ?_, cubic_small, ?_, ?_⟩
  · change 8*base ≐ₖ 1
    kgrow [base_same]
  · simp only [opus]
    split
    · exact Stable.bias_range (by assumption)
    · exact ⟨by norm_num, by norm_num⟩
  · rintro p w h rfl rfl j z
    exact Passage.speck ⟨stable_anchor (w.reach _ zero_mem_delta), w, fun c => h _ c, j, z, rfl⟩
  · rintro p h rfl rfl
    exact Hit.long h (stable_anchor h.reach)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal
