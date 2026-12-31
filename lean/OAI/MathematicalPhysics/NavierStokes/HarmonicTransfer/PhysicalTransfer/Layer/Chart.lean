module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.SmoothRepresentatives
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.Proof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Bands
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Charting the Col event on a fixed slab

A19 to real representatives: convert the torus coordinates of
`Transfer.Flock` into a normalized sheet and hanging tapes. Still
all in Col: we prove `SlabLaw` and `ChartNote` in `slabStep`.

1. Level the torus: periods both 1; fixed vertical margins between
   active bands for smooth representative constructions. Preserve
   quantitative chart and determinant bounds.
2. Hang tapes via Piola pullback. For the later stress transport
   it matters that the density encoding the circle generator has
   coefficient independent of time *and* angle. In the latter
   direction we use Piola again.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.PhysicalTransfer.Layer

open Analysis.AsymptoticField Set Function Transfer Event Slot
open scoped Matrix Matrix.Norms.Elementwise FastNormed FastCol

@[expose] public section
open Slab

variable [Scale] [p : Params] [Capacity] [Nominal] [Event] [Slab]

/-- The interval of the layer. -/
abbrev spanC := Icc Nominal.launch last

/-- Coarse budget (for the time-variable estimate, add the slot compression factor). -/
abbrev fee := Real.exp (p.B 940)

/-- Alongside `SlabLaw` on an open interval, the comparison with
the Col event (on the closed interval), support and bills. The
`draw` operation is Piola pullback by the sheet. In particular the
string field pulls back to a fixed axial field; `direction` says
that on dividing out the jacobian, we get exactly the angle
direction up to the positive factor `(2π)⁻¹`. -/
class ChartNote : Prop where
  inside : spanC ⊆ Slab.span
  motion : ∀ s ∈ spanC, ∀ q ∈ cslab 10,
    dirDerivWithin univ 1 (sheet · q) s = (body s).b (sheet s q) + ambient s (sheet s q)
  base : ∀ s ∈ spanC, ∀ q ∈ cslab 10, draw (sheet s) (body s).ω q = f s q
  variation : ∀ s ∈ spanC, ∀ q ∈ cslab 10, draw (sheet s) (omega1 s) q = g s q
  tangent : ∀ s ∈ spanC, ∀ q ∈ cslab 10, draw (sheet s)
    (body s).W q = clockDet q • asymptoticUnitVec 1
  direction : ∀ s ∈ spanC, ∀ q ∈ cslab 10,
    clockDet q / (jacobianWithin univ (sheet s) q).det = (2 * cpi)⁻¹
  weight : ∀ s ∈ spanC, ∀ q ∈ cslab 10, (body s).a (sheet s q) = piece q
  support : ∀ s ∈ spanC, ∀ x, (body s).ω x ≠ 0 ∨ (body s).a x ≠ 0 ∨ omega1 s x ≠ 0 →
    x ∈ sheet s '' cslab 8
  lower : ∀ s ∈ spanC, ∀ q ∈ cslab 10, fee⁻¹ ≤ ‖(body s).W (sheet s q)‖
  det : ∀ s ∈ spanC, ∀ q ∈ cslab 10, fee⁻¹ ≤ ‖(jacobianWithin univ (sheet s) q).det‖
  bill : ∃ P ∈ Icc 1 fee, ∀ s ∈ spanC, ∀ q ∈ cslab 10,
    Material.Bill P (spanWidth s) (uncurry sheet) s q
  local_bill : ∃ P ∈ Icc 1 fee, ∀ s ∈ spanC, ∀ q ∈ cslab 10,
    Material.Bill P (spanWidth s) (uncurry ambient) s (sheet s q)

end

namespace Normalize

/-! ## Vertical regrading

Use three monotone steps, smoothed and with a small linear slope
added. Cross the inner and outer bands separately. -/

section Level
open Material Metric

variable [Scale] {d : Thread} {A : ℝ}

/-- Target specifications for the vertical change of labels.
Input is the *new* label. The crucial point: there is room to spare
between vertical margins 2 (enough to cover the leading vorticity)
and 4 (where the string weight is still 1), and between margins
6 (enough to cover the weight and vorticity variation) and 10
(our working slab). -/
structure Rise (A : ℝ) (d : Thread) (f : 𝓡 → 𝓡) : Prop where
  regular : Regular f
  mono : StrictMono f
  slope (z) : (A ^ 3)⁻¹ ≤ ‖dirDerivWithin univ 1 f z‖
  soft {z} : |z| ≤ 10 → Soft A f z
  maps {z} : |z| ≤ 10 → d.ρ (f z) < 9
  core {z} : |z| ≤ 4 → d.ρ (f z) < 4
  inner {y} : d.ρ y < 1 → y ∈ f '' Icc (-2) 2
  all {y} : d.ρ y < 6 → y ∈ f '' Icc (-6) 6

lemma modest {z : 𝓡} (hz : |z| ≤ 10) : ‖z‖ ≤ 1 := by
  rw [← norm_abs_eq_norm]
  exact (norm_mono (abs_nonneg z) hz).trans_eq (by simp)

lemma modest_id {z : 𝓡} (hz : |z| ≤ 10) (a : 1 ≤ A) :
    JetBound (closedBall 0 A⁻¹) (fun y => y) z 1 :=
  JetBound.id (modest hz) (fun _ h => (mem_closedBall_zero_iff.mp h).trans
    (inv_le_one_of_one_le₀ a))

/-- Pass from a monotone staircase with plateaus to an increasing
map by a small linear tilt. -/
lemma tilt {g : 𝓡 → 𝓡} (a : 1 < A) (gr : Graded A d)
    (reg : Regular g) (mono : Monotone g)
    (jet : ∀ z, |z| ≤ 10 → Soft A g z)
    (plates :
      (d.Bracket 6 (g (-6)) (g 6) ∧ d.Bracket 6 (g (-10)) (g 10)) ∧
      (d.Bracket 1 (g (-2)) (g 2) ∧ d.Bracket 1 (g (-4)) (g 4))) :
    ∃ f, Rise A d f := by
  obtain ⟨e, pos, ne⟩ := exists_col_pos (by positivity : 0 < (A ^ 3)⁻¹)
  let f z := g z + e * z
  have r : Regular f := reg.add ((RegularOn.const _).mul RegularOn.id)
  -- Perturbing the staircase changes its level by less than 1.
  have stays {z R r} (hz : |z| ≤ R) (R₀ : R ≤ 10) (b : d.Bracket r (g (-R)) (g R)) :
      d.ρ (f z) < r + 1 := by
    refine lt_of_lt_of_le ?_ (add_le_add_left (show d.ρ (g z) ≤ r from
      b.inside (mono.mapsTo_Icc (abs_le.mp hz))) 1)
    rw [← sub_lt_iff_lt_add']
    apply col_lt zero_le_one
    refine (gr.reg.lip_of_cjet isOpen_univ (fun _ _ => trivial)
      (by positivity : 0 < A⁻¹) (fun z _ => gr.jet z)).trans_lt ?_
    rw [show f z - g z = e * z from add_sub_cancel_left .., norm_mul, ne, norm_one]
    trop [a, modest (hz.trans R₀)]
  -- The tilt only strengthens coverage.
  have cover {z r₀ y} (hz : 0 ≤ z) (b : d.Bracket r₀ (g (-z)) (g z)) (hy : d.ρ y < r₀) :
      y ∈ f '' Icc (-z) z := by
    have h := b.covers hy
    have l : f (-z) ≤ y := (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos pos.le (neg_nonpos.mpr hz))).trans h.1.le
    have u : y ≤ f z := h.2.le.trans (le_add_of_nonneg_right (mul_nonneg pos.le hz))
    obtain ⟨s, hs, he, _⟩ := (r.ni.mono (subset_univ _)).hit l u
    exact ⟨s, uIcc_of_le (neg_le_self hz) ▸ hs, he⟩
  refine ⟨f, r, fun _ _ h => add_lt_add_of_le_of_lt (mono h.le)
    (mul_lt_mul_of_pos_left h pos), ?_, ?_,
    fun h => (stays h le_rfl plates.1.2).trans (by norm_num),
    fun h => (stays h (by norm_num) plates.2.2).trans (by norm_num),
    cover (by norm_num) plates.2.1, cover (by norm_num) plates.1.1⟩
  · intro z
    rw [← ne, dirDerivWithin_univ]
    refine norm_mono pos.le ?_
    change _ ≤ deriv f z
    have h := (reg.regAt (x := z) Filter.univ_mem).diff.hasFDerivAt.hasDerivAt
    rw [show deriv f z = deriv g z + e * 1 from
      (h.add ((hasDerivAt_id' z).const_mul e)).deriv, mul_one]
    exact le_add_of_nonneg_left mono.deriv_nonneg
  · intro z hz
    refine (jet z hz).add_same (((JetBound.const e).mul (modest_id hz a.le)).mono ?_)
    rw [ne]
    trop [a]

lemma rise (a : 1 < A) (gr : Graded A d) : ∃ f, Rise A d f := by
  obtain ⟨l, r, w⟩ := gr.bracket (r := 6) ⟨by norm_num, by norm_num⟩
  obtain ⟨b, c, m⟩ := gr.bracket (r := 1) ⟨le_rfl, by norm_num⟩
  have lb : l ≤ b := (w.covers (m.left.trans_lt (by norm_num))).1.le
  have cr : c ≤ r := (w.covers (m.right.trans_lt (by norm_num))).2.le
  -- Three-step staircase; outer plateaus through level 6 and
  -- inner plateaus through level 1.
  let g z := l + (b - l) * cstep (z + 6) + (c - b) * cstep z + (r - c) * cstep (z + (-4))
  refine tilt (g := g) a gr ?_ ?_ ?_ ?_
  · change RegularOn _ univ
    unfold g
    fun_prop
  · have step k := monotone_cstep.comp (monotone_id.add_const k)
    exact (((monotone_const (c := l)).add ((step _).const_mul (sub_nonneg.mpr lb))).add
      (monotone_cstep.const_mul (sub_nonneg.mpr m.lt.le))).add
      ((step _).const_mul (sub_nonneg.mpr cr))
  · intro z hz
    have i := modest_id hz a.le
    have mv {u : 𝓡} (h : ‖u‖ ≤ 1) :=
      (cjet_cstep _).comp (i.add_same ((JetBound.const u).mono h)).map
    refine ((((JetBound.const l).add ((JetBound.const (b - l)).mul (mv (u := 6) (by simp)))).add
      ((JetBound.const (c - b)).mul ((cjet_cstep _).comp i.map))).add
      ((JetBound.const (r - c)).mul (mv (u := -4) (by simp)))).mono ?_
    trop [gr.vertical_cost (w.slab (left_mem_Icc.mpr w.lt.le)),
      gr.vertical_cost (w.slab (right_mem_Icc.mpr w.lt.le)),
      gr.vertical_cost (m.slab (left_mem_Icc.mpr m.lt.le)),
      gr.vertical_cost (m.slab (right_mem_Icc.mpr m.lt.le))]
  · norm_num [g, cstep_zero_of_nonpos, cstep_one_of_one_le, w, m]

/-! ## Full label change

To normalize both periods to 1 we need horizontal periods
quantitatively bounded above *and below*. For the lower bound on
the first, note that the nonsingular chart repeats after one period;
the linearization estimate gives it.

The spatial relabeling is diagonal: multiply the first two
coordinates by the period and `2π`; apply a `Rise` to the last.
Its jacobian determinant has sharp norm bounded below. -/

variable {Z : AsymptoticVector3 → AsymptoticVector3}

lemma long_period (w : Wrap A d Z) : (A ^ 8)⁻¹ ≤ ‖d.period‖ := by
  obtain ⟨x, hx, _⟩ := w.puncture
  let v : AsymptoticVector3 := asymptoticUnitVec 0
  have point (t : 𝓡) : x + t • v ∈ d.slab := by
    simpa [Thread.slab, v, asymptoticUnitVec] using hx
  have eq : Z (x + d.period • v) = Z x := by
    apply (w.embedded _ (point _) _ hx).mpr
    rw [add_sub_cancel_left]
    constructor
    · simp [v, asymptoticUnitVec, w.positive.ne']
    · simp [v, asymptoticUnitVec]
    · simp [v, asymptoticUnitVec]
  have norm : ‖v‖ = 1 := by simp [v, asymptoticUnitVec, Pi.norm_single]
  have a := w.large
  have u : 0 < A⁻¹ := by positivity
  have k := w.regular.quadratic_open d.isOpen_slab (t := d.period) (fun t _ => point t)
    (fun t _ => (((w.price _ (point t)).dirDerivWithin_ball u v).dirDerivWithin_ball u v).norm)
  rw [eq, sub_self, zero_sub, norm_neg, norm_smul] at k
  have low := Soft.reverse (w.price _ hx) a (w.det _ hx) v
  trop [a, norm, norm_pos_iff.mpr w.positive.ne', low, k]

/-- The label change `P`, to be used at *all* times. The last
bound is a jet-map bound: it does not matter that the labels
themselves can be very large. -/
structure Collar (A : ℝ) (d : Thread) (P : AsymptoticVector3 → AsymptoticVector3) : Prop where
  regular : Regular P
  maps : MapsTo P (cslab 10) d.slab
  deck (x y) : d.Deck (P x - P y) ↔ CDeck (x - y)
  level {x y} : x 2 = y 2 → P x 2 = P y 2
  core {x} : |x 2| ≤ 4 → P x ∈ d.below 4
  inner : d.below 1 ⊆ P '' {x | |x 2| ≤ 2}
  all : d.below 6 ⊆ P '' {x | |x 2| ≤ 6}
  angle (x) : dirDerivWithin univ (asymptoticUnitVec 1) P x = (2 * cpi) • asymptoticUnitVec 1
  det (x) : (A ^ 11)⁻¹ ≤ ‖(jacobianWithin univ P x).det‖
  high {x} : x ∈ cslab 10 →
    PositiveOrderJetBound (closedBall 0 (A ^ 3)⁻¹) P x (closedBall 0 A⁻¹)

def diagonal (p : 𝓡) (f : 𝓡 → 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ![p * x 0, (2 * cpi) * x 1, f (x 2)]

variable {f : 𝓡 → 𝓡}

lemma diag_dirDerivWithin (r : Regular f) (p : 𝓡) (x v : AsymptoticVector3) :
    dirDerivWithin univ v (diagonal p f) x =
      ![p * v 0, (2 * cpi) * v 1, dirDerivWithin univ (v 2) f (x 2)] := by
  have u := HasRegularDerivAlongAt.id (x := x) (v := v)
  have c := ((r.regAt Filter.univ_mem).cdat _).comp (u.apply 2)
  exact (((u.apply 0).const_mul p).vecCons
    (((u.apply 1).const_mul (2 * cpi)).vecCons (c.vecCons .vecEmpty))).eqn

lemma diag_det (r : Regular f) (p : 𝓡) (x : AsymptoticVector3) :
    (jacobianWithin univ (diagonal p f) x).det = p * (2 * cpi) * dirDerivWithin univ 1 f (x 2) := by
  simp [Matrix.det_fin_three, jacobianWithin_apply,
    diag_dirDerivWithin r, asymptoticUnitVec, dirDerivWithin_zero_dir]

lemma diag_high (gr : Graded A d) (h : Rise A d f) {x} (hx : x ∈ cslab 10) :
    PositiveOrderJetBound (closedBall 0 (A ^ 3)⁻¹) (diagonal d.period f) x (closedBall 0 A⁻¹) := by
  have a := gr.large
  have lift (i : Fin 3) {g : 𝓡 → 𝓡}
      (j : PositiveOrderJetBound (closedBall 0 (A ^ 3)⁻¹) g (x i) (closedBall 0 A⁻¹)) :
      PositiveOrderJetBound (closedBall 0 (A ^ 3)⁻¹) (fun y => g (y i)) x (closedBall 0 A⁻¹) :=
    j.comp_const_fderiv (f := fun y : AsymptoticVector3 => y i)
      (.proj i) (.eval i) (hasFDerivAt_apply i)
      (fun v hv => mem_closedBall_zero_iff.mpr
        ((norm_le_pi_norm v i).trans (mem_closedBall_zero_iff.mp hv)))
  have linear z {c : 𝓡} (hc : ‖c‖ ≤ A) :
      PositiveOrderJetBound (closedBall 0 (A ^ 3)⁻¹) (c * ·) z (closedBall 0 A⁻¹) :=
    (PositiveOrderJetBound.id_closedBall z (by positivity)).const_smul c fun _ hv =>
      mem_closedBall_zero_iff.mpr (by trop [a, hc, mem_closedBall_zero_iff.mp hv])
  rw [closedBall_pi _ (by positivity : 0 ≤ A⁻¹)]
  refine (PositiveOrderJetBound.pi (f := diagonal d.period f)
    (R := fun _ => closedBall 0 A⁻¹) ?_).mono
    (fun _ hv i _ => hv i)
  intro i; fin_cases i
  · exact lift 0 (linear _ gr.period)
  · exact lift 1 (linear _ (norm_two_mul_cpi.trans_le a))
  · have s := (h.soft (le_of_lt hx)).fine a a
    rw [← pow_succ] at s
    exact lift 2 s

lemma collar (w : Wrap A d Z) (a : 1 < A) :
    ∃ P, Collar A d P := by
  obtain ⟨f, h⟩ := rise a w.toGraded
  obtain ⟨l, hl, r, hr, b⟩ := w.buffer
  have maps {x} (hx : x ∈ cslab 10) : diagonal d.period f x ∈ d.slab := by
    have e := b _ (h.maps (le_of_lt hx))
    exact ⟨hl.1.trans_le e.1, e.2.trans_lt hr.2⟩
  have u := w.positive.ne'
  have v := two_mul_cpi_pos.ne'
  have land {y : AsymptoticVector3} {r : 𝓡} (hy : y 2 ∈ f '' Icc (-r) r) :
      y ∈ diagonal d.period f '' {x | |x 2| ≤ r} := by
    obtain ⟨z, hz, e⟩ := hy
    refine ⟨![y 0 / d.period, y 1 / (2 * cpi), z], abs_le.mpr hz, ?_⟩
    funext i; fin_cases i <;> simp [diagonal, e, mul_div_cancel₀ _ u, mul_div_cancel₀ _ v]
  refine ⟨diagonal d.period f, ?_, fun _ => maps, ?_, fun e => congrArg f e,
    fun hx => ⟨maps (lt_of_le_of_lt hx (by norm_num)), h.core hx⟩,
    fun _ hy => land (h.inner hy.2), fun _ hy => land (h.all hy.2),
    ?_, ?_, fun hx => diag_high w.toGraded h hx⟩
  · unfold diagonal
    change RegularOn _ univ
    apply RegularOn.pi
    intro i; fin_cases i
    · simp; fun_prop
    · simp; fun_prop
    · simp; exact h.regular.after (by fun_prop)
  · intro x y
    have e (z) : d.Deck z ↔ z 0 / d.period ∈ cInt ∧ z 1 / (2 * cpi) ∈ cInt ∧ z 2 = 0 :=
      ⟨fun h => ⟨h.meridian, h.angle, h.vertical⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    simp [e, CDeck, diagonal, ← mul_sub, sub_eq_zero, h.mono.injective.eq_iff,
      mul_div_cancel_left₀ _ u, mul_div_cancel_left₀ _ v]
  · intro x
    rw [diag_dirDerivWithin h.regular]
    funext i; fin_cases i <;> simp [asymptoticUnitVec, dirDerivWithin_zero_dir]
  · intro x
    rw [diag_det h.regular, norm_mul, norm_mul, norm_two_mul_cpi, mul_one,
      show (A ^ 11)⁻¹ = (A ^ 8)⁻¹ * (A ^ 3)⁻¹ by rw [← mul_inv, ← pow_add]]
    exact mul_le_mul (long_period w) (h.slope _) (by positivity) (norm_nonneg _)

end Level

/-! ## Hanging densities -/

open Material (Bill Thread)

section
variable [Scale]

lemma constant_angle {d : AsymptoticVector3 → 𝓡} (r : RegularOn d (cslab 10))
    (h : ∀ q ∈ cslab 10, cdiv univ (fun q => d q • asymptoticUnitVec 1) q = 0)
    {q q'} (hq : q ∈ cslab 10) (e : q 0 = q' 0) (k : q 2 = q' 2) :
    d q = d q' := by
  have v : q' - q = (q' 1 - q 1) • asymptoticUnitVec 1 := by
    ext i; fin_cases i <;> simp [asymptoticUnitVec, e, k]
  have cd0 {x} (hx : x ∈ cslab 10) : dirDerivWithin univ (q' - q) d x = 0 := by
    have a := h x hx
    rw [(r.regAt (isOpen_cslab.mem_nhds hx)).cdiv_smul (RegularAt.const _),
      cdiv_const, mul_zero, add_zero] at a
    rw [v, dirDerivWithin_smul_dir, a, smul_zero]
  have seg (t : 𝓡) : q + t • (q' - q) ∈ cslab 10 := by simpa [cslab, k] using hq
  symm
  simpa [sub_eq_zero] using r.step isOpen_cslab (fun t _ => seg t) (A := 0)
    (fun t _ => by rw [cd0 (seg t), norm_zero])

lemma jac_per {Y : AsymptoticVector3 → AsymptoticVector3} (h : CPerOn (cslab 10) Y) :
    CPerOn (cslab 10) (jacobianWithin univ Y) := by
  intro x hx y hy d
  let a := x - y
  have add : y + a = x := add_sub_cancel ..
  have e : (fun z => Y (z + a)) =ᶠ[nhds y] Y := by
    have c : ContinuousAt (· + a) y := by fun_prop
    filter_upwards [isOpen_cslab.eventually_mem hy, c.eventually (isOpen_cslab.eventually_mem
      (show y + a ∈ _ from add.symm ▸ hx))] with z hz k
    exact h _ k _ hz (by rw [add_sub_cancel_left]; exact d)
  have eq := e.fderiv_eq (𝕜 := 𝓡)
  rw [fderiv_comp_add_right, add] at eq
  ext i j
  rw [jacobianWithin_apply, jacobianWithin_apply, dirDerivWithin_univ, dirDerivWithin_univ, eq]

end

variable [Scale] [p : Params] [Capacity] [Nominal] [Event]

abbrev cost := Real.exp (p.B 910)
abbrev at0 : 𝓡 := Nominal.launch
abbrev disc : Set AsymptoticVector3 := cslab 10

/-- The time interval, original chart and relabeling for our slab.
We define the slab in `Stage.out` and verify `Stage.law`, `Stage.note`. -/
structure Stage where
  l : 𝓡
  r : 𝓡
  cover : spanC ⊆ Ioo l r
  start : at0 ∈ Ioo l r
  sub : Ioo l r ⊆ domain
  d : Thread
  Z : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  P : AsymptoticVector3 → AsymptoticVector3
  F : Flock cost d domain body omega1 ambient Z
  C : Collar cost d P

namespace Stage

variable (w : Stage)

abbrev days := Ioo w.l w.r
abbrev Y (s : 𝓡) := w.Z s ∘ w.P

/-- The angular coefficient of the pulled-back circle field. -/
abbrev D (q) := (2 * cpi)⁻¹ * (jacobianWithin univ (w.Y at0) q).det

/-- The weight in slab coordinates. -/
abbrev M := (body at0).a ∘ w.Y at0

abbrev out : Slab :=
  ⟨w.l, w.r, w.Y,
    fun s => draw (w.Y s) (body s).ω,
    fun s => draw (w.Y s) (omega1 s),
    w.M, w.D⟩

variable {s : 𝓡} {q : AsymptoticVector3}

lemma bird (hs : s ∈ w.days) :
    Robin cost w.d (body s) (omega1 s) (w.Z s) :=
  w.F.bird _ (w.sub hs)

lemma joint : RegularOn (uncurry w.Y) (w.days ×ˢ disc) :=
  w.F.regular.comp (RegularOn.id.fst.prod (w.C.regular.after RegularOn.id.snd))
    fun _ h => ⟨w.sub h.1, w.C.maps h.2⟩

lemma reg (hs : s ∈ w.days) (hq : q ∈ disc) : RegularAt (w.Y s) q :=
  ((w.bird hs).regular.regAt
    (w.d.isOpen_slab.mem_nhds (w.C.maps hq))).comp (w.C.regular.regAt Filter.univ_mem)

lemma jac (hs : s ∈ w.days) (hq : q ∈ disc) :
    jacobianWithin univ (w.Y s) q =
      jacobianWithin univ (w.Z s) (w.P q) * jacobianWithin univ w.P q :=
  jacobianWithin_comp ((w.bird hs).regular.regAt
    (w.d.isOpen_slab.mem_nhds (w.C.maps hq))).diff
      (w.C.regular.regAt Filter.univ_mem).diff

lemma lower (hs : s ∈ w.days) (hq : q ∈ disc) :
    (cost ^ 12)⁻¹ ≤ ‖(jacobianWithin univ (w.Y s) q).det‖ := by
  rw [w.jac hs hq, Matrix.det_mul, norm_mul, pow_succ', mul_inv]
  exact mul_le_mul ((w.bird hs).det _ (w.C.maps hq)) (w.C.det _)
    (by unfold cost; positivity) (norm_nonneg _)

lemma chart : Portal w.days w.Y where
  regular := w.joint
  det _ hs _ hq := norm_pos_iff.mp (lt_of_lt_of_le (by unfold cost; positivity) (w.lower hs hq))
  deck _ hs _ hq _ hx :=
    ((w.bird hs).embedded _ (w.C.maps hq) _ (w.C.maps hx)).trans (w.C.deck ..)

lemma per (hs : s ∈ w.days) : CPerOn disc (w.Y s) :=
  fun _ hq _ hx => (w.chart.deck _ hs _ hq _ hx).mpr

lemma D_eq (hs : s ∈ w.days) (hq : q ∈ disc) :
    w.D q = (2 * cpi)⁻¹ * (jacobianWithin univ (w.Y s) q).det := by
  rw [D, w.jac w.start hq, w.jac hs hq, Matrix.det_mul, Matrix.det_mul,
    w.F.jac _ (w.sub w.start) _ (w.sub hs) _ (w.C.maps hq)]

lemma tangent (hs : s ∈ w.days) (hq : q ∈ disc) :
    draw (w.Y s) (body s).W q = w.D q • asymptoticUnitVec 1 := by
  have eq :
      (body s).W (w.Y s q) = (2 * cpi)⁻¹ •
        (jacobianWithin univ (w.Y s) q *ᵥ asymptoticUnitVec 1) := by
    rw [w.jac hs hq, ← Matrix.mulVec_mulVec, jacobianWithin_mulVec (f := w.P),
      w.C.angle, Matrix.mulVec_smul, inv_smul_smul₀ two_mul_cpi_pos.ne', jacobianWithin_mulVec]
    exact (w.bird hs).tangent _ (w.C.maps hq)
  rw [draw, eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, w.D_eq hs hq]

lemma jac_reg :
    RegularOn (fun z => jacobianWithin univ (w.Y z.1) z.2) (w.days ×ˢ disc) :=
  w.joint.jacobianWithin_slice (isOpen_Ioo.prod isOpen_cslab)

lemma supported (hs : s ∈ w.days) :
    support (body s).ω ⊆ w.Y s '' {q | |q 2| ≤ 2} ∧
    support (body s).a ⊆ w.Y s '' {q | |q 2| ≤ 6} ∧
    support (omega1 s) ⊆ w.Y s '' {q | |q 2| ≤ 6} := by
  have f := w.bird hs
  rw [Y, image_comp, image_comp]
  exact ⟨f.vort.trans (image_mono w.C.inner),
    f.weight.trans (image_mono w.C.all),
    f.var.trans (image_mono w.C.all)⟩

lemma fits {b : 𝓡} (hb : b < 10) (hs : s ∈ w.days) (hq : q ∈ disc)
    (h : w.Y s q ∈ w.Y s '' {p | |p 2| ≤ b}) : |q 2| ≤ b := by
  obtain ⟨z, hz, e⟩ := h
  have d := (w.chart.deck _ hs _ (lt_of_le_of_lt hz hb) _ hq).mp e
  rwa [← show z 2 = q 2 from sub_eq_zero.mp d.2.2]

section
variable {u : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

lemma draw_div (r : RegularOn (uncurry u) (domain ×ˢ univ))
    (d : ∀ s ∈ domain, ∀ x, cdiv univ (u s) x = 0)
    (hs : s ∈ w.days) (hq : q ∈ disc) :
    cdiv univ (draw (w.Y s) (u s)) q = 0 := by
  have t : Regular (u s) := r.comp ((RegularOn.const s).prod RegularOn.id)
    (fun _ _ => ⟨w.sub hs, trivial⟩)
  exact (cdiv_pull (w.reg hs hq) (t.regAt Filter.univ_mem)).trans
    (by rw [d _ (w.sub hs), mul_zero])

lemma ink {b : 𝓡} (hb : b < 10) (r : RegularOn (uncurry u) (domain ×ˢ univ))
    (d : ∀ s ∈ domain, ∀ x, cdiv univ (u s) x = 0)
    (cover : ∀ s ∈ w.days, support (u s) ⊆ w.Y s '' {p | |p 2| ≤ b}) :
    CInk w.days b (fun s => draw (w.Y s) (u s)) where
  regular := w.jac_reg.adjugate.mulVec
    (r.comp (RegularOn.id.fst.prod w.joint) (fun _ h => ⟨w.sub h.1, trivial⟩))
  per _ hs _ hq _ hx e := by
    rw [draw, draw, jac_per (w.per hs) _ hq _ hx e, w.per hs _ hq _ hx e]
  support _ hs _ hq nz := w.fits hb hs hq (cover _ hs
    (fun hz => nz (by rw [draw, hz, Matrix.mulVec_zero])))
  div _ hs _ hq := w.draw_div r d hs hq

end

section
variable [Stress] [Foundation]

-- Independence of the angular coefficient from angle is not just
-- by construction! Use that the circle field is divergence free.
lemma motifD : CMotif w.D := by
  have jac := w.jac_reg.det.comp (f := fun q => (at0, q))
    ((RegularOn.const at0).prod RegularOn.id) (fun _ (h : _ ∈ disc) => ⟨w.start, h⟩)
  have r : RegularOn w.D disc := (RegularOn.const (2 * cpi)⁻¹).mul jac
  have d {q} (hq : q ∈ disc) : cdiv univ (fun q => w.D q • asymptoticUnitVec 1) q = 0 := by
    refine (cdiv_congr ?_).trans (w.draw_div (u := fun s => (body s).W)
      Foundation.equations.reg.snd.fst (fun s hs => (Foundation.equations.frame s hs).div)
      w.start hq)
    exact (isOpen_cslab.eventually_mem hq).mono fun _ hx => (w.tangent w.start hx).symm
  refine ⟨r, ?_, fun _ hq _ _ => constant_angle r (fun _ => d) hq⟩
  exact fun _ hq _ hx e => by rw [D, D, jac_per (w.per w.start) _ hq _ hx e]

lemma motifM : CMotif w.M where
  regular := (Foundation.equations.reg.snd.snd.comp (RegularOn.id.fst.prod w.joint)
    (fun _ h => ⟨w.sub h.1, trivial⟩)).comp ((RegularOn.const at0).prod RegularOn.id)
      (fun _ h => ⟨w.start, h⟩)
  per _ hq _ hx e := congrArg (body at0).a (w.per w.start _ hq _ hx e)
  axis _ hq _ hx _ e := w.F.stripes _ (w.sub w.start) _ (w.sub w.start)
    _ (w.C.maps hq) _ (w.C.maps hx) (w.C.level e)

lemma law : @SlabLaw _ w.out := by
  let localSlab := w.out
  have eq := Foundation.equations
  exact ⟨w.chart,
    w.ink (u := fun s => (body s).ω) (by norm_num) eq.reg.fst eq.div
      (fun _ hs => (w.supported hs).1),
    w.ink (by norm_num) eq.regδω eq.divδ (fun _ hs => (w.supported hs).2.2),
    w.motifD, w.motifM,
    fun _ _ => (w.bird w.start).a_range _,
    fun _ hq nz => w.fits (by norm_num) w.start hq ((w.supported w.start).2.1 nz),
    fun _ hq => (w.bird w.start).core _ (w.C.core hq)⟩

end

lemma to_Z (hs : s ∈ w.days) (hq : q ∈ disc) :
    dirDerivWithin univ 1 (w.Y · q) s = dirDerivWithin univ (1, 0) (uncurry w.Z) (s, w.P q) := by
  have r := w.F.regular.mono (prod_mono w.sub Subset.rfl)
  exact (r.regAt ((isOpen_Ioo.prod w.d.isOpen_slab).mem_nhds
    (show (s, w.P q) ∈ _ from ⟨hs, w.C.maps hq⟩))).dirDerivWithin_left 1

lemma speed (hs : s ∈ w.days) (hq : q ∈ disc) :
    dirDerivWithin univ (1, 0) (uncurry w.Y) (s, q) =
      dirDerivWithin univ (1, 0) (uncurry w.Z) (s, w.P q) := by
  rw [← (w.joint.regAt ((isOpen_Ioo.prod isOpen_cslab).mem_nhds ⟨hs, hq⟩)).dirDerivWithin_left]
  exact w.to_Z hs hq

variable [FarApart]

lemma bill (hs : s ∈ w.days) (hq : q ∈ disc) :
    Bill (cost ^ 3) (Slot.spanWidth s) (uncurry w.Y) s q := by
  have b := w.F.cost _ (w.sub hs) _ (w.C.maps hq)
  have high := w.C.high hq
  have pos : 0 < cost := by tfast
  have le : cost ≤ cost ^ 3 := by tfast
  have t : 0 ≤ Slot.spanWidth s := (Slot.spanWidth_pos s).le
  constructor
  · refine (b.jet.comp (x := (s, q)) (f := fun z => (z.1, w.P z.2)) ?_).mono le
    have sub := div_le_div_of_nonneg_left t pos le
    exact ((PositiveOrderJetBound.id_closedBall _ (by positivity)).comp_fst
      (fun _ hx => Metric.closedBall_subset_closedBall sub hx.1)).prod
        (high.comp_snd (fun _ hx => hx.2))
  · exact ((b.lip.comp (f := w.P) high).mono le).congr
      ((isOpen_cslab.eventually_mem hq).mono fun _ hx => w.speed hs hx)

lemma live (hs : s ∈ w.days) (hq : q ∈ disc) :
    fee⁻¹ ≤ ‖(body s).W (w.Y s q)‖ := by
  have x := w.C.maps hq
  have f := w.bird hs
  rw [Y, comp_apply, f.tangent _ x]
  exact le_trans (by tfast) (f.angle_bound x)

lemma note : @ChartNote _ _ _ _ _ w.out := by
  let localSlab := w.out
  refine
    { inside := w.cover
      motion := ?_
      base := fun _ _ _ _ => rfl
      variation := fun _ _ _ _ => rfl
      tangent := fun _ hs _ => w.tangent (w.cover hs)
      direction := ?_
      weight := fun _ hs _ hq =>
        w.F.stripes _ (w.sub (w.cover hs)) _ (w.sub w.start)
          _ (w.C.maps hq) _ (w.C.maps hq) rfl
      support := ?_
      lower := fun _ hs _ => w.live (w.cover hs)
      det := fun _ hs _ hq => le_trans (by tfast) (w.lower (w.cover hs) hq)
      bill := ⟨_, ⟨by tfast, by tfast⟩, fun _ hs _ => w.bill (w.cover hs)⟩
      local_bill := ⟨_, ⟨by tfast, by tfast⟩, fun _ hs _ hq =>
        w.F.local_fee _ (w.sub (w.cover hs)) _ (w.C.maps hq)⟩ }
  · intro s hs q hq
    have h := w.cover hs
    refine (w.to_Z h hq).trans ?_
    rw [w.F.speed _ (w.sub h) _ (w.C.maps hq), Raw.vel, one_smul, add_comm]
    rfl
  · intro s hs q hq
    change w.D q / _ = _
    rw [w.D_eq (w.cover hs) hq]
    exact mul_div_cancel_right₀ _ (w.chart.det _ (w.cover hs) _ hq)
  · intro s hs x
    have put {b} (hb : b < 8) : w.Y s '' {q | |q 2| ≤ b} ⊆ w.Y s '' cslab 8 :=
      image_mono (fun _ h => lt_of_le_of_lt h hb)
    obtain ⟨first, weight, variation⟩ := w.supported (w.cover hs)
    rintro (h | h | h)
    · exact put (by norm_num) (first h)
    · exact put (by norm_num) (weight h)
    · exact put (by norm_num) (variation h)

end Stage

end Normalize

open Normalize

public theorem slabStep :
    WStep (FarApart Proper Foundation Fields)
      (Slab SlabLaw : ChartNote) := by
  filter_upwards
  intros
  have e : at0 ≤ last := Proper.launch.2.le.trans
    (le_trans (by norm_num [TwoRegionControl.tReset]) one_lt_last.le)
  have cover := Foundation.interval
  have o := Foundation.equations.isOpen
  have start := cover (left_mem_Icc.mpr e)
  obtain ⟨l, r, ll, rr, sub⟩ := widen_Icc o e cover
  obtain ⟨d, Z, f⟩ := Fields.torus
  obtain ⟨P, h⟩ := collar (f.bird _ start).toWrap (by tfast)
  let w : Stage := ⟨l, r, fun _ hx => ⟨ll.trans_le hx.1, hx.2.trans_lt rr⟩,
    ⟨ll, e.trans_lt rr⟩, sub, d, Z, P, f, h⟩
  exact ⟨w.out, w.law, w.note⟩

end HarmonicTransfer.PhysicalTransfer.Layer

end

end OAI.MathematicalPhysics.NavierStokes
