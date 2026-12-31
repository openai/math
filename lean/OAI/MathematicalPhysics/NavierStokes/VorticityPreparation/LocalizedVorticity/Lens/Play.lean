module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ControlHypothesesForLensEstimates
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus
public import OAI.Analysis.Fourier.Quadrature.TrapezoidalRule
public import OAI.Analysis.AsymptoticField.Symbol.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke
import OAI.Analysis.VectorCalculus.CyclicSums

/-! # Lens products

* General contract: play motions in a chamber, carrying frame
  geometry and pulse affordability along.
* Loops: for averaging local heat or quadratic effects.
* Probe: amplify in a direction by an exact factor.
* For the engine (small slides), see Slide.Realize.
* Carry: large slides for joining chambers.
-/

open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.Quadrature OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric

namespace VorticityPreparation.LocalizedVorticity.Lens
open Analysis.AsymptoticField

/-- A performance in the chamber torus with frame guarantees on the active set `A`. -/
structure Rig.Play (r : Rig) (p : Cell) (k : Kind) (A : Set R3)
    (a b : ℝ) (G : Motion) : Prop extends G.IsMove a b where
  frame (t : ℝ) : Frame p k r.pay.P A G t
  reach (t : ℝ) : MapsTo (G t) (closedBall 0 r.seat) (closedBall 0 r.work)
  performs : MotionSchedule.Performs ⟨a, b, G.velocity⟩ r.pay

lemma Rig.Play.per {r : Rig} {p k A a b G} (h : r.Play p k A a b G) : G.Per p.L :=
  fun t => (h.frame t).domain

/-- Deliver a sealed motion with geometry to its slot. As well as
`Play`, any additional depth information can be taken along.
-/
def Rig.Delivery (r : Rig) (p : Cell) (C : ℝ) : Prop :=
  ∀ {k P A F a b}, r.Seal P F → P ≤ C →
    A ⊆ closedBall 0 r.seat →
    (∀ t, ∃ q : Depth, q.View p k P A F t r.side) → C⁻¹ ≤ b - a →
    ∃ G, r.Play p k A a b G ∧
      (F.slot a b).IsPeriodization G p.L ∧
      (∀ t x, ‖x‖ ≤ p.L / 3 → G t x = F ((t - a) / (b - a)) x) ∧
      (F 1 = id → G b = id) ∧
      ∀ k' (q : Depth), ∀ t, q.View p k' P A F ((t - a) / (b - a)) r.side →
        q.View p k' r.pay.P A G t (sidePer p.L)

/-! ## Lens loops and quadrature

For averaging effects of the lens (see Paper I, diffusion calibration),
many loops are used, with changes of axis and/or phase. We have
common depth scales. During the winding portion (middle), there is
usable quadrature **at each time**, including while moving from depth
to depth.

The marker for quadrature consists of a normalized inverse frame
and its derivative along the last axis. We only need the marker
on the input axis. Although it can have high frequencies, we get
a small sampling grid: after averaging over phase shifts, an
axis shift is invisible to all powers of the principal scale.
-/

def Proper (O : Axes) : Prop := O.toLinearMap.det = 1

lemma choose_axes (j : Fin 3) : ∃ O, Proper O ∧ O (unitVec 0) = unitVec j := by
  fin_cases j
  · exact ⟨.refl .., LinearMap.det_id, rfl⟩
  · exact ⟨_, det_cyc3_symm, cyc3_symm_unitVec 0⟩
  · exact ⟨_, det_cyc3, cyc3_unitVec 0⟩

abbrev Mark := Mat 3 3 × Mat 3 3

def Depth.marker (q : Depth) (F : Motion) (t z : ℝ) : Mark :=
  let M (z : ℝ) := q.ninv F t (q.axes (z • unitVec 2))
  (M z, q.m⁻¹ • deriv M z)

/-- Loops with common depth schedules, indexed by axes and phase. -/
structure Loop where
  run : Axes → ℝ → Motion
  base : ℝ → Depth

namespace Loop

def middle : Set ℝ := Icc (1 / 4) (3 / 4)
def tip : Set ℝ := Icc (9 / 20) (11 / 20)

variable (L : Loop)

def depth (O : Axes) (t : ℝ) : Depth :=
  { L.base t with axes := O }

def mark (O : Axes) (σ t z : ℝ) : Mark :=
  (L.depth O t).marker (L.run O σ) t z

/-- Contract for lens loops, valid for all axis/phase choices.
`heat weak quad` are lower bounds on the effect during dwell; `deep`
says either even the minor axis is greatly amplified, or even the major
axis is weak relative to the heat threshold. `axes` decouples the
axis averaging from marker tests. -/
structure Sound (p : Cell) (r : Rig) (k : Kind) (R S P : ℝ) : Prop where
  path : ∀ O, Proper O → ∀ σ, r.Seal S (L.run O σ)
  closed : ∀ O, Proper O → ∀ σ, L.run O σ 1 = id
  basics : ∀ O, Proper O → ∀ σ t,
    (L.depth O t).Basic S (closedBall 0 R) (L.run O σ) t
  view : ∀ O, Proper O → ∀ σ t,
    (L.depth O t).View p k P (closedBall 0 R) (L.run O σ) t r.side
  shallow : ∀ t ∉ middle, (L.base t).m = 1
  heat : k = .heat → ∀ t ∈ tip, S ^ (100 : ℝ) ≤ (L.base t).d⁻¹ / (p.V * p.h)
  weak : k = .weak → ∀ t ∈ tip,
    S ^ (100 : ℝ) * p.E ^ (-5 : ℝ) ≤ (L.base t).d⁻¹ / (p.V * p.h)
  quad : k = .quad → ∀ t ∈ tip, p.E ^ (0.2 : ℝ) ≤ p.h * (L.base t).m
  deep : ∀ t, (L.base t).e ≤ p.V ^ (-0.1 : ℝ) ∨
    (L.base t).d⁻¹ / (p.V * p.h) ≤ p.E ^ (-100 : ℝ)
  axes : ∀ O O', Proper O → Proper O' → ∀ σ, ∀ t ∈ middle, ∀ z, |z| ≤ R →
    L.mark O σ t z = L.mark O' σ t z

variable {L} in
lemma Sound.jet {p r k R S P} (h : L.Sound p r k R S P)
    (O : Axes) (hO : Proper O) (σ t j x) (hx : ‖x‖ ≤ R) :
    JetBoundAt j 2 ((S * (L.base t).m)⁻¹) ((L.depth O t).ninv (L.run O σ) t) x S :=
  (h.basics O hO σ t).inv_jet x (mem_closedBall_zero_iff.mpr hx) j

end Loop

/-- Grid size and quadrature estimate in a scale limit. On the winding
portion, the phase-averaged effect varies super-polynomially little
under longitudinal shifts. Test any moderate observable with polynomial
bounds in a neighborhood of marker values (uniformly along all phase
sequences). -/
structure Marked [Scale] (L : RepresentativeSequence Loop)
    (R : RepresentativeSequence ℝ) (s : ℝ) (n : RepresentativeSequence ℕ) : Prop where
  pos : Ev i, 0 < n i
  small : Ev i, (n i : ℝ) ≤ scalePower (10 ^ 9 * s) i
  test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {t z : RepresentativeSequence ℝ} {O : RepresentativeSequence Axes}
        {H : RepresentativeSequence (Mark → E)} {b : ℝ}
      (good : Ev i, Proper (O i) ∧ t i ∈ Loop.middle ∧ |z i| ≤ R i)
      (sym : ∀ (σ : RepresentativeSequence ℝ) (x : RepresentativeSequence Mark),
        (fun i => x i - (L i).mark (O i) (σ i) (t i) 0) ≺ scalePower (-(10 ^ 4 * s)) →
        SymbolAt (scalePower (-(10 ^ 4 * s))) H x (scalePower b)) :
    Rapid (fun i =>
      Trapezoidal.avg (n i) (fun σ => H i ((L i).mark (O i) σ (t i) (z i))) -
      Trapezoidal.avg (n i) (fun σ => H i ((L i).mark (O i) σ (t i) 0)))

/-! ## Reading through a lens

On the dwell of a shear-depth excursion, the Jacobian sends the
chosen input direction into the first output axis, *at every point
of the aperture*, with a fixed scale. See the GR session.
-/

def Probe (p : Cell) (r : Rig) (Q : ℝ) : Prop :=
  ∃ c ∈ Icc (Real.sqrt p.h / r.pay.P) (Real.sqrt p.h * r.pay.P),
    ∀ j : Fin 3, ∀ A ⊆ closedBall (0 : R3) r.aperture,
    ∀ {a b}, Q⁻¹ ≤ b - a →
    ∃ F : Motion, r.Play p .shear A a b F ∧
      F b = id ∧
      ∀ t ∈ Icc ((2 * a + b) / 3) ((a + 2 * b) / 3),
        ∀ x ∈ A, F.D t x (unitVec j) = c • unitVec 0

/-- An excursion designed for one scale can be used at a smaller cell scale. -/
theorem Frame.shrink {p : Cell} {P h E : ℝ} {A F t}
    (hf : Frame p .shear P A F t) (hP : 0 ≤ P)
    (h0 : 0 < h) (hh : h ≤ p.h) :
    Frame {p with h, E} .shear P A F t := by
  refine { hf with view := ?_ }
  obtain ⟨q, hv⟩ := hf.view
  have hM : 0 < q.m := zero_lt_one.trans_le hv.safe.one_le
  refine ⟨q, { hv with safe := ?_, dbwd_shear := ?_, active := ?_ }⟩
  · refine ⟨hv.safe.toOrdered, hv.safe.round, fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hh hM.le).trans (hv.safe.shear_m rfl)
    all_goals simp
  · have hd := hv.safe.pos
    exact fun h x => (hv.dbwd_shear h x).trans (div_le_div_of_nonneg_left hP
      (mul_pos h0 hd) (mul_le_mul_of_nonneg_right hh hd.le))
  · have hk : 0 < p.h := h0.trans_le hh
    exact fun x hx => (hv.active x hx).shrink (inv_anti₀ (by positivity)
      (by simpa only [add_le_add_iff_left] using inv_anti₀ h0 hh))

/-! ## Large slides

Geometry of a shear or twin donation step. We produce two halves,
framed in their respective labels, with exact transition. Only
small-noise patches, not active pressure geometry, are needed here.
-/

namespace Carry

abbrev price (p : Cell) (r : Rig) (R : ℝ) := (p.N * R * r.speed) ^ 1000

structure Half (p : Cell) (r : Rig) (a b : ℝ) (F : Motion) : Prop where
  framed : Stroke.Framed ⟨a, b, F⟩ p .shear r.pay.P ∅
  patch : Dark.Patch ⟨a, b, F⟩ p (closedBall 0 r.aperture)
  reach : ∀ t ∈ Icc a b, MapsTo (F t) (closedBall 0 r.seat) (closedBall 0 r.work)
  zero : F.velocity a = 0
  end_zero : F.velocity b = 0

/-- One slot. Use `F` for the left half and `G` for the right half,
with instantaneous label change by `yaw` at the splice. The generating
velocity is unchanged; indeed it's zero there. -/
structure Pass (p : Cell) (r : Rig) (a b : ℝ) (yaw : R3 ≃ R3) (F G : Motion) : Prop where
  left : Half p r a ((a + b) / 2) F
  right : Half p r ((a + b) / 2) b G
  starts : F a = id
  ends : G b = id
  switch (t) : F t = G t ∘ yaw
  velocity : G.velocity = F.velocity
  performs : MotionSchedule.Performs ⟨a, b, F.velocity⟩ r.pay

/-- We can run in any slot of suitable duration. Controls the actual
global switch `yaw`, including displacement and slope bounds locally. -/
structure Runs (p : Cell) (r : Rig) (R pitch : ℝ) (yaw : R3 ≃ R3) : Prop where
  carry {a b} : b - a ∈ Icc (price p r R)⁻¹ 1 → ∃ F G, Pass p r a b yaw F G
  diff : Differentiable ℝ yaw
  disp (x) : ‖x‖ ≤ r.aperture → ‖yaw x - x‖ ≤ r.scope / 2
  slope (x) : ‖x‖ ≤ r.aperture → ‖fderiv ℝ yaw x‖ ≤ r.pay.P / pitch

structure Pattern (p : Cell) (r : Rig) (R pitch : ℝ) (O : Axes) (f : ℝ → ℝ) : Prop where
  wide : pitch ∈ Icc (p.h / price p r R) (p.h * price p r R)
  det : O.toLinearMap.det = 1
  per : Function.Periodic f 1
  jet (k : ℕ) (x : ℝ) : JetBoundAt k 2 (price p r R)⁻¹ f x (price p r R)
  size (x) : |f x| ≤ 4 * R

/-- We print the desired shear locally, on the aperture portion selected by `A`. -/
def Printed (r : Rig) (pitch : ℝ) (O : Axes) (A : Set ℝ)
    (f : ℝ → ℝ) (yaw : R3 ≃ R3) : Prop :=
  ∀ x : R3, ‖x‖ ≤ r.aperture → O.symm x 2 ∈ A →
    yaw x = x + f (O.symm x 2 / pitch) • O (unitVec 0)

/-- Single shear in one slot. -/
def Ordinary (p : Cell) (r : Rig) (R : ℝ) : Prop :=
  ∀ {pitch O f}, Pattern p r R pitch O f →
    ∃ yaw, Runs p r R pitch yaw ∧ Printed r pitch O univ f yaw

structure Twin (p : Cell) (r : Rig) (R pitch T : ℝ)
    (O : Axes) (f : ℝ → ℝ) (yaw : R3 ≃ R3) : Prop extends Runs p r R pitch yaw where
  donor : Printed r pitch O (Iic (0.03 * T)) f yaw
  quiet (x : R3) : ‖x‖ ≤ r.aperture → 0.09 * T ≤ O.symm x 2 → yaw x = x

/-- A donated slide, with two separate regions (donor and quiet).
We also deliver the reverse switch. -/
def Twins (p : Cell) (r : Rig) (R : ℝ) : Prop :=
  ∀ {pitch O f}, Pattern p r R pitch O f → ∀ T ∈ Icc 1 R,
    ∃ yaw, Twin p r R pitch T O f yaw ∧ Twin p r R pitch T O (-f) yaw.symm

end Carry

end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
