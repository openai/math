module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Visit
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure

/-!
# Lighting the nominal seed

The first-harmonic writing wave gives an exact solution of the Lag system
in the frozen final cell. This part is used not only in response but
already in preparing the intermediate stack.

First the minimal stage conditions used here. These are
particularly simple; e.g., at this level of generality,
no need for axial conditions.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
  {w : World I} {J : ℕ}

namespace Seat
variable (r : Seat I) (s : Score w J)

/-- Basic layout in a stack. Includes probe angular resolution. -/
structure Layout : Prop extends r.Open w where
  ok : s.OK
  slots (i) : s.slot i = Fin.last J ↔ i = r.X ∨ i = r.Y
  probe : 1 ≤ ‖w.da r.X‖

variable [Params]

/-- Location of active lines relative to the geometry.
Covectors as seen in the lines must match the ones used in the cell gradient
(factoring out the probe frequency in X); the line Gram and skew must
match the ones used for the cell operator. -/
structure Screen (film : Venue I → Stage)
    (G B : DifferentialLayer.Mat3 w.Sym) : Prop extends r.Layout s where
  wx (z : Visit r w) : z.Live → ∀ x, z.readV x (s.wave r.X) = ShearAmplifier.probe • (film z.q).tri.kx
  wy (z : Visit r w) : z.Live → ∀ x, z.readV x (s.wave r.Y) = (film z.q).tri.ky
  gram (z : Visit r w) : z.Live → ∀ x, z.readM x G = (film z.q).G z.t z.y
  skew (z : Visit r w) : z.Live → ∀ x, z.readM x B = (film z.q).B z.t z.y

end Seat

/-- Tape for a nominal write. -/
structure Tape.Shows [Params] (r : Tape I) (w : World I) (film : Venue I → Stage)
    : Prop extends ink : r.Ink w where
  plus_wave (q) : q ∈ r.Bases w ∩ r.live → (film q).Wave w.U w.start (r.duo q).plus
  minus_wave (q) : q ∈ r.Bases w ∩ r.live → (film q).Wave w.U w.start (r.duo q).minus
  off (q) : q ∈ r.Bases w \ r.live → r.plus q = 0 ∧ r.minus q = 0

/-! ## Support rules

On the final cell, the active angles are X,Y. Consequently
operators respect the darkness predicate: vanishing off of
live lines (membership doesn't vary with either angle).
Predicates for vectors or states apply to each scalar entry.
-/

namespace Seat

variable (r : Seat I)

/-- Vanishing away from the live lines. -/
def Dark (a : w.Sym) : Prop :=
  ∀ z : Visit r w, ¬ z.Live → ∀ x, z.read x a = 0

/-- Plays first harmonics, with support control. -/
structure Single (a : w.Sym) : Prop where
  pitch : r.Pitch 1 a
  dark : r.Dark a

variable {r} {s : Score w J}

namespace Layout
variable (l : r.Layout s)
include l

theorem angles : s.angles (Fin.last J) = {r.X, r.Y} := by
  ext i
  simp [Score.angles, l.slots]

/-- Two-angle formula for the cell gradient. -/
theorem grad (i a) :
    (s.cell (Fin.last J)).b i a =
      s.wave r.X i * w.daAngle r.X a + s.wave r.Y i * w.daAngle r.Y a := by
  change s.fast (Fin.last J) i a = _
  simp [Score.fast_apply, l.angles, l.ne]

private theorem pull (k) (u : DifferentialLayer.Vec w.Sym) :
    w.daAngle k (s.wave k ⬝ᵥ u) = s.wave k ⬝ᵥ (w.daAngle k ∘ u) := by
  have d i : w.daAngle k (s.wave k i) = 0 :=
    daAngle_indep ((l.ok.label_wave k i).indep k)
  simp [dotProduct, d]

/-- In divergence the covectors can pass inside differentiation. -/
theorem divergence (u : DifferentialLayer.Vec w.Sym) :
    (DifferentialLayer.jacobian (s.cell (Fin.last J)).b u).trace =
      w.daAngle r.X (s.wave r.X ⬝ᵥ u) + w.daAngle r.Y (s.wave r.Y ⬝ᵥ u) := by
  rw [l.pull, l.pull]
  simp [Matrix.trace, DifferentialLayer.jacobian, l.grad, dotProduct, Finset.sum_add_distrib]

end Layout

variable {a b : w.Sym} {u v : DifferentialLayer.Vec w.Sym}

namespace Dark

theorem zero : r.Dark (0 : w.Sym) := fun _ _ _ => map_zero _

theorem add (h : r.Dark a) (g : r.Dark b) : r.Dark (a + b) :=
  fun z d x => by rw [map_add, h z d, g z d, zero_add]

theorem sub (h : r.Dark a) (g : r.Dark b) : r.Dark (a - b) :=
  fun z d x => by rw [map_sub, h z d, g z d, sub_self]

theorem sum {K : Type} {f : K → w.Sym} (t : Finset K) (h : ∀ i, r.Dark (f i)) :
    r.Dark (∑ i ∈ t, f i) :=
  fun z d x => by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => h i z d x

theorem mul_left (h : r.Dark a) (b) : r.Dark (b * a) :=
  fun z d x => by rw [map_mul, h z d, mul_zero]

theorem mul_right (h : r.Dark a) (b) : r.Dark (a * b) :=
  mul_comm b a ▸ h.mul_left b

theorem smul (h : r.Dark a) (c : 𝓡) : r.Dark (c • a) :=
  fun z d x => by rw [map_smul, h z d, smul_zero]

theorem prim (h : r.Dark a) : r.Dark (A.prim a) := by
  intro z d x
  rw [z.prim _ _ (f := fun _ => 0)
    (fun t ht => h (z.rewind t ht) d x), intervalIntegral_const, smul_zero]

theorem avgX (h : r.Dark a) : r.Dark (A.avg r.X a) := by
  intro z d x
  simp only [z.avgX, h z d, intervalIntegral_const, smul_zero]

theorem avgY (h : r.Dark a) : r.Dark (A.avg r.Y a) := by
  intro z d x
  simp only [z.avgY, (fun y => h (z.atY y) d x), intervalIntegral_const, smul_zero]

/-- Darkness is respected even by the Y angular antiderivative. -/
theorem antiY (h : r.Dark a) : r.Dark (w.anti r.Y a) := by
  intro z d x
  have hv y : a (w.here ((z.atY y).pt x)) = 0 := h (z.atY y) d x
  refine (z.world.anti r.Y a (z.mem x)).trans ?_
  simp only [z.stepY, hv, mul_zero, intervalIntegral_const, smul_zero]

theorem dX (h : r.Dark a) : r.Dark (w.daAngle r.X a) := by
  intro z d x
  have f := z.dX a x
  simp only [h z d] at f
  exact f.unique (hasDerivAt_const ..)

theorem dY (h : r.Dark a) : r.Dark (w.daAngle r.Y a) := by
  intro z d x
  have f := z.dY a x
  simp only [(fun y => h (z.atY y) d x)] at f
  exact f.unique (hasDerivAt_const ..)

theorem grad (h : r.Dark a) (l : r.Layout s) (i) :
    r.Dark ((s.cell (Fin.last J)).b i a) := by
  rw [l.grad]; exact add (h.dX.mul_left _) (h.dY.mul_left _)

theorem start (h : r.Dark a) : r.Dark (A.start a) :=
  fun z d x => (z.start a x).trans (h (z.rewind _ z.world.start) d x)

/-- It suffices to check at live visits. -/
theorem ext (h : r.Dark a) (g : r.Dark b) (o : r.Open w)
    (e : ∀ z : Visit r w, z.Live → ∀ x, z.read x a = z.read x b) :
    a = b :=
  Visit.ext o fun z x => by
    by_cases l : z.Live
    · exact e z l x
    · exact (h z l x).trans (g z l x).symm

end Dark

abbrev DarkV (r : Seat I) (u : DifferentialLayer.Vec w.Sym) := DifferentialLayer.VPred r.Dark u

namespace DarkV

theorem add (h : r.DarkV u) (g : r.DarkV v) : r.DarkV (u + v) :=
  fun i => (h i).add (g i)

theorem sub (h : r.DarkV u) (g : r.DarkV v) : r.DarkV (u - v) :=
  fun i => (h i).sub (g i)

theorem prim (h : r.DarkV u) : r.DarkV (A.prim ∘ u) :=
  fun i => (h i).prim

theorem act (h : r.DarkV u) (M) : r.DarkV (M *ᵥ u) :=
  fun i => Dark.sum Finset.univ fun j => (h j).mul_left (M i j)

end DarkV

namespace Single

theorem zero : r.Single (0 : w.Sym) := ⟨fun _ => ⟨_, Visit.Note.zero⟩, Dark.zero⟩

theorem add (h : r.Single a) (g : r.Single b) : r.Single (a + b) :=
  ⟨fun z =>
    have ⟨_, u⟩ := h.pitch z
    have ⟨_, v⟩ := g.pitch z
    ⟨_, u.add v⟩, h.dark.add g.dark⟩

theorem sum {K : Type} {f : K → w.Sym} (t : Finset K) (h : ∀ i, r.Single (f i)) :
    r.Single (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => h i

/-- If the other factor is independent of X, the probe pitch survives. -/
theorem mul (h : r.Single a) (g : A.Indep r.X b) : r.Single (b * a) :=
  ⟨fun z =>
    have ⟨_, u⟩ := h.pitch z
    ⟨_, u.mul (z.sameX g)⟩, h.dark.mul_left b⟩

theorem smul (h : r.Single a) (c : 𝓡) : r.Single (c • a) :=
  ⟨fun z =>
    have ⟨_, u⟩ := h.pitch z
    ⟨_, u.smul c⟩, h.dark.smul c⟩

/-- In particular, no zero mode. -/
theorem tone (h : r.Single a) (o : r.Open w) : FirstVariation.tone r.X a :=
  h.pitch.tone o (one_mem _) one_ne_zero

end Single

abbrev SingleV (r : Seat I) (u : DifferentialLayer.Vec w.Sym) := DifferentialLayer.VPred r.Single u

namespace SingleV

theorem add (h : r.SingleV u) (g : r.SingleV v) : r.SingleV (u + v) :=
  fun i => (h i).add (g i)

theorem smul (h : r.SingleV u) (c : 𝓡) : r.SingleV (c • u) := fun i => (h i).smul c

theorem dot (h : r.SingleV u) (g : DifferentialLayer.VPred (A.Indep r.X) v) : r.Single (v ⬝ᵥ u) :=
  Single.sum _ fun j => (h j).mul (g j)

theorem act {M} (h : r.SingleV u)
    (g : DifferentialLayer.MPred (A.Indep r.X) M) : r.SingleV (M *ᵥ u) :=
  fun i => h.dot (g i)

end SingleV
end Seat

/-!
## Harmonic excitation

The Lag equation as a symbol identity, obtained from playing beats
on all final-cell lines.
-/

namespace Seat

variable (r : Seat I)

/-- A recorded part, with time integral of its velocity also ready
for playback (`Clip.chord`). Includes the support property needed
to prove equations just by testing on live lines. -/
structure Clip (m : 𝓡) (u : DifferentialLayer.State w.Sym) (V : Venue I → Lag) : Prop where
  plays (z : Visit r w) : z.Notes m u (V z.q z.t z.y)
  ni (z : Visit r w) : NearlyInternalOn (fun t => (V z.q t z.y).1) w.U
  dark : DifferentialLayer.SPred r.Dark u

variable {r} {m : 𝓡} {s : Score w J} {u : DifferentialLayer.State w.Sym} {V : Venue I → Lag}

/-- Dark if realized there by zero amplitude. -/
theorem dark_of_notes (h : ∀ z : Visit r w, ¬ z.Live → z.Notes m u 0) :
    DifferentialLayer.SPred r.Dark u :=
  ⟨fun j z e x => ((h z e).1 j x).trans (map_zero _),
   fun z e x => ((h z e).2 x).trans (map_zero _)⟩

/-- Regular line data can be recorded. -/
theorem Inks.clip (i : r.Inks w V) (p : r.Broadcast w m) (d : r.EmptyAt w V) :
    r.Clip m (r.lightLag w m V) V where
  plays z := i.notes z p
  ni z := (i.ni z).fst
  dark := dark_of_notes (m := m) fun z e =>
    d z.q ⟨z.base, e⟩ z.t z.time z.y ▸ i.notes z p

namespace Clip
variable (c : r.Clip m u V)
include c

theorem smul (b : 𝓡) : r.Clip m (b • u) (b • V) where
  plays z := ⟨(c.plays z).1.smul b, (c.plays z).2.smul b⟩
  ni z := (NearlyInternalOn.const b).smul (c.ni z)
  dark := ⟨fun i => (c.dark.1 i).smul b, c.dark.2.smul b⟩

/-- Taking a primitive respects the harmonic. -/
theorem chord (z : Visit r w) :
    z.Chord m (A.prim ∘ u.1) (displace (V z.q) w.start z.t z.y) :=
  Visit.Chord.prim (c.ni z) (fun t ht => (c.plays (z.rewind t ht)).1)

omit c in
theorem single (c : r.Clip 1 u V) : DifferentialLayer.SPred r.Single u :=
  ⟨fun i => ⟨fun z => ⟨_, (c.plays z).1 i⟩, c.dark.1 i⟩,
   ⟨fun z => ⟨_, (c.plays z).2⟩, c.dark.2⟩⟩

omit c in
theorem prim (c : r.Clip 1 u V) : r.SingleV (A.prim ∘ u.1) :=
  fun i => ⟨fun z => ⟨_, c.chord z i⟩, (c.dark.1 i).prim⟩

variable [Params] {f G B} (a : r.Screen s f G B)
  {z : Visit r w} (l : z.Live)

-- Frequency conversion. In the final cell, `daAngle X` acts in
-- raw angle units and the covectors provide the frequency factor.
omit c in
theorem pitch (v : 𝓒) : ShearAmplifier.probe * (cfreq 1 m * v) = m * Stage.j * v := by
  simp [cfreq, Stage.j, ShearAmplifier.mu, Algebra.smul_def]
  ring

include a l

-- On live lines, lift the rows of the system.
private theorem grad {dy}
    (d : HasDerivAt (fun y => (V z.q z.t y).2) dy z.y) :
    z.Chord m (DifferentialLayer.grad (s.cell (Fin.last J)).b u.2)
      ((m * Stage.j * (V z.q z.t z.y).2) • cVec (f z.q).tri.kx +
        dy • cVec (f z.q).tri.ky) := by
  intro i
  rw [DifferentialLayer.grad, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, cVec_apply, cVec_apply,
    smul_eq_mul, smul_eq_mul, mul_comm _ ((f z.q).tri.kx i : 𝓒), mul_comm dy]
  have wx x : z.read x (s.wave r.X i) = (f z.q).tri.kx i * ShearAmplifier.probe :=
    (congrFun (a.wx z l x) i).trans (mul_comm _ _)
  have g := (c.plays z).2.dX.mul wx
  rw [map_mul, _root_.mul_assoc, pitch] at g
  rw [a.grad]
  exact g.add ((Visit.Note.dY (fun y => (c.plays (z.atY y)).2) d).mul
    (fun x => congrFun (a.wy z l x) i))

variable {v d} (g : (f z.q).Beat w.start z.t z.y (V z.q) v d (m * Stage.j))
include g

private theorem div :
    z.Note m (DifferentialLayer.jacobian (s.cell (Fin.last J)).b u.1).trace d := by
  have x := ((c.plays z).1.dot (a.wx z l)).dX
  rw [smul_dot, mul_left_comm (cfreq ..), pitch] at x
  have y := Visit.Note.dY (z := z)
    (fun y => (c.plays (z.atY y)).1.dot (a.wy (z.atY y) l)) g.div
  rw [a.divergence]
  have hxy := x.add y
  rw [add_sub_cancel] at hxy
  exact hxy

private theorem current :
    z.Chord m ((G *ᵥ u.1) + B *ᵥ (A.prim ∘ u.1) -
      DifferentialLayer.grad (s.cell (Fin.last J)).b u.2) v := by
  obtain ⟨dy, d, h⟩ := g.eqn
  have b := ((c.plays z).1.act (a.gram z l)).add ((c.chord z).act (a.skew z l))
  have k := b.sub (c.grad a l d)
  unfold Stage.p at h
  rwa [h, add_sub_cancel_right] at k

omit l g

-- Elsewhere the Lag operator already gives zero.
private theorem darkLag :
    DifferentialLayer.SPred r.Dark (DifferentialLayer.lagZ (s.cell (Fin.last J)).b A.prim G B u) := by
  have b : r.DarkV u.1 := c.dark.1
  constructor
  · exact ((b.act G).add (b.prim.act B)).sub fun i => c.dark.2.grad a.toLayout i
  · change r.Dark (∑ i, ((s.cell (Fin.last J)).b i) (u.1 i))
    exact Dark.sum _ fun i => (b i).grad a.toLayout i

/-- Check just the divergence. -/
theorem divergence {b : w.Sym} (d : r.Dark b)
    (beats : ∀ z : Visit r w, z.Live → ∃ v e,
      (f z.q).Beat w.start z.t z.y (V z.q) v e (m * Stage.j) ∧ z.Note m b e) :
    (DifferentialLayer.jacobian (s.cell (Fin.last J)).b u.1).trace = b := by
  refine (c.darkLag a).2.ext d a.toOpen fun z l x => ?_
  obtain ⟨_, _, g, k⟩ := beats z l
  exact (c.div a l g x).trans (k x).symm

/-- To verify the cell (symbol) equation, it suffices to match both
sources at each live visit by a beat — no global data required for
the complex sources. -/
theorem equation_general {h} (d : DifferentialLayer.SPred r.Dark h)
    (beats : ∀ z : Visit r w, z.Live → ∃ v e,
      (f z.q).Beat w.start z.t z.y (V z.q) v e (m * Stage.j) ∧ z.Notes m h (v, e)) :
    DifferentialLayer.lagZ (s.cell (Fin.last J)).b A.prim G B u = h := by
  apply Prod.ext
  · funext i
    refine ((c.darkLag a).1 i).ext (d.1 i) a.toOpen fun z l x => ?_
    obtain ⟨_, _, g, k⟩ := beats z l
    exact (c.current a l g i x).trans (k.1 i x).symm
  · exact c.divergence a d.2 fun z t => by
      obtain ⟨_, _, g, k⟩ := beats z t
      exact ⟨_, _, g, k.2⟩

end Clip
end Seat

/-!
## Recording a wave with a contour

Keeps track of a full complex profile. Only on live lines need it
satisfy the equations; the consequences used in the echo calculation
will be exact.
-/

namespace Seat

variable {r : Seat I}

theorem Inks.single {g : Venue I → TY 𝓒}
    (i : r.Inks w g) (p : 1 ≤ ‖w.da r.X‖) (d : r.EmptyAt w g) :
    r.Single (r.light w 1 g) where
  pitch z := ⟨_, i.note z (.one p)⟩
  dark z e x := by rw [i.note z (.one p) x, d _ ⟨z.base, e⟩ _ z.time, map_zero]

theorem Single.vector {a : w.Sym} (h : r.Single a) (j) :
    r.SingleV (Pi.single j a) := by
  intro i
  rw [Pi.single_apply]
  split
  · exact h
  · exact Single.zero

variable [Params]

/-- A recording with a contour.
Here we impose the equations on the lines, but don't need to
specify the vertical source of momentum. -/
structure Take (r : Seat I) (f : Venue I → Stage) (u : DifferentialLayer.State w.Sym) (a : w.Sym)
    (V : Venue I → Lag) (g : Venue I → TY 𝓒) : Prop extends r.Clip 1 u V where
  contour (z : Visit r w) : z.Note 1 a (g z.q z.t z.y)
  darkContour : r.Dark a
  strike (z : Visit r w) : z.Live →
    ∃ m, (f z.q).Strike w.start z.t z.y (V z.q) m (g z.q z.t z.y) (g z.q w.start z.y)

theorem Take.smul {f u a V g} (h : r.Take f u a V g (w := w)) (b : 𝓡) :
    r.Take f (b • u) (b • a) (b • V) (b • g) where
  toClip := h.toClip.smul b
  contour z := (h.contour z).smul _
  darkContour := h.darkContour.smul _
  strike z t := by
    obtain ⟨_, s⟩ := h.strike z t
    rw [← IsScalarTower.algebraMap_smul 𝓒 b V, ← IsScalarTower.algebraMap_smul 𝓒 b g]
    exact ⟨_, s.smul _⟩

end Seat

namespace Tape

variable [Params] {r : Tape I} {f : Venue I → Stage}

namespace Shows
variable (h : r.Shows w f)
include h

section

theorem z_off : r.EmptyAt w r.writeZ := by
  intro q hq t _ y
  simp [Tape.writeZ, Tape.left, Tape.right, (h.off _ hq).1, (h.off _ hq).2]

theorem m_off : r.EmptyAt w r.writeM := by
  intro q hq t _ y
  simp [Tape.writeM, Tape.left, Tape.right, (h.off _ hq).1, (h.off _ hq).2]

theorem f_off : r.EmptyAt w r.writeF := by
  intro q hq t _ y
  simp [Tape.writeF, Tape.left, Tape.right, (h.off _ hq).1, (h.off _ hq).2]

/-- Superposition: the nominal write is a genuine wave with the corresponding
superposition of launches. -/
theorem strike (z : Visit r.toSeat w) (l : z.Live) :
    (f z.q).Strike w.start z.t z.y (r.writeZ z.q)
      (r.writeM z.q z.t z.y) (r.writeF z.q z.t z.y) (r.writeF z.q w.start z.y) :=
  have a := h.plus_wave z.q ⟨z.base, l⟩ _ z.time z.y
  have b := h.minus_wave z.q ⟨z.base, l⟩ _ z.time z.y
  (a.smul (r.left z.q)).add (b.smul (r.right z.q))

end

variable (p : 1 ≤ ‖w.da r.X‖)
include p

theorem launch : r.SingleV (r.launch w) :=
  (h.writeM.single p h.m_off).vector 2

/-- Full recording of the nominal write. -/
theorem write :
    r.Take f (r.nominal w) (r.light w 1 r.writeF) r.writeZ r.writeF where
  toClip := h.writeZ.clip (.one p) h.z_off
  contour z := h.writeF.note z (.one p)
  darkContour := (h.writeF.single p h.f_off).dark
  strike z l := ⟨_, h.strike z l⟩

omit p

/-- Exact final-cell Lag equation (compare `Studio.play`;
here the nominal write alone, before the seed scaling and change of variables). -/
theorem equation {s : Score w J} {G B} (a : r.Screen s f G B) :
    DifferentialLayer.lagZ (s.cell (Fin.last J)).b A.prim G B (r.nominal w) = (r.launch w, 0) :=
  (h.write a.probe).equation_general a
    ⟨fun i => (h.launch a.probe i).dark, Seat.Dark.zero⟩
    (fun z l => by
      simp only [map_one, one_mul]
      exact ⟨_, _, (h.strike z l).toBeat,
        Visit.Chord.single (h.writeM.note z (.one a.probe)) 2, Visit.Note.zero⟩)

end Shows
end Tape
end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
