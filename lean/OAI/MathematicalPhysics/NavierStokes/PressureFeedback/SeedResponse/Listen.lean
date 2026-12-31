module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Take
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Ascent
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy

/-!
# Recording setup for the response

The studio, the early solution (and later, the corrected wave).
We collect the coefficients used in the final cell.
In particular:
verify that the audio on active lines in fact becomes the nominal
Lag wave (`writer`; from the line calculus);
that the early solution gives the right metric source for
calibration (`shift_eq`);
and that the sensing procedure on this solution
is regular in the workspace (`level_ink`).

## Visit, averaging and ink lemmas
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

namespace Visit

variable {s : Seat I} (z : Visit s w) (x : 𝓡)

theorem sameV {v} (h : DifferentialLayer.VPred (A.Indep s.X) v) : z.readV x v = z.readV 0 v :=
  funext fun i => z.sameX (h i) x

theorem sameM {F} (h : DifferentialLayer.MPred (A.Indep s.X) F) : z.readM x F = z.readM 0 F :=
  Matrix.ext fun i j => z.sameX (h i j) x

theorem mul (M N) : z.readM x (M * N) = z.readM x M * z.readM x N :=
  Matrix.map_mul ..

theorem trace (M) : z.read x (Matrix.trace M) = (z.readM x M).trace :=
  map_sum (z.read x) _ _

theorem tr (M) : z.readM x Mᵀ = (z.readM x M)ᵀ := rfl

theorem act (M v) : z.readV x (M *ᵥ v) = z.readM x M *ᵥ z.readV x v :=
  A.vec_mulVec (w.here (z.pt x)) v M

theorem path (M) : z.readM x M = w.pathM (z.place x) M z.t := rfl

theorem pathV (v) : z.readV x v = w.pathV (z.place x) v z.t := rfl

theorem same {a} (g : A.Indep s.X a) (h : A.Indep s.Y a) :
    z.read x a = a (w.here (z.t, z.q)) := by
  rw [z.sameX g, ← z.sameY h 0 0]
  change a (w.here (z.t, s.base z.q)) = _
  rw [z.base.2]

theorem metric (F dF : DifferentialLayer.Defo w.Sym) (h : F.1.det = 1) :
    z.readM x (Cell.linGram F dF) =
      SeedResponse.metric (z.readM x F.1) (z.readM x (dF.1 * F.1.adjugate)) := by
  exact (relative_gram (w.here (z.pt x)) F dF (by rw [← A.det_apply, h]; rfl)).2

theorem wash (F : DifferentialLayer.Mat3 w.Sym) :
    z.readM x (F.map (A.avg s.Y)) = intervalIntegral 0 1 (fun y => (z.atY y).readM x F) := by
  have a := z.world.avg_mat F s.Y ((z.atY 0).mem x)
  simp only [stepY, atY, zero_add] at a
  refine Eq.trans ?_ a
  exact Matrix.ext fun _ _ => (z.sameY (A.indep_avg ..) x 0).symm

theorem smul (r : 𝓡) (F : DifferentialLayer.Mat3 w.Sym) :
    z.readM x (r • F) = r • z.readM x F :=
  Matrix.ext fun _ _ => map_smul (z.read x) r _

/-- A useful scaled form; use symbols to pull out the factor,
to avoid asking separate regularity of the integrand. -/
theorem wash_smul (F : DifferentialLayer.Mat3 w.Sym) (r : 𝓡) (G : 𝓡 → AsymptoticMatrix3)
    (e : ∀ y, (z.atY y).readM x F = r • G y) :
    z.readM x (F.map (A.avg s.Y)) = r • intervalIntegral 0 1 G := by
  by_cases hr : r = 0
  · simp only [z.wash, e, hr, zero_smul, intervalIntegral_const, smul_zero]
  have t := z.wash x (r⁻¹ • F)
  have h : (r⁻¹ • F).map (A.avg s.Y) = r⁻¹ • F.map (A.avg s.Y) :=
    Matrix.ext fun _ _ => (A.indep_const ..).avg_mul _
  rw [h] at t
  simp only [Visit.smul, e, inv_smul_smul₀ hr] at t
  rw [← t, smul_inv_smul₀ hr]

end Visit

namespace Seat.Inks
open World (Nice)

variable {s : Seat I}

theorem of_visits (l : s.Open w) {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : Venue I → TY E}
    {F} (h : w.Nice F) (e : ∀ z : Visit s w, ∀ x, F (z.pt x) = f z.q z.t z.y) :
    s.Inks w f :=
  h.congr l.world fun p hp => by
    obtain ⟨z, x, rfl⟩ := Visit.visit l hp
    exact (z.field f x).trans (e z x).symm

theorem pathM (l : s.Open w) {F} (h : DifferentialLayer.MPred (A.Indep s.X) F) :
    s.Inks w (fun q t y => w.pathM (s.place q 0 y) F t) :=
  of_visits l (l.world.nice_mat F) (fun z x => z.sameM x h)

theorem act {f : Venue I → TY AsymptoticMatrix3} {u : Venue I → TY VecC}
    (h : s.Inks w f) (g : s.Inks w u) :
    s.Inks w (fun q t y => SeedResponse.act (f q t y) (u q t y)) :=
  Nice.pi fun i => Nice.sum Finset.univ fun j => (h.entry i j).ofReal.mul (g.apply j)

end Seat.Inks

/-! ## Working data -/

/-- Data throughout the final-cell response. -/
structure Reel (w : World I) (J : ℕ) extends Studio w J where
  s : Score w J
  b : Flight w J
  drive : DifferentialLayer.Defo w.Sym

namespace Reel

variable (d : Reel w J) [Params]

abbrev cell := d.s.cell (Fin.last J)

/-! ## Coefficients -/

abbrev pre := d.b.F (Fin.last J).castSucc
abbrev post := d.b.F (Fin.last J).succ
/-- Early solution driven by the variation at the root. -/
def early := d.b.early d.s d.drive

abbrev dPre := d.early.F (Fin.last J).castSucc
abbrev dPost := d.early.F (Fin.last J).succ

abbrev v := d.b.v (Fin.last J)
abbrev dv := (d.early.X (Fin.last J)).1

abbrev G := DifferentialLayer.gram d.post
abbrev B := DifferentialLayer.beta d.post
abbrev changeG := Cell.linGram d.post d.dPost

abbrev setup := d.play d.s d.b

/-- Contour of the nominal wave. -/
abbrev filament := d.light w 1 d.writeF

/-- Independence of the probe. -/
abbrev quiet : w.Sym → Prop := A.Indep d.X

abbrev Run := SeedResponse.Visit d.toSeat w

/-! ## Predicates -/

/-- Conditions for the nominal write. -/
structure Valid : Prop extends d.Ready d.s d.b where
  center : d.b.CenterFacts d.s d.X

structure Response : Prop extends d.Valid where
  varies : d.b.Varies d.s 0 d.drive

/-- Conditions when we are charging estimates (σ is the log size of
actuator and root variation). -/
structure Paid (σ : ℝ) : Prop extends d.Response where
  budget : d.price ≤ Real.exp σ
  earlyOK : FirstVariation.EarlyOK d.X d.s.stack d.b.frame (σ + Flight.earlyFee) d.early

namespace Valid

variable {d} (h : d.Valid)
include h

theorem ok : d.s.OK := h.ready.solo.ok

theorem world : w.OK := h.ok.world

theorem layout : d.Layout d.s := ⟨⟨h.world, h.distinct⟩, h.ok, h.slots, h.probe⟩

theorem slotY : d.s.slot d.Y = Fin.last J := (h.slots _).mpr (.inr rfl)

/-- The final mean takes both angles. -/
theorem avg (a) : d.cell.avg a = A.avg d.Y (A.avg d.X a) := by
  have b : d.cell.slow (A.avg d.Y (A.avg d.X a)) := by
    refine Score.slow_iff.mpr fun i hi => ?_
    rcases (h.slots i).mp hi with rfl | rfl
    · exact (A.indep_avg ..).avg _
    · exact A.indep_avg ..
  have c : A.avg d.X (d.cell.avg a) = d.cell.avg a :=
    Score.indep_avg h.ready.solo.last a
  have e : A.avg d.Y (d.cell.avg a) = d.cell.avg a :=
    Score.indep_avg h.slotY a
  have cm (i) : Function.Commute (A.avg i) d.cell.avg :=
    Score.commute_avg fun _ _ => A.avg_comm _ _
  change d.cell.avg _ = _ at b
  rwa [← cm, ← cm, c, e] at b

theorem visit {p} (hp : p ∈ w.S) : ∃ z : d.Run, ∃ x, p = z.pt x :=
  Visit.visit h.layout.toOpen hp

theorem quiet : d.cell.Inv1 d.quiet := h.ok.indep_inv ..

theorem pre : DifferentialLayer.DPred d.quiet d.pre := h.center.F_quiet _

theorem post : DifferentialLayer.DPred d.quiet d.post := h.center.F_quiet _

theorem B : DifferentialLayer.MPred d.quiet d.B :=
  h.quiet.beta h.post

theorem v : DifferentialLayer.VPred d.quiet d.v := (h.center.X_quiet _).1

/-! ## Playing on the active screen -/

section
variable {z : d.Run} (l : z.Live)
include l

theorem look :
    d.Looks d.s d.b z.q z.t z.y (z.place 0) (d.film z.q).tri
      (z.readM 0 d.pre.1) :=
  h.looks _ ⟨z.base, l⟩ _ z.time z.y

theorem showF (x) : z.readM x d.post.1 = (d.film z.q).F z.t z.y :=
  (z.sameM x h.post.1).trans (h.look l).F.symm

end

theorem wave (j) : DifferentialLayer.VPred d.quiet (d.s.wave j) :=
  fun i => (h.ok.label_wave j i).indep _

theorem screen : d.Screen d.s d.film d.G d.B where
  toLayout := h.layout
  wx z l x := (z.sameV x (h.wave _)).trans (h.look l).wx
  wy z l x := (z.sameV x (h.wave _)).trans (h.look l).wy
  gram z l x := by rw [G, DifferentialLayer.gram, z.mul, z.tr, h.showF l]; rfl
  skew z l x := (z.sameM x h.B).trans (h.look l).B.symm

theorem shows : d.Shows w d.film where
  ink := h.ink
  plus_wave q hq := (h.waves q hq).plus
  minus_wave q hq := (h.waves q hq).minus
  off q hq := ⟨(h.off q hq).1, (h.off q hq).2.1⟩

theorem nominal : d.Take d.film (d.nominal w) d.filament d.writeZ d.writeF :=
  h.shows.write h.probe

theorem writer :
    DifferentialLayer.lagZ d.cell.b A.prim d.G d.B (d.nominal w) = (d.launch w, 0) :=
  h.shows.equation h.screen

theorem pulse_off : d.EmptyAt w d.pulseM := by
  intro q hq t _ y
  simp [Tape.pulseM, (h.off _ hq).2.2]

theorem pulse : d.SingleV (d.pulse w) :=
  (h.pulseM.single h.probe h.pulse_off).vector 2

theorem pulseChord (z : d.Run) :
    z.Chord 1 (d.pulse w) (Pi.single 2 (d.pulseM z.q z.t z.y)) :=
  Visit.Chord.single (h.pulseM.note z (.one h.probe)) _

theorem plusStrike {z : d.Run} (l : z.Live) :
    (d.film z.q).Strike w.start z.t z.y (d.duo z.q).plus.z
      ((d.duo z.q).plus.m z.y)
      ((d.duo z.q).plus.f z.t z.y)
      ((d.duo z.q).plus.f w.start z.y) :=
  (h.waves _ ⟨z.base, l⟩).plus _ z.time z.y

end Valid

/-! ## Early response -/

namespace Response

variable {d} (h : d.Response)
include h

theorem facts : d.b.EarlyFacts d.s d.X d.early :=
  h.ready.early h.varies

theorem dPre : DifferentialLayer.DPred d.quiet d.dPre := h.facts.F_quiet _

theorem dPost : DifferentialLayer.DPred d.quiet d.dPost := h.facts.F_quiet _

theorem dv : DifferentialLayer.VPred d.quiet d.dv := (h.facts.X_quiet _).1

theorem changeG : DifferentialLayer.MPred d.quiet d.changeG :=
  h.quiet.linGram h.post h.dPost

end Response

/-! ## The test on which calibration is reading -/

/-- Relative variation before the final aperture. -/
def mark := d.dPre.1 * d.pre.1.adjugate

abbrev test (q) := w.pathM q d.mark

/-- Change of Gram on a line. -/
def shift (q : Venue I) (t y : 𝓡) := w.pathM (d.place q 0 y) d.changeG t

abbrev prior := d.s.stack.pref (Fin.last J).castSucc

namespace Valid

variable {d} (h : d.Valid)
include h

theorem prior : d.cell.Inv1 d.prior :=
  h.ok.pref_inv Fin.castSucc_lt_succ.le

theorem priorX {a} (g : d.prior a) : A.Indep d.X a :=
  g.1 _ (by rw [h.ready.solo.last])

theorem priorY {a} (g : d.prior a) : A.Indep d.Y a :=
  g.1 _ (by rw [h.slotY])

end Valid

namespace Response

variable {d} (h : d.Response)
include h

theorem mark : DifferentialLayer.MPred d.prior d.mark :=
  h.prior.matMul (h.facts.varies _).pref.1 (h.prior.adjugate (h.center.F _).1)

theorem marks (z : d.Run) (x) : z.readM x d.mark = d.test z.q z.t :=
  Matrix.ext fun i j => z.same x (h.priorX (h.mark i j)) (h.priorY (h.mark i j))

theorem shift_ink : d.Inks w d.shift :=
  Seat.Inks.pathM h.layout.toOpen h.changeG

theorem reg {q : Venue I} (hq : q.1 ∈ w.W) : RegularOn (d.test q) w.U :=
  h.world.pathM hq _

theorem trace (q) : ∀ t ∈ w.U, (d.test q t).trace = 0 := by
  intro t _
  have a : d.mark.trace = 0 := (h.facts.varies _).trace
  rw [test, World.pathM, ← A.trace_apply, a]; rfl

theorem carry (z : d.Run) :
    z.readM 0 (d.dPost.1 * d.post.1.adjugate) =
      (d.b.stroke (Fin.last J) (z.place 0)).carry w.start (d.test z.q) z.t := by
  have k := h.facts.carry (Fin.last J) (x := z.place 0) z.loc z.time
  unfold Flight.test at k
  rw [z.path]
  refine k.trans (Stroke.Match.carry ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
    z.world.ord z.world.start z.time fun t ht => ?_)
  have m := h.marks (z.rewind t (z.world.ord.uIcc_subset z.world.start z.time ht)) 0
  rw [Visit.path] at m
  exact m

/-- Thus on live lines, the metric source calibration applies. -/
theorem shift_eq {z : d.Run} (l : z.Live) :
    d.shift z.q z.t z.y = d.dG d.b z.q (d.test z.q) z.t z.y := by
  refine (z.path 0 d.changeG).symm.trans ?_
  exact (z.metric 0 _ _ (h.center.det _)).trans
    (congrArg₂ SeedResponse.metric (h.showF l 0) (h.carry z))

end Response

/-! ## Portraits -/

abbrev curvature := w.daAngle d.Y ∘ w.daAngle d.Y ∘ d.v

def shear := d.pre.1 *ᵥ d.v

def bend := d.pre.1 *ᵥ d.curvature

abbrev plusRay (q) := (d.duo q).plus
abbrev minusRay (q) := (d.duo q).minus

/-- Shear times shear curvature. -/
def ground := DifferentialLayer.odot d.shear d.bend

/-- Interaction tensor in physical coordinates (slip dyad plus
contour-motion term). Arguments are velocity-contour pairs. -/
def portrait (a b : DifferentialLayer.State w.Sym) :=
  DifferentialLayer.odot (d.post.1 *ᵥ a.1) (d.post.1 *ᵥ b.1) + (a.2 * b.2) • d.ground

/-- Velocity and contour one hears on a ray. -/
def still (r : Ray) (t y) := ((r.z t y).1, r.f t y)

/-- Light a ray by some factor. -/
def capture (r : Venue I → Ray) (weight : Venue I → 𝓡 → 𝓡) :=
  d.lightLag w 1 (fun q t y => weight q t • still (r q) t y)

namespace Valid

variable {d} (h : d.Valid)
include h

theorem curvature : DifferentialLayer.VPred d.quiet d.curvature := fun i =>
  (Curved.daAngle _).indep ((Curved.daAngle _).indep (h.v i))

theorem shear : DifferentialLayer.VPred d.quiet d.shear := h.quiet.mulVec h.pre.1 h.v
theorem bend : DifferentialLayer.VPred d.quiet d.bend := h.quiet.mulVec h.pre.1 h.curvature

theorem showV {z : d.Run} (l : z.Live) (x) :
    z.readV x d.shear = (d.film z.q).v z.t z.y := by
  rw [z.sameV x h.shear, Reel.shear, z.act, z.pathV]
  exact (h.look l).v.symm

theorem showBend {z : d.Run} (l : z.Live) (x) :
    z.readV x d.bend = (d.film z.q).v'' z.t z.y := by
  rw [z.sameV x h.bend, Reel.bend, z.act, z.pathV]
  exact (h.look l).v''.symm

private theorem quiet_ground (i j) : d.quiet (d.ground i j) :=
  ((h.shear i).mul (h.bend j)).add ((h.bend i).mul (h.shear j))

theorem capture {r} (a : d.InkRay w r) {weight}
    (b : d.Inks w (fun q t _ => weight q t)) (z : d.Run) :
    z.Notes 1 (d.capture r weight) (weight z.q z.t • still (r z.q) z.t z.y) :=
  have g : d.Inks w (fun q t y => weight q t • still (r q) t y) :=
    b.smul (a.z.fst.prod a.contour)
  g.notes z (.one h.probe)

/-! ### The power identity

If a portrait uses two lights of the same ray,
we know its final-cell average: the color
lifted with a factor, if the clip was used on one light.
-/

omit h [Params] in
private theorem multiply {z : d.Run} {a b} {u v : 𝓒} {α β : 𝓡}
    (ha : z.Note 1 a (α • u)) (hb : z.Note 1 b (β • v)) (x) :
    z.read x (A.avg d.X (a * b)) =
      2 * α * β * (cre u * cre v + cim u * cim v) := by
  rw [ha.avg_mul hb, cre_mul, cre_star, cim_star]
  simp only [map_smul, smul_eq_mul]
  ring

private theorem push {z : d.Run} {a u} {α : 𝓡}
    (ha : z.Chord 1 a (α • u)) (x) :
    z.Chord 1 (d.post.1 *ᵥ a) (α • act (z.readM x d.post.1) u) := by
  rw [z.sameM x h.post.1, act, ← mulVec_smul]
  exact ha.act fun y => z.sameM y h.post.1

private theorem powerX {z : d.Run} {a b} {α β : 𝓡} {u : VecC} {f : 𝓒}
    (ha : z.Notes 1 a (α • (u, f))) (hb : z.Notes 1 b (β • (u, f))) (x) :
    z.readM x ((d.portrait a b).map (A.avg d.X)) =
      (2 * α * β) • energy (act (z.readM x d.post.1) u)
        (z.readV x d.shear) (z.readV x d.bend) f := by
  have av := h.push ha.1 x
  have bv := h.push hb.1 x
  ext i j : 1
  have g : DifferentialLayer.odot (z.readV x d.shear)
    (z.readV x d.bend) i j = z.read x (d.ground i j) := rfl
  simp only [energy, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, g]
  change z.read x (A.avg d.X (d.portrait a b i j)) = _
  simp only [portrait, DifferentialLayer.odot, Matrix.add_apply, vecMulVec_apply, Function.comp_apply,
    Matrix.smul_apply, smul_eq_mul, map_add]
  rw [multiply (av i) (bv j), multiply (bv i) (av j), mul_comm _ (d.ground i j),
    (h.quiet_ground i j).avg_mul, map_mul, multiply ha.2 hb.2]
  unfold cEnergy
  ring

/-- When one play is clipped the averaged portrait reads the color.
Works even off live lines if that play uses zero amplitude. -/
theorem power (z : d.Run) {a b} {α β : 𝓡} {r : Ray}
    (ha : ∀ y, (z.atY y).Notes 1 a ((α * r.clip z.t) • still r z.t y))
    (hb : ∀ y, (z.atY y).Notes 1 b (β • still r z.t y))
    (l : z.Live ∨ α = 0) (x) :
    z.readM x ((d.portrait a b).map d.cell.avg) =
      (2 * α * β) • (d.film z.q).color r z.t := by
  have m (F : DifferentialLayer.Mat3 w.Sym) :
    F.map d.cell.avg = (F.map (A.avg d.X)).map (A.avg d.Y) :=
    Matrix.ext fun _ _ => h.avg _
  rw [m, Stage.color, smul_smul]
  apply z.wash_smul
  intro y
  rw [h.powerX (ha y) (hb y), show 2 * (α * r.clip z.t) * β = (2 * α * β) * r.clip z.t by ring]
  rcases l with l | rfl
  · have k : (z.atY y).Live := l
    rw [h.showF k, h.showV k, h.showBend k]; rfl
  · simp

end Valid

/-! ## Recovering the minus color and sensing

Use two captures of this ray. On live lines the resulting
symbol realizes that color. Thus for sensing (with listening turned
off elsewhere), we can use the symbol.
-/

/-- Sensed coefficient (real). -/
def level (q : Venue I) := d.listen q (d.test q)

private def tint : DifferentialLayer.Mat3 w.Sym :=
  (d.portrait
    (d.capture d.minusRay (fun q t => 2⁻¹ * (d.minusRay q).clip t))
    (d.capture d.minusRay (fun _ _ => 1))).map d.cell.avg

private def pickUp := (d.markᵀ * d.tint).trace

namespace Valid

variable {d} (h : d.Valid)
include h

theorem level_off {q} (hq : q ∈ d.Bases w \ d.live) : d.level q = 0 := by
  simp [level, Studio.listen, (h.off q hq).2.1, (h.off q hq).2.2]

private theorem tint {z : d.Run} (l : z.Live) (x) :
    z.readM x d.tint = (d.film z.q).color (d.minusRay z.q) z.t := by
  have i : d.Inks w (fun q t _ => 2⁻¹ * (d.minusRay q).clip t) :=
    (World.Nice.const _).mul h.minus.clip
  have j : d.Inks w (fun _ _ _ => (1 : 𝓡)) := World.Nice.const _
  simpa [Reel.tint, minusRay] using h.power z (r := d.minusRay z.q)
    (fun y => h.capture h.minus i (z.atY y)) (fun y => h.capture h.minus j (z.atY y)) (.inl l) x

end Valid

namespace Response
variable {d} (h : d.Response)
include h

private theorem pickUp {z : d.Run} (l : z.Live) (x) :
    (z.rewind d.stop h.stop).read x (A.prim d.pickUp) =
      Stroke.pair w.start d.stop (d.test z.q) ((d.film z.q).color (d.minusRay z.q)) := by
  apply (z.rewind d.stop h.stop).prim
  intro t ht
  rw [Reel.pickUp, Visit.trace, Visit.mul, Visit.tr, h.marks, h.tint]
  · rfl
  · exact l

theorem level_ink : d.Inks w (fun q _ _ => d.level q) := by
  apply Seat.Inks.of_visits h.layout.toOpen
    (h.actuator.add (h.minusAmp.mul ((h.world.nice (A.prim d.pickUp)).freeze h.stop)))
  intro z x
  simp only [z.field]
  change d.actuator z.q + d.minus z.q * (z.rewind d.stop h.stop).read x (A.prim d.pickUp) = _
  by_cases l : z.Live
  · rw [h.pickUp l]; rfl
  · simp [level, Studio.listen, (h.off _ ⟨z.base, l⟩).2.1]

end Response
end Reel
end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
