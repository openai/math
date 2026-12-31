module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponseStudio
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Gate
import OAI.Analysis.VectorCalculus.RayIntegrals
import OAI.Analysis.AsymptoticField.FrequencyBand

/-!
# Visiting a line

With the two final angles free, we sit at a valid line (earlier angles
fixed). We have a time and Y position of interest. Variable along X,
and in fact we can change Y or time throughout the world.

The cell calculations take place in the algebra `w.Sym`.
From the line point of view, we can directly compute
evaluation of derivatives (X or Y), average, and primitive.
Thus we can do a calculus for symbols with harmonic
representations on all visits, and realize such symbols
from lines by exciting a harmonic.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [DecidableEq I]

namespace Seat

variable (s : Seat I) (q : Venue I)

theorem x (h : s.X ≠ s.Y) (x y) : (s.place q x y).2 s.X = x := by
  simp [place, h]

theorem y (x y) : (s.place q x y).2 s.Y = y := by simp [place]

theorem place_self : s.place q (q.2 s.X) (q.2 s.Y) = q := by simp [place]

theorem again (x y u v) : s.place (s.place q x y) u v = s.place q u v := by
  refine Prod.ext rfl (funext fun k => ?_)
  by_cases hy : k = s.Y
  · simp [hy, place]
  by_cases hx : k = s.X
  · subst k; simp [place, hy]
  simp [place, hy, hx]

theorem place_x (h : s.X ≠ s.Y) (x y r) :
    s.place q (x + r) y = s.place q x y + r • ((0, Pi.single s.X 1) : Venue I) := by
  simp [place]; funext k
  by_cases hx : k = s.X
  · simp [hx, h]
  by_cases hy : k = s.Y
  · simp [hy, h.symm]
  simp [hx, hy]

theorem place_y (x y r) :
    s.place q x (y + r) = s.place q x y + r • ((0, Pi.single s.Y 1) : Venue I) := by
  simp [place]; funext k
  by_cases hy : k = s.Y <;> simp [hy]

/-- Basic validity for using lines on this world. -/
structure Open (w : World I) : Prop where
  world : w.OK
  ne : s.X ≠ s.Y

end Seat

/-- A visit to the line at base `q`.
A line here fixes a label and all earlier angles;
`q` uses zero for the remaining two angles, X,Y.
A visit to this line fixes also the time and Y angle,
leaving the X angle free. -/
structure Visit (s : Seat I) (w : World I) extends s.Open w where
  q : Venue I
  base : q ∈ s.Bases w
  t : 𝓡
  y : 𝓡
  time : t ∈ w.U

namespace Visit
variable {w : World I} {s : Seat I} (z : Visit s w)

abbrev Live : Prop := z.q ∈ s.live

theorem loc : z.q.1 ∈ w.W := z.base.1

/-- Venue at phase x. -/
def place (x : 𝓡) : Venue I := s.place z.q x z.y

/-- World point. -/
def pt (x : 𝓡) : Pt I := (z.t, z.place x)

def atY (y : 𝓡) : Visit s w := { z with y }

def rewind (u : 𝓡) (hu : u ∈ w.U) : Visit s w := { z with t := u, time := hu }

theorem mem (x) : z.pt x ∈ w.S := ⟨z.time, z.loc, trivial⟩

theorem base_place (x) : s.base (z.place x) = z.q := (s.again ..).trans z.base.2

theorem field {E : Type} (f : Venue I → TY E) (x) :
    s.field f (z.pt x) = f z.q z.t z.y := by
  change f (s.base (z.place x)) z.t ((z.place x).2 s.Y) = _
  rw [base_place, place, Seat.y]

/-- All points in the world arise this way. -/
theorem visit (h : s.Open w) {p} (hp : p ∈ w.S) : ∃ z : Visit s w, ∃ x, p = z.pt x :=
  ⟨⟨h, s.base p.2, ⟨hp.2.1, s.again ..⟩, p.1, p.2.2 s.Y, hp.1⟩, p.2.2 s.X,
   Prod.ext rfl ((s.again ..).trans (s.place_self _)).symm⟩

-- Stepping in X or Y affects just the corresponding angle.
theorem stepX (x r : 𝓡) : z.pt x + r • ea s.X = z.pt (x + r) :=
  Prod.ext (by simp [pt, ea]) (s.place_x _ z.ne ..).symm

theorem stepY (x r : 𝓡) : z.pt x + r • ea s.Y = (z.atY (z.y + r)).pt x :=
  Prod.ext (by simp [pt, ea, atY]) (s.place_y ..).symm

variable [Fintype I]

/-- Scalar evaluation at a given X. -/
def read (x : 𝓡) : w.Sym →ₐ[𝓡] 𝓡 := A.eval (w.here (z.pt x))

theorem const (x) (r : 𝓡) : z.read x (A.const r) = r := by simp [read]

def readV (x : 𝓡) (F : DifferentialLayer.Vec w.Sym) : AsymptoticVector3 := z.read x ∘ F

def readM (x : 𝓡) (M : DifferentialLayer.Mat3 w.Sym) : AsymptoticMatrix3 := M.map (z.read x)

/-- To prove an identity of symbols, prove it on all visits. -/
theorem ext (h : s.Open w) {a b : w.Sym}
    (e : ∀ z : Visit s w, ∀ x, z.read x a = z.read x b) : a = b :=
  h.world.ext fun p hp => by obtain ⟨z, x, rfl⟩ := visit h hp; exact e z x

theorem dX (a : w.Sym) (x) :
    HasDerivAt (fun u => z.read u a) (z.read x (w.daAngle s.X a)) x := by
  have dp := hasDerivAt_add_smul x (z.pt 0) (ea s.X)
  simp only [z.stepX, zero_add] at dp
  exact z.world.da_path (by exact z.mem x) dp a

theorem dY (a : w.Sym) (x) :
    HasDerivAt (fun u => (z.atY u).read x a) (z.read x (w.daAngle s.Y a)) z.y := by
  have dp := hasDerivAt_add_smul z.y ((z.atY 0).pt x) (ea s.Y)
  simp only [stepY, atY, zero_add] at dp
  exact z.world.da_path (by exact z.mem x) dp a

-- A symbol independent of X (or Y) is evaluated the same there
-- even at different X (or Y).
theorem sameX {a : w.Sym} (h : A.Indep s.X a) (x) : z.read x a = z.read 0 a := by
  have t := z.world.indep_iff.mp h _ (z.mem 0) x
  rw [z.stepX, zero_add] at t
  exact t

theorem sameY {a : w.Sym} (h : A.Indep s.Y a) (x y) :
    (z.atY y).read x a = z.read x a := by
  have t := z.world.indep_iff.mp h _ (z.mem x) (y - z.y)
  rw [z.stepY, add_sub_cancel] at t
  exact t

theorem avgX (a : w.Sym) (x) :
    z.read x (A.avg s.X a) = intervalIntegral 0 1 (fun u => z.read u a) := by
  have t := z.world.avg s.X a (z.mem 0)
  simp only [stepX, zero_add] at t
  exact (z.sameX (A.indep_avg ..) x).trans t

theorem avgY (a : w.Sym) (x) :
    z.read x (A.avg s.Y a) = intervalIntegral 0 1 (fun u => (z.atY u).read x a) := by
  have t := z.world.avg s.Y a ((z.atY 0).mem x)
  simp only [stepY, atY, zero_add] at t
  exact (z.sameY (A.indep_avg ..) x 0).symm.trans t

/-- Integrate a path. -/
theorem prim (a : w.Sym) (x) {f : 𝓡 → 𝓡}
    (e : ∀ u, ∀ hu : u ∈ w.U, (z.rewind u hu).read x a = f u) :
    z.read x (A.prim a) = intervalIntegral w.start z.t f :=
  (z.world.prim _ (z.mem _)).trans (intervalIntegral_congr fun u hu =>
    e u (z.world.ord.uIcc_subset z.world.start z.time hu))

theorem start (a : w.Sym) (x) :
    z.read x (A.start a) = (z.rewind w.start z.world.start).read x a :=
  z.world.initial _ (z.mem x)

end Visit

variable [Fintype I] {w : World I} {s : Seat I}

/-! ## Harmonics on a line

Playback of a field at a visit: a real harmonic with complex amplitude.
If we know such a representation for a field on all visits, we can
work with the field on the lines instead of in the symbol algebra.
Here we justify the calculus for this representation.
-/

section

open Modes
variable {m : 𝓡}

namespace Visit
variable (z : Visit s w)

/-- Symbol is heard as a harmonic during the visit. -/
def Note (m : 𝓡) (a : w.Sym) (v : 𝓒) : Prop := ∀ x, z.read x a = harmonic m x v

namespace Note

variable {z} {a b : w.Sym} {u v : 𝓒}

theorem zero : z.Note m 0 0 := fun _ => by rw [map_zero, map_zero]

theorem add (h : z.Note m a u) (g : z.Note m b v) : z.Note m (a + b) (u + v) :=
  fun _ => by rw [map_add, h, g, map_add]

theorem sub (h : z.Note m a u) (g : z.Note m b v) : z.Note m (a - b) (u - v) :=
  fun _ => by rw [map_sub, h, g, map_sub]

/-- Multiplication by a field constant across the probe angle in this visit. -/
theorem mul {r : 𝓡} (h : z.Note m a u) (g : ∀ x, z.read x b = r) :
    z.Note m (b * a) (r * u) :=
  fun _ => by rw [map_mul, g, h, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem smul (h : z.Note m a u) (r : 𝓡) : z.Note m (r • a) (r • u) :=
  fun _ => by rw [map_smul, h, map_smul]

theorem avg (h : z.Note m a u) (hi : m ∈ cInt) (hne : m ≠ 0) (x) :
    z.read x (A.avg s.X a) = 0 := by
  simp only [z.avgX, h _]
  exact intervalIntegral_harmonic_zero hi hne _

/-- Probe average of a product, for the interaction calculation. -/
theorem avg_mul (h : z.Note 1 a u) (g : z.Note 1 b v) (x) :
    z.read x (A.avg s.X (a * b)) = 2 * cre (u * star v) := by
  simp only [z.avgX, map_mul, h _, g _, mul_harmonic]
  rw [intervalIntegral_add (niOn_harmonic _ _) (.const _),
    intervalIntegral_harmonic_zero (add_mem (one_mem _) (one_mem _)) (by norm_num)]
  simp [intervalIntegral_const]

/-- Probe derivative acts by the frequency. -/
theorem dX (h : z.Note m a u) : z.Note m (w.daAngle s.X a) (cfreq 1 m * u) := by
  intro x
  have r := z.dX a x
  simp only [h _] at r
  exact r.unique (hasDerivAt_harmonic ..)

/-- Shear-angle derivative: one can simply differentiate the amplitude. -/
theorem dY {f : 𝓡 → 𝓒}
    (h : ∀ y, (z.atY y).Note m a (f y)) (d : HasDerivAt f u z.y) :
    z.Note m (w.daAngle s.Y a) u := by
  intro x
  have r := z.dY a x
  simp only [h _ _] at r
  exact r.unique ((harmonic m x).hasFDerivAt.comp_hasDerivAt z.y d)

theorem bound (h : z.Note m a u) (x) : ‖z.read x a‖ ≤ ‖u‖ := by
  rw [h]; exact norm_harmonic_le ..

end Note

/-- A chord at a visit. -/
def Chord (m : 𝓡) (a : DifferentialLayer.Vec w.Sym) (v : VecC) : Prop := ∀ i, z.Note m (a i) (v i)

/-- A chord with a scalar. -/
def Notes (m : 𝓡) (a : DifferentialLayer.State w.Sym)
    (v : VecC × 𝓒) : Prop := z.Chord m a.1 v.1 ∧ z.Note m a.2 v.2

namespace Chord
variable {z} {a b : DifferentialLayer.Vec w.Sym} {u v : VecC}

theorem add (h : z.Chord m a u) (g : z.Chord m b v) : z.Chord m (a + b) (u + v) :=
  fun i => (h i).add (g i)

theorem sub (h : z.Chord m a u) (g : z.Chord m b v) : z.Chord m (a - b) (u - v) :=
  fun i => (h i).sub (g i)

theorem smul (h : z.Chord m a u) (r : 𝓡) : z.Chord m (r • a) (r • u) :=
  fun i => (h i).smul r

/-- Test with a vector at readout. -/
theorem hear (h : z.Chord m a u) (x) (v : AsymptoticVector3) :
    v ⬝ᵥ z.readV x a = harmonic m x (SeedResponse.dot v u) := by
  rw [SeedResponse.dot, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readV, Function.comp_apply, h i, cVec_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem dot {r : AsymptoticVector3} (h : z.Chord m a u) (g : ∀ x, z.readV x b = r) :
    z.Note m (b ⬝ᵥ a) (dot r u) := by
  intro x
  rw [← h.hear, ← g x]
  exact (z.read x).toRingHom.map_dotProduct ..

theorem act {M P} (h : z.Chord m a u) (g : ∀ x, z.readM x M = P) :
    z.Chord m (M *ᵥ a) (act P u) :=
  fun i => h.dot fun x => congrFun (g x) i

theorem single {a : w.Sym} {u : 𝓒} (h : z.Note m a u) (i) :
    z.Chord m (Pi.single i a) (Pi.single i u) := by
  intro j; rw [Pi.single_apply, Pi.single_apply]; split
  · exact h
  · exact Note.zero

/-- On a visit, if one has amplitudes for the same visit with time varied,
the primitive plays the integral of these amplitudes. -/
theorem prim {f : 𝓡 → VecC}
    (ni : NearlyInternalOn f w.U) (h : ∀ t, ∀ ht : t ∈ w.U, (z.rewind t ht).Chord m a (f t)) :
    z.Chord m (A.prim ∘ a) (intervalIntegral w.start z.t f) :=
  fun i x =>
    (z.prim (a i) x (fun t ht => h t ht i x)).trans (intervalIntegral_clm
      (ni.mono (z.world.ord.uIcc_subset z.world.start z.time))
      ((harmonic m x).comp (ContinuousLinearMap.proj i)))

end Chord
end Visit

namespace Seat

/-- Plays pure harmonics on all lines. -/
def Pitch (s : Seat I) (m : 𝓡) (a : w.Sym) : Prop :=
  ∀ z : Visit s w, ∃ v, z.Note m a v

namespace Pitch

variable {a b : w.Sym}

theorem tone (h : s.Pitch m a) (o : s.Open w)
    (hi : m ∈ cInt) (hne : m ≠ 0) : FirstVariation.tone s.X a :=
  Visit.ext o fun z x => by
    rw [map_zero]; obtain ⟨_, k⟩ := h z; exact k.avg hi hne x

/-- On an angular section. -/
theorem plays (h : s.Pitch m a) (o : s.Open w)
    {t} (ht : t ∈ w.U) {q : Venue I} (hq : q.1 ∈ w.W) :
    ∃ u : 𝓒, (fun ξ => a (w.here (t, q.1, q.2 + Pi.single s.X ξ))) =
      fun ξ => harmonic m ξ u := by
  obtain ⟨z, x, e⟩ := Visit.visit o (p := (t, q)) ⟨ht, hq, trivial⟩
  obtain ⟨v, k⟩ := h z
  refine ⟨cchar 1 m x * v, funext fun ξ => ?_⟩
  have p : (t, q.1, q.2 + Pi.single s.X ξ) = z.pt (x + ξ) := by
    rw [← z.stepX, ← e]
    cases q; simp [ea, ← Pi.single_smul']
  rw [p, add_comm]
  exact (k _).trans (by rw [harmonic_apply, cchar_add, mul_assoc]; rfl)

theorem sane (h : s.Pitch m a) (o : s.Open w)
    (hm : ∃ k : ℤ, m = k) : w.Sane s.X a := by
  intro t ht x hx θ
  obtain ⟨u, k⟩ := h.plays o ht (q := (x, θ)) hx
  dsimp only at k
  rw [k]
  obtain ⟨n, rfl⟩ := hm
  exact StdBandR.mul (StdBandR.const _) (StdBand.cre ((StdBand.wave n).mul (StdBand.const u)))

end Pitch
end Seat
end

/-! ## Writing families

When the ink (joint regularity) conditions hold and the
frequency is permitted, the symbol obtained by exciting a
harmonic agrees with its line representation.
-/

open ContinuousLinearMap (proj snd) in
/-- A pure angular harmonic (cycle coordinates). -/
theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World.nice_cchar
    (k : I) {m : 𝓡} (hm : m ∈ cInt) (hk : ‖m‖ ≤ ‖w.da k‖) :
    w.Nice (fun p => cchar 1 m (p.2.2 k)) := by
  let L : Pt I →L[𝓡] 𝓡 := (2 * cpi * m / 1) •
    ((proj k).comp ((snd ..).comp (snd ..)))
  refine ⟨(RegularOn.id.clm L).wave, ?_, 1, fun p _ => (cjet_wave (L p)).comp_linear L ?_⟩
  · intro i p _
    by_cases h : k = i
    · simpa [h, ea] using cchar_periodic 1 hm (p.2.2 k)
    · simp [ea, h]
  · intro x hx
    change ‖2 * cpi * m / 1 * x.2.2 k‖ ≤ 1
    have a : ‖w.da k * x.2.2 k‖ ≤ 1 :=
      (norm_le_pi_norm (w.da * x.2.2) k).trans ((le_max_right ..).trans hx.2)
    rw [norm_mul] at a
    simpa only [div_one, norm_mul, norm_ofNat_col, norm_cpi, one_mul] using
      (mul_le_mul_of_nonneg_right hk (norm_nonneg (x.2.2 k))).trans a

namespace Seat

theorem Inks.ni {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] {f : Venue I → TY E} (h : s.Inks w f) (z : Visit s w) :
    NearlyInternalOn (fun t => f z.q t z.y) w.U :=
  (h.reg.ni.comp (NearlyInternalOn.id.prod (.const (z.place 0)))
    (fun _ ht => ⟨ht, z.loc, trivial⟩)).congr
    fun t ht => ((z.rewind t ht).field f 0).symm

/-- Probe mode can be written on this seat. -/
structure Broadcast (s : Seat I) (w : World I) (m : 𝓡) : Prop where
  pitch : ‖m‖ ≤ ‖w.da s.X‖
  int : m ∈ cInt

omit [Fintype I] [DecidableEq I] in
theorem Broadcast.one (p : 1 ≤ ‖w.da s.X‖) : s.Broadcast w 1 :=
  ⟨by simpa using p, one_mem _⟩

-- Closure of ink under the operations in the writing recipe.
namespace Inks

variable {f : Venue I → TY 𝓒} {Z : Venue I → Lag}

theorem weigh (hf : s.Inks w f) (hZ : s.Inks w Z) :
    s.Inks w (fun q t y => f q t y • Z q t y) :=
  (World.Nice.pi (fun i => hf.mul (hZ.fst.apply i))).prod (hf.mul hZ.snd)

variable {m : 𝓡}

/-- The realization agrees on the world. The scalar phase symbol
is regular; then use pointwise bilinearity on the fields. -/
theorem light (hf : s.Inks w f) (hw : w.OK) (p : s.Broadcast w m)
    {u} (hu : u ∈ w.S) :
    s.light w m f (w.here u) = Modes.harmonic m (u.2.2 s.X) (s.field f u) :=
  hw.write_apply ((World.Nice.const (2 : 𝓡)).mul
    (((w.nice_cchar s.X p.int p.pitch).mul hf).clm cre)) hu

theorem note (hf : s.Inks w f) (z : Visit s w) (p : s.Broadcast w m) :
    z.Note m (s.light w m f) (f z.q z.t z.y) := fun x =>
  (hf.light z.world p (z.mem x)).trans
    (congrArg₂ (fun x v => Modes.harmonic m x v) (s.x _ z.ne _ _) (z.field ..))

theorem notes (h : s.Inks w Z) (z : Visit s w) (p : s.Broadcast w m) :
    z.Notes m (s.lightLag w m Z) (Z z.q z.t z.y) := by
  have h₁ i : s.Inks w (fun q t y => (Z q t y).1 i) := h.fst.apply i
  have h₂ : s.Inks w (fun q t y => (Z q t y).2) := h.snd
  exact ⟨fun i => (h₁ i).note z p, h₂.note z p⟩

end Inks
end Seat

namespace Tape
namespace Ink
variable {r : Tape I} (h : r.Ink w)
include h

theorem left : r.Inks w (fun q _ _ => r.left q) :=
  h.plusAmp.ofReal

theorem right : r.Inks w (fun q _ _ => r.right q) :=
  h.amp.mul (h.minusAmp.mul (World.Nice.const (2 : 𝓡)⁻¹)).ofReal

theorem writeZ : r.Inks w r.writeZ :=
  (h.left.weigh h.plus.z).add (h.right.weigh h.minus.z)

theorem writeM : r.Inks w r.writeM :=
  (h.left.mul h.plus.m).add (h.right.mul h.minus.m)

theorem writeF : r.Inks w r.writeF :=
  (h.left.mul h.plus.contour).add (h.right.mul h.minus.contour)

theorem pulseM [Params] : r.Inks w r.pulseM :=
  ((World.Nice.const ShearAmplifier.gain).mul
    (h.actuator.mul (World.Nice.const (2 : 𝓡)⁻¹))).ofReal.mul h.plus.m

end Ink
end Tape
end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
