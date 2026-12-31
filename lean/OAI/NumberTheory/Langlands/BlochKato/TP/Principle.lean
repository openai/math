module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.PowerPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.SensorPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Joint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Integer

/-!
# RAD interface

Default context: reduced measured budget B at entropy point E,
radial hypotheses `B.Radial E`. The interface parameter `[RadAPI]`
asserts the RAD principle (to be proved at closure).

* Power protection on positive bands for any sound shape,
  in the form `Budget.PowerPair` for strips.
* Sensor detection by high projection.
* Joint triangles are sound and commute with sensors.
* Packet orthogonality and quiet gap criterion.
* Inflation of integer shapes.

High lifting (`B.Luminous`, or even `B.Shimmers`) enters only for pulse
triangle commutation (also for external consequences of sensor pairing
such as the pulse length formula).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

namespace Budget

variable (B : Budget R U) (E : Point) [Module E.R R]

/-- Scalar interface. -/
structure Day [B.toSpectrum.Resonates E] : Prop where
  /-- Packet orthogonality, one cut. -/
  orth {x y : R} {p : U} {a : ℝ} (hx : x ∈ B.box p) (hy : B.Below a y) (h : x * y = 0)
      (t : ℝ) : B.cut t x * y = 0
  /-- A gap in an idempotent wide enough to detect that it's quiet. -/
  gap {e : B.Trunc} (he : IsIdempotentElem e) (ht : B.Tame e)
      {I : Band} (hi : I.Pos) (hu : I.hi ≤ 1) (hw : 2 * I.lo ≤ I.hi) :
    e ∈ B.quiet ↔ B.slice I e.val = 0
  quiet_pair : B.SensorPair E ⊥ B.quiet
  inflate {A : Shape B ℕ} {D : Band → U → ℝ → ℝ} (h : A.Integral E D) :
    A.Inflated E D

/-- Stamp interface. -/
structure Light (S : Type) [AddCommGroup S] [Lattice S] [Module ℝ S]
    [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
    [B.toSpectrum.Resonates E] : Prop where
  strip_pair {X : Shape B S} (h : X.Sound E) {I : Band} (hi : I.Pos)
      (a b : U) (s t : S) (n : ℕ) (hn : 0 < n) :
    B.PowerPair E I n hn (X.strip I a b s t)
      (X.strip (I.stretch n hn) a (n • b) s (n • t))
  sensor_pair {X : Shape B S} (h : X.Sound E) (a : U) (s : S) :
    B.SensorPair E (X.cone .high a s) (X.sensor a s)
  joint {X Y : Shape B (S × ℝ)} (hx : X.Sound E) (hy : Y.Sound E) : (X.joint Y).Sound E
  joint_pulse {X Y : Shape B (S × ℝ)} (hx : X.Sound E) (hy : Y.Sound E)
      (hs : B.Shimmers) (G : Type) [AddCommGroup G] [Finite G]
      (a : U) (b : S) (t : ℝ) :
    (X.joint Y).pulse G a (b,t) =
      tri (fun i => X.pulse G a (b,i)) (fun j => Y.pulse G a (b,j)) t

end Budget

class RadAPI : Prop where
  day {R U : Type} [CommRing R] [IsReduced R]
      [AddCommGroup U] [Lattice U] [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
      {B : Budget R U} {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
      (hr : B.Radial E) : B.Day E
  light {R U : Type} [CommRing R] [IsReduced R]
      [AddCommGroup U] [Lattice U] [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
      {B : Budget R U} {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
      (hr : B.Radial E) (S : Type) [AddCommGroup S] [Lattice S] [Module ℝ S]
      [IsOrderedAddMonoid S] [PosSMulMono ℝ S] : B.Light E S

variable [RadAPI] [IsReduced R]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

theorem Budget.Radial.day (hr : B.Radial E) : B.Day E :=
  RadAPI.day hr

theorem Budget.Radial.light (hr : B.Radial E) (S : Type) [AddCommGroup S] [Lattice S]
    [Module ℝ S] [IsOrderedAddMonoid S] [PosSMulMono ℝ S] :
    B.Light E S :=
  RadAPI.light hr S

end OAI.NumberTheory.Langlands.BlochKato.TP
