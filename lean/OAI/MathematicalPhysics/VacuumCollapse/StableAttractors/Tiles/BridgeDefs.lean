module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthTilesPaths
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.Node

/-!
# An infinitesimal test for the Tiles ray hypotheses

This criterion lets `Bridge` establish most of the Tiles hypotheses
(the `Frame.Good` part) from smooth enough inputs, leaving just the
pricing along paths to be checked separately. Covers both signs from
data on just the future sheet via momentum-flip symmetry.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false

open Fourth.Ultra
open scoped Real Matrix Matrix.Norms.Elementwise

/-- Small exponent sufficient for ray analysis (flow estimates). -/
def light : ℝ := 1e-12

variable {ι : Type} [Fintype ι]

def Legal (k : ℝ) (s : Setup ι) (x : Scan.Node) : Prop :=
  GoodAt k s x.t x.z

/-- A spacetime buffer around the zone, so as to have control
in gaps between the two endpoints of an allowed jump. -/
def Buffer (k : ℝ) (s : Setup ι) (p : X 4) : Prop :=
  ∃ y : Scan.Node, Legal k s y ∧ dist p y.pt ≤ k ^ (-2 : ℝ)

/-- Future sheet velocity. -/
def speed (s : Setup ι) (x : Scan.Node) : Scan.Node :=
  (1, Ray.hamil (Wave.ham (eqn s).prin true x.t) x.z)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def along (s : Setup ι) (x : Scan.Node) (F : Scan.Node → E) : E :=
  fderiv ℝ F x (speed s x)

/-- Dilation of a tangent vector: scale its momentum components. -/
def rz (r : ℝ) (v : Scan.Node) : Scan.Node :=
  v.dil r

/-- Derivative cost in frequency-adapted coordinates. -/
def Lips (k : Scale) (s : ℋ (Setup ι)) (F : ℋ (Scan.Node → E)) : Prop :=
  ∀ x : ℋ Scan.Node, Ev x.ok → Ev (Buffer k.val s x.pt) →
    Ev (DifferentiableAt ℝ F x) ∧
    ∀ v : ℋ Scan.Node, Ev (‖v‖ ≤ 1) →
      k.Bd 0.1 (fderiv ℝ F x (rz x.freq v))

/-- Future frame. -/
structure Heart (ι : Type) where
  form : Block → Scan.Node → Matrix ι ι ℝ
  pot : Block → Scan.Node → ℝ

def Heart.q (F : Heart ι) (b : Block) (x : Scan.Node) (u : ι → ℝ) : ℝ :=
  u ⬝ᵥ (F.form b x *ᵥ u)

/-- Infinitesimal variation bound along a transported vector. -/
def Drift [DecidableEq ι] (k : ℝ) (s : Setup ι) (F : Heart ι) (b : Block)
    (x : Scan.Node) (u : ι → ℝ) : Prop :=
  u ⬝ᵥ (along s x (F.form b) *ᵥ u) +
      2 * (u ⬝ᵥ (F.form b x *ᵥ (Wave.bmat (eqn s) true x.t x.z *ᵥ u))) ≤
    2 * along s x (F.pot b) * F.q b x u +
      k ^ (0.2 : ℝ) * (∑ j, if b < j then F.q j x u else 0) +
      k ^ (-2000 : ℝ) * (u ⬝ᵥ u)

/-- Related by jumping-ray paths, through times of order log k. -/
structure Leads (k : Scale) (s : ℋ (Setup ι)) (x y : ℋ Scan.Node) : Prop where
  left : Ev (Legal k.val s x)
  right : Ev (Legal k.val s y)
  reach : Ev (Reach k.val s true x y)
  forward : Ev (x.t ≤ y.t)
  dur : ∃ W : ℝ, Ev (y.t - x.t ≤ W * Real.log k.val)

/-- Infinitesimal hypotheses. No pricing along paths yet. -/
structure HeartOk [DecidableEq ι] (k : Scale) (s : ℋ (Setup ι)) (F : ℋ (Heart ι)) : Prop where
  form (b : Block) : Lips k s (F.form b)
  pot (b : Block) : Lips k s (F.pot b)
  size (x : ℋ Scan.Node) (b : Block) : Ev (Legal k.val s x) →
    Ev (‖F.form b x‖ ≤ k.val ∧ (F.form b x).transpose = F.form b x)
  pos (x : ℋ Scan.Node) (u : ℋ (ι → ℝ)) (b : Block) : Ev (Legal k.val s x) →
    Ev (0 ≤ F.q b x u)
  cover (x : ℋ Scan.Node) (u : ℋ (ι → ℝ)) : Ev (Legal k.val s x) →
    Ev (u ⬝ᵥ u ≤ k.val * ∑ b, F.q b x u)
  drift (x : ℋ Scan.Node) (u : ℋ (ι → ℝ)) (b : Block) : Ev (Legal k.val s x) →
    Ev (Drift k.val s F b x u)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
