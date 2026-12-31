module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.Digit.Moves
public import OAI.NumberTheory.Langlands.Digit.Row
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.LMS.Convolution

/-!
# A positive digit model, before rebasing

Paper 1 realization T. This is an abstraction of the readings
(as yet only for positive depth) in the raw LMS. The criterion
below starts joint Jensen tests there for translated digit settings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit BLine Jensen

variable {C : Ac.{0}} [Tensor C] [Rows C]

structure PosModel (p : Nat.Primes) (T : LMS C) where
  row : ALab finiteKit → Row C
  read (D : ALab finiteKit) : DShell p D → T (row D)

namespace PosModel

variable {p : Nat.Primes} {T : LMS C}

local notation "Gr" => Tilt p (Cp p)

def Positive {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] (U : DShell p D) : Prop :=
  IsShell U ∧ ∀ u ∈ slit p, U u ≤ std p _

structure Valid (M : PosModel p T) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  dist_sq (D : ALab finiteKit) [PPower p D] {U V} :
    Positive U → Positive V →
    dist (M.read D U) (M.read D V)^2 = w * (physical p D).dSq U V
  zero (D : ALab finiteKit) [PPower p D] :
    M.read D (physical p D).std = 0
  rank (D : ALab finiteKit) [PPower p D] {U} :
    Positive U → rk (M.read D U) = 0
  direct (D E : ALab finiteKit) [PPower p D] [PPower p E] :
    ∃ e : (M.row D * M.row E).Iso (M.row (D.prod E)), ∀ U V, Positive U → Positive V →
      M.read (D.prod E) (Digit.direct U V) = T.act e (T.mul (M.read D U) (M.read E V))

/-- A family of measurement rows. -/
structure SensorRow (D : ALab finiteKit) (S : Study Gr) (U : Set (BLine Gr)) where
  k : ℕ
  f : Gr → DA p D →ₗ[AinfC p] DA p (ZMod (p.val^k))
  reg (x) : S.MRegOn U (fun z => f z x)
  depth : ℝ → ℝ
  nonneg (t) : 0 ≤ depth t
  lip : ∃ L, LipschitzWith L depth
  support : ∃ s, IsCompact s ∧ s ⊆ Set.Ioo (-logP p) 0 ∧ Function.support depth ⊆ s

def SensorRow.atPoint {D S U} (r : SensorRow (p := p) D S U) (z : Gr) :
    Digit.Row p D := ⟨r.k,r.f z,r.depth⟩

def signal {D S U} (rs : List (SensorRow (p := p) D S U)) (z : Gr) : DShell p D :=
  rows (rs.map (·.atPoint z))

/-- It suffices to give marks for analytic packets with z-independent cost and norm. -/
def Renders (M : PosModel p T) (S : Study Gr) (U : Set (BLine Gr)) (g : Rack.Gens T Gr) :
    Prop :=
  ∀ (D : ALab finiteKit) [PPower p D] (rs : List (SensorRow D S U)),
    (∃ c, ∀ z, (physical p D).cost (signal rs z) = c) →
    (∃ d, ∀ z, (physical p D).dSq (signal rs z) (physical p D).std = d) →
      MarkOn T U g (fun z => M.read D (signal rs z))

end PosModel

/-- Interface for graph/heat theorem. -/
class PosMotionAPI : Prop where
  mark {p : Nat.Primes} {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C} (hT : T.Convolution)
    {M : PosModel p T} {w} (hM : M.Valid w)
    {S : Study (Tilt p (Cp p))} {V} (hV : IsOpen V) (hS : V ⊆ S.region)
    {g} (hg : On T V g) (hr : M.Renders S V g)
    (D : ALab finiteKit) [PPower p D] {U h k}
    (hU : ShowsOn S V U h k)
    (hc : HarmOn V (fun z => (physical p D).cost (U z)))
    (hh : h ≤ 0) (hk : 0 ≤ k) (t : ℝ) (ht : k - 2*h < t) :
    MarkOn T V g (fun z => M.read D (delta t (U z)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
