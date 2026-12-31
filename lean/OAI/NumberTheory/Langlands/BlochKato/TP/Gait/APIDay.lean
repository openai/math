module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sunlight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Folio

/-!
# Hyper fees for presenting a sun

Unlike a regular Page, our sun grows specifically through ∞.
In AV we use the Wing pairing at a square whose base is the ordinary
desk twist *minus* stamps through depth reach (finite) and u at ∞;
its left corner has raised back the ∞ fee, and its top is the
width-u sun.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Filter Scale Studio

def reachN (n : ℕ) : ℕ := (n+1)^30

def reach (I : Batch) : HB I := hrate I fun n => reachN n

def isDeep (k : ℕ → ℕ) : Prop :=
  ∀ᶠ n in uf.f, (reachN n : ℝ) ≤ days (k n)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

local notation "∞ₚ" => Place.infinite (K := ℚ) default

variable (K) in
def Glow {I : Batch} (u : HB I) : HP I K :=
  HP.tag (fun _ _ => ∞ₚ) u

namespace Desk

variable (d : Desk K) {I : Batch}

def Gleam (u : HB I) : HP I K :=
  HP.tag (fun _ _ => firstPlace d.S) u

def Sky (x : ℕ) (u : HB I) : HD I K :=
  d.start I x + mark x (d.Gleam u)

variable (I) in
def Hill (x : ℕ) : HD I K :=
  d.base I - mark x (HP.stamp (window d.S) (reach I))

def Valley (x : ℕ) (u : HB I) : HD I K :=
  d.Hill I x - mark x (Glow K u)

end Desk

-- At finite levels in AV, also use the reduced modulus.
instance dgNeZero (n : ℕ) : NeZero (dg n) := ⟨(dg_pos n).ne'⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
