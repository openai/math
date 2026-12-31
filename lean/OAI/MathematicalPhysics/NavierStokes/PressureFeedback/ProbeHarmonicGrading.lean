module

public import OAI.Analysis.AsymptoticField.FrequencyDefs
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Stock
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscBasic


open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback

namespace Asymptotic
variable [Scale]

namespace Prism
open Finset PressureFeedback NonlinearStack SymbolAlgebra

/-- Col function with period one and spectral support in the signed
version of a (standard) finite set. -/
structure Spectral (s : Finset ℕ) (f : 𝓡 → 𝓒) : Prop where
  band : StdBand f
  off (m : ℤ) : m.natAbs ∉ s → pcf 1 f m = 0

/-- The real-valued version. -/
abbrev Spectrum (s : Finset ℕ) (f : 𝓡 → 𝓡) :=
  Spectral s (fun x => (f x : 𝓒))

/-- Frequencies allowed in degree `n`. -/
def diamond (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun k => n % 2 = k % 2)

variable {I : Type} [Fintype I] [DecidableEq I] {w : World I} (k : I)

/-- Restrict along probe direction. -/
def line (p : Pt I) (f : w.Sym) (a : 𝓡) : 𝓡 :=
  f (w.here (p + a • ea k))

/-- Symbol of finite spectral support in the given probe. -/
def Tint (s : Finset ℕ) (f : w.Sym) : Prop :=
  ∀ p ∈ w.S, Spectrum s (line k p f)

end Prism
open Prism

/-- Disc family, graded in one angle. First argument: disc parameter. -/
structure Prism (f : 𝓡 → 𝓡 → 𝓡) : Prop where
  disc (x) : Disc (fun z => f z x)
  coeff (n) : Spectrum (diamond n) (fun x => dcoeff (fun z => f z x) n)

end Asymptotic

namespace NonlinearStack.World
open Analysis.AsymptoticField SymbolAlgebra

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable (w : World I) (k : I)

/-- Closed span of finite spectra. -/
def Safe (f : w.Sym) : Prop :=
  f ∈ closure {g | ∃ s, Asymptotic.Prism.Tint k s g}

/-- Probe grading in symbol world, through component `k` of angle. -/
structure PrismGood (f : 𝓡 → w.Sym) : Prop where
  disc : Disc f
  along : ∀ t ∈ w.U, ∀ x ∈ w.W, ∀ θ : I → 𝓡,
    Asymptotic.Prism (fun z ξ => f z (w.here (t, x, θ + Pi.single k ξ)))

def prism : Mark w.Sym := ⟨w.PrismGood k⟩

end NonlinearStack.World
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
