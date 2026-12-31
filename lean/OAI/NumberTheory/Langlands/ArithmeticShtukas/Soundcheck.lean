module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film

/-! Accessibility from regular generic paths. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]

/-- Lamps on paths: through realization in each window as a lattice
ending at the base at time 0. -/
def lamp {A : FB C} (x : Sb (gen C A)) (d : ℝ) : BL A :=
  BL.ofSb (genRed d x)

/-- A sample of stills for interpolation. -/
structure Soundcheck (p : ℕ) [Fact p.Prime] (S : WireSys N)
    (F : TFun N (FB C)) extends Mixer p C where
  I : Type
  z : I → K p
  still : I → Still S F

namespace Soundcheck

variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime] {X : N}
  (s : Soundcheck p S F)

def volume (i : s.I) := v (s.z i)

structure Valid : Prop extends s.toMixer.Valid where
  good (i : s.I) : Good (s.z i)
  peak (b : ℝ) : ∃ i, b < s.volume i
  law {X : N} (i j : s.I) (d : ℝ) (t : PPTrial S.pred ℝ X) :
    rk ((s.still i).trial (s.volume i) d t) / s.volume i =
      rk ((s.still j).trial (s.volume j) d t) / s.volume j

/-- The path correctly records a cut. -/
structure Plays (x : S.pred X) (y : K p → Sb (gen C (F X))) : Prop where
  sample (i : s.I) : y (s.z i) = (s.still i).genCut x
  mood (d : ℝ) : 0 ≤ d → s.toMixer.Mood (fun z => lamp (y z) (d * v z))

/-- Accessibility. -/
def Has (x : S.pred X) := ∃ y, s.Plays x y

/-- Successful interpolation. -/
def Shows (f : Film p S F) : Prop :=
  ∀ {X} (x : S.pred X), s.Plays x (fun z => f.genCut z x)

end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
