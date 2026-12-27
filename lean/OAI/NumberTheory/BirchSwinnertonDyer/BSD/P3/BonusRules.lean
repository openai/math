module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Delta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic

/-!
Phase propagation rules on compact edges. The `SideF` convention on an i/j
edge is incoming pin on j and guard pin on i; `Bonus.side` consequently
uses the reversed edge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
open P2 SharedCat

def phaseBonus (p : Nat.Primes) : Bonus (RefinedPole p) Seam where
  covers x y s := x.away = 0 ∧ y.away = 0 ∧ TriangleF x.here y.here s
  side s x y := x.away = 0 ∧ y.away = 0 ∧ SideF (rev s) x.here y.here

variable {p : Nat.Primes} {I : Type*} {i j : I}
variable {f g : Cut (Duration p)} {s : Cut Seam}

private def durCut (f : Cut (Duration p)) : Cut (RefinedPole p) :=
  ⟨RefinedPole.ofDuration f.val, map_nonneg _ f.property⟩

theorem TriangleF.rule (h : TriangleF f.val g.val s.val)
    (hij : i ≠ j) (hs : s.val.Compact) :
    (phaseBonus p).Rule (durationPin i f) (durationPin j g) (seamCut i j s) :=
  Or.inr (.covers hij (p := durCut f) (q := durCut g) hs ⟨rfl,rfl,h⟩)

theorem SideF.rule (h : SideF s.val f.val g.val)
    (hij : i ≠ j) (hs : s.val.Compact) :
    (phaseBonus p).Rule (seamCut i j s) (durationPin j f) (durationPin i g) := by
  rw [← seamCut_rev]
  refine Or.inr (.side hij.symm (p := durCut f) (q := durCut g) hs.transpose ⟨rfl,rfl,?_⟩)
  change SideF (rev (rev s.val)) f.val g.val
  simpa using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
