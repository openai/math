module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Packet
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seed
import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeedGrow
import OAI.ArithmeticGeometry.Langlands.Script.Generic.PadSquare
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Packet display and fan
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code Filter
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable {C : Ac.{0}} [Scalar C] [Abel C] [Measured C] {Y : C}
variable {I T : Type} [Fintype I]
variable {A : Demand d Y I T} {l : Ultrafilter (Param d)} {P : Packet A l}

abbrev Packet.W (P : Packet A l) := ss d P.m

abbrev Packet.pick (P : Packet A l) (c : Param d) (i : I) : Mor P.O Y :=
  P.p c ≫ₐ proj Y i

/-- Display of packet on supported coefficients; Künneth decomposition. -/
structure Plan (P : Packet A l) where
  K : Type
  [fin : Fintype K]
  a : I → K → Mor P.O Y
  support : ∀ i k, (a i k).range ≤ A.support i
  f : K → Param d → K0
  eval : ∀ c i, ∑ k, f k c • a i k = P.pick c i
  seed : Seed P.W
  fan : Fan P.W f seed.f

attribute [instance] Plan.fin

abbrev Plan.J (p : Plan P) := p.seed.J

theorem Packet.exists_plan [TorsionLaws] [Division.Laws] (P : Packet A l) :
    Nonempty (Plan P) := by
  have w : P.W.Nonneg := ss_nonneg _
  obtain ⟨seed⟩ := seed_exists _ w
  obtain ⟨V,hV,_,hp⟩ := P.based.small
  obtain ⟨q,-⟩ := Puncture.select (V := V) (fun _ => True)
    (fun _ _ h => funext fun _ => h _ trivial)
  obtain ⟨fan⟩ := exists_fan w (fun k => hV (q.L k).property) seed.mem
  refine ⟨⟨q.s, fun i k => P.pick k.val i, ?_, _, ?_, seed, fan⟩⟩
  · intro i k
    rw [Packet.pick, Mor.range_seq, Mor.push_le_iff]
    exact (P.sol _).trans (A.carried ..)
  · intro c i
    rw [Packet.pick, ← hp.interpolate q c, Mor.sum_seq]
    simp only [Scalar.smul_seq, Packet.pick]

end OAI.ArithmeticGeometry.Langlands.Script.Generic
