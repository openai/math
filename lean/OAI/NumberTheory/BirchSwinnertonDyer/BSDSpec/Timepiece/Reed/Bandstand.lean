module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Bank
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.ProjectAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tuned.RotorAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Primary

/-!
# All markers play
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat FM Jump
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {p : Nat.Primes} {X : C}
  {M : Type} {τ : Tuning} {L : Levels} {W : Windows p (len : C → ℝ) L}
  [Length.Complete C] {S : Stack (Cp p) M W} {i : L.Index} {A : Actor p (W.V i)}

namespace Bank

/-- Play the standard family. -/
lemma plays (B : Bank S) (h : Tuned τ S) (i : L.Index) :
    ∃ A, PlaysBank B i A := by
  obtain ⟨c⟩ := h.companion B.atMark B.injective B.width i
  have g := c.performs
  refine ⟨c.primary,⟨g.vanishes,g.depth,g.return_depth⟩,?_⟩
  rintro _ ⟨m,rfl⟩ r
  refine ⟨_,_,?_,g.sharp ⟨m,r⟩⟩
  exact ⟨B.width m,rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

/-- If we have standard markers, we can play any. -/
lemma song (B : Bank S) (h : Tuned τ S) (i : L.Index) : Song S.keys i := by
  obtain ⟨A,ha⟩ := B.plays h i
  refine ⟨A,ha.1,fun μ => ?_⟩
  by_cases hm : μ ∈ Set.range B.atMark
  · exact ha.2 μ hm
  refine blow h μ (fun r => Sings.centered h.laws.elementary B.wide ha.1 ha.2
    (h.laws.sound i μ r)) ?_
  intro r d hd q
  obtain ⟨B',mem,sub⟩ := B.replace hm hd q
  obtain ⟨A',ha'⟩ := B'.plays q.tuned i
  exact ⟨A',ha'.2 μ mem,B.links ha q sub ha'⟩

end Bank

/-- Last, amplification and gluing. -/
theorem Tuned.song (h : Tuned τ S) (w : Wide S.width Set.univ)
    (i : L.Index) : Song S.keys i := by
  refine mix w fun E he => ?_
  obtain ⟨S',h',⟨m,hm,hw⟩,ok⟩ := h.amplify E he
  obtain ⟨A,g,s⟩ := Bank.song ⟨m,hm,fun _ => (hw _).2⟩ h' i
  exact ⟨A,g,fun μ a => Sings.of_eq (ok μ a).1 ((ok μ a).2 i) (s μ)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
