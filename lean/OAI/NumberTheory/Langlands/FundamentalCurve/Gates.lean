module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DeletionLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.UnaryRestrict

/-!
# Including gates on the requested word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StageData

open Set

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Shadow.Pool W}
  {d : Shadow.Model k P} {E : Nat.Primes → Type}

/-- Gates come from the complete stage (a door at each single-prime deletion).
The word carries their images as units. -/
def Armed (D : StageData E A d) (S : Retained) (w : Finset P.I) : Prop :=
  ∀ p ∉ S, ∃ x : (D.stage univ).Chart, Door (D := D) {p}ᶜ univ x ∧
    ∃ u : (D.stage S).Chartˣ, D.del (subset_univ S) x = u ∧
      u.val ∈ (D.stage S).word w ∧ u⁻¹.val ∈ (D.stage S).word w

variable {D : StageData E A d}

open Filter in
theorem Good.armed (h : D.Good) {R : G.Region} [(D.sc.restrict R).Gates d]
    (c : D.circles.Total R) {S : Retained} (fin : Sᶜ.Finite) :
    ∃ s, ∀ w, s ⊆ w → D.Armed S w := by
  classical
  refine (eventually_atTop (p := D.Armed S)).mp ?_
  unfold Armed
  apply (eventually_all_finite fin).mpr
  intro p hp
  have sub : S ⊆ {p}ᶜ := fun _ i e => hp ((mem_singleton_iff.mp e) ▸ i)
  obtain ⟨x,door⟩ := h.door (T := univ) (S := {p}ᶜ) c (by simp)
  obtain ⟨_,g,a⟩ := door.inv
  obtain ⟨u,e⟩ := h.isUnit ((D.del_read (subset_univ S) x).trans g) (a.mono sub)
  obtain ⟨w₁,h₁⟩ := Shadow.Stage.Chart.cover u.val
  obtain ⟨w₂,h₂⟩ := Shadow.Stage.Chart.cover u⁻¹.val
  exact ((eventually_ge_atTop w₁).and (eventually_ge_atTop w₂)).mono fun _ m =>
    ⟨x, door, u, e.symm, (D.stage S).word_mono m.1 h₁, (D.stage S).word_mono m.2 h₂⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StageData

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric]

theorem armed [HaveUnaryGates] (S : Cof) :
    ∃ s, ∀ w, s ⊆ w → T.right.Armed S.val w := by
  have : (T.right.sc.restrict T.low.finitePlaces).Gates B.model :=
    inferInstanceAs ((T.low.score.restrict T.low.finitePlaces).Gates B.model)
  exact Fabric.good.armed T.low.finite_total S.property

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
