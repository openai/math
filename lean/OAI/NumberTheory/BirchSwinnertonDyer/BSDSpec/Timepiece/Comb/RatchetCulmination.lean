module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombCulmination
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid.Verdict
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Draw
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Polished.Handoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Valve.Anchors

/-!
# Primitive phase and recovery: conclusion
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {l : C → ℝ}

private lemma promote (h : GoodLength l) :
    ∃ _ : Length C, len = l ∧ Length.Complete C := by
  let : Length C := .ofLen
    ⟨l, (h.faithful _).mpr, h.nonneg, h.iso, h.additive⟩
    (fun {_} => (h.faithful _).mp)
  refine ⟨inferInstance, rfl, .of_completeSpace ?_⟩
  intro X
  refine Metric.complete_of_cauchySeq_tendsto (fun s hs => ?_)
  obtain ⟨t, ht⟩ := h.complete s (fun ε he => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs ε he
    exact ⟨N, fun i j hi hj => hN i hi j hj⟩)
  exact ⟨t, Metric.tendsto_atTop.mpr ht⟩

open BSD.P3.Timepiece

section
variable [Length C] [Length.Complete C] {X : C}
variable {p : Nat.Primes} {G : Grid (End X)}

private theorem stageVerdict (G : Grid (End X)) (hk : ((p : ℕ) : End X) = 0) :
    Verdict len p G := by
  exact G.verdict p hk

variable (T : Tick (enamel p) len G)

omit [Length.Complete C] in
theorem Tick.tuning (hk : ((p : ℕ) : End X) = 0) :
    Nonempty (Tuning p T.base) := by
  exact T.hasTuning hk

private theorem polished (T : Polished p G) : T.Recovers := by
  exact T.handoff (fun V => V.anchors)

theorem Tick.recovery (pos : 0 < len X) (hk : ((p : ℕ) : End X) = 0)
    (c : Excellent len p T.base (phase p (depth p))) :
    T.Recovers :=
  polished ⟨T, pos, hk, stageVerdict G hk, c⟩

end

theorem conclusions (p : Nat.Primes) : Conclusions.{v,u} p (enamel p) := by
  intro C _ _ l hl X ne hk
  obtain ⟨_, rfl, _⟩ := promote hl
  have pos : 0 < len X :=
    (hl.nonneg X).lt_of_ne (Ne.symm (mt (hl.faithful _).mp ne))
  refine ⟨inferInstance, fun G => ⟨stageVerdict G hk, fun T => ?_⟩⟩
  exact ⟨T.base, T.isBase, T.tuning hk, fun _ h hc => T.recovery pos hk (h.pure _ hc)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
