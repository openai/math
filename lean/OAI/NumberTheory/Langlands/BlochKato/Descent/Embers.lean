module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower

/-!
# Lower-age approximation by strips sparkling with a thin strip
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Analysis.Langlands

open ArithmeticIntersections.Packet Filter TimeGroup Topology Square

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]

theorem embers {f : Age G} (c : f.Compact) {ε : ℝ} (pos : 0 < ε) :
    ∃ B : StripPack G, B.profile ≤ f.toProfile ∧
      f.toProfile.mass < B.profile.mass + ε ∧
      ∀ i, ∀ᶠ t in thin 1, Test f.toProfile t (B.strip i) := by
  let T (c : Cell G) (a : ℝ) := ∀ h : 0 < a, c.strip a ≤ f.toProfile ∧
    ∀ᶠ t in thin 1, Test f.toProfile t ⟨c,a,h⟩
  refine (StripPack.exists_lower_sum f.toProfile T ?ae pos).elim ?_
  swap
  rintro B ⟨d,m⟩
  · refine ⟨B, ?_, by linarith, fun i => (d i (B.strip i).pos).2⟩
    rw [B.profile_eq_sup]
    exact Finset.sup_le fun i _ => (d i (B.strip i).pos).1
  · have h := probes_active f
    unfold Probes at h
    filter_upwards [f.ae_cont,h] with z cont k
    intro a ha l
    rw [Age.toProfile_apply c] at l
    have lt := (lt_max_iff.mp l).resolve_right ha.asymm
    obtain ⟨v,n,t⟩ := Cell.eventually_near.mp (k a ha lt)
    refine ⟨_, inter_mem n (cont.eventually (lt_mem_nhds lt)), fun b sub _ =>
      ⟨?_, (t b fun _ h => (sub h).1).mono fun _ => (active_compact c).mp⟩⟩
    intro x
    rw [Cell.strip_apply, Age.toProfile_apply c]
    rw [Set.indicator]
    split_ifs with e
    · exact max_le_max (show a < f x from (sub (subset_closure e)).2).le le_rfl
    · exact le_max_right _ _

end Descent
end OAI.NumberTheory.Langlands.BlochKato
