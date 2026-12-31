module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.MBasic
import OAI.Topology.Langlands.LatticeFiniteLimit

/-!
# Match: test generation by finite subfamilies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter _root_.Topology

namespace Cartridge

open Topology.Langlands

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {C : Cartridge μ L} {u : Ultrafilter ℕ} {F E : GField}
variable {w : ℝ} {a : μ → ℝ} {c : ℝ} {d : Dial μ}

variable {p : Pin} {ι : Type*}

lemma pack_levels (C : Cartridge μ L) (u : Ultrafilter ℕ) (p : Pin)
    (a : μ → ℝ) (d : ι → Dial μ) (t : ι → ℝ) (s : Finset ι) :
    ∃ e : Dial μ, (C.eval e).ge 0 = (s.inf fun i => (C.eval (d i)).ge (t i)) ∧
      ∀ F, e.lit u F p a 0 =
        deck u F p a ⊓ (s.inf fun i => (d i).lit u F p a (t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨.const 0,by simp,fun _ => by simp [Dial.lit_const]⟩
  | @insert i s _ ih =>
    obtain ⟨e,h,h'⟩ := ih
    refine ⟨(d i).stack (t i) e 0,?_,fun F => ?_⟩
    · rw [ge_stack,h,Finset.inf_insert]
    · rw [Dial.lit_stack,h',Finset.inf_insert,inf_left_comm]

open scoped RankMetric

variable [Finite μ] [BookAPI]

/-- Matching for an arbitrary family of dial tests, certified by
arbitrarily good finite subfamilies. -/
theorem match_tests (C : Cartridge μ L) (d : ι → Dial μ) (t : ι → ℝ)
    {X : GField → Word μ u}
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (hl : ∀ᶠ F in atTop, Legal (X F))
    (hx : ∀ᶠ F in atTop, X F ≤ deck u F p a)
    (h : ∀ i, ∀ᶠ F in atTop, X F ≤ (d i).lit u F p a (t i))
    (hfin : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ι, ∀ᶠ F in atTop,
      gapW F (deck u F p a ⊓ (s.inf fun i => (d i).lit u F p a (t i))) (X F) ≤ ε) :
    C.Match u p a c (⨅ i, (C.eval (d i)).ge (t i)) X where
  legal := hl
  approx ε hε := by
    classical
    let := Ranked.metricSpace L
    obtain ⟨s,hs⟩ := hfin (ε / (c+1)) (by positivity)
    let T i := (C.eval (d i)).ge (t i)
    obtain ⟨r,hr,hsub⟩ := (((Metric.tendsto_nhds.mp (tendsto_finset_inf T)) ε hε).and
      (eventually_ge_atTop s)).exists
    obtain ⟨g, -, hg⟩ := pack_levels C u p a d t s
    obtain ⟨e,he,he'⟩ := pack_levels C u p a d t r
    refine ⟨e,0,by rw [he, rdist_comm]; exact hr.le, ?_⟩
    filter_upwards [hl,hx,hs,(eventually_all_finset r).mpr fun i _ => h i] with F hL hd hs hi
    rw [← hg] at hs
    have h₁ : X F ≤ e.lit u F p a 0 := by
      rw [he']
      exact le_inf hd (Finset.le_inf hi)
    have h₂ : e.lit u F p a 0 ≤ g.lit u F p a 0 := by
      rw [he',hg]
      exact inf_le_inf le_rfl (Finset.inf_mono hsub)
    have h₃ := (gapW_mono hu F (Dial.legal_lit hu) (Dial.legal_lit hu) hL h₂).trans hs
    rw [distW,gapW_of_le F h₁,zero_add]
    refine (mul_le_mul_of_nonneg_left h₃ hc).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

end Cartridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
