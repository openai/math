module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.RealizationTheory
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Fold
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Bill
import OAI.NumberTheory.Langlands.BLine.DiskBasic

/-!
# Input criteria for :T:Jensen.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Filter Topology BLine

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable [IsAlgClosed (Tilt p (Cp p))]
open Study

variable (p)

theorem theory_of [Digit.API] : Theory p := by
  constructor
  · intro S V D _ _ _ U w hw e h hc
    exact ⟨((h.plain hw).shows hw).showsOn.presented, hc⟩
  · intro S V hv s D _ _ _ hr U w hw e h c hc ht hf
    have f : Fold s S V U w e :=
      ⟨hr, hw, h.mono fun i hi ↦ hi.plain (mul_nonneg (Nat.cast_nonneg _) hw)⟩
    exact ⟨f.shows, f.harm hv hc ht, hf⟩
  · intro V hv s D _ _ _ hr U w hw c h hc hp
    have wi (i : ℕ) : 0 ≤ s.n i * w := mul_nonneg (Nat.cast_nonneg _) hw
    have f : Fold s (line K) V U w .left :=
      ⟨hr, hw, h.mono fun i hi ↦ hi.plain (wi i)⟩
    refine ⟨f.shows, f.harm_const hv hc, fun z hz ↦ ?_⟩
    filter_upwards [hp z hz, buds_closed (hv.mem_nhds hz)] with d t hsub
    have hd := hsub d.g_mem_closed
    intro ε hε
    filter_upwards [h, (t hd).eventually_lt_const hε] with i hi ht
    exact (((bill_limit hv (wi i) hi d hd z hz).2.div_const _).eventually_lt_const ht).mono
      (fun _ h ↦ h.le)
  · intro _ _ _ _ _ _ a
    exact a.finite
  · intro V hv D _ _ _ U w hw c h
    exact bill_limit hv hw h
