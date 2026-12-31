module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Eye
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SlotRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes.OwesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralObj.GreatestNeutral

/-!
# Existence of maximum observations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ}
variable {X : R.C} {S : Sb X}

/-- If observations approach V in rank from below, then V too is an observation. -/
theorem Obs.of_approx (hF : F ≤ k.focusing w 1)
    {V : Sb ((k.T w).obj ⊗ₒ X)} (hv : NeutralObj V.obj)
    (h : ∀ ε > (0 : ℝ), ∃ U, k.Obs F w S U ∧ U ≤ V ∧ R.rk V.obj - R.rk U.obj < ε) :
    k.Obs F w S V := by
  obtain ⟨_,ho,_⟩ := h 1 zero_lt_one
  refine ⟨ho.tape, ho.ambient, hv, fun ε he ↦ ?_⟩
  obtain ⟨U,hu,hl,hr⟩ := h (ε / 2) (half_pos he)
  have ht := (mass_norm_one hF).mul_const (R.rk V.obj - R.rk U.obj)
  rw [one_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hr), (aims_of_le hF).mass_pos,
    hu.owes _ (half_pos he)] with f ht hp ho
  refine (ho.enlarge hl).mono le_rfl ?_
  rw [hv.chi, hu.neutral.chi, ← mul_sub]
  have hs := mul_le_mul_of_nonneg_left ht hp.le
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne'] at hs
  linarith only [hs]

private theorem greatest [R.Ambient] (ht : (k.T w).Neutral)
    (hF : F ≤ k.focusing w 1) (hx : NeutralObj X) (S : Sb X) :
    IsGreatest {U | k.Obs F w S U} (k.eye F w S) := by
  obtain ⟨V,hv,hub,h⟩ := (ht.obj.tensor hx).upper {U | k.Obs F w S U}
    ⟨⊥, (Obs.bot ht hx).mono bot_le⟩
    (fun U hU V hV ↦ ⟨U ⊔ V, (Obs.sup hU hV).mono (sup_le le_rfl le_rfl),
      le_sup_left, le_sup_right⟩)
    (fun _ h ↦ Obs.neutral h)
  apply Classical.epsilon_spec
  refine ⟨V, Obs.of_approx hF hv (fun ε he ↦ ?_), hub⟩
  obtain ⟨U,hU,hr⟩ := h ε he
  exact ⟨U,hU,hub hU,hr⟩

theorem Good.eyeLaws [R.Ambient] [PenaltyAPI] [T2Space G] [SecondCountableTopology G]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ} (hk : k.Good s m)
    [F.NeBot] (hw : 0 < w) (hF : F ≤ k.focusing w 1) :
    k.EyeLaws F w :=
  let ht := hk.source.neutral hw.le
  ⟨ht, hk.source.mult_pos, greatest ht hF, fun hx S ↦
    (hk.penalty hw hF).bound (greatest ht hF hx S).1⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
