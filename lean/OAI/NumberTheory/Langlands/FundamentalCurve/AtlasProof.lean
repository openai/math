module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simultaneous
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelRestore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CoverTowerProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC

/-!
# Simultaneous marking of an amplified tape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections


open Tower Jet Transverse Qualify TopologicalSpace Filter Cardinal

private theorem mk_lie_le (K : Type) [Group K] [TopologicalSpace K]
    [SecondCountableTopology K] : #(LieQuotient K) ≤ 𝔠 := by
  let F (q : LieQuotient K) : Set (countableBasis K) :=
    {U | U.val ⊆ (q.kernel : Set K)ᶜ}
  have le_ker (q r) (e : F q = F r) : r.kernel ≤ q.kernel := by
    intro x hx
    by_contra h
    obtain ⟨U,hu,hx',hh⟩ :=
      (isBasis_countableBasis K).exists_subset_of_mem_open h q.isClosed_kernel.isOpen_compl
    have hq : (⟨U,hu⟩ : countableBasis K) ∈ F q := hh
    rw [e] at hq
    change U ⊆ _ at hq
    exact hq hx' hx
  refine (mk_le_of_injective (f := F) fun q r h =>
    LieQuotient.ext (le_antisymm (le_ker _ _ h.symm) (le_ker _ _ h))).trans ?_
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left (by norm_num) mk_le_aleph0

variable [RealizeAPI] [HaveSC] [WitnessAPI] [BaseStrongAPI] [BaseTailsAPI]
variable [LieQuotientSeparationAPI] [LevelCoverAPI] [TowerCompletionAPI]
variable [SetupAPI] [MotionAPI] [CoreAPI] [Arith.HaveTiltTrick]


theorem haveSimultaneous : HaveSimultaneous where
  amplify {B} _ T _ {L} t ht hf hu := by
    obtain ⟨C,cn,cr,hf',F,_,_,hv,h⟩ := RealizeAPI.simultaneous B T.cover_via_witness
      ht hf (hu ▸ univ_mem)
    have hu' : (t.amplify C).uses = Set.univ := hu
    have all : ∀ᶠ l in F, ∀ q : LieQuotient T.K, (l.post q.proj).Phase (T.motion q) := by
      refine (eventually_cardinal_forall
        (Order.lt_succ_of_le (mk_lie_le T.K))).mpr (fun q => ?_)
      filter_upwards [h q.proj q.proj_surjective (T.isLevel q).cover
        (T.complete.quotient q).comp_le] with l hl
      obtain ⟨m, _, hp, hm⟩ := hl
      exact phase_of_le (T.isLevel q) hp hf' (hu'.symm ▸ Set.subset_univ _) hm
    obtain ⟨l,hl,hs⟩ := (hv.and all).exists
    exact ⟨C,cn,cr,l,hu',(hs ⊥).tape,hf',hl,hs⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
