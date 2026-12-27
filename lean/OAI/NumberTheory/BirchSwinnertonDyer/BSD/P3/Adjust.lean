module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TranslationStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Action

/-!
# Adjustment to a common residue coordinate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open CategoryTheory Limits MeasureTheory Filter Set
open SharedCat SharedCat.QSlot P2 Common.Hodge

variable {p : Nat.Primes}

namespace Phase

theorem exists_adjust (q : Phase p) :
    ∃ g : Gp p, (ratPlace p).loc g = q.place.transport⁻¹ * q.rep.g := by
  apply (ratPlace p).mem_decomp_iff.mpr
  intro x
  have ea := place_abs (p := p) ⟨0, q.place.transport⟩ (q.rep.g x)
  have eb := place_abs (p := p) q.rep (q.rep.g x)
  rw [PhasePlace.place_transport] at ea
  rw [of_rep, show q.rep.g⁻¹ (q.rep.g x) = x from AlgEquiv.symm_apply_apply _ _] at eb
  exact ea.symm.trans eb

def adjust (q : Phase p) : Gp p := q.exists_adjust.choose

theorem loc_adjust (q : Phase p) :
    (ratPlace p).loc q.adjust = q.place.transport⁻¹ * q.rep.g :=
  q.exists_adjust.choose_spec

@[fun_prop] theorem measurable_adjust : Measurable (adjust (p := p)) := by
  apply (ratPlace p).isClosedEmbedding_loc.measurableEmbedding.measurable_comp_iff.mp
  simpa only [Function.comp_def, loc_adjust] using!
    (PhasePlace.continuous_transport.measurable.comp measurable_place).inv.mul
      (TimeType.continuous_g.measurable.comp (measurable_rep (p := p)))

theorem adjust_readRep (q : Phase p) (a : Qbar) :
    q.adjust • q.readRep a = q.place.read a := by
  rw [readRep_apply, Cp.smul_algebraMap, PhasePlace.read_apply]
  have e := (Place.finite (ratPlace p)).loc_apply q.adjust (q.rep.g⁻¹ a)
  congr 1
  refine e.symm.trans (congrArg (ratPlace p).prolong ?_)
  rw [loc_adjust, AlgEquiv.mul_apply]
  simp



end Phase

open Topology

theorem exists_simple_near {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β] [CompactSpace β] [Nonempty β]
    {g : α → β} (hg : Measurable g) (R : β → β → Prop)
    (hR : ∀ b, ∀ᶠ b' in 𝓝 b, R b b') :
    ∃ s : SimpleFunc α β, ∀ x, R (s x) (g x) := by
  classical
  let V b := interior {b' | R b b'}
  obtain ⟨B, -, hB⟩ := isCompact_univ.elim_nhds_subcover V
    (fun b _ => interior_mem_nhds.mpr (hR b))
  suffices ∀ C : Finset β, ∃ s : SimpleFunc α β, ∀ x, (∃ b ∈ C, g x ∈ V b) → R (s x) (g x) by
    obtain ⟨s, hs⟩ := this B
    exact ⟨s, fun x => hs x (by simpa using hB (mem_univ (g x)))⟩
  intro C
  induction C using Finset.induction_on with
  | empty => exact ⟨SimpleFunc.const _ (Classical.ofNonempty), by simp⟩
  | @insert b C h ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨SimpleFunc.piecewise (g ⁻¹' V b) (hg isOpen_interior.measurableSet)
      (SimpleFunc.const _ b) s, ?_⟩
    rintro x ⟨u, hu, hx⟩
    by_cases hb : g x ∈ V b
    · simpa [hb] using interior_subset hb
    · have : u ≠ b := by rintro rfl; contradiction
      simpa [hb] using hs x ⟨u, by simpa [this] using hu, hx⟩

variable {n : ℕ}

theorem WInt.exists_simple_smul [ContinuousSMul (Gp p) (AInf p)]
    {α : Type*} [MeasurableSpace α] {g : α → Gp p} (hg : Measurable g)
    (k : ℕ) (b : SimpleFunc α (WInt p n)) :
    ∃ c : SimpleFunc α (WInt p n), ∀ q, WInt.z p n ^ k ∣ g q • b q - c q := by
  obtain ⟨s, hs⟩ := exists_simple_near hg
    (fun u v => ∀ x ∈ range b, WInt.z p n ^ k ∣ v • x - u • x)
    (fun u => (eventually_all_finite b.finite_range).mpr fun _ _ => WInt.eventually_z_pow_dvd ..)
  exact ⟨(s.pair b).map (fun x => x.1 • x.2), fun q => hs q _ (mem_range_self _)⟩

namespace PhaseActions

variable {I : Type} {S C : Type*} [Category* C] [Preadditive C] [HasCokernels C]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable {X : Twist I (RefinedPole p) S ⥤ C}

/-- Formula in terms of placewise actions on a slot killed by exponent `k`. -/
def Rephased (A : PhaseActions p n X)
    (W : (i : I) → WindowActions p (TowerEnd X [window p i 1])) : Prop :=
  ∀ (i : I) (qs) (l : Live X [expPin p i 1] qs)
    (k : ℕ) (_ : Killed (QSlot X qs) (expPin p i k))
    (b : SimpleFunc (Phase p) (WInt p n)) (x : AInf p) (s : Set (Phase p)),
    (∀ᵐ q, q ∈ s → WInt.z p n ^ k ∣ q.adjust • b q - WInt.map p n x) →
    TowerEnd.slot qs l (A.act i b) * TowerEnd.slot qs l (A.event i s) =
      TowerEnd.slot qs (live_expPin_iff.mp l) ((W i).t x) * TowerEnd.slot qs l (A.event i s)

end PhaseActions

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
