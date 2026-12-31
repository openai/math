module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
public import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.GridProfile

/-! A finite pack of elementary strips on disjoint cells. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

variable (G) in
structure StripPack where
  ι : Type
  [fintype : Fintype ι]
  strip : ι → Strip G
  disjoint : Pairwise fun i j ↦ Disjoint (strip i).cell.set (strip j).cell.set

attribute [instance] StripPack.fintype

theorem Strip.support_profile (s : Strip G) :
    Function.support s.profile = s.cell.set := by
  ext x
  by_cases h : x ∈ s.cell.set <;> simp [Strip.profile_apply, h, s.pos.ne']

namespace StripPack

variable (B : StripPack G)

/-- Pack profile. -/
def profile : Profile G := ∑ i, (B.strip i).profile

theorem profile_eq_sup :
    B.profile = Finset.univ.sup (fun i ↦ (B.strip i).profile) :=
  Profile.sum_eq_sup _ B.disjoint (fun _ ↦ (Strip.support_profile _).subset)

theorem profile_apply_of_mem {i : B.ι} {x} (hx : x ∈ (B.strip i).cell.set) :
    B.profile x = (B.strip i).age := by
  rw [profile, Profile.sum_apply_of_mem _ B.disjoint
    (fun _ ↦ (Strip.support_profile _).subset) hx, Strip.profile_apply, indicator_of_mem hx]

theorem profile_apply_of_notMem {x} (hx : ∀ i, x ∉ (B.strip i).cell.set) :
    B.profile x = 0 :=
  Profile.sum_apply_of_notMem _ (fun _ ↦ (Strip.support_profile _).subset) hx

theorem mass_profile : B.profile.mass = ∑ i, (B.strip i).mass :=
  Profile.mass_sum _ _

theorem moment_profile : B.profile.moment = ∑ i, (B.strip i).profile.moment :=
  let f : Profile G →+ ℝ := ⟨⟨Profile.moment, Profile.moment_zero⟩, Profile.moment_add⟩
  map_sum f _ _

theorem jordan_profile : B.profile.Jordan :=
  Profile.Jordan.sum (fun _ _ ↦ Strip.jordan_profile _)

theorem lowerSemicontinuous_profile : LowerSemicontinuous B.profile :=
  Profile.lowerSemicontinuous_sum _ (fun _ ↦ Strip.lowerSemicontinuous_profile _)

theorem profile_le {f : Profile G}
    (h : ∀ i, ∀ x ∈ (B.strip i).cell.set, (B.strip i).age ≤ f x) :
    B.profile ≤ f := by
  intro x
  by_cases hx : ∃ i, x ∈ (B.strip i).cell.set
  · obtain ⟨i, hi⟩ := hx
    rw [B.profile_apply_of_mem hi]
    exact h i x hi
  · rw [B.profile_apply_of_notMem (not_exists.mp hx)]
    exact f.nonneg_apply _

end StripPack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
