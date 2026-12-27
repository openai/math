module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Runoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Potential

/-!
# Trace of dry pull is dry pull along the sum of points

Using a symmetric potential to compare pulls even at cochain level.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
open _root_.Topology Topology Filter

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ι → Y → X}
  (hp : ∀ i, IsFiniteCover (p i))
  (hn : ∀ x, ∑ i, Nat.card ((p i) ⁻¹' {x}) = n)
include hp

local notation "I" => Fin n
local notation "F" x => Σ i, ((p i) ⁻¹' {x})

private theorem split_all (x : X) :
    ∃ U ∈ 𝓝 x, ∃ s : (i : ι) → ((p i) ⁻¹' {x}) → U → Y,
      (∀ i j, Continuous (s i j)) ∧
      ∀ u (i : ι), Set.BijOn (fun j => s i j u) Set.univ ((p i) ⁻¹' {u.val}) := by
  choose U hx hu s hc he using fun i => (hp i).splits x
  exact ⟨⋂ i, U i, iInter_mem.mpr (fun i => (hu i).mem_nhds (hx i)),
    fun i j => s i j ∘ Set.inclusion (Set.iInter_subset _ i),
    fun i j => (hc i j).comp (continuous_inclusion _), fun _ i => he i _⟩

private theorem ray (r : ∀ x, F x) :
    Tendsto (fun x => (r x).2.val) (cocompact X) (cocompact Y) := by
  refine hasBasis_cocompact.tendsto_right_iff.mpr fun K hK => ?_
  have ev := (isCompact_iUnion fun i => hK.image (hp i).continuous).compl_mem_cocompact
  filter_upwards [ev] with x hx
  exact fun hy => hx (Set.mem_iUnion.mpr ⟨_, (r x).2.val, hy, (r x).2.property⟩)

variable {M : Type} [AddCommGroup M]

omit hp in
private theorem pot_compact [T2Space X] {v : X → M}
    (hv : ∀ᶠ x in cocompact X, v x = 0) :
    co₀ v ∈ KSub (cocompact X) M := by
  obtain ⟨K,hK,hv⟩ := hasBasis_cocompact.mem_iff.mp hv
  refine mem_KSub.mpr (mem_of_superset hK.compl_mem_cocompact ?_)
  intro x hx
  refine zeroNear_iff.mpr ⟨Kᶜ,hK.isClosed.isOpen_compl.mem_nhds hx,?_⟩
  apply atPt_ext ((res ..).deg₀ (deg_co₀ _)) (DG.deg_zero ..)
  intro y
  rw [map_zero, res, atPt_pull, atPt_co₀]
  exact hv y.property

variable [T2Space X]
variable [AddCommGroup E] [IsTopologicalAddGroup E] [OpenLC E] [PathConnectedSpace E]
variable {f : Y → E} {g : X → E}
  (cf : Continuous f) (tf : Tendsto f (cocompact Y) (𝓝 0))
  (cg : Continuous g) (tg : Tendsto g (cocompact X) (𝓝 0))

include hn

theorem transfer_sip
    (hsum : ∀ x, ∑ i, ∑ᶠ y : ((p i) ⁻¹' {x}), f y = g x) (a : Betti E M) :
    ∑ i, ((hp i).compactTransfer M).H (sip cf tf M a) = sip cg tg M a := by
  obtain ⟨b,c,d,ed⟩ := (deg_dry 0 a).exists_cl
  change ∑ i, ((hp i).compactTransfer M).H (((kPull cf tf M).H) (dry 0 M a)) = (kPull cg tg M).H (dry 0 M a)
  rw [← ed]
  simp only [DG.Hom.H_cl]
  rw [← DG.cl_sum, ← sub_eq_zero, ← DG.cl_sub, DG.cl_eq_zero]
  obtain ⟨w,hperm,hlim,hpot⟩ := sum_potential I c d
  let (i : ι) (x : X) : Fintype ((p i) ⁻¹' {x}) := ((hp i).finite x).fintype
  let e (x : X) : I ≃ (F x) :=
    (Fintype.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hn x)).symm
  let y x j := f (e x j).2.val
  have ty : Tendsto y (cocompact X) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => tf.comp (ray hp (fun x => e x j))
  refine ⟨⟨_, pot_compact (v := w ∘ y) (ty.eventually hlim)⟩,?_⟩
  apply Subtype.ext
  rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
  simp only [IsFiniteCover.coe_compactTransfer]
  change (Co X M).d (co₀ (w ∘ y)) =
    (∑ i, (hp i).transfer M (pull cf M b)) - pull cg M b
  rw [← sub_eq_zero, ← forall_zeroNear]
  intro x
  obtain ⟨U,hu,s,cs,he⟩ := split_all hp x
  let t (u : U) : I ≃ (F u.val) := (e x).trans (Equiv.sigmaCongrRight fun i =>
    (Equiv.Set.univ _).symm.trans ((he u i).equiv _))
  let l (u : U) j := f (t u j).2.val
  have cl : Continuous l := continuous_pi fun j =>
    cf.comp (cs (e x j).1 (e x j).2)
  have eq : (w ∘ y) ∘ (Subtype.val : U → X) = w ∘ l := funext fun u => by
    refine Eq.trans ?_ (hperm (l u) ((e u.val).trans (t u).symm))
    exact congrArg w (funext fun j =>
      congrArg (fun p : F u.val => f p.2.val) ((t u).apply_symm_apply (e u.val j)).symm)
  refine zeroNear_iff.mpr ⟨U,hu,?_⟩
  rw [res,map_sub,sub_eq_zero,map_sub,map_sum,
    ← DG.Hom.d_apply₀, pull_co₀, eq, ← pull_co₀ cl w, DG.Hom.d_apply₀, hpot, map_sub, map_sum]
  congr 1
  · have hy := (e x).sum_comp (fun j => pull (cf.comp (cs j.1 j.2)) M b)
    rw [Fintype.sum_sigma] at hy
    simp only [pull_pull]
    refine hy.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hp i).pull_transfer_split _ (cs i) (fun u => he u i)]
    simp only [pull_pull]
  · rw [pull_pull, pull_pull, pull_congr _ (cg.comp continuous_subtype_val) M]
    intro u
    have hy := (t u).sum_comp (fun j => f j.2.val)
    rw [Fintype.sum_sigma] at hy
    specialize hsum u.val
    simp_rw [finsum_eq_sum_of_fintype] at hsum
    exact hy.trans hsum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
