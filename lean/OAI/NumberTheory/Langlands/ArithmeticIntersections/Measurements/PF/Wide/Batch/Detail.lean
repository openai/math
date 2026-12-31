module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Array

/-!
# Independent score perturbations in every sensor
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open Filter
open scoped Topology

namespace Batch

variable {N L : Type} (b : Batch N L)

/-- One letter-score increment **per sensor**, besides the profile increments. -/
abbrev Detail := ∀ g, ((b.r g).I → (b.r g).X → ℝ) × ((b.r g).I → ℝ)

def detailPair (d x : b.Detail) :=
  ∑ g, ((∑ i, ∑ a, (d g).1 i a * (x g).1 i a) + ∑ i, (d g).2 i * (x g).2 i)

def total : b.Detail →ₗ[ℝ] b.Param where
  toFun x g := (∑ i, (x g).1 i, (x g).2)
  map_add' _ _ := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext <;> simp [Finset.smul_sum]

def repeatScore (d : b.Param) : b.Detail := fun g => (fun _ => (d g).1, (d g).2)

theorem detail_total (d : b.Param) (x : b.Detail) :
    b.detailPair (b.repeatScore d) x = b.pair d (b.total x) := by
  simp only [detailPair,repeatScore,total,pair,Cluster.pair]
  refine Finset.sum_congr rfl (fun g _ => congrArg₂ (· + ·) ?_ rfl)
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

open Classical in
private def concentrate (i : ∀ g, (b.r g).I) : b.Param →ₗ[ℝ] b.Detail where
  toFun x g := (Pi.single (i g) (x g).1, (x g).2)
  map_add' _ _ := by ext <;> simp [Pi.single_add]
  map_smul' _ _ := by ext <;> simp [Pi.single_smul]


private lemma total_concentrate (i : ∀ g, (b.r g).I) (x : b.Param) :
    b.total (b.concentrate i x) = x := by
  funext g
  refine Prod.ext ?_ rfl
  simp only [total, concentrate, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (i g)]
  · simp
  · intro j _ hj; simp [hj]
  · simp

private lemma charge_concentrate (i : ∀ g, (b.r g).I) (d : b.Detail) (x : b.Param) :
    b.detailPair d (b.concentrate i x) = b.pair (fun g => ((d g).1 (i g),(d g).2)) x := by
  simp only [detailPair,pair,Cluster.pair]
  refine Finset.sum_congr rfl (fun g _ => congrArg₂ (· + ·) ?_ rfl)
  rw [Finset.sum_eq_single (i g)]
  · simp [concentrate]
  · intro j _ hj
    simp [concentrate, hj]
  · simp

private def bill (d : b.Detail) : b.Detail →ₗ[ℝ] ℝ where
  toFun := b.detailPair d
  map_add' _ _ := by simp [detailPair,mul_add,Finset.sum_add_distrib]; abel
  map_smul' t _ := by simp [detailPair,mul_add,Finset.mul_sum, mul_left_comm t]

private lemma detail_pos (d : b.Detail) (hz : b.detailPair d d = 0) : d = 0 := by
  simp only [detailPair, ← sq] at hz
  have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hz
  funext g
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp
    (hd g (Finset.mem_univ _))
  ext i a
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp h₁ i
      (Finset.mem_univ _)
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hi a
      (Finset.mem_univ _)
  · simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp h₂ i
      (Finset.mem_univ _)

private lemma paired (d e : b.Detail)
    (h : ∀ x, b.detailPair d x = b.detailPair e x) : d = e := by
  apply sub_eq_zero.mp
  apply detail_pos
  have sub x : b.detailPair (d - e) x = b.detailPair d x - b.detailPair e x := by
    simp [detailPair,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    abel
  rw [sub, h, sub_self]


variable [VerticalSystem] [Nontrivial N] [Finite L]
variable (B : Samples N) (p : B.Pack L)

/-- Any joint subgradient in the detailed perturbations.
See `Cluster.solo_prod` for the literal perturbed-price interpretation:
the price with independent perturbations is the price at totals. -/
def Detailed (d : b.Detail) : Prop :=
  ∀ᶠ x in 𝓝 0, b.price B p 0 + b.detailPair d x ≤ b.price B p (b.total x)

theorem repeat_detailed (d : b.Param) (h : b.Subgrad B p d) :
    b.Detailed B p (b.repeatScore d) := by
  have t : Tendsto b.total (𝓝 0) (𝓝 0) := by
    simpa using b.total.continuous_of_finiteDimensional.tendsto 0
  filter_upwards [t.eventually h] with x hx
  rwa [detail_total]

private lemma detail_nonpos {z : ℝ} (hz : b.price B p 0 = z)
    {d : b.Detail} (h : b.Detailed B p d)
    (x : b.Detail) (hx : b.total x = 0) : b.bill d x ≤ 0 := by
  have move : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Continuous fun t : ℝ => t • x from by fun_prop).tendsto 0)
  obtain ⟨t,ht,g⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    (move.eventually h)).exists
  change b.price B p 0 + (b.bill d (t • x) : ℝ) ≤ b.price B p (b.total (t • x)) at g
  rw [map_smul,map_smul,hx,smul_zero,hz,← EReal.coe_add, EReal.coe_le_coe_iff,
    smul_eq_mul,add_le_iff_nonpos_right] at g
  exact nonpos_of_mul_nonpos_right g ht


/-- **All** joint subgradients use one probability per cluster. -/
theorem detailed_iff [∀ g, Nonempty (b.r g).I] {z : ℝ} (hz : b.price B p 0 = z)
    (d : b.Detail) :
    b.Detailed B p d ↔ ∃ e, b.Subgrad B p e ∧ d = b.repeatScore e := by
  refine ⟨fun h => ?_, by rintro ⟨e,he,rfl⟩; exact b.repeat_detailed B p e he⟩
  let i : ∀ g, (b.r g).I := fun _ => Classical.ofNonempty
  let e : b.Param := fun g => ((d g).1 (i g),(d g).2)
  refine ⟨e, ?_, ?_⟩
  · have t : Tendsto (b.concentrate i) (𝓝 0) (𝓝 0) := by
      simpa using (b.concentrate i).continuous_of_finiteDimensional.tendsto 0
    filter_upwards [t.eventually h] with x hx
    rwa [charge_concentrate,total_concentrate] at hx
  · apply paired
    intro x
    rw [detail_total, ← charge_concentrate b i d]
    change b.bill d x = b.bill d _
    apply le_antisymm
    all_goals
      rw [← sub_nonpos, ← map_sub]
      apply detail_nonpos b B p hz h
      rw [map_sub,total_concentrate,sub_self]

end Batch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
