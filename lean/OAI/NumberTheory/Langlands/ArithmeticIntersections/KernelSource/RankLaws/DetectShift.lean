module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Kernel tests detect shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws

open scoped Ac


open Filter _root_.MeasureTheory TimeGroup Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {k : KernelSource R G} (hk : k.RankLaws)
include hk

theorem ae_of_ker_le {f g : Profile G} (h : ∀ w : ℝ, 0 ≤ w → k.ker w g ≤ k.ker w f) :
    f.toFun ≤ᵐ[kappa G] g.toFun := by
  have hw := (f ⊔ g).mass_nonneg
  have e : (f ⊔ g).mass ≤ g.mass := (hk.ker_eq_bot hw).mp (by
    rw [← inf_eq_right.mpr (h _ hw), ← hk.ker_sup hw, hk.ker_bot hw le_rfl])
  rw [Profile.mass_sup] at e
  exact (Profile.mass_sub_eq_zero_iff ..).mp (by linarith [(f-g).mass_nonneg])

theorem detectShift [T2Space G] {x y : TimeGroup G}
    (h : ∀ w : ℝ, 0 ≤ w → ∀ f : Profile G, k.ker w (f.right x) = k.ker w (f.right y)) :
    x = y := by
  by_contra ne
  have hn : {y⁻¹}ᶜ ∈ 𝓝 x⁻¹ :=
    isClosed_singleton.isOpen_compl.mem_nhds (inv_injective.ne ne)
  obtain ⟨K,hc,hx,hy⟩ := exists_compact_subset isClosed_singleton.isOpen_compl
    (mem_of_mem_nhds hn)
  rw [mem_interior_iff_mem_nhds] at hx
  have hy' : Kᶜ ∈ 𝓝 y⁻¹ := hc.isClosed.isOpen_compl.mem_nhds fun ha => hy ha rfl
  let f := Profile.strip hc.measurableSet hc.closure 1
  have ae := hk.ae_of_ker_le (fun w hw => (h w hw f).ge)
  have t (z : TimeGroup G) : Tendsto (· * z) (𝓝 1) (𝓝 z) := by
    simpa using! (continuous_id'.mul (continuous_const (y := z))).tendsto (1 : TimeGroup G)
  have mem : ∀ᶠ u in 𝓝 1, ¬ f.right x u ≤ f.right y u := by
    filter_upwards [(t _).eventually (eventually_mem_set.mpr hx),
      (t _).eventually (eventually_mem_set.mpr hy')] with u hu hv
    rw [Profile.right_apply, Profile.right_apply]
    unfold f
    rw [Profile.coe_strip, Set.indicator_of_mem hu, Set.indicator_of_notMem hv]
    simp
  exact (Measure.measure_pos_of_mem_nhds (kappa G) mem).ne' (ae_iff.mp ae)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
