module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
public import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.TimeGrid

/-! Asymptotics and frequent tests in the thin filter. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

section Estimates

theorem moment_sub_le {f : Profile G} {a ε : ℝ}
    (h : ∀ x, f x ≠ 0 → |scale x - a| ≤ ε) :
    |f.moment - a * f.mass| ≤ ε * f.mass := by
  have hw : Integrable (fun x ↦ scale x * f x) (kappa G) := by
    simpa only [Profile.weight, Profile.coe_mk, one_mul, scale] using (f.weight 1).integrable
  change |(∫ x, scale x * f x ∂kappa G) - a * f.mass| ≤ _
  rw [Profile.mass, ← integral_const_mul, ← integral_sub hw (f.integrable.const_mul _),
    ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono ((hw.sub (f.integrable.const_mul _)).abs) (f.integrable.const_mul _) ?_
  intro x
  change |scale x * f x - a * f x| ≤ ε * f x
  rw [← sub_mul, abs_mul, abs_of_nonneg (f.nonneg_apply _)]
  by_cases hx : f x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_right (h x hx) (f.nonneg_apply _)

theorem Strip.mem_of_ne_zero {s : Strip G} {f : Profile G} (h : f ≤ s.profile)
    {x} (hx : f x ≠ 0) : x ∈ s.cell.set := by
  by_contra he
  have hh := h x
  rw [s.profile_apply, indicator_of_notMem he] at hh
  exact hx (le_antisymm hh (f.nonneg_apply _))

variable {ι : Type*} {l : Filter ι} {b : ι → Strip G} {z : TimeGroup G}

theorem tendsto_moment_div_mass (hb : Tendsto b l (thin z))
    {f : ι → Profile G} (hf : ∀ᶠ i in l, f i ≤ (b i).profile)
    (hm : Tendsto (fun i ↦ (f i).mass / (b i).mass) l (𝓝 1)) :
    Tendsto (fun i ↦ (f i).moment / (b i).mass) l (𝓝 (scale z)) := by
  have h := hm.const_mul (scale z)
  rw [mul_one] at h
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  have hn : {x | |scale x - scale z| < ε / 2} ∈ 𝓝 z := by
    simp only [← Real.dist_eq, ← Metric.mem_ball]
    exact continuous_scale.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (scale z) (half_pos hε))
  filter_upwards [hf, h _ (half_pos hε), ((tendsto_cell_thin _).comp hb).eventually
    (Cell.eventually_closure_subset hn)] with i hi hmi hn
  apply lt_of_le_of_lt (dist_triangle _ (scale z * ((f i).mass / (b i).mass)) _)
  rw [← add_halves ε]
  apply add_lt_add_of_le_of_lt _ hmi
  rw [Real.dist_eq, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (b i).mass_pos,
    div_le_iff₀ (b i).mass_pos]
  refine (moment_sub_le (a := scale z) (ε := ε / 2) ?_).trans ?_
  · intro x hx
    exact le_of_lt (hn (subset_closure (Strip.mem_of_ne_zero hi hx)))
  · exact mul_le_mul_of_nonneg_left (Profile.mass_le_mass hi) (half_pos hε).le

theorem Strip.tendsto_moment_div_mass (z : TimeGroup G) :
    Tendsto (fun s ↦ s.profile.moment / s.mass) (thin z) (𝓝 (scale z)) := by
  refine Packet.tendsto_moment_div_mass tendsto_id (.of_forall fun _ ↦ le_rfl) ?_
  exact tendsto_const_nhds.congr (fun s ↦ (div_self s.mass_pos.ne').symm)

theorem tendsto_mass_inf_dual (hb : Tendsto b l (thin 1))
    (hs : ∀ᶠ i in l, (b i).cell.check = (b i).cell) :
    Tendsto (fun i ↦ ((b i).profile ⊓ (b i).profile.dual).mass / (b i).mass) l (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (max_lt ha zero_lt_one)
    obtain ⟨ha, hc⟩ := max_lt_iff.mp hc
    have hu : {x : TimeGroup G | c < scale x} ∈ 𝓝 1 :=
      continuous_scale.continuousAt.preimage_mem_nhds
        (x := (1 : TimeGroup G)) (t := Ioi c) (Ioi_mem_nhds (by simpa using hc'))
    filter_upwards [hs, ((tendsto_cell_thin _).comp hb).eventually
      (Cell.eventually_closure_subset hu)] with i hs hu
    apply ha.trans_le
    rw [le_div_iff₀ (b i).mass_pos]
    let d : ℝ≥0 := ⟨c, hc.le⟩
    change (d : ℝ) * (b i).profile.mass ≤ _
    rw [← Profile.mass_smul]
    apply Profile.mass_le_mass
    intro x
    rw [Profile.smul_apply]
    by_cases hx : x ∈ (b i).cell.set
    · have hx' : x ∈ (b i).cell.check.set := by rwa [hs]
      have hxinv : x⁻¹ ∈ (b i).cell.set := hx'
      rw [Profile.inf_apply, Profile.dual_apply, Strip.profile_apply,
        Strip.profile_apply, indicator_of_mem hx, indicator_of_mem hxinv, div_eq_inv_mul,
        ← scale_inv]
      exact le_inf (mul_le_of_le_one_left (b i).pos.le hc'.le)
        (mul_le_mul_of_nonneg_right (le_of_lt (hu (subset_closure hxinv))) (b i).pos.le)
    · rw [Strip.profile_apply, indicator_of_notMem hx, mul_zero]
      exact Profile.nonneg_apply _ _
  · exact .of_forall fun i ↦ lt_of_le_of_lt
      ((div_le_one (b i).mass_pos).mpr (Profile.mass_le_mass inf_le_left)) ha

end Estimates

theorem frequently_cell_mass_thin {z : TimeGroup G} {P : Cell G → Prop} {Q : ℝ → Prop}
    (hP : ∃ᶠ c in Cell.near z, P c) (hQ : ∃ᶠ m in 𝓝[>] 0, Q m) :
    ∃ᶠ s in thin z, P s.cell ∧ Q s.mass := by
  rw [frequently_iff]
  intro U hU
  have h : ∀ᶠ c in Cell.near z, ∀ᶠ s in c.tiny, s ∈ U := eventually_thin.mp hU
  obtain ⟨c, hc, hc'⟩ := (hP.and_eventually h).exists
  obtain ⟨δ, hδ, h⟩ := Cell.eventually_tiny.mp hc'
  obtain ⟨m, ⟨hm, hm'⟩, hQ⟩ := frequently_iff.mp hQ (Ioo_mem_nhdsGT (mul_pos hδ c.area_pos))
  have hp := div_pos hm c.area_pos
  refine ⟨⟨c, _, hp⟩, h _ hp ((div_lt_iff₀ c.area_pos).mpr hm'), hc, ?_⟩
  simpa [Strip.mass_eq, mul_div_cancel₀ _ c.area_pos.ne']

theorem frequently_div_nat_mem_nhdsGT {a : ℝ} (ha : 0 < a) :
    ∃ᶠ x in 𝓝[>] (0 : ℝ), ∃ n : ℕ, x = a / n := by
  rw [frequently_iff]
  intro U hU
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨n, hn⟩ := exists_nat_gt (a / δ)
  have hn' := (div_pos ha hδ).trans hn
  refine ⟨_, h ⟨div_pos ha hn', (div_lt_iff₀ hn').mpr ?_⟩, n, rfl⟩
  rw [mul_comm]
  exact (div_lt_iff₀ hδ).mp hn

variable [T2Space G]

namespace Cell

theorem exists_mem {z : TimeGroup G} {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 z) :
    ∃ c : Cell G, z ∈ c.set ∧ closure c.set ⊆ U := by
  obtain ⟨s, hs, hz, h⟩ := exists_isOpenRect_mem hU
  exact ⟨⟨s, hs, z, hz⟩, hz, h⟩

theorem frequently_mem (z : TimeGroup G) : ∃ᶠ c in near z, z ∈ c.set := by
  rw [frequently_iff]
  rintro S ⟨U, hU, h⟩
  obtain ⟨c, hc, hc'⟩ := exists_mem hU
  exact ⟨c, h _ hc', hc⟩

instance (z : TimeGroup G) : (near z).NeBot := by
  refine ⟨fun he ↦ ?_⟩
  have h := frequently_mem z
  simp [he] at h

theorem frequently_mem_symmetric :
    ∃ᶠ c in near (1 : TimeGroup G), 1 ∈ c.set ∧ c.check = c := by
  rw [frequently_iff]
  rintro S ⟨U, hU, h⟩
  obtain ⟨c, hc, hc'⟩ := exists_mem hU
  have h₁ : 1 ∈ c.set ∩ c.check.set := by
    simp only [set_check, mem_inter_iff, mem_preimage, inv_one]
    exact ⟨hc, hc⟩
  refine ⟨⟨_, c.rect.inter c.check.rect, 1, h₁⟩,
    h _ ((closure_mono inter_subset_left).trans hc'), h₁, ?_⟩
  ext
  simp [set_check, and_comm]

end Cell

instance (z : TimeGroup G) : (thin z).NeBot := by
  refine ⟨fun he ↦ ?_⟩
  have h := frequently_cell_mass_thin (Cell.frequently_mem z)
    (frequently_div_nat_mem_nhdsGT zero_lt_one)
  simp [he] at h

theorem exists_strip_mass {a : ℝ} (ha : 0 < a) :
    ∃ s : Strip G, s.mass = a := by
  obtain ⟨c, _⟩ := (Cell.frequently_mem (1 : TimeGroup G)).exists
  refine ⟨⟨c, _, div_pos ha c.area_pos⟩, ?_⟩
  simp [Strip.mass_eq, mul_div_cancel₀ _ c.area_pos.ne']

theorem exists_jordan_mass {a : ℝ} (ha : 0 ≤ a) :
    ∃ f : Profile G, f.Jordan ∧ f.mass = a := by
  rcases ha.eq_or_lt with he|ha
  · exact ⟨0, .of_forall (fun _ ↦ continuousAt_const), by simp [← he]⟩
  obtain ⟨s, hs⟩ := exists_strip_mass (G := G) ha
  exact ⟨_, s.jordan_profile, hs⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
