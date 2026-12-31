module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Visible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripRight

/-!
# Choosing local ratio tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable [T2Space G] [SecondCountableTopology G]

lemma Strip.tail_tests (r : Strip G) {w : ℝ} (hw : w < r.mass) :
    ∃ t : Strip G, w < t.mass ∧ ∀ᶠ s in thin 1, Test r.profile s t := by
  rw [mass_eq] at hw
  obtain ⟨d, hd, dr⟩ := r.cell.exists_trim ((div_lt_iff₀ r.pos).mpr hw)
  obtain ⟨b, hb, br⟩ := exists_between (max_lt (show w / d.area < r.age from
    (div_lt_iff₀ d.area_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ r.pos).mp hd)) r.pos)
  obtain ⟨hm, bp⟩ := max_lt_iff.mp hb
  let t : Strip G := ⟨d, b, bp⟩
  refine ⟨t, ?_, ?_⟩
  · rw [mass_eq, mul_comm]; exact (div_lt_iff₀ d.area_pos).mp hm
  let z (y : TimeGroup G × TimeGroup G × ℝ) := y.1 * y.2.1⁻¹
  have cz : Continuous z := by unfold z; fun_prop
  have op : IsOpen {y | z y ∈ r.cell.set ∧ b + y.2.2 / scale (z y) < r.age} :=
    (r.cell.isOpen.preimage cz).inter (isOpen_lt (continuous_const.add
      ((continuous_snd.comp continuous_snd).div
        (continuous_scale.comp cz) (fun _ => (scale_pos _).ne'))) continuous_const)
  obtain ⟨_, V, -, vo, u, v, m⟩ := generalized_tube_lemma d.isCompact
    (isCompact_singleton (x := (1, 0))) op (by
      rintro ⟨y, x⟩ ⟨hy, hx⟩
      change x = _ at hx
      subst x
      simpa [z] using And.intro (dr hy) br)
  have V1 : V ∈ 𝓝 (1,0) := vo.mem_nhds (v rfl)
  rw [nhds_prod_eq] at V1
  obtain ⟨X, x1, B, b1, xb⟩ := mem_prod_iff.mp V1
  filter_upwards [(tendsto_cell_thin 1).eventually (Cell.eventually_closure_subset x1),
    ((tendsto_age_thin 1).mono_right nhdsWithin_le_nhds).eventually
      (show ∀ᶠ a in 𝓝 0, a ∈ B from b1)]
      with s sx sb
  intro x hx y hy
  obtain ⟨hz, hz'⟩ := @m (y,x,s.age) ⟨u hy, xb ⟨sx hx, sb⟩⟩
  refine ⟨r.age, hz', ?_⟩
  filter_upwards [r.cell.isOpen.mem_nhds hz] with v hv
  rw [profile_apply, indicator_of_mem hv]

lemma Strip.lit {r s z : Strip G} (age : r.age ≤ z.age)
    (supp : r.cell.set * s.cell.set ⊆ z.cell.set) :
    LitBy r.profile s.profile z.profile := by
  refine ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨t, ht, e⟩ := r.tail_tests hw
    obtain ⟨s, hs⟩ := e.exists
    exact ⟨s, t, hs, ht⟩
  · intro s' t test u hu hs pos v
    rw [profile_apply]
    by_cases hv : v ∈ t.cell.set; swap
    · rw [indicator_of_notMem hv]; exact z.profile.nonneg v
    obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
      by_contra! bad
      rw [show u = 0 from Profile.ext bad, Profile.mass_zero] at pos
      exact (lt_irrefl _ pos)
    obtain ⟨c, hc, hc'⟩ := test x (subset_closure (mem_of_ne_zero hs hx))
      v (subset_closure hv)
    have lt : t.age < r.profile (v*x⁻¹) :=
      (lt_add_of_pos_right _ (div_pos s'.pos (scale_pos _))).trans
        (hc.trans_le hc'.self_of_nhds)
    have hr := mem_of_ne_zero (s := r) le_rfl (t.pos.trans lt).ne'
    have hz := supp (mul_mem_mul hr (mem_of_ne_zero hu hx))
    rw [inv_mul_cancel_right] at hz
    rw [profile_apply, indicator_of_mem hr] at lt
    rw [profile_apply, indicator_of_mem hz, indicator_of_mem hv]
    exact lt.le.trans age

lemma exists_light {U : Set (TimeGroup G)} (u : U ∈ 𝓝 1) :
    ∃ f Z : Profile G, f.Jordan ∧ tsupport Z ⊆ U ∧
      ∀ᶠ s in thin 1, f.moment + s.mass < 1 ∧ LitBy f s.profile Z ∧ ∃ t, Test f s t := by
  obtain ⟨c, c1, cu⟩ := Cell.exists_mem u
  let z : Strip G := ⟨c, 1, zero_lt_one⟩
  have cn : c.set ∈ 𝓝 ((1 : TimeGroup G)*1) := by simpa using c.isOpen.mem_nhds c1
  obtain ⟨A, a, B, b, ab⟩ := mem_prod_iff.mp
    ((tendsto_fst.mul tendsto_snd) cn)
  have small : Tendsto (fun r : Strip G => r.profile.moment) (thin 1) (𝓝 0) := by
    have hm := (Strip.tendsto_moment_div_mass (1 : TimeGroup G)).mul
      (Strip.tendsto_mass_thin 1)
    rw [mul_zero] at hm
    exact hm.congr' (Eventually.of_forall fun r => div_mul_cancel₀ _ r.mass_pos.ne')
  obtain ⟨r, ⟨ra, age⟩, rm⟩ := ((((tendsto_cell_thin 1).eventually
    (Cell.eventually_closure_subset a)).and
      (((tendsto_age_thin 1).mono_right nhdsWithin_le_nhds).eventually
        (gt_mem_nhds z.pos))).and
          (small.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨r.profile, z.profile, r.jordan_profile, ?_, ?_⟩
  · exact (closure_mono (fun _ hv => Strip.mem_of_ne_zero (s := z) le_rfl hv)).trans cu
  · obtain ⟨t, -, tests⟩ := r.tail_tests r.mass_pos
    have e : 0 < 1 - r.profile.moment := sub_pos.mpr rm
    filter_upwards [(tendsto_cell_thin 1).eventually (Cell.eventually_closure_subset b),
      (Strip.tendsto_mass_thin 1).eventually (gt_mem_nhds e), tests]
        with s sb sm test
    refine ⟨(lt_sub_iff_add_lt').mp sm, Strip.lit (le_of_lt age) ?_, t, test⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact @ab (x, y) ⟨ra (subset_closure hx), sb (subset_closure hy)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
