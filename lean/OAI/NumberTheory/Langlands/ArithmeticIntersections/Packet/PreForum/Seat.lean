module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.Profile.Lower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Strip seats for horizon matching
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace PreForum

variable (T : PreForum G ι S) (p : Pack)

/-- A direct match from early strip to a sub-strip of f. -/
def SeatEarly (s : Strip G) (f : Profile G) (c : Cell G) (d : ℝ) : Prop :=
  ∃ t : Strip G, t.profile ≤ f ∧ s.age ≤ t.age ∧
    T.good p t.age s.cell ∧ T.good p t.age t.cell ∧ MatchEarly s t c d

/-- A direct match from late strip to a sub-strip of f. -/
def SeatLate (s : Strip G) (f : Profile G) (c : Cell G) (d : ℝ) : Prop :=
  ∃ t : Strip G, t.profile ≤ f ∧ s.age ≤ t.age ∧
    T.good p t.age s.cell ∧ T.good p t.age t.cell ∧ MatchLate s t c d

variable [T2Space G]
variable {f : Profile G} {a d : ℝ} {x y z : TimeGroup G}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
private theorem margin (hd : 0 ≤ d) (e : a + d / TimeGroup.scale y < f.lower z) :
    ∃ b a' : ℝ, a < a' ∧ a' ≤ b ∧ b < f.lower z ∧
      ∀ᶠ v in 𝓝 y, d < TimeGroup.scale v * (b - a') := by
  obtain ⟨b, be, eb⟩ := exists_between e
  obtain ⟨a', lt, k⟩ := exists_between (lt_sub_iff_add_lt.mpr be)
  refine ⟨b, a', lt, k.le.trans (sub_le_self _ (div_nonneg hd (scale_pos y).le)), eb, ?_⟩
  have h : d / TimeGroup.scale y < b - a' := by linarith only [k]
  exact (continuous_scale.continuousAt.mul_const _).eventually
    (eventually_gt_nhds ((div_lt_iff₀' (scale_pos y)).mp h))

private theorem target {b : ℝ} (hb : 0 < b) (h : b < f.lower z)
    {U : Set (TimeGroup G)} (u : U ∈ 𝓝 z) :
    ∃ t : Strip G, t.age = b ∧ t.profile ≤ f ∧ z ∈ t.cell.set ∧
      T.good p b t.cell ∧ closure t.cell.set ⊆ U := by
  have e : {v | b ≤ f v} ∈ 𝓝 z := (f.lowerSemicontinuous_lower z b h).mono
    fun v hv => hv.le.trans (f.lower_le v)
  obtain ⟨c, cz, good, k, l⟩ := (Cell.frequently_mem z).and_eventually
    (((T.fine p b).eventually z).and
      ((Cell.eventually_closure_subset e).and (Cell.eventually_closure_subset u))) |>.exists
  refine ⟨⟨c, b, hb⟩, rfl, ?_, cz, good, l⟩
  intro v
  rw [Strip.profile_apply]
  by_cases hv : v ∈ c.set
  · rw [indicator_of_mem hv]; exact k (subset_closure hv)
  · rw [indicator_of_notMem hv]; exact f.nonneg _

/-- Local uniform matching. -/
theorem seatEarly_local (ha : 0 ≤ a) (hd : 0 ≤ d)
    (e : a + d / TimeGroup.scale (x * y⁻¹) < f.lower (x * y⁻¹)) :
    ∃ b > a, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ (s : Strip G) (c : Cell G), s.age ≤ b →
      closure s.cell.set ⊆ U → closure c.set ⊆ V → T.SeatEarly p s f c d := by
  obtain ⟨b, a', lt, le, m, cost⟩ := margin hd e
  obtain ⟨t, rfl, tf, mem, good, charge⟩ :=
    T.target p ((ha.trans_lt lt).trans_le le) m cost
  have h := ((tendsto_fst (f := 𝓝 x) (g := 𝓝 y)).mul tendsto_snd.inv)
    (t.cell.isOpen.mem_nhds mem)
  obtain ⟨U, u, V, v, k⟩ := mem_prod_iff.mp h
  obtain ⟨W, w, ok⟩ := T.fine p t.age x
  refine ⟨a', lt, U ∩ W, inter_mem u w, V, v, fun s c a₁ sub sub' =>
    ⟨t, tf, a₁.trans le, ok _ (sub.trans inter_subset_right), good, ?_, ?_⟩⟩
  · intro r hr z hz
    exact @k (z, r) ⟨(sub hz).1, sub' hr⟩
  · intro z hz
    exact lt_of_lt_of_le (show d < _ from charge hz)
      (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl a₁) (scale_pos z).le)

/-- Local uniform matching. -/
theorem seatLate_local (ha : 0 ≤ a) (hd : 0 ≤ d)
    (e : a + d / TimeGroup.scale x < f.lower (x * y)) :
    ∃ b > a, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ (s : Strip G) (c : Cell G), s.age ≤ b →
      closure s.cell.set ⊆ U → closure c.set ⊆ V → T.SeatLate p s f c d := by
  obtain ⟨b, a', lt, le, m, cost⟩ := margin hd e
  obtain ⟨t, rfl, tf, mem, good, _⟩ :=
    T.target p ((ha.trans_lt lt).trans_le le) m univ_mem
  have h := ((tendsto_fst (f := 𝓝 x) (g := 𝓝 y)).mul tendsto_snd)
    (t.cell.isOpen.mem_nhds mem)
  obtain ⟨U, u, V, v, k⟩ := mem_prod_iff.mp h
  obtain ⟨W, w, ok⟩ := T.fine p t.age x
  refine ⟨a', lt, _ ∩ (U ∩ W), inter_mem cost (inter_mem u w), V, v, fun s c a₁ sub sub' =>
    ⟨t, tf, a₁.trans le, ok _ ((sub.trans inter_subset_right).trans inter_subset_right), good, ?_, ?_⟩⟩
  · intro r hr z hz
    exact @k (z, r) ⟨(sub hz).2.1, sub' hr⟩
  · intro z hz
    exact lt_of_lt_of_le (show d < _ from (sub hz).1)
      (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl a₁) (scale_pos z).le)

theorem seatEarly_thin (hd : 0 ≤ d)
    (e : d / TimeGroup.scale (x * y⁻¹) < f.lower (x * y⁻¹)) :
    ∀ᶠ c in Cell.near y, ∀ᶠ s in thin x, T.SeatEarly p s f c d := by
  obtain ⟨b, hb, U, u, V, v, k⟩ := T.seatEarly_local p le_rfl hd
    (show 0 + _ < _ from (zero_add _).trans_lt e)
  filter_upwards [Cell.eventually_closure_subset v] with c hc
  filter_upwards [(tendsto_age_thin x).mono_right nhdsWithin_le_nhds (ge_mem_nhds hb),
    (tendsto_cell_thin x).eventually (Cell.eventually_closure_subset u)]
    with s b' hs using k s c b' hs hc

theorem seatLate_thin (hd : 0 ≤ d)
    (e : d / TimeGroup.scale x < f.lower (x * y)) :
    ∀ᶠ c in Cell.near y, ∀ᶠ s in thin x, T.SeatLate p s f c d := by
  obtain ⟨b, hb, U, u, V, v, k⟩ := T.seatLate_local p le_rfl hd
    (show 0 + _ < _ from (zero_add _).trans_lt e)
  filter_upwards [Cell.eventually_closure_subset v] with c hc
  filter_upwards [(tendsto_age_thin x).mono_right nhdsWithin_le_nhds (ge_mem_nhds hb),
    (tendsto_cell_thin x).eventually (Cell.eventually_closure_subset u)]
    with s b' hs using k s c b' hs hc

end PreForum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
