module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripRight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Symmetric lens geometry

For a small symmetric cell `c`, compactly trim with small loss (`d`).
Its inverse is compactly contained, still contained after translations
by an even smaller cell (`e`). Use the intersection of the outer strip
with its dual for the band. The test uses a slight age trim for `d`
to take care of scales; `e` can be thin as desired.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

private def Small (U : Set (TimeGroup G)) (b : ℕ → Strip G) : Prop :=
  ∃ c : Cell G, closure c.set ⊆ U ∧ Tendsto b UFrame.omega.f c.tiny

private theorem tendsto_small {U : ℕ → Set (TimeGroup G)}
    (hU : (𝓝 1).HasAntitoneBasis U)
    {b : ℕ → ℕ → Strip G} (hb : ∀ n, Small (U n) (b n)) :
    Tendsto (Function.uncurry b) thinU.f (thin 1) := by
  intro S hS
  obtain ⟨V, hV, h⟩ := eventually_thin.mp (show ∀ᶠ s in thin 1, s ∈ S from hS)
  change ∀ᶠ i in thinU.f, b i.1 i.2 ∈ S
  rw [eventually_thinU]
  filter_upwards [(hU.eventually_subset hV).filter_mono UFrame.omega_le_atTop] with n hn
  obtain ⟨c, hc, ht⟩ := hb n
  exact ht.eventually (h c (hc.trans hn))

private theorem small {U : Set (TimeGroup G)} {c : Cell G} (hc : closure c.set ⊆ U)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ n, 0 < a n) :
    Small U (fun n ↦ ⟨c, a n, hp n⟩) := by
  refine ⟨c, hc, ?_⟩
  rintro S ⟨δ, hδ, h⟩
  change ∀ᶠ n in UFrame.omega.f, Strip.mk c _ (hp n) ∈ S
  filter_upwards [(ha.mono_left UFrame.omega_le_atTop).eventually (gt_mem_nhds hδ)] with n hn
  exact h _ (hp n) hn

private theorem lower_ineq {r : ℝ} (hr : r < 1)
    (b : Strip G) (hc : b.cell.check = b.cell)
    (hs : ∀ x ∈ b.cell.set, r ≤ scale x)
    (x) (hx : x ∈ b.cell.set) :
    r * b.age ≤ (b.profile ⊓ b.profile.dual) x := by
  have hx' : x⁻¹ ∈ b.cell.set := show x ∈ b.cell.check.set by rwa [hc]
  rw [Profile.inf_apply, Profile.dual_apply, Strip.profile_apply, Strip.profile_apply,
    indicator_of_mem hx, indicator_of_mem hx', div_eq_inv_mul, ← scale_inv]
  exact le_min (mul_le_of_le_one_left b.pos.le hr.le)
    (mul_le_mul_of_nonneg_right (hs _ hx') b.pos.le)

private theorem test_ineq {r s a : ℝ} (hr : r ∈ Ioo 0 1) (hs : r ≤ s) (ha : 0 < a) :
    (r - r ^ 2) / 2 * a + r ^ 3 * a / s < r * a := by
  have h : r ^ 3 * a / s ≤ r ^ 2 * a := by
    rw [div_le_iff₀ (hr.1.trans_le hs)]
    calc r ^ 3 * a
        = r ^ 2 * a * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  apply (add_le_add le_rfl h).trans_lt
  rw [← add_mul]
  refine mul_lt_mul_of_pos_right ?_ ha
  linarith [mul_pos hr.1 (sub_pos.mpr hr.2)]

private theorem mass_le (s b : Strip G)
    (hc : s.cell.set ⊆ b.cell.set) (ha : s.age ≤ b.age) : s.mass ≤ b.mass := by
  rw [Strip.mass_eq, Strip.mass_eq]
  exact mul_le_mul (Cell.area_mono hc) ha s.pos.le b.cell.area_pos.le

variable [T2Space G] [SecondCountableTopology G]

private theorem exists_stage {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 1)
    {r : ℝ} (hr : r ∈ Ioo 0 1) (i : ℕ) :
    ∃ b s t : ℕ → Strip G,
      Small U b ∧ Small U s ∧ Small U t ∧
      (∀ j, (b j).cell.check = (b j).cell) ∧
      (∀ j, (b j).mass = zMass (i,j)) ∧
      (∀ j, r ^ 4 ≤ (s j).mass / (b j).mass) ∧
      (∀ j, (s j).mass ≤ (b j).mass) ∧
      (∀ j, (t j).mass ≤ (b j).mass) ∧
      (∀ j, Test ((b j).profile ⊓ (b j).profile.dual) (s j) (t j)) := by
  have hr0 := hr.1
  have hr1 := hr.2
  have hscale : {x : TimeGroup G | r < scale x} ∈ 𝓝 1 :=
    continuous_scale.continuousAt.preimage_mem_nhds
      (x := (1 : TimeGroup G)) (t := Ioi r) (Ioi_mem_nhds (by simpa using hr1))
  obtain ⟨c, ⟨h1, hsym⟩, hc⟩ := (Cell.frequently_mem_symmetric.and_eventually
    (Cell.eventually_closure_subset (inter_mem hU hscale))).exists
  have hcU := hc.trans inter_subset_left
  have hcS (x) (hx : x ∈ c.set) : r ≤ scale x :=
    le_of_lt (hc (subset_closure hx)).2
  obtain ⟨d, hd, hdc⟩ := c.exists_trim (mul_lt_of_lt_one_left c.area_pos hr1)
  have h : ({1} : Set (TimeGroup G)) ×ˢ closure d.set ⊆
      (fun p ↦ p.1 * p.2⁻¹) ⁻¹' c.set := by
    rintro ⟨x,y⟩ ⟨hx, hy⟩
    change x = 1 at hx
    change x * y⁻¹ ∈ c.set
    rw [hx, one_mul]
    change y ∈ c.check.set
    rw [hsym]
    exact hdc hy
  obtain ⟨V, W, hV, -, hV1, hW, h⟩ := generalized_tube_lemma isCompact_singleton d.isCompact
    (c.isOpen.preimage (continuous_fst.mul continuous_snd.inv)) h
  obtain ⟨e, -, he⟩ := Cell.exists_mem
    (inter_mem (c.isOpen.mem_nhds h1) (hV.mem_nhds (hV1 rfl)))
  have hec := he.trans inter_subset_left
  let a (j : ℕ) := zMass (i,j) / c.area
  have ap (j) : 0 < a j := div_pos (zMass_pos _) c.area_pos
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const c.area
    simpa [a, zMass, zCount] using h
  have hr3 : 0 < r ^ 3 := by positivity
  have hrs : 0 < (r - r ^ 2) / 2 := by linarith [mul_pos hr0 (sub_pos.mpr hr1)]
  refine ⟨fun j ↦ ⟨c, a j, ap j⟩,
    fun j ↦ ⟨d, _, mul_pos hr3 (ap j)⟩, fun j ↦ ⟨e, _, mul_pos hrs (ap j)⟩,
    small hcU ha ap, ?_, ?_, fun _ ↦ hsym, ?_, ?_, ?_, ?_, ?_⟩
  · apply small (hdc.trans (subset_closure.trans hcU))
    simpa using ha.const_mul (r ^ 3)
  · apply small (hec.trans (subset_closure.trans hcU))
    simpa using ha.const_mul ((r - r ^ 2) / 2)
  · intro j
    rw [Strip.mass_eq]
    exact mul_div_cancel₀ _ c.area_pos.ne'
  · intro j
    rw [le_div_iff₀ (Strip.mass_pos _), Strip.mass_eq, Strip.mass_eq]
    calc r ^ 4 * (c.area * a j)
        = (r * c.area) * (r ^ 3 * a j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd.le (mul_pos hr3 (ap j)).le
  · exact fun j ↦ mass_le _ _ (subset_closure.trans hdc)
      (mul_le_of_le_one_left (ap j).le (pow_le_one₀ hr0.le hr1.le))
  · exact fun j ↦ mass_le _ _ (subset_closure.trans hec)
      (mul_le_of_le_one_left (ap j).le (by linarith [sq_nonneg r]))
  · intro j x hx y hy
    have hz : y * x⁻¹ ∈ c.set := h (a := (y,x)) ⟨(he hy).2, hW hx⟩
    refine ⟨_, test_ineq hr (hcS _ hz) (ap j), ?_⟩
    filter_upwards [c.isOpen.mem_nhds hz] with z hz
    exact lower_ineq hr1 (Strip.mk c _ (ap j)) hsym hcS z hz

private theorem lens_nonempty : Nonempty (Lens G) := by
  obtain ⟨U, hU⟩ := (𝓝 (1 : TimeGroup G)).exists_antitone_basis
  obtain ⟨r, -, hr, hr1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  choose b s t hb hs ht hsym hm hlo hsle htle htest using
    fun i ↦ exists_stage (hU.mem i) (hr i) i
  let B : ZIdx → Strip G := Function.uncurry b
  have hB := tendsto_small hU hb
  have hm' (i) : zMass i = (B i).mass := (hm _ _).symm
  refine ⟨⟨fun i ↦ (B i).profile ⊓ (B i).profile.dual, _, _, ?_, ?_, fun i ↦ htest _ _,
    fun i ↦ (hsle _ _).trans_eq (hm' i).symm,
    fun i ↦ (htle _ _).trans_eq (hm' i).symm,
    ?_, tendsto_small hU hs, tendsto_small hU ht⟩⟩
  · intro i; rw [Profile.dual_inf, Profile.dual_dual, inf_comm]
  · refine ⟨.of_forall (fun i ↦ (B i).jordan_profile.inf (B i).jordan_profile.dual),
      ⟨B, hB, .of_forall fun i ↦ ⟨inf_le_left, (hm' i).symm⟩⟩, ?_⟩
    simp only [hm']
    exact tendsto_mass_inf_dual hB (.of_forall fun i ↦ hsym _ _)
  · have h : Tendsto Prod.fst thinU.f atTop :=
      (UFrame.omega.prodFst UFrame.omega).tendsto.mono_right UFrame.omega_le_atTop
    have h' := (hr1.comp h).pow 4
    rw [one_pow] at h'
    simp only [hm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds
      (fun i ↦ hlo _ _) (fun i ↦ (div_le_one (B i).mass_pos).mpr (hsle _ _))

public theorem zoomGeometry : ZoomGeometry where
  lens_exists _ := lens_nonempty

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
