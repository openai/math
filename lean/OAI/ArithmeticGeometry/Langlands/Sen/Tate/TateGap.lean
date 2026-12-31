module

public import OAI.ArithmeticGeometry.Langlands.Sen.AxTools
public import OAI.ArithmeticGeometry.Langlands.Sen.CycloTower

/-!
# Tate difference gap

For a fixed open subgroup and a sufficiently small element, on the
invariants of the cyclotomic kernel the range of `g - 1` makes a uniformly
good angle with the constants.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen.Tate

open NumberTheory.Langlands

open Filter Topology IsUltrametricDist

variable {p : ℕ} [hp : Fact p.Prime]

local notation "χ" => cycloQ ℚ_[p] p

public section

/-- Kernel in the subgroup. -/
def ker (H : Subgroup (Gp p)) : Subgroup H :=
  MonoidHom.ker ((χ).toMonoidHom.comp H.subtype)

theorem mem_ker {H : Subgroup (Gp p)} (g : H) :
    g ∈ ker H ↔ χ g = 1 := Iff.rfl

/-- Fixed field. -/
def fixed (H : Subgroup (Gp p)) : Subfield (Cp p) :=
  FixedPoints.subfield (ker H) (Cp p)

variable {H : Subgroup (Gp p)}

theorem mem_fixed {x : Cp p} :
    x ∈ fixed H ↔ ∀ g : H, χ g = 1 → g • x = x := by
  change (∀ g : ker H, _ = x) ↔ _
  exact ⟨fun h g hg ↦ h ⟨g, hg⟩, fun h g ↦ h g.val g.property⟩

theorem closed_fixed : IsClosed (fixed H : Set (Cp p)) := by
  change IsClosed {x | ∀ g : ker H, g • x = x}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_const.smul continuous_id) continuous_id

theorem fixed_eq {x : Cp p} (hx : x ∈ fixed H) {g h : H} (e : χ g = χ h) :
    g • x = h • x := by
  have : χ (h⁻¹ * g : H) = 1 := by
    rw [Subgroup.coe_mul, map_mul, e, ← map_mul]
    simp
  have he := congrArg (h • ·) (mem_fixed.mp hx _ this)
  simpa [← mul_smul] using he

theorem fixed_action {x : Cp p} (hx : x ∈ fixed H) (g : H) : g • x ∈ fixed H := by
  refine mem_fixed.mpr fun h e ↦ ?_
  rw [← mul_smul]
  exact fixed_eq hx (by rw [Subgroup.coe_mul, map_mul, e, one_mul])

theorem fixed_smul {x : Cp p} (hx : x ∈ fixed H) (a : ℚ_[p]) : a • x ∈ fixed H :=
  mem_fixed.mpr fun g h ↦ by rw [smul_comm, mem_fixed.mp hx _ h]

end

private abbrev N (p : ℕ) [Fact p.Prime] : Subgroup (Gp p) :=
  (tower p).fixingSubgroup

private lemma gap_full [AxAPI] (g : Gp p) (hg : g (zeta p 1) = zeta p 1)
    {x : Cp p} (hx : ∀ h : N p, h • x = x) :
    (p : ℝ)⁻¹ ≤ ‖g • x - x - 1‖ := by
  apply (isClosed_le continuous_const
    (((continuous_const.smul continuous_id).sub continuous_id).sub continuous_const).norm
    ).closure_subset_iff.mpr _ (fixed_mem_closure _ hx)
  rintro _ ⟨y, rfl⟩
  obtain ⟨n, hn⟩ := (mem_tower p).mp y.property
  change _ ≤ ‖g • algebraMap _ (Cp p) y - algebraMap _ (Cp p) y - 1‖
  rw [IsScalarTower.algebraMap_apply (tower p) (QpBar p), Cp.smul_algebraMap,
      ← map_sub, ← map_one (algebraMap (QpBar p) (Cp p)), ← map_sub, norm_algebraMap']
  exact (level_gap p g hg hn).le

public lemma coset_shift {G : Type*} [Group G] (U : Subgroup G) (g : G) (i : G ⧸ U) :
    ∃ h ∈ U, g * i.out = (g • i).out * h := by
  have he : ((g • i).out : G ⧸ U) = ((g * i.out : G) : G ⧸ U) := by
    change _ = g • (i.out : G ⧸ U)
    rw [show (i.out : G ⧸ U) = i from i.out_eq']
    exact (g • i).out_eq'
  exact ⟨_, QuotientGroup.eq.mp he, by rw [mul_inv_cancel_left]⟩

public lemma norm_act {G E : Type*} [Group G] [SeminormedAddCommGroup E]
    [DistribMulAction G E] [IsIsometricSMul G E] (g : G) (x : E) :
    ‖g • x‖ = ‖x‖ := by
  simpa using (isometry_smul E g).dist_eq x 0

variable {H : Subgroup (Gp p)}

private lemma commutes_small (ho : IsOpen (H : Set (Gp p))) (n : Gp p) :
    ∀ᶠ g : H in 𝓝 1, ∀ x ∈ fixed H, (g : Gp p) • n • x = n • (g : Gp p) • x := by
  let f (g : H) := (n * g.val)⁻¹ * (g.val * n)
  have hc : Continuous f := by unfold f; fun_prop
  filter_upwards [hc.continuousAt (ho.mem_nhds (show f 1 ∈ H by simp [f]))]
    with g hg x hx
  have he : χ (f g) = 1 := by
    have h : χ (g.val * n) = χ (n * g.val) := by rw [map_mul, map_mul, mul_comm]
    unfold f
    rw [map_mul, h, ← map_mul, inv_mul_cancel, map_one]
  have ha : f g • x = x := mem_fixed.mp hx ⟨_, hg⟩ he
  rw [← mul_smul, ← mul_smul,
      show g.val * n = (n * g.val) * f g by unfold f; rw [mul_inv_cancel_left], mul_smul, ha]

private lemma gap_one [AxAPI] (ho : IsOpen (H : Set (Gp p))) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ g : H in 𝓝 1, ∀ x ∈ fixed H,
      r ≤ ‖g • x - x - 1‖ := by
  have hc : IsClosed (N p : Set (Gp p)) := by
    have : (N p : Set (Gp p)) = {g | χ g = 1} := Set.ext (mem_fixing_tower p)
    rw [this]; exact isClosed_eq (χ).continuous continuous_const
  have : CompactSpace (N p) := isCompact_iff_compactSpace.mp hc.isCompact
  let U := H.subgroupOf (N p)
  let I := N p ⧸ U
  have : Finite I := U.quotient_finite_of_isOpen (ho.preimage continuous_subtype_val)
  let : Fintype I := Fintype.ofFinite I
  have hp' := hp.out.pos
  let m : Cp p := Fintype.card I
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  have hz : ∀ᶠ g : H in 𝓝 1, g.val (zeta p 1) = zeta p 1 := by
    simp only [zeta_fix_iff]
    have hc' : Continuous fun g : H ↦ ‖χ g - 1‖ :=
      (((χ).continuous.comp continuous_subtype_val).sub continuous_const).norm
    exact hc'.continuousAt.eventually (ge_mem_nhds (by
      simp only [Subgroup.coe_one, map_one, sub_self, norm_zero]
      positivity))
  refine ⟨(p : ℝ)⁻¹ * ‖m‖, by positivity, ?_⟩
  filter_upwards [hz, Filter.eventually_all.mpr
    (fun i : I ↦ commutes_small ho i.out)] with g hg hcom x hx
  let y := ∑ i : I, (i.out : Gp p) • x
  have hy (n : N p) : n • y = y := by
    unfold y
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm n) _ _ (fun i ↦ ?_)
    obtain ⟨h, hh, he⟩ := coset_shift U n i
    have hfix : h • x = x :=
      mem_fixed.mp hx ⟨h, hh⟩ ((mem_fixing_tower ..).mp h.property)
    change n • i.out • x = (n • i).out • x
    rw [← mul_smul, he, mul_smul, hfix]
  have hmfix (a : Gp p) : a • m = m := by
    unfold m
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), Cp.smul_algebraMap_base]
  have hy' (n : N p) : n • (y/m) = y/m := by
    rw [smul_div₀', hy, show n • m = m from hmfix n.val]
  have hb := gap_full g.val hg hy'
  rw [smul_div₀', show g.val • m = m from hmfix _, ← sub_div, div_sub_one hm, norm_div] at hb
  apply ((le_div_iff₀ (norm_pos_iff.mpr hm)).mp hb).trans
  have hm' : m = ∑ _i : I, (1 : Cp p) := by simp [m]
  unfold y
  rw [hm', Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦ ?_
  rw [hcom i x hx, ← smul_sub, ← smul_one (i.out : Gp p), ← smul_sub, norm_act,
      smul_one]
  exact le_rfl

@[expose] public def Gap (g : H) (B : ℝ) : Prop :=
  ∀ x ∈ fixed H, ∀ c ∈ fixed H, g • c = c →
    ‖g • x - x‖ ≤ B * ‖g • x - x - c‖

public lemma gap [AxAPI] (ho : IsOpen (H : Set (Gp p))) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ g : H in 𝓝 1, Gap g B := by
  obtain ⟨r, hr, h⟩ := gap_one ho
  refine ⟨max 1 r⁻¹, le_max_left .., ?_⟩
  filter_upwards [h] with g hg x hx c hc he
  have hb : ‖c‖ ≤ r⁻¹ * ‖g • x - x - c‖ := by
    by_cases h0 : c = 0
    · rw [h0, norm_zero]; positivity
    have hh := hg _ (div_mem hx hc)
    rw [smul_div₀', he, ← sub_div, div_sub_one h0, norm_div] at hh
    exact (le_inv_mul_iff₀ hr).mpr ((le_div_iff₀ (norm_pos_iff.mpr h0)).mp hh)
  have ht := norm_add_le_max (g • x - x - c) c
  rw [sub_add_cancel] at ht
  exact ht.trans (max_le
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))))

end OAI.ArithmeticGeometry.Langlands.Sen.Tate
