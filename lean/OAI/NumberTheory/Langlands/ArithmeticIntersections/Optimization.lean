module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RecoveryAPI
public import OAI.NumberTheory.Langlands.Profile.CountableOrder
public import OAI.NumberTheory.Langlands.Profile.TranslateCont

/-!
# Existence and comparison of minimizers for Jordan recovery

For a height with a local translated-submodularity property, minimize
`h x + M * dist x g + t * x.mass`. Increasing `t` while decreasing
the target `g` (and the ceiling) makes the minimizers decrease; in fact
we have local translated comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped NNReal ENNReal Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {h : Profile G → ℝ≥0∞} {w : ℝ} {c p : TimeGroup G → ℝ≥0} {R : G → G → Prop}

variable {x y : Profile G}

theorem RecoveryInput.scale_one (hi : RecoveryInput w h c p) : c 1 = 1 :=
  tendsto_nhds_unique (tendsto_pure_nhds c 1) (hi.scale.mono_left (pure_le_nhds _))

theorem RecoveryInput.price_one (hi : RecoveryInput w h c p) : p 1 = 1 :=
  tendsto_nhds_unique (tendsto_pure_nhds p 1) (hi.price.mono_left (pure_le_nhds _))

theorem RecoveryInput.submod_one (hi : RecoveryInput w h c p)
    (hw : (x ⊔ y).mass < w) :
    h (x ⊔ y) + h (x ⊓ y) ≤ h x + h y := by
  have hxm : x.mass < w := (Profile.mass_le_mass le_sup_left).trans_lt hw
  have hh := hi.submod.self_of_nhds (by simp) x y hxm
  simp only [hi.price_one, hi.scale_one, inv_one, Profile.left_one, one_smul,
    ENNReal.coe_one, one_mul] at hh
  exact hh hw

section
omit [CompactSpace G]

/-- Relations between labels respect left translation locally. -/
def LocalLabels (R : G → G → Prop) : Prop :=
  ∀ᶠ k in 𝓝 (1 : G), ∀ i j, R i j → R (k * i) (k * j)

theorem LocalLabels.left (hR : LocalLabels R) :
    ∀ᶠ z : TimeGroup G in 𝓝 1, ∀ x : Profile G, LabelRespect R x → LabelRespect R (x.left z) := by
  have ht : Tendsto (fun z : TimeGroup G ↦ z.2⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using! continuous_snd.inv.tendsto (1 : TimeGroup G)
  filter_upwards [ht.eventually hR] with z hz x hx i j hij t
  exact hx _ _ (hz i j hij) _

omit [IsTopologicalGroup G] [BorelSpace G] [Group G]

theorem LabelRespect.sup (hx : LabelRespect R x) (hy : LabelRespect R y) :
    LabelRespect R (x ⊔ y) :=
  fun i j hij t ↦ congrArg₂ (· ⊔ ·) (hx i j hij t) (hy i j hij t)

theorem LabelRespect.inf (hx : LabelRespect R x) (hy : LabelRespect R y) :
    LabelRespect R (x ⊓ y) :=
  fun i j hij t ↦ congrArg₂ (· ⊓ ·) (hx i j hij t) (hy i j hij t)

theorem LabelRespect.smul (hx : LabelRespect R x) (a : ℝ≥0) :
    LabelRespect R (a • x) :=
  fun i j hij t ↦ congrArg ((a : ℝ) * ·) (hx i j hij t)

end

namespace Recovery

open Optimization.Langlands

def domain (R : G → G → Prop) (b : Profile G) : Set (Profile G) :=
  {x | x ≤ b ∧ LabelRespect R x}

theorem complete_domain (R : G → G → Prop) (b : Profile G) :
    IsMonotoneComplete (domain R b) :=
  Profile.isMonotoneComplete ⟨b, fun _ hx ↦ hx.1⟩
    (fun hx hy ↦ ⟨sup_le hx.1 hy.1, hx.2.sup hy.2⟩)
    (fun hx hy ↦ ⟨inf_le_left.trans hx.1, hx.2.inf hy.2⟩)
    (fun _ _ hf ht ↦
      ⟨fun x ↦ le_of_tendsto (ht x) (.of_forall fun n ↦ (hf n).1 x),
       fun i j hij t ↦ tendsto_nhds_unique_of_eventuallyEq (ht _) (ht _)
         (.of_forall fun n ↦ (hf n).2 i j hij t)⟩)

variable {M t s : ℝ} {g k b d : Profile G}

def penalty (M t : ℝ) (g x : Profile G) : ℝ := M * dist x g + t * x.mass

def cost (h : Profile G → ℝ≥0∞) (M t : ℝ) (g x : Profile G) : ℝ≥0∞ :=
  h x + ENNReal.ofReal (penalty M t g x)

theorem le_cost : h x ≤ cost h M t g x := le_self_add

theorem penalty_nonneg (hM : 0 ≤ M) (ht : 0 ≤ t) : 0 ≤ penalty M t g x :=
  add_nonneg (mul_nonneg hM dist_nonneg) (mul_nonneg ht x.mass_nonneg)

theorem submod_cost (hi : RecoveryInput w h c p) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hw : (x ⊔ y).mass < w) :
    cost h M t g (x ⊔ y) + cost h M t g (x ⊓ y) ≤ cost h M t g x + cost h M t g y := by
  have hp (x y : Profile G) :=
    ENNReal.ofReal_add (penalty_nonneg (x := x) (g := g) hM ht)
      (penalty_nonneg (x := y) (g := g) hM ht)
  unfold cost
  rw [add_add_add_comm, add_add_add_comm (h x)]
  apply add_le_add (hi.submod_one hw)
  rw [← hp, ← hp]
  unfold penalty
  rw [add_add_add_comm, add_add_add_comm (M * dist x g), ← mul_add, ← mul_add t,
    Profile.dist_sup_add_inf, Profile.mass_sup_add_mass_inf, mul_add, mul_add]

structure Minimal (h : Profile G → ℝ≥0∞) (M : ℝ) (R : G → G → Prop)
    (t : ℝ) (g b x : Profile G) : Prop where
  mem : x ∈ domain R b
  finite : h x ≠ ∞
  min : ∀ y ∈ domain R b, cost h M t g x ≤ cost h M t g y

theorem exists_minimal (hi : RecoveryInput w h c p) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hx : x ∈ domain R b) {C : ℝ≥0∞} (hc : cost h M t g x < C)
    (hw : ∀ x y, cost h M t g x < C → cost h M t g y < C → (x ⊔ y).mass < w) :
    ∃ y, Minimal h M R t g b y := by
  have hlsc : LowerSemicontinuous (cost h M t g) := by
    apply hi.lsc.add
    apply Continuous.lowerSemicontinuous
    exact ENNReal.continuous_ofReal.comp (by show Continuous (penalty M t g); unfold penalty; fun_prop)
  obtain ⟨y, hy, hm⟩ := (complete_domain R b).exists_min hlsc ⟨x, hx, hc⟩
    (fun u _ v _ hu hv ↦ submod_cost hi hM ht (hw u v hu hv))
  exact ⟨y, hy, ((le_cost.trans (hm _ hx)).trans_lt (hc.trans_le le_top)).ne, hm⟩

private theorem penalty_le
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hx : Minimal h M R t g b x) (hy : Minimal h M R s k d y)
    {u v : Profile G} (hu : u ∈ domain R b) (hv : v ∈ domain R d)
    {r : ℝ≥0} (hh : h v + r * h u ≤ r * h x + h y) :
    r * penalty M t g x + penalty M s k y ≤ r * penalty M t g u + penalty M s k v := by
  have hr := r.coe_nonneg
  have hp {x y : Profile G} :
      ENNReal.ofReal (r * penalty M t g x + penalty M s k y) =
      r * ENNReal.ofReal (penalty M t g x) + ENNReal.ofReal (penalty M s k y) := by
    rw [ENNReal.ofReal_add (mul_nonneg hr (penalty_nonneg hM ht)) (penalty_nonneg hM hs),
      ENNReal.ofReal_mul hr, ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg hr (penalty_nonneg hM ht)) (penalty_nonneg hM hs)), hp, hp]
  have hc := add_le_add (mul_le_mul_right (hx.min _ hu) (r : ℝ≥0∞)) (hy.min _ hv)
  rw [add_comm] at hh
  have hf : r * h x + h y ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) hx.finite, hy.finite⟩
  unfold cost at hc
  rw [mul_add, add_add_add_comm, mul_add _ (h u), add_add_add_comm (_ * h u)] at hc
  exact (ENNReal.add_le_add_iff_left hf).mp (hc.trans (add_le_add hh le_rfl))

private theorem penalty_strict
    (hM : 0 ≤ M) {p c : ℝ} (hp : 0 ≤ p)
    (hst : c * s + M * |c - p| < p * t) (hg : g ≤ k)
    (hh : p * penalty M t g x + c * penalty M s k y ≤
      p * penalty M t g (x ⊓ y) + c * penalty M s k (x ⊔ y)) :
    x.toFun ≤ᵐ[kappa G] y.toFun := by
  let m := (x - y).mass
  have hd := Profile.dist_submod x g y k
  rw [sup_eq_right.mpr hg, inf_eq_left.mpr hg] at hd
  have haa : |dist (x ⊔ y) k - dist y k| ≤ m := by
    have he : dist (x ⊔ y) y = m := by
      rw [dist_comm, Profile.dist_of_le le_sup_right, Profile.mass_sup, add_sub_cancel_right]
    rw [← he]
    exact abs_dist_sub_le _ _ _
  have he := calc
    (c-p) * (dist (x ⊔ y) k - dist y k) ≤ _ := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ |c-p| * m := mul_le_mul_of_nonneg_left haa (abs_nonneg _)
  rw [← Profile.mass_sub_eq_zero_iff]
  by_contra hm
  have hm' : 0 < m := lt_of_le_of_ne (Profile.mass_nonneg _) (Ne.symm hm)
  have hi : (x ⊓ y).mass = x.mass - m := by dsimp [m]; rw [Profile.mass_sub, sub_sub_cancel]
  unfold penalty at hh
  rw [hi, Profile.mass_sup] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hd (mul_nonneg hp hM),
    mul_le_mul_of_nonneg_left he hM, mul_lt_mul_of_pos_right hst hm']

private theorem penalty_scaled (a : ℝ≥0) (z : TimeGroup G) :
    penalty M t (a • g.left z) (a • x.left z) = a * penalty M t g x := by
  unfold penalty
  rw [Profile.dist_smul, Profile.dist_left, Profile.mass_smul, Profile.mass_left]
  ring

theorem Minimal.compare
    (hi : RecoveryInput w h c p) (hR : LocalLabels R)
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hst : s < t)
    (hx : Minimal h M R t g b x) (hy : Minimal h M R s k d y)
    (hw : (x ⊔ y).mass < w)
    (hg : ∀ᶠ z in 𝓝 1, c z • g.left z ≤ k) (hb : ∀ᶠ z in 𝓝 1, c z • b.left z ≤ d) :
    ∀ᶠ z in 𝓝 1, z.1.toAdd ≤ 0 → (c z • x.left z).toFun ≤ᵐ[kappa G] y.toFun := by
  have hm : Tendsto (fun z ↦ (c z • x.left z ⊔ y).mass) (𝓝 1) (𝓝 (x ⊔ y).mass) := by
    have hl : Tendsto x.left (𝓝 1) (𝓝 x) := by
      simpa using (Profile.continuous_left (f := fun _ ↦ x) continuous_const continuous_id).tendsto 1
    have h' := hi.scale.smul hl
    rw [one_smul] at h'
    exact Profile.continuous_mass.continuousAt.tendsto.comp (h'.sup_nhds tendsto_const_nhds)
  have hgap : ∀ᶠ z in 𝓝 1, c z * s + M * |(c z : ℝ) - p z| < p z * t := by
    have hc := NNReal.continuous_coe.continuousAt.tendsto.comp hi.scale
    have hp := NNReal.continuous_coe.continuousAt.tendsto.comp hi.price
    exact ((hc.mul_const s).add ((hc.sub hp).abs.const_mul M)).eventually_lt
      (hp.mul_const t) (by simpa using hst)
  have htinv : Tendsto (fun z : TimeGroup G ↦ z⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using continuous_inv.tendsto (1 : TimeGroup G)
  filter_upwards [hm.eventually (gt_mem_nhds hw), hgap, hg, hb, hi.submod, hR.left,
    htinv.eventually hR.left, hi.scale.eventually (lt_mem_nhds zero_lt_one)]
    with z hw' gap hg' hb' hz hr hr' hc hz'
  change 0 < c z at hc
  let u := x ⊓ (c z)⁻¹ • y.left z⁻¹
  have hu : u ∈ domain R b :=
    ⟨inf_le_left.trans hx.mem.1, hx.mem.2.inf ((hr' y hy.mem.2).smul _)⟩
  have hv : c z • x.left z ⊔ y ∈ domain R d :=
    ⟨sup_le (hb'.trans' (fun _ ↦ mul_le_mul_of_nonneg_left (hx.mem.1 _) (c z).coe_nonneg))
      hy.mem.1, ((hr x hx.mem.2).smul _).sup hy.mem.2⟩
  have he : c z • u.left z = c z • x.left z ⊓ y := by
    dsimp only [u]
    rw [Profile.left_inf, Profile.left_smul, Profile.left_inv_cancel']
    ext
    simp only [Profile.smul_apply, Profile.inf_apply,
      mul_min_of_nonneg _ _ (c z).coe_nonneg, NNReal.coe_inv]
    rw [mul_inv_cancel_left₀ (NNReal.coe_ne_zero.mpr hc.ne')]
  apply penalty_strict hM (p z).coe_nonneg gap hg'
  rw [← he, penalty_scaled, penalty_scaled, mul_left_comm (p z : ℝ) (c z : ℝ),
    ← mul_add, mul_left_comm (p z : ℝ) (c z : ℝ), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (c z).coe_nonneg
  exact penalty_le hM (hs.trans hst.le) hs hx hy hu hv
    (hz hz' x y ((Profile.mass_le_mass le_sup_left).trans_lt hw) hw')

end Recovery
end OAI.NumberTheory.Langlands.ArithmeticIntersections
