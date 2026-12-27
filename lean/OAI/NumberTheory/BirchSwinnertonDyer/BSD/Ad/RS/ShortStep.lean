module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Remit

/-!
# Short steps for tangent propagation

Every sufficiently short step on an arena lies in a chart with endpoints at
0,1, extending to large radius. Supply the twin-hole geometry in the
filling of an arbitrary finite cover.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open Set Metric Filter Topology

structure ShortStep (R Γ : Type) [MetricSpace R] [Surface R] [Group Γ]
    [MulAction Γ R] (D : ℝ) where
  hD : 4 ≤ D
  map : ℂ → R
  ét : ÉtOn map (ball 0 (D+1))
  sep {z : ℂ} : z ∈ ball 0 (D+1) → ∀ {w}, w ∈ ball 0 (D+1) →
    ∀ {g : Γ}, g • map z = map w → z = w
  lip {z : ℂ} : z ∈ ball 0 (D+1) → ∀ {w}, w ∈ ball 0 (D+1) →
    dist (map z) (map w) ≤ dist z w

variable {R Γ : Type} [MetricSpace R] [Surface R] [Group Γ] [MulAction Γ R] {D : ℝ}

theorem Arena.shortStep (a : Arena R Γ) [GoodMetric R] (hD : 4 ≤ D) (x : R) :
    ∀ᶠ y in 𝓝 x, x = y ∨ ∃ p : ShortStep R Γ D, p.map 0 = x ∧ p.map 1 = y := by
  obtain ⟨c,hc,rfl⟩ := exists_chart_zero x
  obtain ⟨s,hs,hs'⟩ := a.exists_slice (c 0)
  obtain ⟨K,t,ht,hK⟩ := GoodMetric.of_chart c 0 hc
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.source_mem_nhds hc)
    (inter_mem ht ((c.continuousAt hc).preimage_mem_nhds hs)))
  rw [← c.map_nhds_eq hc, eventually_map]
  filter_upwards [((isOpen_lt (continuous_norm.mul continuous_const)
    (continuous_const (y:=r))).mem_nhds (show ‖(0:ℂ)‖*(D+1)<r by simpa)),
    ((isOpen_lt (continuous_const.mul continuous_norm) (continuous_const (y:=(1:ℝ)))).mem_nhds
      (show K * ‖(0:ℂ)‖ < 1 by simp))] with v hv hv'
  by_cases h : v = 0
  · exact .inl (by rw [h])
  have H z (hz : z ∈ ball (0:ℂ) (D+1)) := hu (show v*z ∈ ball 0 r from by
    rw [mem_ball_zero_iff, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le
      (norm_nonneg _)) hv)
  refine .inr ⟨⟨hD,fun z => c (v*z),?_,?_,?_⟩,by simp,by simp⟩
  · exact fun z hz => (c.étAt (H z hz).1).comp (((Patch.affine 0 v h).étAt trivial).congr
      (Eventually.of_forall fun _ => zero_add _))
  · intro z hz w hw g he
    rw [hs' (H z hz).2.2 g (he.symm ▸ (H w hw).2.2), one_smul] at he
    exact mul_left_cancel₀ h (c.injOn (H z hz).1 (H w hw).1 he)
  · intro z hz w hw
    apply (hK.dist_le_mul _ (H z hz).2.1 _ (H w hw).2.1).trans
    rw [dist_eq_norm, ← mul_sub, norm_mul, ← mul_assoc, ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg hv'.le

namespace ShortStep
variable (p : ShortStep R Γ D)

def center (i : Bool) : ℂ := if i then 1 else 0

def jump (i : Bool) (z : ℂ) : ℂ := center i + 2⁻¹ * z

private theorem size (i : Bool) {z : ℂ} (hz : z ∈ ball 0 1) :
    dist (jump i z) (center i) < 2⁻¹ := by
  rw [jump, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_ofNat]
  linarith [mem_ball_zero_iff.mp hz]

include p in
theorem mem (i : Bool) {z : ℂ} (hz : z ∈ ball 0 1) :
    jump i z ∈ ball 0 (D+1) := by
  have h : dist (center i) 0 ≤ 1 := by cases i <;> simp [center]
  rw [mem_ball]
  linarith [dist_triangle (jump i z) (center i) 0, size i hz, p.hD]

def kit : Kit R Γ Bool where
  map i z := p.map (jump i z)
  ét i z hz := (p.ét _ (mem p i hz)).comp
    ((Patch.affine _ _ (by norm_num : (2⁻¹:ℂ) ≠ 0)).étAt trivial)
  sep {i j z w} hz hw _ h := by
    have e := p.sep (mem p i hz) (mem p j hw) h
    have hij : i = j := by
      by_contra hne
      have : dist (center i) (center j) = 1 := by
        cases i <;> cases j <;> simp [center] at hne ⊢
      have ht := dist_triangle (center i) (jump i z) (center j)
      rw [dist_comm _ (jump i z)] at ht
      linarith [size i hz, e.symm ▸ size j hw]
    subst j
    exact ⟨rfl,mul_left_cancel₀ (by norm_num) (add_left_cancel e)⟩

theorem kit_zero (i : Bool) : p.kit.map i 0 = p.map (center i) := by
  simp [kit,jump]

theorem kit_lip (i : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    dist (p.kit.map i z) (p.kit.map i 0) ≤ ‖z‖ := by
  apply (p.lip (p.mem i (mem_ball_zero_iff.mpr hz)) (p.mem i (by simp))).trans
  simpa [jump, dist_eq_norm] using
    mul_le_of_le_one_left (norm_nonneg z) (show (2⁻¹:ℝ) ≤ 1 by norm_num)

def tag (X : Type) : X ⊕ X ↪ Bool × X where
  toFun := Sum.elim (false, ·) (true, ·)
  inj' := by rintro (_|_) (_|_) <;> simp

variable {a : Arena R Γ} {K : Subgroup Γ} [K.Normal]

theorem twins (c : a.Filling K) {σ : ℝ} (hσ : σ ∈ Ioo 0 1) (hs : σ ≤ 1/2) :
    Twins D (σ/2) ((c.config p.kit hσ).reindex (tag _)) := by
  have ht (z) (hz : z ∈ closedBall (0:ℂ) D) : z ∈ ball 0 (D+1) :=
    lt_of_le_of_lt (mem_closedBall.mp hz) (lt_add_one _)
  refine ⟨half_pos hσ.1, by linarith, fun i => c.chart isOpen_ball p.ét (@p.sep) i.out,
    fun i => ?_, ?_, ?_, ?_⟩
  · exact fun _ hz => ht _ hz
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    change c.proj (j.out • p.map w) = c.proj (i.out • p.map z) at e
    obtain ⟨_,he,h⟩ := c.sheet_eq e.symm
    obtain rfl := p.sep (ht _ hz) (ht _ hw) he
    exact hij (by simpa using h rfl)
  · intro i z _
    simp [Config.reindex, tag, kit,jump,center, c.chart_apply isOpen_ball p.ét (@p.sep)]
    ring_nf
  · intro i z _
    simp [Config.reindex, tag, kit,jump,center, c.chart_apply isOpen_ball p.ét (@p.sep)]
    ring_nf

end ShortStep

/-- Propagate a symmetric transitive relation from short steps. -/
theorem Arena.chain (a : Arena R Γ) [GoodMetric R] [ConnectedSpace R]
    (hD : 4 ≤ D) (P : R → R → Prop)
    (refl : ∀ x, P x x)
    (symm : ∀ {x y}, P x y → P y x)
    (trans : ∀ {x y z}, P x y → P y z → P x z)
    (step : ∀ p : ShortStep R Γ D, P (p.map 0) (p.map 1))
    (x y : R) : P x y := by
  have loc (z : R) : ∀ᶠ w in 𝓝 z, P x z ↔ P x w := by
    filter_upwards [a.shortStep hD z] with w hw
    rcases hw with rfl | ⟨p,rfl,rfl⟩
    · rfl
    · exact ⟨fun h => trans h (step p), fun h => trans h (symm (step p))⟩
  have h : IsClopen {z | P x z} :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z hz =>
        (loc z).mono fun _ hw => hw.not.mp hz),
      isOpen_iff_mem_nhds.mpr fun z hz => (loc z).mono fun _ hw => hw.mp hz⟩
  change y ∈ {z | P x z}
  exact h.eq_univ ⟨x,refl x⟩ ▸ (mem_univ y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
