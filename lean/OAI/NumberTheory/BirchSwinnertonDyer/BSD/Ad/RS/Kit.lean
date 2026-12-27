module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config

/-! # Hole kits

Upstairs seed disks (`Kit`) and lifting to the fillings. See `Energy.lean` for
energy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

/-- A family of disks in the arena, pairwise disjoint modulo Γ. -/
structure Kit (R Γ : Type) [TopologicalSpace R] [Surface R]
    [Group Γ] [MulAction Γ R] (ι : Type) where
  map : ι → ℂ → R
  ét (i) : ÉtOn (map i) (ball 0 1)
  sep : ∀ {i j} {z w}, z ∈ ball (0:ℂ) 1 → w ∈ ball (0:ℂ) 1 →
    ∀ {g : Γ}, g • map i z = map j w → i = j ∧ z = w

namespace Arena.Filling

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  {a : Arena R Γ} {K : Subgroup Γ} [K.Normal]
  (c : a.Filling K)

lemma period_proj : IsPeriod K c.proj :=
  fun g hg _ ↦ (c.proj_eq.mpr ⟨g,hg,rfl⟩).symm

lemma injOn_proj {s : Set R} (hs : Slice Γ s) : InjOn c.proj s := by
  intro x hx y hy e
  obtain ⟨g,_,rfl⟩ := c.proj_eq.mp e
  rw [hs hx _ hy,one_smul]

lemma sheet_eq {x y : R} {g h : Γ}
    (e : c.proj (g • x) = c.proj (h • y)) :
    ∃ k : Γ, k • x = y ∧
      (x = y → (g : Γ ⧸ K) = (h : Γ ⧸ K)) := by
  obtain ⟨u,hu,he⟩ := c.proj_eq.mp e
  refine ⟨h⁻¹ * (u * g), by rw [mul_smul,mul_smul,he,inv_smul_smul],?_⟩
  rintro rfl
  rw [← mul_smul] at he
  rw [← a.free_eq he, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hu, one_mul]

section

variable {s : Set ℂ} (hs : IsOpen s) {p : ℂ → R} (hp : ÉtOn p s)
  (sep : ∀ {z}, z ∈ s → ∀ {w}, w ∈ s → ∀ {g : Γ}, g • p z = p w → z = w)
  (g : Γ)

include hs hp sep in
def chart : Chart c.X :=
  let f := c.proj ∘ (g • ·) ∘ p
  ÉtOn.patch (f:=f) (fun _ hz ↦ (c.ét_proj _).comp ((a.ét_smul g _).comp (hp _ hz))) hs
    (by
      intro z hz w hw e
      obtain ⟨_,he,_⟩ := c.sheet_eq e
      exact sep hz hw he)

@[simp] lemma chart_source : (c.chart hs hp sep g).source = s := rfl

@[simp] lemma chart_apply (z : ℂ) : c.chart hs hp sep g z = c.proj (g • p z) := rfl

end

variable {ι : Type} (kit : Kit R Γ ι)

lemma kit_eq {i j : ι} {p q : Γ ⧸ K} {z w : ℂ} (hz : z ∈ ball (0:ℂ) 1)
    (hw : w ∈ ball (0:ℂ) 1)
    (e : c.proj (p.out • kit.map i z) = c.proj (q.out • kit.map j w)) :
    i = j ∧ p = q ∧ z = w := by
  obtain ⟨_,he,h⟩ := c.sheet_eq e
  obtain ⟨rfl,rfl⟩ := kit.sep hz hw he
  exact ⟨rfl, by simpa using h rfl,rfl⟩

variable {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1)

include kit hσ in
def kitChart (iq : ι × Γ ⧸ K) : Chart c.X :=
  have hne : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.1.ne'
  have het : ÉtOn (fun z : ℂ ↦ kit.map iq.1 (σ*z))
      {z | (σ:ℂ)*z ∈ ball (0:ℂ) 1} :=
    fun _ hz ↦ (kit.ét _ _ hz).comp (((Patch.affine 0 _ hne).étAt trivial).congr
      (Eventually.of_forall fun _ ↦ zero_add _))
  c.chart (isOpen_ball.preimage (continuous_const.mul continuous_id)) het
    (fun hz _ hw _ he ↦ mul_left_cancel₀ hne (kit.sep hz hw he).2) iq.2.out

include hσ in
lemma scaled {r : ℝ} (hr : σ * r < 1)
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) r) :
    (σ:ℂ)*z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1.le]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hσ.1.le).trans_lt hr

lemma kit_disjoint {r : ℝ} (hr : σ * r < 1) :
    Pairwise fun i j ↦ Disjoint
      (c.kitChart kit hσ i '' closedBall 0 r)
      (c.kitChart kit hσ j '' closedBall 0 r) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
  obtain ⟨he,hq,_⟩ := c.kit_eq kit (scaled hσ hr hz) (scaled hσ hr hw) e.symm
  exact hij (Prod.ext he hq)

/-- Projecting scaled copies of the kit to the filling on every sheet. -/
def config : Config c.X (ι × Γ ⧸ K) :=
  have h : σ * 1 < 1 := by simpa using hσ.2
  ⟨fun i ↦ ⟨c.kitChart kit hσ i, fun _ hz ↦ scaled hσ h hz⟩,
    c.kit_disjoint kit hσ h⟩

@[simp] lemma config_apply (i : ι × Γ ⧸ K) (z : ℂ) :
    ((c.config kit hσ).hole i).map z = c.proj (i.2.out • kit.map i.1 (σ*z)) := rfl

lemma config_source (i : ι × Γ ⧸ K) :
    ((c.config kit hσ).hole i).map.source = {z | (σ:ℂ)*z ∈ ball (0:ℂ) 1} := rfl

lemma config_room {r : ℝ} (hr : σ * r < 1) :
    (c.config kit hσ).Room r :=
  ⟨fun _ _ hz ↦ scaled hσ hr hz, c.kit_disjoint kit hσ hr⟩

end Arena.Filling
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
