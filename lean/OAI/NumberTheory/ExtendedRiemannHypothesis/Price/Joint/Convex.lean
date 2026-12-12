module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# Joint convexity and translation invariance on the plane

Consequences of the general `real_between`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {K M X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
  (p : PlanePrice v)

/-- Joint placement convexity (the paper at `r:jointplacement`). -/
public theorem convexOn_real (L : Layout M X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun z => p.real (L.map z) T) := by
  classical
  refine ⟨convex_univ, ?_⟩
  rintro h - k - a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine p.real_between L T h k _ ⟨hb, by linarith⟩ ?_
  intro i _
  simp only [Flat.Cap.width_pair, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
  rw [show h i - ((1 - b) • h i + b • k i) = b • (h i - k i) by module,
    show (1 - b) • h i + b • k i - k i = (1 - b) • (h i - k i) by module,
    norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg ha]
  exact ⟨rfl,rfl⟩

lemma translation_le (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T ≤ p.real L T := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (v ∘ T)
  -- Interpolate with total collapse to translate at the limit.
  let f (t : ℝ) (i : Plane) := (1 - t) • i + z
  have hf : Continuous f := by unfold f; fun_prop
  have h := ((p.continuous_real_map L T).comp hf).tendsto 0
  simp only [Function.comp_def, show f 0 = (· + z) by ext; simp [f]] at h
  refine le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h₁ := (p.convexOn_real L T).2 (Set.mem_univ id) (Set.mem_univ (fun _ => t⁻¹ • z))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  dsimp only at h₁
  rw [show (1 - t) • id + t • (fun _ => t⁻¹ • z) = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, Layout.map_const, smul_eq_mul, smul_eq_mul] at h₁
  have h₂ : p.real (Layout.atom (t⁻¹ • z) X) T ≤ p.real L T := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, p.val_atom _ T x hx]
    exact p.entry_le_val ..
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.1.le]

/-- Translation invariance. -/
public theorem translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T = p.real L T := by
  apply le_antisymm (p.translation_le L T z)
  have := p.translation_le (L.map (· + z)) T (-z)
  rwa [← Layout.map_comp, show (· + -z) ∘ (· + z) = id by ext; simp, Layout.map_id] at this

public theorem val_translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.val (L.map (· + z)) T = p.val L T := by
  by_cases h : T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, p.translation]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
