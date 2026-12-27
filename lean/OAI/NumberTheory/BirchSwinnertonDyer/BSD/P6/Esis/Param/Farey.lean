module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Comb
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vane
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Displacement on Farey edges

For each sign-cycle the cusp displacement isn't zero on all Farey edges.
Otherwise it would be zero on all pairs of cusps, so the corresponding
real part of the primitive descends and tends to zero at each cusp;
yet its image is open.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular Modular.Auto
open Filter _root_.Matrix Matrix
open scoped UpperHalfPlane Topology OnePoint Real MatrixGroups

open CongruenceSubgroup UpperHalfPlane ModularGroup

lemma no_open (f : ℍ → ℝ) (N : ℕ) [NeZero N]
    (cf : Continuous f) (inv : ∀ γ ∈ Gamma N, ∀ z, f (γ • z) = f z)
    (tail : ∀ u, Tendsto f (cuspFilter u) (𝓝 0)) :
    ¬ IsOpen (Set.range f) := by
  intro hf
  have more (z : ℍ) : ∃ w, |f z| < |f w| := by
    obtain ⟨a, b, ⟨haz, hzb⟩, h⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hf.mem_nhds (Set.mem_range_self z))
    rcases le_total (f z) 0 with hz | hz
    · obtain ⟨t, ht, ht'⟩ := exists_between haz
      obtain ⟨w, rfl⟩ := h ⟨ht, ht'.trans hzb⟩
      exact ⟨w, by rw [abs_of_nonpos hz]; exact (neg_lt_neg ht').trans_le (neg_le_abs _)⟩
    · obtain ⟨t, ht, ht'⟩ := exists_between hzb
      obtain ⟨w, rfl⟩ := h ⟨haz.trans ht, ht'⟩
      exact ⟨w, by rw [abs_of_nonneg hz]; exact ht.trans_le (le_abs_self _)⟩
  obtain ⟨z₀, hz₀⟩ := more default
  have pos : 0 < |f z₀| := lt_of_le_of_lt (abs_nonneg _) hz₀
  have : (Gamma N).Normal := Gamma_normal N
  have low : ∀ᶠ z in atImInfty, ∀ i : SL(2, ℤ) ⧸ Gamma N, |f (i.out • z)| < |f z₀| := by
    refine eventually_all.mpr fun i => ?_
    have t := tendsto_cuspFilter (GQ.int i.out) ∞
    rw [GQ.real_int, cuspFilter_infty] at t
    exact ((tail _).comp t).abs.eventually (gt_mem_nhds (by rwa [abs_zero]))
  obtain ⟨y, hy⟩ := eventually_atTop.1 (eventually_comap.mp low)
  let K := ⋃ i : SL(2, ℤ) ⧸ Gamma N, (i.out • ·) '' truncatedFundamentalDomain y
  have ck : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_truncatedFundamentalDomain y).image
      (continuous_const_smul ((SpecialLinearGroup.mapGL ℝ) i.out))
  have capture (z : ℍ) (hz : |f z₀| ≤ |f z|) : ∃ w ∈ K, f w = f z := by
    obtain ⟨γ, h⟩ := exists_smul_mem_fd z
    let i : SL(2, ℤ) ⧸ Gamma N := ↑γ⁻¹
    have e : f (i.out • γ • z) = f z := by
      have hγ : i.out / γ⁻¹ ∈ Gamma N :=
        QuotientGroup.eq_iff_div_mem.mp (Quotient.out_eq i)
      rw [div_inv_eq_mul] at hγ
      rw [← mul_smul, inv _ hγ]
    refine ⟨_, Set.mem_iUnion.mpr ⟨i, γ • z, ⟨h, ?_⟩, rfl⟩, e⟩
    exact le_of_not_gt fun g => (hy _ g.le _ rfl i).not_ge (by rwa [e])
  obtain ⟨w, hw, e⟩ := capture z₀ le_rfl
  obtain ⟨z, _, hz⟩ := ck.exists_isMaxOn ⟨_, hw⟩ cf.abs.continuousOn
  obtain ⟨u, hu⟩ := more z
  obtain ⟨t, ht, et⟩ := capture u (by rw [← e]; exact le_trans (hz hw) hu.le)
  rw [← et] at hu
  exact hu.not_ge (hz ht)

lemma open_spool (E : EC ℚ) : IsOpen (Set.range E.spool) := by
  have hc : Convex ℝ upperHalfPlaneSet :=
    convex_halfSpace_gt (f := Complex.imLm) ⟨map_add _, map_smul _⟩ 0
  have hd := (UpperHalfPlane.mdifferentiable_iff.mp E.primitive_spool.holo).analyticOnNhd
    isOpen_upperHalfPlaneSet
  rcases hd.is_constant_or_isOpen hc.isPreconnected with ⟨w, hw⟩ | h
  · have e : E.spool = fun _ => w := by
      funext z; simpa using hw z z.im_pos
    obtain rfl : w = 0 := tendsto_nhds_unique tendsto_const_nhds (e ▸ E.tendsto_spool)
    have s := E.qSeries_spool
    rw [e] at s
    have := congrFun (s.unique QSeries.zero one_pos) 1
    simp [EC.an_one] at this
  · have : Set.range E.spool = (E.spool ∘ ofComplex) '' upperHalfPlaneSet := by
      refine le_antisymm ?_ (Set.image_subset_iff.mpr fun _ _ => Set.mem_range_self _)
      rintro _ ⟨z, rfl⟩
      exact ⟨z, z.im_pos, by simp⟩
    exact this.symm ▸ h _ le_rfl isOpen_upperHalfPlaneSet

lemma Comb.some_shock {E : EC ℚ} (c : Comb E) : ∃ u, c.shock u ≠ 0 := by
  by_contra! h
  have h' (u) : c.tone (E.bob u) = 0 := by rw [c.tone_bob, h]; simp
  have : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
  let t := c.tone.toContinuousLinearMap
  apply no_open (c.tone ∘ E.spool) E.conductor
  · exact t.continuous.comp E.primitive_spool.holo.continuous
  · intro γ hγ z
    rw [Function.comp_apply, E.spool_gamma (gamma_le_gamma0 _ hγ), map_add, h', add_zero]
    rfl
  · intro u
    rw [← h' u]
    exact (t.continuous.tendsto _).comp (E.tendsto_bob u)
  · rw [Set.range_comp]
    exact t.isOpenMap (LinearMap.surjective_of_ne_zero c.tone_nonzero) _ (open_spool E)

-- Farey graph connectivity as in OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Primitive (edge_induct).
lemma farey {α : Type} (f : OnePoint ℚ → α)
    (h : ∀ γ, f (GQ.int γ • ↑(0 : ℚ)) = f (GQ.int γ • ∞)) (u) :
    f u = f ∞ := by
  let tip (γ : SL(2, ℤ)) := f (GQ.int γ • ∞)
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∀ γ, tip (γ * g) = tip γ}
      one_mem' := by intro γ; rw [mul_one]
      mul_mem' := by intro g h e e' γ; rw [← mul_assoc, e', e]
      inv_mem' := by intro g e γ; rw [← e (γ * g⁻¹), inv_mul_cancel_right] }
  have gen : Subgroup.closure {S, T} ≤ H := by
    rw [Subgroup.closure_le]
    rintro γ (rfl | hγ)
    · intro γ
      dsimp only [tip]
      rw [map_mul, mul_smul, show GQ.int S • ∞ = ↑(0 : ℚ) by simp [GQ.smul_infty, coe_S]]
      exact h γ
    · obtain rfl : γ = T := hγ
      intro γ
      dsimp only [tip]
      rw [map_mul, mul_smul, show GQ.int T • ∞ = ∞ by simp [coe_T]]
  obtain ⟨γ, rfl⟩ := GQ.exists_int u
  rw [SpecialLinearGroup.SL2Z_generators] at gen
  have : γ ∈ H := gen (by trivial)
  simpa [tip] using this 1

namespace Comb
variable {E : EC ℚ}

theorem drum_exists (c : Comb E) : ∃ γ, c.drum γ ≠ 0 := by
  obtain ⟨u, hu⟩ := c.some_shock
  by_contra! h
  rw [farey c.shock (fun γ => sub_eq_zero.mp (h γ)), c.shock_infty] at hu
  exact hu rfl

lemma drum_same (c : Comb E) {γ δ : Mob}
    (h : γ * δ⁻¹ ∈ Gamma0 E.conductor) : c.drum γ = c.drum δ := by
  rw [← inv_mul_cancel_right γ δ, drum, map_mul, mul_smul, mul_smul,
    c.shock_gamma h, c.shock_gamma h (GQ.int δ • ∞), add_sub_add_right_eq_sub]
  rfl

lemma drum_S (c : Comb E) (γ : Mob) : c.drum (γ * S) = -c.drum γ := by
  rw [drum, map_mul, mul_smul, mul_smul, drum, neg_sub,
    show GQ.int S • ∞ = ↑(0 : ℚ) by simp [GQ.smul_infty, coe_S],
    show GQ.int S • (↑(0 : ℚ) : OnePoint ℚ) = ∞ by simp [GQ.smul_coe, coe_S]]

lemma small_angle (n : ℕ) (hn : 1 ≤ n) (hk : n ≤ 4) :
    ∀ x y : ZMod n, ∃ i : Fin 4, y = x * ((i.val : ℤ) - 1 : ℤ) ∨ -x = y * ((i.val : ℤ) - 1 : ℤ) := by
  interval_cases n <;> decide

lemma shock_half (c : Comb E) (hc : c.e = 1) (u : ℚ) (k : ℤ) (h : -u = u + k) :
    c.shock u = 0 := by
  have h' := c.shock_reflect u
  rw [h, c.shock_period, η, hc] at h'
  linarith

lemma drum_small (c : Comb E) (hc : c.e = 1) (γ : Mob) (i : Fin 4)
    (h : (γ 1 1 : ZMod E.conductor) = γ 1 0 * ((i.val : ℤ) - 1 : ℤ)) :
    c.drum γ = 0 := by
  let δ : Mob := ⟨!![0, -1; 1, (i.val : ℤ) - 1], by simp [det_fin_two]⟩
  have he : γ * δ⁻¹ ∈ Gamma0 E.conductor := by
    simp [Gamma0_mem, δ, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h]
  rw [c.drum_same he, drum, GQ.smul_infty, GQ.smul_coe]
  simp [δ, c.shock_half hc 0 0 (by simp)]
  fin_cases i <;> norm_num [GL2.cuspOf]
  · exact c.shock_half hc _ (-2) (by norm_num)
  · exact c.shock_half hc _ 2 (by norm_num)
  · exact c.shock_half hc _ 1 (by norm_num)

theorem width (c : Comb E) (hc : c.e = 1) : 5 ≤ E.conductor := by
  obtain ⟨γ, hγ⟩ := c.drum_exists
  by_contra! h
  obtain ⟨i, h | h⟩ := small_angle E.conductor E.conductor_pos
    (Nat.le_of_lt_succ h) (γ 1 0) (γ 1 1)
  · exact hγ (c.drum_small hc γ i h)
  · have he := c.drum_small hc (γ * S) i (by
      simpa [coe_S, Matrix.mul_apply, Fin.sum_univ_two] using h)
    rw [c.drum_S, neg_eq_zero] at he
    exact hγ he

end Comb

/-- Convenient for full-level markings, so moduli interpretation
needs no small-level caveat. -/
public theorem five (E : EC ℚ) : 5 ≤ E.conductor := by
  obtain ⟨p⟩ := Pin.nonempty E
  obtain ⟨y, hy⟩ := E.exists_vane (Or.inl rfl)
  exact Comb.width ⟨p, y, hy.ne_zero, 1, by decide, hy.conj⟩ rfl

@[expose] public def twirl (γ : Mob) : Mob :=
  ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    have h := γ.property
    rw [det_fin_two] at h
    simpa [det_fin_two] using h⟩

/-- Reflection calculation on a translated cusp pair, also useful
for radial coefficients. -/
public lemma farey_reflect {α : Type} (γ : Mob) (f g : OnePoint ℚ → α)
    (h : ∀ x : ℚ, f (-x : ℚ) = g x) (h' : f ∞ = g ∞) :
    f (GQ.int (twirl γ) • ↑(0 : ℚ)) = g (GQ.int γ • ↑(0 : ℚ)) ∧
    f (GQ.int (twirl γ) • ∞) = g (GQ.int γ • ∞) := by
  have a (x y : ℚ) : f (GL2.cuspOf (-x) y) = g (GL2.cuspOf x y) := by
    by_cases hy : y = 0 <;> simp [GL2.cuspOf, hy, neg_div, h', h]
  have b (x y : ℚ) : GL2.cuspOf x (-y) = GL2.cuspOf (-x) y := by
    simp [GL2.cuspOf, div_neg, neg_div]
  simp [GQ.smul_coe, GQ.smul_infty, twirl, b, a]

namespace Comb

variable {E : EC ℚ}

lemma drum_flip (c : Comb E) (γ : Mob) : c.drum (twirl γ) = c.η * c.drum γ := by
  obtain ⟨l, r⟩ := farey_reflect γ c.shock (fun x => c.η * c.shock x)
    c.shock_reflect (by simp)
  rw [drum, l, r, drum, mul_sub]

end Comb

open Comb in
/-- Pick translated paths with prescribed pairing (up to scale) for both signs. -/
public theorem couple {E : EC ℚ} (c d : Comb E) (hc : c.e = 1) (hd : d.e = -1) :
    ∃ (ι : Type) (_ : Fintype ι) (β : ι → ℤ) (γ : ι → Mob) (b : ℤ),
      b ≠ 0 ∧ ∑ i, β i * c.drum (γ i) = -b ∧ ∑ i, β i * d.drum (γ i) = -b := by
  obtain ⟨γ, hg⟩ := c.drum_exists
  obtain ⟨δ, hd'⟩ := d.drum_exists
  refine ⟨Fin 4, inferInstance, ![d.drum δ, -d.drum δ, c.drum γ, c.drum γ],
    ![γ, twirl γ, δ, twirl δ], -(2 * c.drum γ * d.drum δ), by simp [hg, hd'], ?_, ?_⟩
  · simp [Fin.sum_univ_succ, drum_flip, Comb.η, hc]; ring
  · simp [Fin.sum_univ_succ, drum_flip, Comb.η, hd]; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
