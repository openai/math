module

public import OAI.LieTheory.Langlands.Jet
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.LieTheory.Langlands.Local

/-!
# Jet bounds under invariant derivatives
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg Set

lemma norm_iterated_comp_le_at {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {d i : ℕ} {q : E → D} {f : D → F} {x : E} (hf : ContDiff ℝ d f)
    (hq : ContDiffAt ℝ d q x) (hi : i ≤ d) {B C : ℝ}
    (hB : ∀ j ≤ i, ‖iteratedFDeriv ℝ j f (q x)‖ ≤ B)
    (hC : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j q x‖ ≤ C ^ j) :
    ‖iteratedFDeriv ℝ i (f ∘ q) x‖ ≤ i.factorial * B * C ^ i := by
  obtain ⟨s, hs, h⟩ := hq.contDiffOn le_rfl (by simp)
  have hx : x ∈ interior s := mem_interior_iff_mem_nhds.mpr hs
  rw [← iteratedFDerivWithin_of_isOpen i isOpen_interior hx]
  refine norm_iteratedFDerivWithin_comp_le hf.contDiffOn (h.mono interior_subset)
    (by exact_mod_cast hi) uniqueDiffOn_univ isOpen_interior.uniqueDiffOn
    (mapsTo_univ ..) hx (by simpa only [iteratedFDerivWithin_univ]) ?_
  intro j h1 h2
  rw [iteratedFDerivWithin_of_isOpen j isOpen_interior hx]
  exact hC j h1 h2

variable [IsMatrixLie G]

variable (F) in
lemma PlotAt.jet_bound {p : E → G} {x : E} {d : ℕ} (hp : PlotAt d p x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ f : G → F, IsC d f → ∀ (g : G) (B : ℝ),
      (∀ i ≤ d, ‖leftJet i f (g * p y)‖ ≤ B) →
      ∀ i ≤ d, ‖iteratedFDeriv ℝ i (fun z => f (g * p z)) y‖ ≤ C * B := by
  let q (z : E × E) := (p z.1)⁻¹ * p z.2
  have hq : PlotAt d q (x, x) :=
    ((show PlotAt d p (x, x).1 from hp).comp contDiffAt_fst).inv.mul
      ((show PlotAt d p (x, x).2 from hp).comp contDiffAt_snd)
  let u := fun y z => log (q (y, z))
  have hu0 (y) : u y y = 0 := by simp [u, q]
  have hu : ContDiffAt ℝ d (Function.uncurry u) (x, x) := by
    simpa [q] using! hq.2
  obtain ⟨b, hb⟩ := ((finite_Iic d).image
    (fun j => ‖iteratedFDeriv ℝ j (u x) x‖)).bddAbove
  let c := max 1 (b + 1)
  have hc : 1 ≤ c := le_max_left ..
  have hc0 := zero_le_one.trans hc
  have hdia : Tendsto (fun y => (y, y)) (𝓝 x) (𝓝 (x, x)) :=
    tendsto_id.prodMk_nhds tendsto_id
  have hevent : ∀ᶠ y in 𝓝 x, ∀ j ∈ Iic d, ‖iteratedFDeriv ℝ j (u y) y‖ < c := by
    refine (eventually_all_finite (finite_Iic d)).mpr fun j hj => ?_
    have hle : (0 : WithTop ℕ∞) + j ≤ d := by
      rw [zero_add]
      exact_mod_cast mem_Iic.mp hj
    have ht : ContinuousAt (fun z : E × E => iteratedFDeriv ℝ j (u z.1) z.2) (x, x) :=
      (contDiffAt_iteratedFDeriv_slice hu hle).continuousAt
    exact hdia.eventually (ht.norm.eventually (gt_mem_nhds
      (((hb ⟨j, hj, rfl⟩).trans_lt (lt_add_one b)).trans_le (le_max_right ..))))
  refine ⟨d.factorial * c ^ d, by positivity, ?_⟩
  have hd : (d : WithTop ℕ∞) ≠ ∞ := by simp
  filter_upwards [hevent, hdia.eventually (hu.eventually hd), hp.eventually hd]
    with y hy huy hpy
  intro f hf g B hB i hi
  have hy' : ContDiffAt ℝ d (u y) y :=
    huy.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hB0 := (norm_nonneg _).trans (hB d le_rfl)
  have he' : (fun z => f (g * p z)) =ᶠ[𝓝 y]
      (fun Y => f (g * p y * exp Y)) ∘ u y := by
    have ht : Tendsto (fun z => (p y)⁻¹ * p z) (𝓝 y) (𝓝 1) := by
      simpa using! (continuousAt_const.mul hpy.1 (f := fun _ => (p y)⁻¹)).tendsto
    filter_upwards [ht.eventually eventually_exp_log] with z hz
    simp only [Function.comp_apply, u, q, hz, mul_assoc, mul_inv_cancel_left]
  rw [(he'.iteratedFDeriv ℝ i).eq_of_nhds]
  calc
    _ ≤ i.factorial * B * c ^ i := norm_iterated_comp_le_at (hf _) hy' hi
      (fun j hj => by rw [hu0]; exact hB j (hj.trans hi))
      (fun j h1 hj => (hy j (hj.trans hi)).le.trans (le_self_pow₀ hc (by omega)))
    _ ≤ d.factorial * B * c ^ d :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.factorial_le hi) hB0)
        (pow_le_pow_right₀ hc hi) (by positivity) (by positivity)
    _ = _ := mul_right_comm ..

lemma norm_iterated_slice_fderiv {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {q : E × D → F} {i : ℕ} (hq : ContDiff ℝ (i + 1) q) (v : D) :
    ‖iteratedFDeriv ℝ i (fun x => fderiv ℝ (fun y => q (x, y)) 0 v) 0‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (i + 1) q 0‖ := by
  let L := ContinuousLinearMap.inl ℝ E D
  let w : E × D := (0, v)
  have he : (fun x => fderiv ℝ (fun y => q (x, y)) 0 v) =
      (fun x => ((fderiv ℝ q) ∘ L) x w) := by
    ext x
    have hx := hq.differentiable (by simp) (x, 0)
    have h := hx.hasFDerivAt.comp (0 : D)
      ((hasFDerivAt_const x (0 : D)).prodMk (hasFDerivAt_id _))
    exact DFunLike.congr_fun h.fderiv v
  have hq' : ContDiff ℝ i (fderiv ℝ q) := hq.fderiv_right le_rfl
  rw [he]
  refine (norm_iteratedFDeriv_clm_apply_const
    (hq'.comp L.contDiff).contDiffAt le_rfl).trans ?_
  rw [L.iteratedFDeriv_comp_right hq' _ le_rfl, map_zero,
    ← norm_iteratedFDeriv_fderiv, show ‖w‖ = ‖v‖ by simp [w]]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun x => by simp [L])
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL))

variable (G F) in
lemma jet_leftDeriv_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : G → F, IsC (d + 1) f → ∀ (g : G) (B : ℝ),
      (∀ i ≤ d + 1, ‖leftJet i f g‖ ≤ B) →
      ∀ X, ∀ i ≤ d, ‖leftJet i (leftDeriv X f) g‖ ≤ ‖X‖ * (C * B) := by
  let p (z : LieAlg G × LieAlg G) := exp z.1 * exp z.2
  have hp (z) : PlotAt (↑(d + 1 : ℕ)) p z :=
    (plotAt_exp.comp contDiffAt_fst).mul (plotAt_exp.comp contDiffAt_snd)
  obtain ⟨C, hc, hb⟩ := (hp 0).jet_bound F
  refine ⟨C, hc, fun f hf g B hB X i hi => ?_⟩
  have hf' : IsC (↑(d + 1 : ℕ)) f := by simpa using hf
  let q := fun z => f (g * p z)
  have hq : ContDiff ℝ (↑(d + 1 : ℕ)) q :=
    contDiff_iff_contDiffAt.mpr fun z => hf'.comp_plotAt ((plotAt_const g).mul (hp z))
  have he : (fun Y => leftDeriv X f (g * exp Y)) =
      (fun Y => fderiv ℝ (fun Z => q (Y, Z)) 0 X) := by
    simp only [leftDeriv, leftD, q, p, mul_assoc]
  rw [leftJet, he]
  have hlo : (i : WithTop ℕ∞) + 1 ≤ ↑(d + 1 : ℕ) := by
    exact_mod_cast Nat.add_le_add_right hi 1
  refine (norm_iterated_slice_fderiv (hq.of_le hlo) X).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact hb.self_of_nhds f hf' g B (by simpa [p]) _ (Nat.add_le_add_right hi 1)

variable (G F) in
lemma smoothNorm_leftDeriv_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : G → F, IsC (d + 1) f → HasCompactSupport f →
      ∀ X, smoothNorm d (leftDeriv X f) ≤ ‖X‖ * (C * smoothNorm (d + 1) f) := by
  obtain ⟨C, hc, hb⟩ := jet_leftDeriv_bound G F d
  refine ⟨C, hc, fun f hf hs X => smoothNorm_le fun i hi g =>
    hb f hf g _ (fun j hj => norm_leftJet_le_smoothNorm ?_ hs hj g) X i hi⟩
  simpa using hf

end OAI.LieTheory.Langlands
