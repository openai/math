module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterStationConcord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Roots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Setup
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools

/-!
# Tangency at the station for Theorem C

We justify the adapted-coordinate hypothesis in `PinStation` using the
symplectic structure and the absence of nonzero bounded linear orbits on
the hyperbolic normal. This is elementary linear algebra; we use a
compactness argument instead of Jordan or spectral theory.

Then we translate the pin statuses from the calibration, using the
bicharacteristic flow; the linearized return on slope states tangent to
nullity is a quotient of the homogeneous linearized return, even when
the slope return uses the *physical* metric. This gives `Orbital` at any
station with a pin tangency in the normalized metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false
noncomputable section

section

open Set Filter
open scoped Topology FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Hyperbolic splitting by long orbit segments

Suppose invertible dynamics has no bounded two-way orbit other than zero.
For a solution on a long segment, the difference between the endpoints
controls the whole segment (`segment`). This is compactness — either the
peak is far from the ends and we can test the window gap (`window`) at
the peak, or it's near an end and we can test across the jump. In particular
the periodic boundary condition is nonsingular. Solving instead with
prescribed jump, then passing to the limit of long segments, gives a
decomposition of the jump into stable and unstable components (`split`).
-/

namespace Split

/-- Forward-decaying subspace. -/
def decays (A : E ≃L[ℝ] E) : Submodule ℝ E where
  carrier := {x | Tendsto (fun j : ℤ => (A ^ j) x) atTop (𝓝 0)}
  zero_mem' := by
    simp only [mem_ofPred_eq, map_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    simp only [mem_ofPred_eq, map_add] at *
    simpa only [add_zero] using hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [mem_ofPred_eq, map_smul] at *
    simpa only [smul_zero] using hx.const_smul c

variable [FiniteDimensional ℝ E]

def Hyper (A : E ≃L[ℝ] E) : Prop :=
  ∀ (x : E) (C : ℝ), (∀ j : ℤ, ‖(A ^ j) x‖ ≤ C) → x = 0

variable {A : E ≃L[ℝ] E}

omit [FiniteDimensional ℝ E] in
lemma it_add (i j : ℤ) (x : E) : (A ^ (i + j)) x = (A ^ i) ((A ^ j) x) := by
  rw [zpow_add]; rfl

omit [FiniteDimensional ℝ E] in
lemma Hyper.inv (h : Hyper A) : Hyper A⁻¹ := by
  intro x C hb
  exact h x C fun j => by simpa only [inv_zpow, zpow_neg, inv_inv] using hb (-j)

lemma Hyper.decay (h : Hyper A) (x : E) (C : ℝ) (hb : ∀ j : ℤ, 0 ≤ j → ‖(A ^ j) x‖ ≤ C) :
    x ∈ decays A := by
  refine (tendsto_iff_ultrafilter ..).mpr fun u hu => ?_
  have bd : ∀ᶠ i : ℤ in u, (A ^ i) x ∈ Metric.closedBall (0 : E) C := by
    apply hu
    filter_upwards [eventually_ge_atTop 0] with i hi
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb i hi
  obtain ⟨y, -, hy⟩ := compact_lim (isCompact_closedBall ..) bd
  suffices y = 0 by rwa [← this]
  refine h y C fun j => le_of_tendsto (((A ^ j).continuous.continuousAt.tendsto.comp hy).norm) ?_
  apply hu
  filter_upwards [eventually_ge_atTop (-j)] with i hi
  simpa only [it_add, Function.comp_apply] using hb (j + i) (by omega)

lemma Hyper.window (h : Hyper A) :
    ∃ m : ℤ, 0 ≤ m ∧ ∀ x : E, ∃ j ∈ Icc (-m) m, 2 * ‖x‖ ≤ ‖(A ^ j) x‖ := by
  have ev : ∀ᶠ m : ℤ in atTop, ∀ x : E, ‖x‖ = 1 → ∃ j ∈ Icc (-m) m, 2 ≤ ‖(A ^ j) x‖ := by
    refine ev_all_ultra fun u hu x => Ultrafilter.eventually_imp.mpr fun hx => ?_
    have hx' : ∀ᶠ m in u, x m ∈ Metric.sphere (0 : E) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hx
    obtain ⟨y, hy, ty⟩ := compact_lim (isCompact_sphere ..) hx'
    have ne : y ≠ 0 := by rintro rfl; simp at hy
    obtain ⟨j, hj⟩ := not_forall.mp (mt (h y 2) ne)
    have large := ((A ^ j).continuous.continuousAt.tendsto.comp ty).norm.eventually
      (le_mem_nhds (not_le.mp hj))
    filter_upwards [large, (eventually_ge_atTop (max j (-j))).filter_mono hu]
      with m hm hm'
    exact ⟨j, ⟨by omega, by omega⟩, hm⟩
  obtain ⟨m, m0, hm⟩ := ((eventually_ge_atTop 0).and ev).exists
  refine ⟨m, m0, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, ⟨neg_nonpos.mpr m0, m0⟩, by simp⟩
  have hpos := norm_pos_iff.mpr hx
  have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  obtain ⟨j, hj, hj'⟩ := hm _ h1
  refine ⟨j, hj, ?_⟩
  rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    ← div_eq_inv_mul, le_div_iff₀ hpos] at hj'

/-- Long finite orbit segments are controlled by their endpoint mismatch. -/
lemma Hyper.segment (h : Hyper A) :
    ∃ C : ℝ, ∀ᶠ n : ℤ in atTop, ∀ x : E, ∀ j ∈ Icc 0 n,
      ‖(A ^ j) x‖ ≤ C * ‖x - (A ^ n) x‖ := by
  obtain ⟨m, m0, gap⟩ := h.window
  obtain ⟨j, -, hmax⟩ := exists_max_image (Icc (-m) m)
    (fun j => ‖(A ^ j).toContinuousLinearMap‖) (finite_Icc ..)
    (nonempty_Icc.mpr ((neg_nonpos.mpr m0).trans m0))
  let C := ‖(A ^ j).toContinuousLinearMap‖
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn x j' hj'
  obtain ⟨i, ⟨i0, hi⟩, top⟩ := exists_max_image (Icc 0 n)
    (fun j => ‖(A ^ j) x‖) (finite_Icc ..) ⟨j', hj'⟩
  refine (top j' hj').trans ?_
  have seam (k : ℤ) (hk : k ∈ Icc (-m) m) :
      ‖(A ^ k) x - (A ^ (k + n)) x‖ ≤ C * ‖x - (A ^ n) x‖ := by
    rw [it_add, ← map_sub]
    exact ((A ^ k).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hmax k hk) (norm_nonneg _))
  obtain ⟨k, ⟨kl, kh⟩, large⟩ := gap ((A ^ i) x)
  rw [← it_add, two_mul] at large
  refine le_of_add_le_add_right (large.trans ?_)
  by_cases lo : k + i < 0
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (seam (k+i) ⟨by omega, by omega⟩) (top _ ⟨by omega, by omega⟩))
  by_cases up : n < k + i
  · have hs := seam (k+i-n) ⟨by omega, by omega⟩
    rw [sub_add_cancel, norm_sub_rev] at hs
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hs (top _ ⟨by omega, by omega⟩))
  exact (top _ ⟨by omega, by omega⟩).trans
    (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

lemma Hyper.split (h : Hyper A) (x : E) :
    ∃ y ∈ decays A, ∃ z ∈ decays A⁻¹, y + z = x := by
  obtain ⟨C, segment⟩ := h.segment
  have aux : ∀ᶠ n : ℤ in atTop, ∃ y, y - (A ^ n) y = x ∧
      ∀ j ∈ Icc 0 n, ‖(A ^ j) y‖ ≤ C * ‖x‖ := by
    filter_upwards [segment, eventually_ge_atTop 0] with n hn n0
    let L := LinearMap.id - (A ^ n).toLinearMap
    have surj : Function.Surjective L := by
      refine LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp
        (LinearMap.ker_eq_bot'.mpr fun y hy => ?_))
      have hy' : y - (A ^ n) y = 0 := hy
      simpa [hy'] using hn y 0 ⟨le_rfl, n0⟩
    obtain ⟨y, hy⟩ := surj x
    change y - (A ^ n) y = x at hy
    exact ⟨y, hy, hy ▸ hn y⟩
  obtain ⟨y, hy⟩ := aux.choice
  have bd : ∀ᶠ n in atTop, y n ∈ Metric.closedBall (0 : E) (C * ‖x‖) := by
    filter_upwards [hy, eventually_ge_atTop 0] with n hn n0
    simpa [Metric.mem_closedBall] using! hn.2 0 ⟨le_rfl, n0⟩
  obtain ⟨a, -, ha⟩ := compact_lim (isCompact_closedBall ..)
    (bd.filter_mono (Ultrafilter.of_le _))
  refine ⟨a, h.decay _ (C * ‖x‖) fun j hj => ?_, x - a,
    h.inv.decay _ (C * ‖x‖) fun j hj => ?_, add_sub_cancel ..⟩
  · refine le_of_tendsto (((A ^ j).continuous.continuousAt.tendsto.comp ha).norm) ?_
    apply Ultrafilter.of_le
    filter_upwards [hy, eventually_ge_atTop j] with n hn hnj
    exact hn.2 _ ⟨hj, hnj⟩
  · rw [inv_zpow, ← zpow_neg]
    refine le_of_tendsto (((A ^ (-j)).continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub ha)).norm) ?_
    apply Ultrafilter.of_le
    filter_upwards [hy, eventually_ge_atTop j] with n hn hnj
    have eq : x - y n = -((A ^ n) (y n)) := by rw [← hn.1, sub_sub_cancel_left]
    rw [Function.comp_apply, eq, map_neg, norm_neg, ← it_add]
    exact hn.2 _ ⟨by omega, by omega⟩

/-! ## In the symplectic case both spaces have equal dimension -/

variable {W : E →L[ℝ] E →L[ℝ] ℝ}

structure Pairing (A : E ≃L[ℝ] E) (W : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  sep (x : E) : (∀ y, W x y = 0) → x = 0
  invariant (x y : E) : W (A x) (A y) = W x y

omit [FiniteDimensional ℝ E] in
lemma Pairing.inv (w : Pairing A W) : Pairing A⁻¹ W where
  sep := w.sep
  invariant x y := by simpa using! (w.invariant (A.symm x) (A.symm y)).symm

omit [FiniteDimensional ℝ E] in
lemma decay_nat {x : E} (hx : x ∈ decays A) :
    Tendsto (fun j : ℕ => (A ^ j) x) atTop (𝓝 0) := by
  change Tendsto _ _ _ at hx
  simpa only [Function.comp_def, zpow_natCast] using hx.comp tendsto_natCast_atTop_atTop

omit [FiniteDimensional ℝ E] in
lemma Pairing.zero (w : Pairing A W) {x y : E} (hx : x ∈ decays A) (hy : y ∈ decays A) :
    W x y = 0 := by
  have eq (j : ℕ) : W ((A ^ j) x) ((A ^ j) y) = W x y := by
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih => rw [pow_succ']; exact (w.invariant _ _).trans ih
  have hc : Continuous (fun p : E × E => W p.1 p.2) :=
    (W.continuous.comp continuous_fst).clm_apply continuous_snd
  have lim : Tendsto (fun _ : ℕ => W x y) atTop (𝓝 (W x y)) := tendsto_const_nhds
  refine tendsto_nhds_unique lim ?_
  simpa only [Function.comp_def, eq, map_zero] using!
    hc.continuousAt.tendsto.comp ((decay_nat hx).prodMk_nhds (decay_nat hy))

lemma Hyper.direct (h : Hyper A) (w : Pairing A W)
    {x : E} (hp : x ∈ decays A) (hn : x ∈ decays A⁻¹) : x = 0 := by
  refine w.sep x fun y => ?_
  obtain ⟨z, hz, r, hr, rfl⟩ := h.split y
  rw [map_add, w.zero hp hz, w.inv.zero hn hr, add_zero]

open Module

lemma Hyper.rank_le (h : Hyper A) (w : Pairing A W) :
    finrank ℝ (decays A) ≤ finrank ℝ (decays A⁻¹) := by
  let ω := (ContinuousLinearMap.coeLM ℝ).comp W.toLinearMap
  let L : decays A →ₗ[ℝ] Dual ℝ (decays A⁻¹) :=
    ω.compl₁₂ (decays A).subtype (decays A⁻¹).subtype
  have hi : Function.Injective L := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx =>
      Subtype.ext (w.sep x fun y => ?_))
    obtain ⟨z, hz, r', hr, rfl⟩ := h.split y
    rw [map_add, w.zero x.property hz, zero_add]
    exact DFunLike.congr_fun hx ⟨r', hr⟩
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq Subspace.dual_finrank_eq

lemma Hyper.rank (h : Hyper A) (w : Pairing A W) :
    2 * finrank ℝ (decays A) = finrank ℝ E := by
  have h1 := h.rank_le w
  have h2 := h.inv.rank_le w.inv
  rw [inv_inv] at h2
  have hs : decays A ⊔ decays A⁻¹ = ⊤ :=
    top_unique fun x _ => Submodule.mem_sup.mpr (h.split x)
  have hi : decays A ⊓ decays A⁻¹ = ⊥ :=
    bot_unique fun x hx => (Submodule.mem_bot ..).mpr (h.direct w hx.1 hx.2)
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (decays A) (decays A⁻¹)
  rw [hs, hi, finrank_top, finrank_bot] at ht
  omega

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : F ≃L[ℝ] F} {J : E →L[ℝ] F}

/-- An injective invariant chart conjugates powers on its image. -/
lemma lift (hi : Function.Injective J) (h : ∀ x, ∃ y, J y = B (J x)) :
    ∃ A : E ≃L[ℝ] E, ∀ x, J (A x) = B (J x) := by
  choose f hf using h
  let L : E →ₗ[ℝ] E := {
    toFun := f
    map_add' x y := hi (by rw [hf, map_add, map_add, map_add, hf, hf])
    map_smul' r x := hi (by simp only [hf, map_smul, RingHom.id_apply])
  }
  have inj : Function.Injective L := fun x y he => hi (B.injective <| by
    rw [← hf, ← hf]; exact congrArg J he)
  exact ⟨(LinearEquiv.ofBijective L ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
    ).toContinuousLinearEquiv, hf⟩

omit [FiniteDimensional ℝ E] in
lemma semi_inv (h : ∀ x, J (A x) = B (J x)) (x : E) :
    J (A⁻¹ x) = B⁻¹ (J x) :=
  B.injective (by
    rw [← h]
    change J (A (A.symm x)) = B (B.symm (J x))
    simp)

omit [FiniteDimensional ℝ E] in
lemma semi_pow (h : ∀ x, J (A x) = B (J x)) (n : ℕ) (x : E) :
    J ((A ^ n) x) = (B ^ n) (J x) := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ih (A x)).trans (congrArg _ (h x))

omit [FiniteDimensional ℝ E] in
lemma semi_zpow (h : ∀ x, J (A x) = B (J x)) (n : ℤ) (x : E) :
    J ((A ^ n) x) = (B ^ n) (J x) := by
  cases n with
  | ofNat n => simpa using semi_pow h n x
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    exact semi_inv (semi_pow h _) x

lemma semi_decay (hi : Function.Injective J) (h : ∀ x, J (A x) = B (J x))
    {x : E} (hx : J x ∈ decays B) : x ∈ decays A := by
  have emb := LinearMap.isClosedEmbedding_of_injective (f := J.toLinearMap)
    (LinearMap.ker_eq_bot.mpr hi)
  refine emb.isEmbedding.tendsto_nhds_iff.mpr ?_
  change Tendsto (fun j : ℤ => J ((A ^ j) x)) atTop (𝓝 (J 0))
  simp only [semi_zpow h, map_zero]
  exact hx

omit [FiniteDimensional ℝ E] in
lemma decays_step {x : E} (hx : x ∈ decays A) : A x ∈ decays A := by
  change Tendsto _ _ _ at hx ⊢
  refine (hx.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).congr fun j => ?_
  simp only [Function.comp_apply, id, it_add, zpow_one]

/-- Extract coordinates on the stable subspace. -/
lemma Hyper.coords (h : Hyper A) (w : Pairing A W) (dim : finrank ℝ E = 4) :
    ∃ (p : V 2 →L[ℝ] E) (S : V 2 ≃L[ℝ] V 2),
      Function.Injective p ∧
      (∀ x, p x ∈ decays A) ∧
      (∀ x, p (S x) = A (p x)) ∧
      (∀ x, Tendsto (fun n : ℕ => (S ^ n) x) atTop (𝓝 0)) := by
  have rank := h.rank w
  have deq : finrank ℝ (V 2) = finrank ℝ (decays A) := by simp [V]; omega
  let e := ContinuousLinearEquiv.ofFinrankEq deq
  let p := (decays A).subtypeL ∘L e.toContinuousLinearMap
  have hi : Function.Injective p := Subtype.val_injective.comp e.injective
  have hs (x) : p x ∈ decays A := (e x).property
  obtain ⟨S, eq⟩ := lift (B := A) hi (fun x =>
    ⟨_, congrArg Subtype.val (e.apply_symm_apply ⟨_, decays_step (hs x)⟩)⟩)
  exact ⟨p, S, hi, hs, eq, fun x => decay_nat (semi_decay hi eq (hs x))⟩

/-- Symplectically remove two neutral dimensions. The return on the
skew-orthogonal complement gets the induced pairing (again nondegenerate).
This gives the four-dimensional hyperbolic case. -/
lemma complement (w : Pairing A W) (skew : ∀ x y, W x y = -W y x)
    (dim : finrank ℝ E = 6) (r c : E)
    (hr : A r = r) (hc : ∃ a : ℝ, A c = c + a • r) (hne : W r c ≠ 0)
    (hyp : ∀ x : E, W r x = 0 → W c x = 0 → ∀ C : ℝ,
      (∀ n : ℤ, ‖(A ^ n) x‖ ≤ C) → x = 0) :
    ∃ (H : Submodule ℝ E) (B : H ≃L[ℝ] H) (V : H →L[ℝ] H →L[ℝ] ℝ),
      (∀ x : H, W r x = 0 ∧ W c x = 0) ∧
      (∀ x : H, (B x : E) = A x) ∧
      finrank ℝ H = 4 ∧ Hyper B ∧ Pairing B V := by
  let π := ((W r).prod (W c)).toLinearMap
  let H := π.ker
  have alt (x) : W x x = 0 := by linarith [skew x x]
  have surj (z : ℝ × ℝ) :
      π ((z.1 / W r c) • c - (z.2 / W r c) • r) = z := by
    change (W r _, W c _) = _
    simp [map_sub, alt, smul_eq_mul, skew c r, div_mul_cancel₀ _ hne]
  have mem (x : H) : W r x = 0 ∧ W c x = 0 := by
    have t : π x = 0 := x.property
    exact ⟨congrArg Prod.fst t, congrArg Prod.snd t⟩
  have inv (x : H) : A x ∈ H := by
    have tr : W r (A x) = 0 := by
      simpa only [hr] using (w.invariant r x).trans (mem x).1
    have tc : W c (A x) = 0 := by
      obtain ⟨a, ha⟩ := hc
      simpa [ha, tr] using (w.invariant c x).trans (mem x).2
    change (W r (A x), W c (A x)) = (0,0)
    rw [tr, tc]
  obtain ⟨B, eq⟩ := lift (J := H.subtypeL) (B := A) Subtype.val_injective
    (fun x => ⟨⟨_, inv x⟩, rfl⟩)
  let V := H.subtypeL.precomp ℝ (τ := RingHom.id ℝ) (ρ := RingHom.id ℝ) ∘L W ∘L H.subtypeL
  refine ⟨H, B, V, mem, eq, ?_, ?_, ?_⟩
  · have rank := π.finrank_range_add_finrank_ker
    rw [dim, LinearMap.range_eq_top.mpr (fun z => ⟨_, surj z⟩),
      finrank_top, finrank_prod, finrank_self] at rank
    exact Nat.add_left_cancel rank
  · intro x C hb
    refine Subtype.ext (hyp x (mem x).1 (mem x).2 C fun n => ?_)
    have he : ((B ^ n) x : E) = (A ^ n) x := semi_zpow eq n x
    rw [← he]
    exact hb n
  · constructor
    · intro x hx
      refine Subtype.ext (w.sep x fun y => ?_)
      let y' := ((π y).1 / W r c) • c - ((π y).2 / W r c) • r
      have hm : y - y' ∈ H := by
        change π _ = 0
        rw [map_sub, surj, sub_self]
      have ht : W x (y - y') = 0 := hx ⟨_, hm⟩
      have hy : W x y' = 0 := by simp [y', skew x c, skew x r, (mem x).1, (mem x).2]
      rwa [map_sub, hy, sub_zero] at ht
    · intro x y
      change W (H.subtypeL (B x)) (H.subtypeL (B y)) = _
      rw [eq, eq, w.invariant]
      rfl

lemma eventual_small (A : E ≃L[ℝ] E)
    (h : ∀ x, Tendsto (fun n : ℕ => (A ^ n) x) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ‖(A ^ n).toContinuousLinearMap‖ < 1 := by
  let L : (E →L[ℝ] E) →ₗ[ℝ] E → E := {
    toFun := fun f => f
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have emb := LinearMap.isClosedEmbedding_of_injective (f := L)
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have ht : Tendsto (fun n : ℕ => (A ^ n).toContinuousLinearMap) atTop (𝓝 0) :=
    emb.isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr h)
  exact ht.norm.eventually (gt_mem_nhds (by simp))

lemma pinLinear_pow {L : QPX →L[ℝ] QPX} (S : V 2 ≃L[ℝ] V 2) (U : V 3 ≃L[ℝ] V 3)
    (hs : ∀ x, Tendsto (fun n : ℕ => (S ^ n) x) atTop (𝓝 0))
    (hu : ∀ y, Tendsto (fun n : ℕ => (U ^ n) y) atTop (𝓝 0))
    (h : ∀ x y z, L (x, U y, z) = (S x, y, z)) :
    ∃ m : ℕ, 0 < m ∧ PinLinear (L ^ m) := by
  have step (x y z) : L (x,y,z) = (S x, U⁻¹ y, z) := by
    simpa using! h x (U.symm y) z
  have it (m : ℕ) (x y z) : (L ^ m) (x,y,z) = ((S ^ m) x, (U⁻¹ ^ m) y, z) := by
    induction m with
    | zero => simp only [pow_zero]; rfl
    | succ m ih =>
      simp only [pow_succ', mul_apply_eq_comp, ih]
      exact step _ _ z
  obtain ⟨m, hm, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((eventual_small S hs).and (eventual_small U hu))).exists
  refine ⟨m, hm, (S^m).toContinuousLinearMap, (U^m).symm, h1, h2, ?_⟩
  simp only [inv_pow] at it
  exact fun p => it m p.1 p.2.1 p.2.2

/-- Add a spare expanding dimension (working with the inverse map). -/
lemma extend (e : V 3 ≃L[ℝ] V 2 × ℝ) (U : V 2 ≃L[ℝ] V 2)
    (hu : ∀ y, Tendsto (fun n : ℕ => (U ^ n) y) atTop (𝓝 0)) :
    ∃ U' : V 3 ≃L[ℝ] V 3, (∀ y, Tendsto (fun n : ℕ => (U' ^ n) y) atTop (𝓝 0)) ∧
      ∀ y, e (U' y) = (U (e y).1, 2⁻¹ * (e y).2) := by
  let v : ℝˣ := Units.mk0 _ (show (2:ℝ)⁻¹ ≠ 0 by simp)
  let m : ℝ ≃L[ℝ] ℝ := v • ContinuousLinearEquiv.refl ℝ ℝ
  let U' := (e.trans (U.prodCongr m)).trans e.symm
  have eq (y) : e (U' y) = (U (e y).1, 2⁻¹ * (e y).2) := e.apply_symm_apply _
  refine ⟨U', fun y => e.toHomeomorph.isEmbedding.tendsto_nhds_iff.mpr ?_, eq⟩
  have it (n : ℕ) : e ((U' ^ n) y) = ((U ^ n) (e y).1, 2⁻¹ ^ n * (e y).2) := by
    induction n with
    | zero => simp only [pow_zero, one_mul]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ']
      change e (U' ((U' ^ n) y)) = _
      rw [eq, ih, mul_assoc]
      rfl
  change Tendsto (fun n : ℕ => e ((U' ^ n) y)) _ (𝓝 (e 0))
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by positivity) (by norm_num)
  simp only [it, map_zero]
  exact (hu (e y).1).prodMk_nhds (by simpa using t.mul_const (e y).2)

end Split

/-! ## Slope-adapted coordinates from homogeneous ray dynamics -/

open Split Slope Module

/-- Transfer the splitting through a map `B` from homogeneous ray variations
to slope variations. It kills the radial direction `r`, while its image
lies in the kernel of the linearized defect `b`. We have a symplectic
return `A` preserving `r`, with a center vector `c` fixed modulo `r`, and
a hyperbolic complement. We can take `B c` as center after normalizing
by the contact pairing `α`.

Conclusion: the slope return derivative `D` can be given adapted
coordinates as in `PinStation`, including the correction by a multiple
of the defect to make the spare dimension expanding. -/
theorem adapted_of_symplectic [FiniteDimensional ℝ E]
    (A : E ≃L[ℝ] E) (W : E →L[ℝ] E →L[ℝ] ℝ) (r c : E)
    (sep : ∀ x, (∀ y, W x y = 0) → x = 0)
    (skew : ∀ x y, W x y = -W y x)
    (inv : ∀ x y, W (A x) (A y) = W x y)
    (dim : finrank ℝ E = 6)
    (hr : A r = r) (hc : ∃ a : ℝ, A c = c + a • r) (hne : W r c ≠ 0)
    (hyp : ∀ x : E, W r x = 0 → W c x = 0 → ∀ C : ℝ,
      (∀ n : ℤ, ‖(A ^ n) x‖ ≤ C) → x = 0)
    (B : E →L[ℝ] Z) (D : Z →L[ℝ] Z) (b α : Z →L[ℝ] ℝ)
    (ker : ∀ x, B x = 0 ↔ ∃ a : ℝ, x = a • r)
    (semi : ∀ x, D (B x) = B (A x))
    (null : ∀ x, b (B x) = 0)
    (align : ∀ x, α (B x) = 0 ↔ W r x = 0)
    (v : Z) (vb : b v = 1) (va : α v = 0) :
    ∃ (e : Z ≃L[ℝ] QPX) (d : QPX),
      (∀ L : QPX →L[ℝ] QPX, (∀ x, L (e x) = e (D x) - b x • d) → ∃ m : ℕ, 0 < m ∧ PinLinear (L ^ m)) ∧
      (∀ x, α x = (e x).2.2) := by
  obtain ⟨H, R, W', orth, eq, rank, hyper, pair⟩ :=
    complement ⟨sep, inv⟩ skew dim r c hr hc hne hyp
  obtain ⟨p, S, ip, mp, sp, ts⟩ := hyper.coords pair rank
  obtain ⟨q, U, iq, mq, uq, tu⟩ := hyper.inv.coords pair.inv rank
  have br : B r = 0 := (ker r).mpr ⟨1, (one_smul ℝ r).symm⟩
  have bc : D (B c) = B c := by
    obtain ⟨a, ha⟩ := hc
    rw [semi, ha, map_add, map_smul, br, smul_zero, add_zero]
  -- Center with the right normalization.
  let w := (α (B c))⁻¹ • B c
  have aw : α w = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ((align c).not.mpr hne)]
  have bw : b w = 0 := by simp [w, null]
  have dw : D w = w := by simp [w, bc]

  let g : V 3 ≃L[ℝ] V 2 × ℝ := .ofFinrankEq (by simp [V])
  let P := B ∘L H.subtypeL
  -- Basis matrix on slopes. Stable columns p; unstable columns q
  -- augmented by the extra transverse column v; center w.
  let f : QPX →ₗ[ℝ] Z := {
    toFun := fun t => P (p t.1 + q (g t.2.1).1) + (g t.2.1).2 • v + t.2.2 • w
    map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
    map_smul' x y := by simp [smul_add, mul_smul]
  }
  have af (t) : α (f t) = t.2.2 := by
    have z (x : H) : α (P x) = 0 := (align x).mpr (orth x).1
    change α (P _ + _ • v + _ • w) = _
    rw [map_add, map_smul, aw, map_add, z, map_smul, va]
    simp
  have bf (t) : b (f t) = (g t.2.1).2 := by
    have z (x : H) : b (P x) = 0 := null x
    change b (P _ + _ • v + _ • w) = _
    rw [map_add, map_smul, bw, map_add, z, map_smul, vb]
    simp
  have p0 (x : H) (hx : P x = 0) : x = 0 := by
    obtain ⟨a, ha⟩ := (ker x).mp hx
    have ez := (orth x).2
    rw [ha, map_smul, skew, smul_eq_mul] at ez
    have : a = 0 := (mul_eq_zero.mp ez).resolve_right (neg_ne_zero.mpr hne)
    rw [this, zero_smul] at ha
    exact Subtype.ext ha
  have inj : Function.Injective f := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun t ht => ?_)
    have hz : t.2.2 = 0 := by rw [← af, ht, map_zero]
    have hv : (g t.2.1).2 = 0 := by rw [← bf, ht, map_zero]
    change P (p t.1 + q (g t.2.1).1) + (g t.2.1).2 • v + t.2.2 • w = 0 at ht
    rw [hz, hv, zero_smul, zero_smul, add_zero, add_zero] at ht
    have rel := eq_neg_of_add_eq_zero_left (p0 _ ht)
    have px : p t.1 = 0 := hyper.direct pair (mp _) (by rw [rel]; exact neg_mem (mq _))
    have qy : q (g t.2.1).1 = 0 := neg_eq_zero.mp (rel.symm.trans px)
    refine Prod.ext (ip ?_) (Prod.ext (g.injective ?_) hz)
    · simpa using px
    · simpa using (show g t.2.1 = 0 from Prod.ext (iq (by simpa using qy)) hv)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Z, QPX, V])).mp inj
  let e := (LinearEquiv.ofBijective f ⟨inj, surj⟩).toContinuousLinearEquiv.symm
  -- Choose defect correction for expansion 2 in the extra dimension.
  refine ⟨e, e (D v - (2 : ℝ) • v), ?_, ?_⟩
  · intro L hl
    obtain ⟨T, tt, gt⟩ := extend g U tu
    refine pinLinear_pow S T ts tt fun x y z => ?_
    have ef (a) : e (f a) = a := e.apply_symm_apply a
    rw [← ef (x, T y, z), hl, bf, ← map_smul, ← map_sub, ← ef (S x, y, z)]
    refine congrArg e ?_
    have dp (a : H) : D (P a) = P (R a) := (semi a).trans (congrArg B (eq a).symm)
    have rqu (a) : R (q (U a)) = q a := by rw [uq]; exact R.apply_symm_apply _
    change D (P (p x + q (g (T y)).1) + (g (T y)).2 • v + z • w)
        - (g (T y)).2 • (D v - (2:ℝ) • v) =
        P (p (S x) + q (g y).1) + (g y).2 • v + z • w
    rw [gt, map_add, map_add, dp, map_add R, ← sp, rqu, map_smul, map_smul, dw,
      smul_sub, smul_smul _ _ v]
    have half : 2⁻¹ * (g y).2 * 2 = (g y).2 := by ring
    dsimp only
    rw [half]; abel
  · intro x
    exact (congrArg α (e.symm_apply_apply x)).symm.trans (af (e x))

end

section
/-! ## Nonlinear return and trapping test

Conformal change leaves the homogeneous ray evolution unchanged. Also,
on each section `toSlope` commutes in the literal sense: the spatial
momentum to velocity map is identical. Thus we can run entirely
physical rays as far as slope evolution is concerned, but use exact
periodicity for the homogeneous rays.
-/

namespace Bridge

open Set Filter Bichar Pin
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Periodic gauge `h` and physical gauge `g`. -/
structure Pair (g h : Met) (P : ℝ) : Prop where
  reg : ∀ y, Regular g y
  reg' : ∀ y, Regular h y
  conform : ∀ y, ∃ r : ℝ, 0 < r ∧ g y = r • h y
  period : shift P h = h

namespace Pair

variable {g h : Met} {P s t : ℝ} {e : Phase} {K : Set (V 3)} (p : Pair g h P)
include p

lemma rays_eq : rays g = rays h := by
  unfold rays
  have : domain g = domain h := by simp [domain, p.reg, p.reg']
  rw [this]
  have he : field g = field h := funext (fun (_, _) =>
    field_conformal (Eventually.of_forall p.conform))
  rw [he]

lemma ray_eq : ray g = ray h := by unfold ray; rw [p.rays_eq]
lemma lives_eq : Lives g = Lives h := by unfold Lives; rw [p.rays_eq]

lemma seam : toSlope g (-P) = toSlope g 0 := by
  have eq t : toSlope g t = toSlope h t := by
    funext x
    obtain ⟨_, hr, he⟩ := p.conform (tx t x.1)
    rw [toSlope, he, vel_scale hr]
    rfl
  rw [eq, eq]
  funext x
  have := shift_tx P h (-P) x.1
  rw [p.period, neg_add_cancel] at this
  rw [toSlope, this]; rfl

lemma tracks [Concord] (hl : Lives h s e t) :
    Slope.Lives g s (toSlope g s e) t ∧
    Slope.flow g s (toSlope g s e) t = toSlope g t (ray h s e t) := by
  rw [← p.lives_eq] at hl
  rw [← p.ray_eq]
  exact ⟨hl.lives_toSlope, hl.flow_toSlope⟩

lemma through [Concord] (ht : Through h (cage K) s e t) :
    Slope.Stays g s (toSlope g s e) t K := by
  refine ⟨(p.tracks ht.lives).1, fun u hu => ?_⟩
  rw [(p.tracks (ht.lives.sub hu)).2]
  simpa only [cage, mem_preimage, sp_tx] using! ht.mem u hu

lemma from_slope [Concord] {z : Slope.Z} (hz : Slope.b g s z = 0)
    (ht : Slope.Stays g s z t K) :
    Through h (cage K) s (ofSlope g s z) t := by
  have hl := ht.lives.lives_ofSlope hz (fun _ _ => p.reg _)
  rw [p.lives_eq] at hl
  refine ⟨hl, fun u hu => ?_⟩
  have eq := (p.tracks (hl.sub hu)).2
  rw [(p.reg _).toSlope_ofSlope hz] at eq
  rw [cage, mem_preimage, sp_tx]
  simpa only [eq] using! ht.mem u hu

/-- Any two-way sequence passing the pin-station test concatenates to
a complete projective orbit in the periodic gauge. -/
lemma trap [Concord] (hp : 0 < P) (tan : Tangency h P K e) (f : ℤ → Slope.Z)
    (hf : ∀ i, Slope.Stays g 0 (f i) (-P) K ∧ Slope.b g 0 (f i) = 0 ∧
      Slope.flow g 0 (f i) (-P) = f (i + 1)) :
    f 0 = toSlope g 0 e := by
  let x (i) := ofSlope g 0 (f i)
  have tof (i) : toSlope g 0 (x i) = f i := (p.reg _).toSlope_ofSlope (hf i).2.1
  let T i := Through h (cage K) 0 (x i)
  have shot (i) : T i (-P) := p.from_slope (hf i).2.1 (hf i).1
  have shiftT (i t) : T i t ↔ T (i+1) (t+P) := by
    have he : pRay h 0 (x i) (-P) = x (i+1) := by
      have q := (p.tracks (shot i).lives).2
      rw [tof, (hf i).2.2, p.seam] at q
      symm
      change ofSlope g 0 (f _) = _
      rw [q]
      exact (p.reg _).ofSlope_toSlope (shot i).lives.finish.2
    unfold T
    rw [← (shot i).p_iff, he]
    simpa only [p.period, neg_add_cancel] using
      (through_shift (g := h) (s := -P) (t := t) (e := x (i+1))
        (U := cage K) (W := cage K) P (by simp [cage, sp_add]))
  have alln (n : ℕ) (i) : T i (n * P) ∧ T i (-(n * P)) := by
    induction n generalizing i with
    | zero =>
      rw [Nat.cast_zero, zero_mul, neg_zero, and_self]
      exact (shot i).sub left_mem_uIcc
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      constructor
      · simpa only [sub_add_cancel] using (shiftT _ _).mp (ih (i-1)).1
      · rw [shiftT, neg_add, neg_add_cancel_right]
        exact (ih _).2
  suffices x 0 = e from this ▸ (tof 0).symm
  refine tan.uniq _ ⟨(p.reg _).rad_ofSlope (hf 0).2.1, fun t => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|t|/P)
  obtain ⟨hl,hr⟩ := abs_le.mp ((div_lt_iff₀ hp).mp hn).le
  rcases le_total 0 t with ht|ht
  · exact (alln n 0).1.sub (mem_uIcc_of_le ht hr)
  · exact (alln n 0).2.sub (mem_uIcc_of_ge hl ht)

end Pair

/-! ## Return on homogeneous rays -/

variable {g h : Met} {P : ℝ} {e c : Phase} {K : Set (V 3)}

section

variable (tan : Tangency h P K e)
include tan

lemma fixed : ray h 0 e P = e := by
  have r : rad (ray h 0 e P).2 = 1 := by
    have := tan.neutral
    rw [mult, tan.unit, one_div, inv_eq_one] at this
    exact this
  exact (normed_eq r).symm.trans tan.fixed

variable (per : shift P h = h)
include per

lemma fixed_neg : ray h 0 e (-P) = e := by
  have he := ray_shift P h 0 e (-P)
  rw [per, zero_add, neg_add_cancel] at he
  exact he.trans (by simpa only [fixed tan] using (tan.stays P).lives.back)

lemma exists_equiv :
    ∃ A : Phase ≃L[ℝ] Phase,
      (∀ x, A x = phaseD (ray h) 0 e (-P) x) ∧
      (∀ x, A.symm x = phaseD (ray h) 0 e P x) := by
  have hx := phaseD_shift P h 0 e (-P)
  have hy := phaseD_shift P h (-P) e 0
  rw [per, neg_add_cancel, zero_add] at hx hy
  have h₁ := (tan.stays P).lives.comp_phaseD (tan.stays 0).lives
  have h₂ := (tan.stays (-P)).lives.comp_phaseD (tan.stays 0).lives
  rw [phaseD_self, fixed tan, ← hx] at h₁
  rw [phaseD_self, fixed_neg tan per, hy] at h₂
  exact ⟨.equivOfInverse' _ _ h₁ h₂, fun _ => rfl, fun _ => rfl⟩

end

lemma sep (x : Phase) (hx : ∀ y, dtaut x y = 0) : x = 0 := by
  have h₁ := hx (0, x.1)
  have h₂ := hx (x.2, 0)
  simp [dtaut, taut, dotProduct_self_eq_zero] at h₁ h₂
  exact Prod.ext h₁ h₂

lemma dtaut_rad (e x : Phase) : dtaut (radial e) x = taut e x := by
  simp [dtaut, taut, radial]

section

variable (tan : Tangency h P K e) {A : Phase ≃L[ℝ] Phase}
  (hA : ∀ x, A.symm x = phaseD (ray h) 0 e P x)
include tan hA

lemma fix_rad : A (radial e) = radial e := by
  apply A.symm.injective
  rw [A.symm_apply_apply, hA, (tan.stays P).lives.phaseD_radial, fixed tan]

variable (hc : Center h P e c)
include hc

/-- The projective forward center lifts to a homogeneous backward
center, modulo the radial direction. -/
lemma center_neg : ∃ a : ℝ, A c = c + a • radial e := by
  have he := hc.fixed
  rw [(tan.stays P).lives.p_phaseD_eq, fixed tan, ContinuousLinearMap.comp_apply,
    ← hA, fderiv_normed_unit tan.unit] at he
  have := congrArg A he
  rw [map_sub, A.apply_symm_apply, map_smul, fix_rad tan hA, sub_eq_add_neg, ← neg_smul] at this
  exact ⟨_, this.symm⟩

/-- No bounded two-way orbit on the symplectic complement. -/
lemma hyper (x : Phase) (hr : dtaut (radial e) x = 0) (hcx : dtaut c x = 0)
    (C : ℝ) (hb : ∀ i : ℤ, ‖(A ^ i) x‖ ≤ C) : x = 0 := by
  -- Project the backwards orbit onto normalized representatives,
  -- then read in the opposite direction to apply `HyperSide`.
  let y i := (A ^ (-(i : ℤ))) x
  let N := fderiv ℝ normed e
  have y0 : y 0 = x := by unfold y; rw [neg_zero, zpow_zero]; rfl
  have step (i) : y (i+1) = phaseD (ray h) 0 e P (y i) := by
    unfold y
    rw [neg_add_rev, Split.it_add, zpow_neg, zpow_one, ← hA]
    rfl
  have l := (tan.stays P).lives
  have per : Function.Periodic (fun i => taut e (y i)) 1 := by
    intro i
    dsimp only
    rw [step]
    simpa only [fixed tan] using l.taut_ray (y i)
  have nil : (fun i => N (y i)) = 0 := by
    refine tan.side _ (fun i => ?_) (fun i => ?_)
      ⟨‖N‖ * C, fun i => (N.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb (-i)) (norm_nonneg _))⟩
    · unfold N
      conv_rhs => rw [fderiv_normed_unit tan.unit, map_sub, map_smul,
        l.p_phaseD_radial, smul_zero, sub_zero]
      rw [step, l.p_phaseD_eq, fixed tan]
      rfl
    · unfold N
      rw [fderiv_normed_unit tan.unit]
      have q : taut e (y i) = 0 := by
        rw [dtaut_rad] at hr
        simpa [y0, hr] using per.int_mul i 0
      simpa [taut, radial] using q
  have hx : N x = 0 := by rw [← y0]; exact congrFun nil 0
  unfold N at hx
  rw [fderiv_normed_unit tan.unit, sub_eq_zero] at hx
  rw [hx, dtaut_eq, map_smul, ← dtaut_eq, dtaut_skew,
    dtaut_rad, hc.pair, neg_neg, smul_eq_mul, mul_one] at hcx
  rw [hx, hcx, zero_smul]

end

/-! ## The linearized null-slope hypersurface

We apply `adapted_of_symplectic` with `B` the differential of `toSlope`
at the pin. The center coordinate on slopes is the physical endpoint
pairing; this is just a nonzero multiple of evaluation by the tautological
form at the pin (`anchor`). The linearized null defect is nonzero even
on pure velocity variations (`extra`).
-/

open Slope (Z vec pos)

lemma metric {y} (r : Regular g y) : Coord.IsMetricAt 2 g y :=
  ⟨r.cd, r.sliced_near.mono (fun _ a => a.isSymm), r.sliced.det_ne⟩

def defectD (g : Met) (z : Z) := fderiv ℝ (Slope.b g 0) z

section
open SmoothBranching.Extensions
variable [Slope.API] {z : Z} (r : Regular g (pos 0 z))
include r

lemma diff_defect : HasFDerivAt (Slope.b g 0) (defectD g z) z :=
  (((Slope.contDiffAt_b (metric r)).comp z
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt

lemma defectD_vert (v : V 3) :
    defectD g z (0, v) = -(2 * bil (g (pos 0 z)) (vec z) (tx 0 v)) := by
  let w (t : ℝ) := (z.1, z.2 + t • v)
  have dw : HasDerivAt w (0, v) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z.2
  have w0 : w 0 = z := by simp [w]
  have dv : HasDerivAt (fun t => vec (w t)) (tx 0 v) 0 :=
    (hasDerivAt_const _ _).tx dw.snd
  have db : HasFDerivAt (Slope.b g 0) (defectD g z) (w 0) := by rw [w0]; exact diff_defect r
  refine (db.comp_hasDerivAt 0 dw).unique ?_
  have q := ((hasDerivAt_const _ (g (pos 0 z))).bil dv dv).neg
  have zz : bil 0 (vec z) (vec z) = 0 := by simp [bil]
  rw [w0, zz, zero_add, bil_comm r.sliced.isSymm (tx 0 v), ← two_mul] at q
  exact q

end

def anchor (g : Met) (e : Phase) : Z →L[ℝ] ℝ :=
  (aff (g (tx 0 e.1)) e.2)⁻¹ • tautB e

def slopeD (g : Met) (e : Phase) := fderiv ℝ (toSlope g 0) e

section
variable (r : Regular g (tx 0 e.1)) (ne : e.2 ≠ 0)
include r ne

lemma anchor_eq (w : Z) :
    anchor g e w = bil (g (tx 0 e.1)) (vec (toSlope g 0 e)) (tx 0 w.1) := by
  have q := wav_dot r.sliced ne (tx 0 w.1)
  rw [dot_tx_zero, sp_wav] at q
  change _⁻¹ * (e.2 ⬝ᵥ w.1) = _
  rw [q, inv_mul_cancel_left₀ (aff_neg r.sliced ne).ne]
  rfl

lemma extra [Slope.API] :
    ∃ v, defectD g (toSlope g 0 e) v = 1 ∧ anchor g e v = 0 := by
  let b := defectD g (toSlope g 0 e)
  have h : b (0, e.2) ≠ 0 := by
    have eq := defectD_vert (z := toSlope g 0 e) r e.2
    change b _ = -(2 * bil (g (tx 0 e.1)) _ (tx 0 e.2)) at eq
    rw [eq, ← anchor_eq r ne (e.2, 0)]
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (mul_ne_zero
      (inv_ne_zero (aff_neg r.sliced ne).ne)
      (dotProduct_self_eq_zero.not.mpr ne)))
  refine ⟨(b (0, e.2))⁻¹ • (0, e.2), ?_, ?_⟩
  · rw [map_smul]; exact inv_mul_cancel₀ h
  · rw [map_smul, anchor_eq r ne]
    simp [bil]

variable [Concord]

lemma diff_slope : HasFDerivAt (toSlope g 0) (slopeD g e) e :=
  (r.toSlope_diff ne).hasFDerivAt

lemma align (x : Phase) :
    anchor g e (slopeD g e x) = 0 ↔ dtaut (radial e) x = 0 := by
  have f := (hasFDerivAt_id (𝕜 := ℝ) e).fst
  have eq : (slopeD g e x).1 = x.1 :=
    DFunLike.congr_fun ((diff_slope r ne).fst.unique f) x
  rw [dtaut_rad]
  change _⁻¹ * (e.2 ⬝ᵥ (slopeD g e x).1) = 0 ↔ _
  rw [eq, mul_eq_zero, or_iff_right (inv_ne_zero (aff_neg r.sliced ne).ne)]
  rfl

omit [Concord] in
lemma evdom : ∀ᶠ y in 𝓝 e, (0,y) ∈ domain g :=
  (continuous_const.prodMk continuous_id').continuousAt.eventually
    ((isOpen_domain g).eventually_mem (x := (0,e)) ⟨r, ne⟩)

lemma ker (he : rad e.2 = 1) (x : Phase) :
    slopeD g e x = 0 ↔ ∃ a : ℝ, x = a • radial e := by
  have df := diff_slope r ne
  have dn := (diff_normed ne).hasFDerivAt
  constructor
  · intro hx
    have ev : ofSlope g 0 ∘ toSlope g 0 =ᶠ[𝓝 e] normed :=
      (evdom r ne).mono fun _ hy => hy.1.ofSlope_toSlope hy.2
    have d := (Concord.ofSlope_diff (z := toSlope g 0 e) r (r.b_toSlope ne)).hasFDerivAt.comp e df
    have eq := DFunLike.congr_fun ((dn.congr_of_eventuallyEq ev).unique d) x
    rw [ContinuousLinearMap.comp_apply, hx, map_zero, fderiv_normed_unit he,
      sub_eq_zero] at eq
    exact ⟨_, eq⟩
  · rintro ⟨a,rfl⟩
    rw [map_smul]
    have ev : toSlope g 0 =ᶠ[𝓝 e] toSlope g 0 ∘ normed := Eventually.of_forall fun y => by
      simp [toSlope, normed_snd, vel_dir]
    have d : HasFDerivAt (toSlope g 0) (slopeD g e) (normed e) := by rwa [normed_eq he]
    have eq := DFunLike.congr_fun (df.unique ((d.comp e dn).congr_of_eventuallyEq ev)) (radial e)
    rw [eq, ContinuousLinearMap.comp_apply, fderiv_normed_radial ne, map_zero, smul_zero]

lemma null [Slope.API] (x : Phase) : defectD g (toSlope g 0 e) (slopeD g e x) = 0 := by
  have ev : Slope.b g 0 ∘ toSlope g 0 =ᶠ[𝓝 e] fun _ => 0 :=
    (evdom r ne).mono fun _ hy => hy.1.b_toSlope hy.2
  have d := (diff_defect (z := toSlope g 0 e) r).comp e (diff_slope r ne)
  exact DFunLike.congr_fun (d.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq ev)) x

end

variable [Slope.API]

lemma pinD {z : Z} (r : Regular g (pos 0 z)) (l : Slope.Lives g 0 z (-P))
    (f : Z ≃L[ℝ] QPX) (d : QPX) (x : Z) :
    fderiv ℝ (pinMap P g z f d) 0 (f x) =
      f (Slope.Dflow g 0 z (-P) x) - defectD g z x • d := by
  let a (y : QPX) := z + f.symm y
  have da : HasFDerivAt a f.symm.toContinuousLinearMap 0 :=
    f.symm.hasFDerivAt.const_add _
  have hd : HasFDerivAt (Slope.b g 0) (defectD g z) (a 0) := by
    simpa [a] using diff_defect r
  have hs : HasFDerivAt (fun w => Slope.flow g 0 w (-P)) (Slope.Dflow g 0 z (-P)) (a 0) := by
    simpa [a] using l.hasFDerivAt
  have D := (f.hasFDerivAt.comp 0 ((hs.comp 0 da).sub_const z)).sub ((hd.comp 0 da).smul_const d)
  change HasFDerivAt (pinMap P g z f d) _ 0 at D
  rw [D.fderiv]
  simp

variable [Concord]

/-- Intertwining the returns, on the tangent to null slopes. -/
lemma Pair.semi (p : Pair g h P) (tan : Tangency h P K e) (x : Phase) :
    Slope.Dflow g 0 (toSlope g 0 e) (-P) (slopeD g e x) =
      slopeD g e (phaseD (ray h) 0 e (-P) x) := by
  have l := (tan.stays (-P)).lives
  have df := diff_slope (p.reg _) l.start.2
  have ev : (fun z => Slope.flow g 0 z (-P)) ∘ toSlope g 0 =ᶠ[𝓝 e]
      toSlope g 0 ∘ (fun x => ray h 0 x (-P)) :=
    l.eventually_phase.mono fun x hx =>
      (p.tracks hx).2.trans (congrFun p.seam _)
  have dg : HasFDerivAt (toSlope g 0) (slopeD g e) (ray h 0 e (-P)) :=
    (fixed_neg tan p.period).symm ▸ df
  exact DFunLike.congr_fun (((p.tracks l).1.hasFDerivAt.comp e df).unique
    ((dg.comp e (phaseD_deriv l.cd1)).congr_of_eventuallyEq ev)) x

/-! ## The station -/

theorem Pair.station (p : Pair g h P) (hp : 0 < P) (hK : IsCompact K)
    (tan : Tangency h P K e) :
    PinStation K P g (toSlope g 0 e) where
  compact := hK
  period := hp
  metric _ _ _ _ := metric (p.reg _)
  temporal _ _ _ _ := (p.reg _).sliced
  stays := p.through (tan.enclosed.stays _)
  fixed := by rw [(p.tracks (tan.stays _).lives).2, fixed_neg tan p.period, p.seam]
  null := (p.reg _).b_toSlope (tan.stays 0).lives.start.2
  trap := p.trap hp tan
  adapted := by
    have r := p.reg (tx 0 e.1)
    have l := (tan.stays (-P)).lives
    have ne := l.start.2
    obtain ⟨A, hA, hA'⟩ := exists_equiv tan p.period
    obtain ⟨c, hc⟩ := tan.center
    obtain ⟨v, vb, va⟩ := extra r ne
    have nz : dtaut (radial e) c ≠ 0 := by simp [dtaut_rad, hc.pair]
    obtain ⟨f, d, hf, pair⟩ :=
      adapted_of_symplectic A dtautB (radial e) c sep dtaut_skew
        (fun x y => by rw [hA, hA]; exact l.symplectic _ _)
        (by simp [Phase, V]) (fix_rad tan hA') (center_neg tan hA' hc) nz
        (hyper tan hA' hc) (slopeD g e) (Slope.Dflow g 0 (toSlope g 0 e) (-P))
        _ _ (ker r ne tan.unit)
        (fun x => by rw [hA]; exact p.semi tan x) (null r ne) (align r ne) v vb va
    obtain ⟨m, hm, lin⟩ := hf _ (pinD (p.reg _) (p.tracks l).1 f d)
    exact ⟨f,d,m,hm,lin, fun w => (anchor_eq r ne w).symm.trans (pair w)⟩

end Bridge

open Set Filter Bichar Pin World BaseStation Merger
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [BaseStation] [BaseOK] [Target] [BiGauge] [ECore] [EBase]

lemma base_pair : Bridge.Pair BaseStation.ge e P := by
  have d : ContDiff ℝ 2 e := EBase.cd.of_le (by
    exact_mod_cast (show 2 ≤ reserve Target.r by unfold reserve; omega))
  have dg : ContDiff ℝ 2 BaseStation.ge := by
    unfold BaseStation.ge expanding
    simp only [stamp, neg_neg, Pi.zero_apply, add_zero]
    fun_prop
  exact {
    reg := fun _ => ⟨dg.contDiffAt, Eventually.of_forall
      fun _ => (EBase.sliced _).smul (Real.exp_pos _)⟩
    reg' := fun _ => ⟨d.contDiffAt, Eventually.of_forall EBase.sliced⟩
    conform := fun _ => ⟨_, Real.exp_pos _, rfl⟩
    period := funext BaseOK.period_e
  }

lemma stride_pair [Stride] : Bridge.Pair BaseStation.ge e Stride.T := by
  refine { base_pair with period := ?_ }
  have eq : tx Stride.T 0 = Stride.reps • tx P (0 : V 3) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← tx_smul, smul_zero]
    rfl
  unfold shift
  rw [eq]
  exact funext (BaseOK.period_e.nsmul _)

variable [RootsAPI] [Concord] [Slope.API] [Lor.PathCalc]

theorem orbital_of_tangency {x : Phase}
    (tan : Tangency e P annulus x) (src : ∀ t, ECore.src t = (pRay e 0 x t).1) :
    Orbital := by
  have l t : Lives BaseStation.ge 0 x t := by
    rw [base_pair.lives_eq]; exact (tan.stays t).lives
  have mem t : ECore.src t ∈ interior annulus := by
    rw [src, pRay_fst]
    simpa only [cage, mem_preimage, sp_tx] using! (tan.enclosed.stays t).finish
  refine ⟨?_, mem, ?_, ?_, ?_⟩
  · intro inst
    have tan' := tan.repeated base_pair.period Stride.pos
    refine ⟨_, ?_, stride_pair.station Stride.T_pos isCompact_annulus tan'⟩
    rw [src, pRay_fst, ray_self]; rfl
  · intro a b hab
    have eq t : ECore.src t = (ray BaseStation.ge 0 x t).1 := by
      rw [base_pair.ray_eq, src, pRay_fst]
    rw [eq, eq]
    refine Lor.Causal.of_deriv (q := fun t => tx t (ray BaseStation.ge 0 x t).1)
      hab (fun t _ => (l t).base_deriv.differentiableAt) ?_ ?_
    · intro t _
      refine ⟨trivial, ?_⟩
      rw [sp_tx, ← eq]
      exact interior_subset (mem t)
    · intro t _
      rw [(l t).base_deriv.deriv]
      exact tang_causal (l t).finish.1.sliced (l t).finish.2
  · rw [funext src]
    exact continuous_iff_continuousAt.mpr fun t =>
      (tan.stays t).lives.p_deriv.continuousAt.fst
  · intro t
    rw [src, src, tan.periodic base_pair.period t]

/-- On the crease branch the trapping region covers the annulus, so
the station provides all orbital conditions. -/
public theorem makeOrbital [Attach.Setup] [Attach.SetupOK] [Attach.Placement]
    [Attach.CreaseCase] : Orbital := by
  obtain ⟨x, tan, src⟩ := Attach.Placement.extended
  rw [Attach.SetupOK.proper.full Attach.CreaseCase.branch] at tan
  exact orbital_of_tangency tan src

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Crease.makeOrbital

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
