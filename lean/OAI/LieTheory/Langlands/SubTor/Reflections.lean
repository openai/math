module

public import OAI.LieTheory.Langlands.SubTor.Spaces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exponentiating roots

Characters, coroot periods, reflections and regular centralizers.
-/

open scoped RealInnerProductSpace Real
open Complex (I)

public section

namespace OAI.LieTheory.Langlands.SubTor

open LinearAlgebra.Langlands NumberTheory.Langlands

open Complexif LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  (T : SubTor G) {a : T.h}

private lemma rotate {X Y Z : LieAlg G} {c : ℝ} (hY : ⁅X, Y⁆ = c • Z)
    (hZ : ⁅X, Z⁆ = -c • Y) (t : ℝ) :
    Ad (LieAlg.exp (t • X)) Y = Real.cos (t * c) • Y + Real.sin (t * c) • Z := by
  let A (s : ℝ) := Ad (LieAlg.exp (s • X))
  have d (s : ℝ) (v) : HasDerivAt (fun u ↦ A u v) (A s ⁅X, v⁆) s := by
    have e : A s X = X := Ad_exp_of_commute (by rw [smul_lie, lie_self, smul_zero])
    rw [LieEquiv.map_lie, e, hasDerivAt_iff_isLittleO_nhds_zero]
    have h := hasDerivAt_Ad_exp X (A s v)
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at h
    have hm (r) : A (s + r) v = Ad (LieAlg.exp (r • X)) (A s v) := by
      rw [add_comm]; unfold A; rw [exp_add_smul, Ad_mul]
    simp_rw [hm]
    simpa only [zero_add, zero_smul, LieAlg.exp_zero, Ad_one] using h
  let F (s) := Real.cos ((t - s) * c) • A s Y + Real.sin ((t - s) * c) • A s Z
  have h (s) : HasDerivAt F 0 s := by
    have hd : HasDerivAt (fun u ↦ (t - u) * c) ((0 - 1) * c) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).mul_const c
    convert! (hd.cos.smul (d s Y)).add (hd.sin.smul (d s Z)) using 1
    rw [hY, hZ, map_smul, map_smul]
    module
  have := is_const_of_deriv_eq_zero (fun s ↦ (h s).differentiableAt)
    (fun s ↦ (h s).deriv) t 0
  simpa [F, A, Ad_one, LieAlg.exp_zero] using this

private noncomputable def AdC (g : G) :=
  Complexif.map (Ad g).toLinearEquiv.toLinearMap

private lemma Ad_exp {v} (hv : v ∈ T.rootSpace a) (x : T.h) :
    AdC (T.exp x).val v = Complex.exp (⟪a, x⟫ * I) • v := by
  rw [T.coe_exp, Complex.exp_ofReal_mul_I]
  have hr : ⁅x.val, v.re⁆ = -⟪a, x⟫ • v.im := by
    simpa using congrArg Complexif.re (T.mem_rootSpace.mp hv x)
  have hi : ⁅x.val, v.im⁆ = ⟪a, x⟫ • v.re := by
    simpa using congrArg Complexif.im (T.mem_rootSpace.mp hv x)
  ext
  · change Ad _ v.re = _
    simpa [sub_eq_add_neg, -Complex.ofReal_sin, -Complex.ofReal_cos]
      using rotate hr (by rw [neg_neg, hi]) 1
  · change Ad _ v.im = _
    simpa [-Complex.ofReal_sin, -Complex.ofReal_cos] using rotate hi hr 1

private lemma mem_X_root {v} (hv : v ∈ T.rootSpace a) (hv0 : v ≠ 0) :
    a ∈ T.X := by
  refine T.mem_X.mpr fun y hy ↦ ?_
  have h := T.Ad_exp hv ((2 * π) • y)
  have e : AdC (1 : G) v = v := Complexif.ext (Ad_one _) (Ad_one _)
  rw [T.mem_Y.mp hy, Subgroup.coe_one, e, real_inner_smul_right] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp
    (smul_left_injective ℂ hv0 (h.symm.trans (one_smul ℂ v).symm))
  refine ⟨n, mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity) (Complex.ofReal_injective ?_)⟩
  apply mul_right_cancel₀ Complex.I_ne_zero
  rw [hn]
  push_cast
  ring

lemma aux_root_mem_X (ha : a ∈ T.roots) : a ∈ T.X := by
  obtain ⟨v, hv, hv0⟩ := T.aux_exists_root ha
  exact T.mem_X_root hv hv0

lemma aux_Ad_rootSpace {v} (hv : v ∈ T.rootSpace a) (t : T.S) :
    Complexif.map (Ad t.val).toLinearEquiv.toLinearMap v = T.char a t • v := by
  obtain rfl | hv0 := eq_or_ne v 0
  · simp
  obtain ⟨x, rfl⟩ := T.exp_surjective t
  rw [T.char_exp (T.mem_X_root hv hv0)]
  exact T.Ad_exp hv x

lemma aux_mem_center_iff [ConnectedSpace G] (t : T.S) :
    t.val ∈ Subgroup.center G ↔ ∀ a ∈ T.roots, T.char a t = 1 := by
  rw [← Ad_eq_id_iff]
  constructor
  · intro h a ha
    obtain ⟨v, hv, hv0⟩ := T.aux_exists_root ha
    apply smul_left_injective ℂ hv0
    dsimp only
    rw [← T.aux_Ad_rootSpace hv, one_smul]
    exact Complexif.ext (h _) (h _)
  · intro h x
    suffices ∀ v, AdC t.val v = v from congrArg Complexif.re (this (incl x))
    have : (⨆ a, T.rootSpace a) ≤ (AdC t.val).eqLocus LinearMap.id := by
      refine iSup_le fun a v hv ↦ ?_
      obtain rfl | hv0 := eq_or_ne v 0
      · exact zero_mem _
      have hc : T.char a t = 1 := by
        obtain rfl | ha := eq_or_ne a 0
        · exact T.char_zero _
        exact h a (T.aux_root ha hv hv0)
      exact (T.aux_Ad_rootSpace hv t).trans (by rw [hc, one_smul]; rfl)
    rw [T.aux_iSup_rootSpace] at this
    exact fun _ ↦ this trivial

lemma aux_w_mem_roots (w : T.W) : w.val a ∈ T.roots ↔ a ∈ T.roots := by
  suffices ∀ (w : T.W), ∀ a ∈ T.roots, w.val a ∈ T.roots by
    refine ⟨fun h ↦ ?_, this w _⟩
    rw [← w.val.symm_apply_apply a]
    exact this w⁻¹ _ h
  intro w a ha
  obtain ⟨g, hg⟩ := T.exists_represents w
  obtain ⟨v, hv, hv0⟩ := T.aux_exists_root ha
  have hn : AdC g v ≠ 0 := by
    intro h
    refine hv0 (Complexif.ext ((Ad g).injective ?_) ((Ad g).injective ?_))
    · rw [zero_re, map_zero]
      exact congrArg Complexif.re h
    · rw [zero_im, map_zero]
      exact congrArg Complexif.im h
  refine T.aux_root (by simpa using (T.aux_mem_roots.mp ha).1) (T.mem_rootSpace.mpr ?_) hn
  intro x
  obtain ⟨x, rfl⟩ := w.val.surjective x
  rw [w.val.inner_map_map, ← map_smul, ← T.mem_rootSpace.mp hv x, ← hg]
  ext <;> simp [AdC, LieEquiv.map_lie]

lemma aux_pair_self (ha : a ∈ T.roots) : ⟪T.coroot a, a⟫ = 2 := by
  rw [coroot, real_inner_smul_left,
    div_mul_cancel₀ _ (real_inner_self_pos.mpr (T.aux_mem_roots.mp ha).1).ne']

namespace IsMax

variable {T}

lemma aux_coroot (hT : T.IsMax) (ha : a ∈ T.roots) :
    T.coroot a ∈ T.Y ∧ T.refl a ∈ T.W := by
  obtain ⟨X, Y, hXY, hX, hY⟩ := hT.aux_triple ha
  let H := T.coroot a
  have haH : ⟪a, H⟫ = 2 := by rw [real_inner_comm]; exact T.aux_pair_self ha
  have hHX : ⁅H.val, X⁆ = (2 : ℝ) • Y := by rw [hX, haH]
  have hHY : ⁅H.val, Y⁆ = (-2 : ℝ) • X := by rw [hY, haH]
  let g := LieAlg.exp ((π / 2) • X)
  have e : Ad g H.val = -H.val := by
    have h : ⁅X, H.val⁆ = (-2 : ℝ) • Y := by rw [← lie_skew, hHX, neg_smul]
    unfold g
    rw [rotate h (by rw [neg_neg]; exact hXY), show π / 2 * -2 = -π by ring]
    simp
  constructor
  · let z := LieAlg.exp (π • H.val)
    have hz : Ad z X = X := by
      unfold z
      rw [rotate hHX hHY, mul_comm]
      simp
    have hz' : g * z * g⁻¹ = z := by
      rw [mul_inv_eq_iff_eq_mul]
      exact ((Ad_eq_iff_commute ..).mp hz _).symm
    unfold z at hz'
    rw [← exp_Ad, map_smul, e, smul_neg, LieAlg.exp_neg] at hz'
    rw [T.mem_Y]
    apply Subtype.ext
    rw [T.coe_exp, Submodule.coe_smul_of_tower, two_mul, exp_add_smul]
    exact (congrArg (z * ·) hz'.symm).trans (mul_inv_cancel z)
  · refine T.mem_W.mpr ⟨g, fun x ↦ ?_⟩
    let c := ⟪a, x⟫ / 2
    have hf : Ad g (x.val - c • H.val) = x.val - c • H.val := by
      apply Ad_exp_of_commute
      rw [smul_lie, ← lie_skew, sub_lie, smul_lie, hX, hHX, smul_smul,
        show c * 2 = ⟪a, x⟫ by unfold c; ring, sub_self, neg_zero, smul_zero]
    rw [map_sub, map_smul, e, sub_eq_iff_eq_add] at hf
    rw [hf, T.refl_apply]
    unfold H c
    rw [coroot, real_inner_smul_left, Submodule.coe_sub,
      Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
    module

lemma aux_integral (hT : T.IsMax) (ha : a ∈ T.roots) {b} (hb : b ∈ T.X) :
    ∃ n : ℤ, ⟪T.coroot a, b⟫ = n := by
  rw [real_inner_comm]
  exact T.mem_X.mp hb _ (hT.aux_coroot ha).1

private lemma one_le_ratio (hT : T.IsMax) (ha : a ∈ T.roots) {r : ℝ}
    (hr : r • a ∈ T.roots) (hp : 0 < r) : 1 ≤ r := by
  by_contra! h
  obtain ⟨n, hn⟩ := hT.aux_integral ha (T.aux_root_mem_X hr)
  rw [real_inner_smul_right, T.aux_pair_self ha] at hn
  have : (0 : ℝ) < n ∧ (n : ℝ) < 2 := by constructor <;> linarith
  norm_cast at this
  obtain rfl : n = 1 := by omega
  rw [Int.cast_one] at hn
  apply hT.aux_no_double hr
  rwa [← add_smul, show r + r = 1 by linarith, one_smul]

lemma aux_roots_reduced (hT : T.IsMax) (ha : a ∈ T.roots) {r : ℝ}
    (hr : r • a ∈ T.roots) : r = 1 ∨ r = -1 := by
  have h {s : ℝ} (hs : s • a ∈ T.roots) (hp : 0 < s) : s = 1 :=
    le_antisymm ((one_le_inv₀ hp).mp (hT.one_le_ratio hs
      (by rwa [inv_smul_smul₀ hp.ne']) (inv_pos.mpr hp))) (hT.one_le_ratio ha hs hp)
  rcases lt_trichotomy r 0 with hn|rfl|hp
  · have hh := h (by rwa [neg_smul, T.aux_neg_mem_roots]) (neg_pos.mpr hn)
    right
    linarith
  · exact ((T.aux_mem_roots.mp hr).1 (zero_smul _ _)).elim
  · exact .inl (h hr hp)

variable [ConnectedSpace G]

lemma aux_Ad_fix_regular (hT : T.IsMax) {x} (hx : T.Regular x) (g : G) :
    Ad g x.val = x.val ↔ g ∈ T.S := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ T.aux_Ad_fix ⟨g, hg⟩ _⟩
  let f := expParam x.val
  let S := f.range.topologicalClosure
  have hs : S ≤ T.S := by
    apply closure_minimal _ T.isClosed
    rintro _ ⟨t, rfl⟩
    exact mem_tangent_iff.mp x.prop _
  let : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  let U : SubTor G :=
    ⟨S, isClosed_closure, isConnected_iff_connectedSpace.mp
      (isConnected_range f.continuous).closure,
      ⟨⟨fun y z ↦ Subtype.ext <| congrArg (fun t : T.S ↦ (t : G))
        (mul_comm (⟨y, hs y.prop⟩ : T.S) ⟨z, hs z.prop⟩)⟩⟩⟩
  let K := Subgroup.centralizer (U.S : Set G)
  have : IsClosed (K : Set G) := Set.isClosed_centralizer _
  have : ConnectedSpace K := U.connected_centralizer
  have h : K ≤ T.S := by
    refine tangent_le_iff.mp (fun y hy ↦ hT.aux_of_regular hx
      ((lie_eq_zero_iff ..).mpr (fun t ↦ ?_)))
    exact mem_tangent_centralizer_iff.mp hy (f (.ofAdd t)) (subset_closure ⟨_, rfl⟩)
  refine h fun s hs ↦ closure_minimal (t := {s | s * g = g * s}) ?_
    (isClosed_eq (continuous_id.mul continuous_const)
      (continuous_const.mul continuous_id)) hs
  rintro _ ⟨t, rfl⟩
  exact ((Ad_eq_iff_commute ..).mp hg _).symm

lemma aux_eq_one_of_regular (hT : T.IsMax) {x} (hx : T.Regular x)
    (w : T.W) (hw : w.val x = x) : w = 1 := by
  obtain ⟨g, hg⟩ := T.exists_represents w
  have h := (hT.aux_Ad_fix_regular hx g).mp (by rw [hg, hw])
  apply Subtype.ext
  refine LinearIsometryEquiv.ext (fun y ↦ Subtype.ext ?_)
  rw [← hg]
  exact T.aux_Ad_fix ⟨g, h⟩ y

end IsMax

end OAI.LieTheory.Langlands.SubTor
