module

public import OAI.LieTheory.Langlands.SubTor.TorusLattice
import OAI.NumberTheory.Langlands.LieCompact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Maximal tori

Lie-algebra conjugacy by maximizing a matrix coefficient against a regular
toral generator. Group conjugacy by relative openness via transverse slices.
-/

open Topology Filter
open scoped RealInnerProductSpace

public section

namespace OAI.LieTheory.Langlands.SubTor

open NumberTheory.Langlands
open LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

lemma aux_exists_max_extension (T : SubTor G) :
    ∃ T' : SubTor G, T'.IsMax ∧ T.S ≤ T'.S := by
  let d (U : SubTor G) := Module.finrank ℝ U.h
  have h : BddAbove (d '' {U | T.S ≤ U.S}) :=
    ⟨Module.finrank ℝ (LieAlg G), by rintro _ ⟨U, _, rfl⟩; exact U.h.finrank_le⟩
  obtain ⟨U, hU, e⟩ := Nat.sSup_mem (s := d '' {U | T.S ≤ U.S}) ⟨_, T, le_refl T.S, rfl⟩ h
  refine ⟨U, fun V hV ↦ tangent_le_iff.mp ?_, hU⟩
  have : U.h = V.h := Submodule.eq_of_le_of_finrank_le (tangent_le hV)
    (show d V ≤ d U by rw [e]; exact le_csSup h ⟨V, le_trans hU hV, rfl⟩)
  exact this.ge

lemma aux_exists_isMax : ∃ T : SubTor G, T.IsMax := by
  let T : SubTor G := ⟨⊥, isClosed_singleton, isConnected_iff_connectedSpace.mp
    isConnected_singleton, by infer_instance⟩
  exact T.aux_exists_max_extension.imp (fun _ ↦ And.left)

namespace IsMax

variable {T : SubTor G}

lemma aux_mem_h_of_fix (hT : T.IsMax) {x : LieAlg G}
    (h : ∀ t : T.S, Ad t.val x = x) : x ∈ T.h := by
  let f := expParam x
  let F : Multiplicative ℝ × T.S →* G :=
    { toFun p := f p.1 * p.2.val
      map_one' := by simp
      map_mul' := by
        rintro ⟨a, t⟩ ⟨b, s⟩
        have hc : Commute t.val (f b) := (Ad_eq_iff_commute ..).mp (h t) _
        simp only [Prod.mk_mul_mk, map_mul, Subgroup.coe_mul, mul_assoc]
        rw [hc.left_comm] }
  have hc : Continuous F := (f.continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  let : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  let U : SubTor G := ⟨F.range.topologicalClosure, isClosed_closure,
    isConnected_iff_connectedSpace.mp (isConnected_range hc).closure, by
      refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
      change x.val * y.val = y.val * x.val
      have sub : (F.range : Set G) ×ˢ F.range ⊆ {p | p.1 * p.2 = p.2 * p.1} := by
        rintro ⟨_, _⟩ ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩
        change F s * F t = F t * F s
        rw [← map_mul, ← map_mul, mul_comm s]
      refine closure_minimal sub (isClosed_eq (continuous_fst.mul continuous_snd)
        (continuous_snd.mul continuous_fst)) (a := (x.val, y.val)) ?_
      rw [closure_prod_eq]
      exact ⟨x.prop, y.prop⟩⟩
  have hs : T.S ≤ U.S := by
    intro t ht
    exact subset_closure ⟨(1, ⟨t, ht⟩), by change f 1 * t = _; simp⟩
  refine mem_tangent_iff.mpr fun t ↦ hT U hs ?_
  exact subset_closure ⟨(.ofAdd t, 1), mul_one _⟩

private lemma exists_generator (hT : T.IsMax) :
    ∃ y ∈ T.h, ∀ x, ⁅x, y⁆ = 0 → x ∈ T.h := by
  obtain ⟨a, hd⟩ := T.aux_exists_dense_zpow
  obtain ⟨y, rfl⟩ := T.aux_exp_surjective a
  refine ⟨y, y.prop, fun x hx ↦ hT.aux_mem_h_of_fix (fun t ↦ ?_)⟩
  have fix : Ad (T.exp y).val x = x := by
    rw [T.aux_coe_exp]
    exact Ad_exp_of_commute (by rw [← lie_skew, hx, neg_zero])
  rw [Ad_eq_iff_commute] at fix ⊢
  intro s
  exact hd.induction_on t (isClosed_eq (continuous_subtype_val.mul continuous_const)
    (continuous_const.mul continuous_subtype_val))
    (fun n ↦ by rw [SubgroupClass.coe_zpow]; exact (fix s).zpow_left _)

private lemma exists_Ad_in (hT : T.IsMax) (K : Subgroup G) [hc : IsClosed (K : Set G)]
    (hs : T.S ≤ K) {x : LieAlg G} (hx : x ∈ tangent K) :
    ∃ g ∈ K, Ad g x ∈ T.h := by
  obtain ⟨y, hy, h⟩ := exists_generator hT
  have cont : Continuous (fun g ↦ ⟪Ad g x, y⟫) :=
    (continuous_Ad.comp (continuous_id.prodMk continuous_const)).inner continuous_const
  obtain ⟨g, hg, hm⟩ := hc.isCompact.exists_isMaxOn ⟨1, K.one_mem⟩ cont.continuousOn
  let b := ⁅Ad g x, y⁆
  have hb : b ∈ tangent K := (tangent K).lie_mem
    (Ad_maps_tangent (fun _ hk ↦ K.mul_mem (K.mul_mem hg hk) (K.inv_mem hg)) _ hx)
    (tangent_le hs hy)
  have hl : IsLocalMax (fun t : ℝ ↦ ⟪Ad (LieAlg.exp (t • b)) (Ad g x), y⟫) 0 := by
    filter_upwards with t
    change ⟪_, _⟫ ≤ ⟪_, _⟫
    rw [zero_smul, LieAlg.exp_zero, Ad_one, ← Ad_mul]
    exact hm (K.mul_mem (mem_tangent_iff.mp hb _) hg)
  have e := hl.hasDerivAt_eq_zero
    ((hasDerivAt_Ad_exp b (Ad g x)).inner ℝ (hasDerivAt_const _ y))
  rw [inner_zero_right, zero_add, inner_lie] at e
  exact ⟨g, hg, h _ (inner_self_eq_zero.mp e)⟩

lemma aux_exists_conj_Ad (hT : T.IsMax) (x : LieAlg G) : ∃ g, Ad g x ∈ T.h := by
  have : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  exact (hT.exists_Ad_in ⊤ le_top (mem_tangent_iff.mpr fun _ ↦ trivial)).imp (fun _ ↦ And.right)
private lemma exists_conj_in (hT : T.IsMax) (K : Subgroup G) [IsClosed (K : Set G)]
    (hs : T.S ≤ K) (U : SubTor G) (a : G) (ha : ∀ u ∈ U.S, a * u * a⁻¹ ∈ K) :
    ∃ k ∈ K, ∀ u ∈ U.S, (k * a) * u * (k * a)⁻¹ ∈ T.S := by
  obtain ⟨t, hd⟩ := U.aux_exists_dense_zpow
  obtain ⟨x, rfl⟩ := U.aux_exp_surjective t
  obtain ⟨k, hk, he⟩ := hT.exists_Ad_in K hs (Ad_maps_tangent ha _ x.prop)
  let f : U.S →* G := (MulAut.conj (k * a)).toMonoidHom.comp U.S.subtype
  have hf : Continuous f := (continuous_const.mul continuous_subtype_val).mul continuous_const
  have ht : f (U.exp x) ∈ T.S := by
    change _ * (U.exp x).val * _ ∈ T.S
    rw [U.aux_coe_exp, ← exp_Ad, Ad_mul]
    exact exp_mem he
  refine ⟨k, hk, fun u hu ↦ ?_⟩
  change f ⟨u, hu⟩ ∈ T.S
  exact hd.induction_on ⟨u, hu⟩ (T.isClosed.preimage hf)
    (fun n ↦ by rw [map_zpow]; exact T.S.zpow_mem ht _)

lemma aux_exists_conj (hT : T.IsMax) (U : SubTor G) :
    ∃ g, ∀ u ∈ U.S, g * u * g⁻¹ ∈ T.S := by
  have : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
  obtain ⟨k, -, h⟩ := hT.exists_conj_in ⊤ le_top U 1 (by simp)
  exact ⟨_, h⟩

/-- If the sum of three linear maps is onto, products of the corresponding
exponentials fill a neighborhood of one. -/
private lemma triple {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A B C : V →L[ℝ] LieAlg G)
    (h : (A + B + C).toLinearMap.range = ⊤) :
    ∀ᶠ g in 𝓝 1, ∃ v, g = LieAlg.exp (A v) * LieAlg.exp (B v) * LieAlg.exp (C v) := by
  let e := LieAlg.exp (G := G)
  let b (p : LieAlg G × LieAlg G) := log (e p.1 * e p.2)
  have hb := (contDiffAt_bch (G := G)).hasStrictFDerivAt' hasFDerivAt_bch (by simp)
  have eo : e 0 = 1 := LieAlg.exp_zero
  have bo : b (0, 0) = 0 := by simp [b, eo]
  let f v := b (b (A v, B v), C v)
  let L : LieAlg G × LieAlg G →L[ℝ] LieAlg G :=
    ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
  have hd₁ : HasStrictFDerivAt (fun v ↦ b (A v, B v)) (A + B) 0 :=
    (show HasStrictFDerivAt b L (A 0, B 0) from by rw [map_zero, map_zero]; exact hb).comp 0
      (f := fun v ↦ (A v, B v))
      (A.hasStrictFDerivAt.prodMk B.hasStrictFDerivAt)
  have hd₂ : HasStrictFDerivAt f (A + B + C) 0 :=
    (show HasStrictFDerivAt b L (b (A 0, B 0), C 0) from by
      simp only [map_zero, bo]; exact hb).comp 0
        (f := fun v ↦ (b (A v, B v), C v)) (hd₁.prodMk C.hasStrictFDerivAt)
  have ht (D : V →L[ℝ] LieAlg G) : Tendsto (fun v ↦ e (D v)) (𝓝 0) (𝓝 1) :=
    tendsto_exp_zero.comp (by simpa using D.continuous.tendsto 0)
  have hab : Tendsto (fun v ↦ e (A v) * e (B v)) (𝓝 0) (𝓝 1) := by
    simpa using (ht A).mul (ht B)
  have habc : Tendsto (fun v ↦ e (A v) * e (B v) * e (C v)) (𝓝 0) (𝓝 1) := by
    simpa using hab.mul (ht C)
  rw [← map_nhds_exp, ← show f 0 = 0 by simp [f, bo], ← hd₂.map_nhds_eq_of_surj h,
    eventually_map, eventually_map]
  filter_upwards [hab.eventually eventually_exp_log, habc.eventually eventually_exp_log]
    with v hv hv'
  exact ⟨v, by unfold f b e; rw [hv, hv']⟩

private lemma slice (a : G) :
    ∀ᶠ g in 𝓝 a, ∃ y ∈ tangent (Subgroup.centralizer {a}),
      IsConj g (LieAlg.exp y * a) := by
  let K := Subgroup.centralizer {a}
  let L := (tangent K).toSubmodule
  let A := ContinuousLinearMap.fst ℝ (LieAlg G) L
  let B := L.subtypeL.comp (ContinuousLinearMap.snd ℝ (LieAlg G) L)
  let C := -((Ad a).toLinearEquiv.toLinearMap.toContinuousLinearMap.comp A)
  have surj : (A + B + C).toLinearMap.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    refine bot_unique fun x hx ↦ ?_
    have eq (u : LieAlg G) (v : L) : ⟪u + v.val + -Ad a u, x⟫ = 0 :=
      hx _ ⟨(u, v), rfl⟩
    have e := eq x 0
    rw [ZeroMemClass.coe_zero, add_zero, inner_add_left, inner_neg_left] at e
    have ha : Ad a x = x := by
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
      simp only [inner_sub_left, inner_sub_right, inner_Ad_Ad, real_inner_comm x (Ad a x)]
      linarith [real_inner_comm x (Ad a x)]
    have hx' : x ∈ L := mem_tangent_centralizer_iff.mpr (by simpa)
    simpa using eq 0 ⟨x, hx'⟩
  have ht : Tendsto (fun g ↦ g * a⁻¹) (𝓝 a) (𝓝 1) := by
    rw [← mul_inv_cancel a]
    exact continuousAt_id.mul continuousAt_const
  filter_upwards [ht.eventually (triple A B C surj)] with g hg
  obtain ⟨⟨x, y⟩, he⟩ := hg
  change g * a⁻¹ = LieAlg.exp x * LieAlg.exp y.val * LieAlg.exp (-Ad a x) at he
  rw [← map_neg, exp_Ad, LieAlg.exp_neg, mul_inv_eq_iff_eq_mul] at he
  refine ⟨_, y.prop, (isConj_iff.mpr ⟨LieAlg.exp x, ?_⟩).symm⟩
  rw [he]; group

omit [IsCompactLie G] in
private lemma tor_le_cent (t : T.S) : T.S ≤ Subgroup.centralizer {t.val} := by
  intro u hu g hg
  rw [Set.mem_singleton_iff] at hg
  subst g
  exact congrArg Subtype.val (mul_comm t (⟨u, hu⟩ : T.S))

variable [ConnectedSpace G]

lemma aux_exists_isConj (hT : T.IsMax) (g : G) : ∃ t : T.S, IsConj g t.val := by
  let S := {g : G | ∃ t : T.S, IsConj g t.val}
  have hc : IsClosed S := by
    have : S = Set.range (fun p : G × T.S ↦ p.1 * p.2.val * p.1⁻¹) := by
      ext x
      constructor
      · rintro ⟨t, ht⟩
        obtain ⟨a, ha⟩ := isConj_iff.mp ht.symm
        exact ⟨(a, t), ha⟩
      · rintro ⟨⟨a, t⟩, rfl⟩
        exact ⟨t, (isConj_iff.mpr ⟨a, rfl⟩).symm⟩
    rw [this]
    exact (isCompact_range (by fun_prop)).isClosed
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨t, hx⟩
    obtain ⟨a, ha⟩ := isConj_iff.mp hx
    have ht : Tendsto (fun z ↦ a * z * a⁻¹) (𝓝 x) (𝓝 t.val) := by
      rw [← ha]
      exact (continuousAt_const.mul continuousAt_id).mul continuousAt_const
    filter_upwards [ht.eventually (slice t.val)] with z hz
    obtain ⟨y, hy, h⟩ := hz
    have : IsClosed (Subgroup.centralizer {t.val} : Set G) := Set.isClosed_centralizer _
    obtain ⟨k, hk, he⟩ := hT.exists_Ad_in _ (tor_le_cent t) hy
    refine ⟨⟨_, T.S.mul_mem (exp_mem he) t.prop⟩, ?_⟩
    refine ((isConj_iff.mpr ⟨a, rfl⟩).trans h).trans (isConj_iff.mpr ⟨k, ?_⟩)
    have kc : k * t.val = t.val * k := (hk _ rfl).symm
    change _ = LieAlg.exp _ * t.val
    rw [exp_Ad, mul_inv_eq_iff_eq_mul, mul_assoc _ _ k, ← kc]
    group
  exact isPreconnected_univ.subset_isClopen ⟨hc, ho⟩
    ⟨1, trivial, (show (1 : G) ∈ S from ⟨1, IsConj.refl _⟩)⟩ (Set.mem_univ g)

omit [ConnectedSpace G] in
lemma aux_joint (hT : T.IsMax) (U : SubTor G) {g : G}
    (hg : g ∈ Subgroup.centralizer (U.S : Set G)) {t : T.S} (ht : IsConj g t.val) :
    ∃ b, b * g * b⁻¹ = t.val ∧ ∀ u ∈ U.S, b * u * b⁻¹ ∈ T.S := by
  obtain ⟨a, ha⟩ := isConj_iff.mp ht
  have : IsClosed (Subgroup.centralizer {t.val} : Set G) := Set.isClosed_centralizer _
  have he : ∀ u ∈ U.S, a * u * a⁻¹ ∈ Subgroup.centralizer {t.val} := by
    intro u hu x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, ← ha]
    exact (Commute.map (hg u hu) (MulAut.conj a)).symm
  obtain ⟨k, hk, hm⟩ := hT.exists_conj_in _ (tor_le_cent t) U a he
  refine ⟨k * a, ?_, hm⟩
  rw [mul_inv_rev, ← mul_assoc, mul_assoc k, mul_assoc k, ha, mul_inv_eq_iff_eq_mul]
  exact (hk _ rfl).symm

end IsMax

lemma aux_connected_centralizer [ConnectedSpace G] (U : SubTor G) :
    ConnectedSpace (Subgroup.centralizer (U.S : Set G)) := by
  let K := Subgroup.centralizer (U.S : Set G)
  refine isConnected_iff_connectedSpace.mp ⟨⟨1, K.one_mem⟩, ?_⟩
  obtain ⟨T, hT⟩ := aux_exists_isMax (G := G)
  apply isPreconnected_of_forall 1
  intro g hg
  obtain ⟨t, ht⟩ := hT.aux_exists_isConj g
  obtain ⟨b, hb, hm⟩ := hT.aux_joint U hg ht
  let f (u : T.S) := b⁻¹ * u.val * b
  refine ⟨Set.range f, ?_, ⟨1, by simp [f]⟩, ⟨t, by simp [f, ← hb, ← mul_assoc]⟩,
    isPreconnected_range (by unfold f; fun_prop)⟩
  rintro _ ⟨t', rfl⟩ u hu
  apply (MulAut.conj b).injective
  rw [map_mul, map_mul _ (f t'),
    show (MulAut.conj b) (f t') = t'.val by simp [f, ← mul_assoc]]
  exact IsMax.tor_le_cent t' (hm u hu) _ rfl |>.symm

lemma IsMax.aux_centralizer_eq [ConnectedSpace G] {T : SubTor G} (hT : T.IsMax) :
    Subgroup.centralizer (T.S : Set G) = T.S := by
  have := T.aux_connected_centralizer
  have : IsClosed (Subgroup.centralizer (T.S : Set G) : Set G) := Set.isClosed_centralizer _
  refine le_antisymm (tangent_le_iff.mp ?_) ?_
  · intro x hx
    exact hT.aux_mem_h_of_fix (fun t ↦ mem_tangent_centralizer_iff.mp hx _ t.prop)
  · intro t ht s hs
    exact IsMax.tor_le_cent (T := T) ⟨s, hs⟩ ht _ rfl

end OAI.LieTheory.Langlands.SubTor
