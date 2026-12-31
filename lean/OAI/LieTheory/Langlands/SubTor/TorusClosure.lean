module

public import OAI.LieTheory.Langlands.TorusAPI
public import OAI.LieTheory.Langlands.SubTor.TorusMax
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Weyl groups — basic theory

Completes the proofs for the `TorusTheory` interface.
-/

open Topology

namespace OAI.LieTheory.Langlands.SubTor

open NumberTheory.Langlands

open LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G] (T : SubTor G)

private lemma mem_W_aux {w} : w ∈ T.W ↔ ∃ g, T.Represents g w := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨1, fun x ↦ Ad_one _⟩
  | mul _ _ _ _ hw hw' =>
    obtain ⟨g, hg⟩ := hw
    obtain ⟨g', hg'⟩ := hw'
    exact ⟨g * g', fun x ↦ by rw [Ad_mul, hg' x, hg]; rfl⟩
  | inv w _ hw =>
    obtain ⟨g, hg⟩ := hw
    refine ⟨g⁻¹, fun x ↦ (Ad g).injective ?_⟩
    change Ad g _ = Ad g _
    rw [← Ad_mul, mul_inv_cancel, Ad_one, hg]
    exact congrArg Subtype.val (w.apply_symm_apply x).symm

private lemma rep_exp {w} {g} (h : T.Represents g w) (x : T.h) :
    g * (T.exp x).val * g⁻¹ = (T.exp (w x)).val := by
  rw [T.aux_coe_exp, T.aux_coe_exp, ← exp_Ad, h]

private lemma rep_exists (g : G) (h : ∀ t ∈ T.S, g * t * g⁻¹ ∈ T.S) :
    ∃ w : T.W, T.Represents g w.val := by
  let f : T.h →ₗᵢ[ℝ] T.h :=
    { (Ad g).toLinearEquiv.toLinearMap.restrict (Ad_maps_tangent h) with
      norm_map' := fun _ ↦ norm_Ad _ _ }
  let w := LinearIsometryEquiv.ofSurjective f
    (LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective)
  have hw : T.Represents g w := fun _ ↦ rfl
  exact ⟨⟨w, T.mem_W_aux.mpr ⟨g, hw⟩⟩, hw⟩

private lemma mem_normalizer_aux {g} :
    g ∈ Subgroup.normalizer T.S ↔ ∃ w : T.W, T.Represents g w.val := by
  rw [Subgroup.mem_normalizer_iff]
  refine ⟨fun h ↦ T.rep_exists g fun _ ↦ (h _).mp, ?_⟩
  rintro ⟨w, hw⟩ t
  constructor
  · intro ht
    obtain ⟨x, hx⟩ := T.aux_exp_surjective ⟨t, ht⟩
    rw [← show (T.exp x).val = t from congrArg Subtype.val hx, T.rep_exp hw]
    exact Subtype.prop _
  · intro ht
    obtain ⟨x, hx⟩ := (T.aux_exp_surjective.comp w.val.surjective) ⟨_, ht⟩
    have e : (T.exp x).val = t :=
      mul_left_cancel (mul_right_cancel ((T.rep_exp hw x).trans (congrArg Subtype.val hx)))
    rw [← e]
    exact Subtype.prop _

private lemma onS_exp_aux (w : T.W) :
    ∀ x, T.onS w (T.exp x) = T.exp (w.val x) := by
  refine Classical.epsilon_spec (p := fun f : T.S →ₜ* T.S ↦ ∀ x,
    f (T.exp x) = T.exp (w.val x)) ?_
  obtain ⟨g, hg⟩ := T.mem_W_aux.mp w.prop
  have hn := Subgroup.mem_normalizer_iff.mp (T.mem_normalizer_aux.mpr ⟨w, hg⟩)
  let f : G →ₜ* G := ⟨(MulAut.conj g).toMonoidHom,
    (continuous_const.mul continuous_id).mul continuous_const⟩
  exact ⟨(f.comp T.S.subtypeₜ).codRestrict _ (fun s ↦ (hn _).mp s.prop),
    fun x ↦ Subtype.ext (T.rep_exp hg x)⟩

private lemma coe_onS_aux {g} (w : T.W) (hg : T.Represents g w.val) (s : T.S) :
    (T.onS w s).val = g * s.val * g⁻¹ := by
  obtain ⟨x, rfl⟩ := T.aux_exp_surjective s
  rw [T.onS_exp_aux, T.rep_exp hg]

private lemma finite_W_aux : Finite T.W := by
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℝ (T.Y : Set T.h)
  rw [T.aux_span_Y] at hspan
  let b := Module.Basis.mk hli (by simp [hspan])
  have : Finite s := hli.finite
  have := T.aux_discreteTopology_Y
  have hc : IsClosed (T.Y : Set T.h) :=
    AddSubgroup.isClosed_of_discreteTopology (U := T.Y.toAddSubgroup)
  let K (y : s) := (Subtype.val : T.Y → T.h) ⁻¹' Metric.closedBall 0 ‖y.val‖
  have : ∀ y, Finite (K y) := by
    intro y
    exact (hc.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_closedBall 0 ‖y.val‖)).finite_of_discrete.to_subtype
  have hmem (w : T.W) (y : s) : w.val y.val ∈ T.Y := by
    rw [T.aux_mem_Y, ← map_smul, ← T.onS_exp_aux,
      T.aux_mem_Y.mp (hs y.prop), map_one]
  let f (w : T.W) (y : s) : K y := ⟨⟨_, hmem w y⟩, by simp [K]⟩
  refine Finite.of_injective f (fun w w' h ↦ ?_)
  have he : w.val.toLinearEquiv.toLinearMap = w'.val.toLinearEquiv.toLinearMap := by
    refine b.ext fun y ↦ ?_
    rw [show b y = y.val by simp [b]]
    exact congrArg (fun x : K y ↦ x.val.val) (congrFun h y)
  exact Subtype.ext (LinearIsometryEquiv.ext (LinearMap.congr_fun he))

private lemma IsMax.isConj_aux {T : SubTor G} (hT : T.IsMax) (s t : T.S) :
    IsConj s.val t.val ↔ ∃ w : T.W, T.onS w s = t := by
  constructor
  · intro h
    obtain ⟨g, e, hg⟩ := hT.aux_joint T
      (fun u hu ↦ congrArg Subtype.val (mul_comm (⟨u, hu⟩ : T.S) s)) h
    obtain ⟨w, hw⟩ := T.rep_exists g hg
    exact ⟨w, Subtype.ext ((T.coe_onS_aux w hw s).trans e)⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨g, hg⟩ := T.mem_W_aux.mp w.prop
    exact _root_.isConj_iff.mpr ⟨g, (T.coe_onS_aux w hg s).symm⟩

public instance : TorusTheory where
  instTorusTheory _ _ _ := {
    coe_exp T := T.aux_coe_exp
    exp_add T := T.aux_exp_add
    continuous_exp T := T.aux_continuous_exp
    isOpenMap_exp T := T.aux_isOpenMap_exp
    exp_surjective T := T.aux_exp_surjective
    mem_X T := T.aux_mem_X
    mem_Y T := T.aux_mem_Y
    mem_Y_dual T := T.aux_mem_Y_dual
    discreteTopology_X T := T.aux_discreteTopology_X
    discreteTopology_Y T := T.aux_discreteTopology_Y
    span_X T := T.aux_span_X
    span_Y T := T.aux_span_Y
    char_exp T := T.aux_char_exp
    bijective_char T := T.aux_bijective_char
    dense_zpow_iff T := T.aux_dense_zpow_iff
    ae_dense_zpow T := T.aux_ae_dense_zpow
    finite_W T := T.finite_W_aux
    mem_W T := T.mem_W_aux
    mem_normalizer T := T.mem_normalizer_aux
    coe_onS T := T.coe_onS_aux
    onS_exp T := T.onS_exp_aux
    exists_isMax' := aux_exists_isMax
    exists_max_extension T := T.aux_exists_max_extension
    connected_centralizer T := T.aux_connected_centralizer
    exists_conj hT := hT.aux_exists_conj
    exists_conj_Ad hT := hT.aux_exists_conj_Ad
    centralizer_eq hT := hT.aux_centralizer_eq
    exists_isConj hT := hT.aux_exists_isConj
    isConj_iff hT := hT.isConj_aux }

end OAI.LieTheory.Langlands.SubTor
