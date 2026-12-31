module

import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
public import OAI.AlgebraicGeometry.Langlands.Berk.Punctured
public import OAI.AlgebraicGeometry.Langlands.CFF.View.Chart

/-! # Off-center rigidity for star charts -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [Affinoid K B] [IsAlgClosed K]

open Polynomial

/-- Realize evaluations of a system of compatible polynomial jets. -/
private lemma jet_realized
    (hk : ∀ a, ‖algebraMap k K a‖ ≤ 1) (P : ℕ → k[X]) (t : B)
    (hc : ∀ m n : ℕ, m ≤ n → X ^ m ∣ P n - P m)
    {s : ℝ} (hs : s < 1) (ht : ∀ z : B →ₐ[K] K, ‖z t‖ ≤ s)
    (f : (B →ₐ[K] K) → K)
    (hf : ∀ z, Tendsto (fun n => aeval (z t) (P n)) atTop (𝓝 (f z))) :
    ∃ b : B, ∀ z : B →ₐ[K] K, z b = f z := by
  have h (x : Berk B) : x t < 1 := by
    refine lt_of_le_of_lt ?_ hs
    exact (Berk.denseRange_pt (K := K)).induction_on x
      (isClosed_le (Berk.continuous_eval _) continuous_const) ht
  have hn : Tendsto (fun n : ℕ => t ^ n) atTop (𝓝 0) :=
    (Affinoid.isTopologicallyNilpotent_iff K t).mpr h
  obtain ⟨D,hD⟩ := (Affinoid.powerBounded_iff K t).mpr (fun x => (h x).le)
  let E (Q : k[X]) := aeval t (Q.map (algebraMap k K))
  have hE (Q : k[X]) : ‖E Q‖ ≤ D := by
    unfold E
    induction Q using Polynomial.induction_on' with
    | add _ _ hp hq =>
      rw [Polynomial.map_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hp hq)
    | monomial n a =>
      rw [map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
        ← Algebra.smul_def, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hk _)).trans (hD n)
  have hq : CauchySeq (fun n => E (P n)) := by
    have hl := hn.norm.mul_const D
    rw [norm_zero, zero_mul] at hl
    refine Metric.cauchySeq_iff'.mpr (fun ε hε => ?_)
    obtain ⟨m,hm⟩ := (hl.eventually (gt_mem_nhds hε)).exists
    refine ⟨m,fun n hmn => lt_of_le_of_lt ?_ hm⟩
    obtain ⟨Q,hQ⟩ := hc m n hmn
    unfold E
    rw [dist_eq_norm_sub, ← map_sub, ← Polynomial.map_sub, hQ, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_mul, map_pow, aeval_X]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hE Q) (norm_nonneg _))
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hq
  refine ⟨b, fun z => tendsto_nhds_unique (((Affinoid.continuous z).tendsto _).comp hb) ?_⟩
  simpa only [Function.comp_def, E, ← aeval_algHom_apply, aeval_map_algebraMap] using hf z

variable {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ} {Γ : Frame K S A}

/-- To show a map on points to the star model is analytic, suffice it
to represent the affine algebra evaluations. -/
private lemma map_of_affine [IsReduced B] (m : Γ.Model R)
    (η : (B →ₐ[K] K) → (A →ₐ[K] K))
    (h : ∀ a, ∃ b : B, ∀ z : B →ₐ[K] K, z b = η z (Γ.eval a)) :
    ∃ f : A →ₐ[K] B, ∀ z : B →ₐ[K] K, z.comp f = η z := by
  choose e he using h
  let Δ : Frame K S B :=
    { eval :=
        { toFun := e
          map_zero' := Affinoid.eq_of_pts K (fun z => by simp [he])
          map_one' := Affinoid.eq_of_pts K (fun z => by simp [he])
          map_add' := fun _ _ => Affinoid.eq_of_pts K (fun z => by simp [he])
          map_mul' := fun _ _ => Affinoid.eq_of_pts K (fun z => by simp [he]) }
      commutes a := Affinoid.eq_of_pts K (fun z =>
        (he _ z).trans (by rw [Γ.commutes,AlgHom.commutes,AlgHom.commutes]))
      branch z := Γ.branch (η z)
      valid z := Γ.valid (η z)
      eval_branch z f := (he f z).trans (Γ.eval_branch (η z) f) }
  obtain ⟨f,hf⟩ := m.lift Δ (eq_univ_of_forall (fun x =>
    (Berk.denseRange_pt (K := K)).induction_on x (Δ.isCompact_star R).isClosed (fun z => by
      rw [Δ.pt_mem_star m.strict]; exact m.branch_inStar (η z))))
  refine ⟨f,fun z => ?_⟩
  have hs : Γ.alg ≤ (z.comp f).equalizer (η z) := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    exact (congrArg z (hf a)).trans (he a z)
  ext a
  exact closure_minimal (fun _ ha => show (z.comp f) _ = η z _ from hs ha)
    (isClosed_eq (Affinoid.continuous _) (Affinoid.continuous _)) (m.dense a)

namespace View

open Berk.PuncturedCurves NumberTheory.Langlands.BLine

section
variable {V : View Γ R} {w : Place k F} {U : Set K}
    (h : V.Patch w U) (t : B) (ht : ∀ z : B →ₐ[K] K, z t ∈ U)
include h ht
omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]

private lemma E_ring_realized (f : w.ring) :
    ∃ b : B, ∀ z : B →ₐ[K] K, z b = V.E f (z t) := by
  obtain ⟨u,hu⟩ : ∃ u : B, ∀ z : B →ₐ[K] K, z u = V.D.t w (z t) := by
    by_cases hw : w = V.D.pole
    · subst w
      obtain ⟨u,hu⟩ := inv_realized (K := K) t (fun z => by
        have : 1 < ‖z t‖ := by simpa using V.D.r_pole_lt.mp (h.lt (ht z))
        exact norm_pos_iff.mp (zero_lt_one.trans this))
      exact ⟨u,fun z => by rw [hu,Fan.t,ite_eq_left rfl]⟩
    exact ⟨t - algebraMap K B (V.D.c w), fun z => by
      rw [map_sub,z.commutes,Fan.t,ite_eq_right hw]; rfl⟩
  obtain ⟨s,_,hs,hh⟩ := h.bound
  refine jet_realized ?_ (fun n => w.jet n f) u ?_ hs ?_ _ ?_
  · intro a
    by_cases ha : a = 0
    · simp [ha]
    exact (V.m.rep.1 _ ha).le
  · intro m n hmn
    apply w.dvd_polynomial
    rw [map_sub,← sub_sub_sub_cancel_left _ _ f]
    exact dvd_sub (w.fits_jet ..) ((pow_dvd_pow _ hmn).trans (w.fits_jet ..))
  · intro z
    rw [hu,V.D.norm_t (h.lt (ht z))]
    exact hh _ (ht z)
  · intro z
    rw [hu]
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).trans_le (h.dist_jet f n (ht z)))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (V.D.r_nonneg ..) (h.lt (ht z))))

private lemma E_realized {f} (hf : w ∈ S ∨ f ∈ w.ring) :
    ∃ b : B, ∀ z : B →ₐ[K] K, z b = V.E f (z t) := by
  by_cases hr : f ∈ w.ring
  · exact E_ring_realized h t ht ⟨_,hr⟩
  have hw := hf.resolve_right hr
  have hn : f ≠ 0 := fun hh => hr (hh ▸ zero_mem _)
  obtain ⟨_,hc,hl⟩ := h.lower_E (inv_ne_zero hn) (.inl hw)
  obtain ⟨b,hb⟩ := E_ring_realized h t ht ⟨_, (w.valuation f).resolve_left hr⟩
  change ∀ z : B →ₐ[K] K, z b = V.E (f⁻¹) (z t) at hb
  obtain ⟨a,ha⟩ := inv_realized b (fun z => by
    rw [hb]
    exact norm_pos_iff.mp (hc.trans_le (hl _ (ht z))))
  refine ⟨a,fun z => ?_⟩
  have hp := h.branch_pos hw (ht z)
  rw [ha,hb,E,E,← Branch.evalField_apply _ hp,← Branch.evalField_apply _ hp,map_inv₀,inv_inv]

end

/-- The star chart identifies analytic maps away from its center. -/
theorem rigid_chart (V : View Γ R) (p : ℕ) [Fact p.Prime] [CharP k p] (h : LocalFinite p k)
    (y) (hy : y ∈ (V.chart p h).e.source) (hn : V.draw y ≠ V.draw (gauss 0 1)) :
    (V.chart p h).RigidAt y := by
  obtain ⟨D,hD,w,hp⟩ := V.exists_patch (show y ≠ gauss 0 1 from ne_of_apply_ne _ hn)
  rw [V.cn_eq hy] at hD
  refine rigid_of_patch _ hy hD ?_ ?_
  · obtain ⟨a,b,c,hc,he⟩ := hp.read
    exact ⟨a,b,fun t ht => ⟨(he t ht).1, norm_pos_iff.mp (hc.trans_le (he t ht).2)⟩⟩
  · intro C _ _ _ _ _ _ t ht
    refine map_of_affine V.m (fun z => V.point (z t)) (fun a => ?_)
    obtain ⟨b,hb⟩ := E_realized hp t ht
      (or_iff_not_imp_left.mpr (mem_affine.mp a.2 _))
    exact ⟨b,fun z => (hb z).trans (V.eval_point a (hp.box _ (ht z))).symm⟩

end View
end OAI.AlgebraicGeometry.Langlands.CFF
