module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellPressure
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bound
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Subdegree
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.BoundOps
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Slope
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.HMat.Cone

/-! Growth bounds, closedness and evaluation in a cell. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

namespace Cell
variable {c : Cell L D}

omit [RankLat L] in
lemma test_cov (c : Cell L D) (x : QCol D) : c.test x.cov = c.probe x :=
  Deg.ext (fun _ => Iff.rfl) (fun _ => HMat.inner_cov _ _)

lemma adm_test {T} (ht : c.d.Adm T) (Y) : (c.test Y).Adm T :=
  ht.map ((innerSL ℝ).flip Y)

lemma fd_test [Finite D] {T} (ht : c.d.Adm T) (Y) :
    (c.test Y).fd T = ⟪c.d.fd T, Y⟫ :=
  ht.fd_map ((innerSL ℝ).flip Y)

lemma adm_probe {T} (ht : c.d.Adm T) (x) : (c.probe x).Adm T := by
  rw [← test_cov]
  exact adm_test ht _

lemma fd_probe [Finite D] {T} (ht : c.d.Adm T) (x) :
    (c.probe x).fd T = (c.d.fd T).quad x := by
  rw [← test_cov, fd_test ht, HMat.inner_cov]

namespace Base
variable (h : c.Base)
include h

lemma subdegree (x) : (c.probe x).Subdegree (c.h x) where
  reg := h.reg x
  eq hu := (h.agree x hu).symm

lemma adm_h {T} (ht : c.d.Adm T) (x) : (c.h x).Adm T :=
  (h.subdegree x).adm h.ebase.top (adm_probe ht x)

lemma fd_h [Finite D] {T} (ht : c.d.Adm T) (x) :
    (c.h x).fd T = (c.d.fd T).quad x := by
  rw [← (h.subdegree x).fd h.ebase.top (adm_probe ht x), fd_probe ht]

variable {β : Beta} (hf : c.Fit β)
include hf

lemma good_h (x) : (c.h x).EGood :=
  (h.full x).eGood_of_square (SLaw.square_of_bounds (hf.lower x) (hf.upper x))

lemma sigma_le (x) :
    (c.h x).sigma ≤ √(total L) * (β.val⁻¹ * ‖x‖ ^ 2) := by
  have := β.pos
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ total L from len_nonneg _)]
  let g := h.good_h hf x
  rw [g.sigma_sq, ← g.slope_ms, ← g.slope_mass]
  exact SLaw.ms_of_bounds (hf.lower x) (hf.upper x)

variable [Finite D]

lemma bound : c.d.EBound (β.val⁻¹ * √(total L)) where
  toEBase := h.ebase
  nonneg := by have := β.pos; positivity
  bound T ht := by
    apply HMat.le_iff.mpr
    intro x
    rw [← h.fd_h (h.ebase.adm ht) x, HMat.smul_quad, HMat.one_quad]
    refine ((h.good_h hf x).fd_le (h.adm_h (h.ebase.adm ht) x)).trans ?_
    exact (mul_le_mul_of_nonneg_right (h.sigma_le hf x) (size_nonneg T)).trans (by apply le_of_eq; ring)

lemma test_bound {Y : HMat D} (hy : 0 ≤ Y) :
    (c.test Y).EBound (β.val⁻¹ * √(total L) * Y.tr) := by
  refine (h.bound hf).map ((innerSL ℝ).flip Y) (fun _ _ => HMat.inner_mono_left hy)
    (HMat.tr_nonneg hy) ?_
  change ⟪1, Y⟫ ≤ _
  rw [real_inner_comm, HMat.inner_one, smul_eq_mul, mul_one]

lemma deg_le {U} (hu : c.d.Reg U) :
    c.d.deg U ≤ (β.val⁻¹ * min (len U) (total L - len U)) • 1 := by
  rw [HMat.le_iff]
  intro x
  rw [← h.agree x hu, HMat.smul_quad, HMat.one_quad, mul_right_comm]
  cases min_choice (len U) (total L - len U) <;> rename_i e <;> rw [e]
  · exact h.le_left hf (h.reg x hu)
  · exact h.le_right hf (h.reg x hu)

lemma test_le {Y : HMat D} (hy : 0 ≤ Y) {U} (hu : c.d.Reg U) :
    (c.test Y).deg U ≤ β.val⁻¹ * Y.tr * min (len U) (total L - len U) := by
  refine (HMat.inner_mono_left hy (h.deg_le hf hu)).trans ?_
  rw [real_inner_smul_left, real_inner_comm, HMat.inner_one, mul_right_comm]

end Base

variable [Fintype D] [DecidableEq D] (β : Beta)

lemma adm_realify {T} : (c.realify β).Adm T ↔ c.d.Adm T := by
  refine ⟨?_, fun h => h.map β.realify⟩
  obtain ⟨f, hf⟩ := (β.realify (ι := D)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr β.realify_injective)
  have e : (c.realify β).map f.toContinuousLinearMap = c.d :=
    Deg.ext (fun _ => Iff.rfl) (fun U => DFunLike.congr_fun hf (c.d.deg U))
  intro h
  rw [← e]
  exact h.map _

lemma fd_realify {T} (ht : c.d.Adm T) :
    (c.realify β).fd T = β.realify (c.d.fd T) :=
  ht.fd_map β.realify

omit [RankLat L] in
lemma realify_test (X) :
    (c.realify β).test X = c.test (β.ease X) :=
  Deg.ext (fun _ => Iff.rfl) (fun U => β.dot_realify X (c.d.deg U))

lemma Base.realify_closed (h : c.Base) : (c.realify β).EClosed := by
  let S := {p : L × β.Form (D × Fin 4) |
    c.d.Reg p.1 ∧ p.2 ≤ β.realify (c.d.deg p.1)}
  change IsClosed S
  rw [← closure_subset_iff_isClosed]
  intro p hp
  have hr : c.d.Reg p.1 := by
    have hs := IsClosed.preimage
      (show Continuous fun q : L × β.Form (D × Fin 4) =>
        (q.1, -(‖q.2‖ • (1 : HMat D))) from by fun_prop)
      h.closed
    refine (closure_minimal ?_ hs hp).1
    intro q hq
    refine ⟨hq.1, (β.realify_le _ _).mp (le_trans ?_ hq.2)⟩
    rw [map_neg, map_smul, β.realify_one, neg_le]
    simpa using Energy.Form.le_norm_one (-q.2)
  refine ⟨hr, Energy.Form.le_iff_quad.mpr fun x => ?_⟩
  rw [β.realify_quad, ← h.agree _ hr, ← β.sq_dot]
  refine (closure_minimal ?_ ((h.full _).closed.preimage
    (continuous_fst.prodMk ((Energy.Form.dot (β.sq x)).continuous_of_finiteDimensional.comp
      continuous_snd))) hp).2
  intro q hq
  refine ⟨h.reg _ hq.1, ?_⟩
  dsimp only [Function.comp_apply]
  rw [h.agree _ hq.1, ← β.realify_quad, β.sq_dot]
  exact Energy.Form.le_iff_quad.mp hq.2 x

variable {β} in
lemma Base.system (h : c.Base) (hf : c.Fit β) : (c.realify β).ESystem := by
  have b := (h.bound hf).map β.realify
    (fun _ _ => (β.realify_le _ _).mpr) zero_le_one (by simp)
  exact ⟨⟨b.toEBase, b.growth⟩, h.realify_closed β⟩

end Cell
end OAI.NumberTheory.BSD.RADCOM.Variation
