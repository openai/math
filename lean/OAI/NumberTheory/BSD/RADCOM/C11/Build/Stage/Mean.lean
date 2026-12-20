module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Grade
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.CatService
import OAI.NumberTheory.BSD.RADCOM.C11.World.Coherent
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Mean
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.WordForm
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Layer
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic

/-!
# Power degrees, center shifts, Euler correction
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Sample
open Energy Sheet OAI.NumberTheory.HeckeWeil.AR

variable {β : Beta} {C : Sheet} [C.Tensor] (s : Sample C β)
  {I : Type} [Fintype I]

theorem letter_probe (p : PProbe) :
    s.plane.words.letter p = s.raw.words.letter (s.A p.x) := by
  rw [plane_words_letter, Quat.words_letter, Quat.words_letter]
  simp only [PProbe.image, HMat.quad_unit_scalar]

theorem probe_letter (p : PProbe) :
    s.plane.words.letter p = s.letter.map (β.sq p.x).dot := by
  rw [letter_probe, Quat.words_letter]
  change _ = s.raw.letter.map (fun g => (β.sq p.x).dot (s.subst.pull (β.realify g)))
  simp only [β.sq_dot, Subst.quad_pull, subst_act, β.realify_quad_coord]

variable [C.Length] [C.Complete]

theorem letter_mean (p : PProbe) (i) :
    (s.plane.words.letter p).single.means s.chain i = (s.g i).quad p.x := by
  rw [probe_letter, ← β.sq_dot, g, Deg.means_def, Deg.means_def, map_smul, map_sub]
  rfl

@[expose] def weight (x : I → s.chain.ι) : ℝ := ∏ i, s.chain.mass (x i)

theorem weight_nonneg (x : I → s.chain.ι) : 0 ≤ s.weight x :=
  Finset.prod_nonneg fun _ _ => s.chain.mass_nonneg _

open Variation

private def distMatch : Match Unit s.chain.ι := ⟨1, s.chain.mass⟩

private theorem dist_wt : s.distMatch.wt = s.chain.mass := rfl

private theorem dist_weight : s.distMatch.weight (I := I) = s.weight :=
  funext s.distMatch.weight_eq

theorem letter_mass_degree [C.Ab] (p : PProbe) (i : s.chain.ι) :
    (s.plane.words.letter p).row.deg (s.fil.hi i) -
      (s.plane.words.letter p).row.deg (s.fil.lo i) = s.chain.mass i * (s.g i).quad p.x := by
  rw [fil_hi, fil_lo, ← s.letter_mean p]
  exact ((s.plane.words.letter p).single.mass_smul_means ..).symm

namespace Valid

variable [C.Rectangle] [C.Linear KB] {s} (h : s.Valid)
include h

theorem sum_g : ∑ i, s.chain.mass i • s.g i = 0 := by
  refine Form.ext_quad fun x => ?_
  let p : PProbe := ⟨1, x⟩
  rw [← β.sq_dot, ← β.sq_dot, map_zero, map_sum]
  change ∑ i, (β.sq p.x).dot _ = _
  simp_rw [map_smul, β.sq_dot, ← s.letter_mean p]
  rw [Deg.sum_mass_smul_means]
  · exact Words.ZeroTotal.letter h.plane.total p _
  · exact (h.plane.law.law_letter p).deg_bot trivial

theorem total_mass : ∑ i, s.chain.mass i = 1 :=
  s.chain.sum_mass.trans h.raw.rk

private theorem dist_valid : s.distMatch.Valid :=
  ⟨s.chain.mass_nonneg, (finsum_eq_sum_of_fintype _).trans h.total_mass⟩

variable [DecidableEq I]

theorem weight_proj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : s.chain.ι → V) (i : I) :
    ∑ x, s.weight x • f (x i) = ∑ x, s.chain.mass x • f x := by
  simpa only [av_eq_sum, dist_weight, dist_wt] using h.dist_valid.av_proj f i

theorem weight_total :
    ∑ x : I → _, s.weight x = 1 := by rw [← dist_weight]; exact h.dist_valid.weight_sum

theorem weight_wordG :
    ∑ x : I → _, s.weight x • s.wordG x = 0 := by
  simp only [wordG, Form.word, Function.comp_apply, Finset.smul_sum, ← map_smul]
  rw [Finset.sum_comm]
  simp only [← map_sum, h.weight_proj, h.sum_g, map_zero, Finset.sum_const_zero]

theorem weight_Q :
    ∑ x : I → _, s.weight x • (s.wordG x).Q (s.wordG x)
      = Euler.word I (∑ j, s.chain.mass j • (s.g j).Q (s.g j)) := by
  have a := h.dist_valid.av_bill Form.Q.toLinearMap₁₂
    (fun (i : I) j => (β.select (Prod.mk i)).pull (s.g j))
    (fun i => by rw [av_map, av_eq_sum, dist_wt, h.sum_g, map_zero])
  simp only [av_eq_sum, dist_weight, dist_wt] at a
  simp only [Euler.word, map_sum, map_smul, Subst.euler_Q]
  exact a

theorem centeredE_word :
    s.centeredE.word I = s.e.word I -
      ∑ x : I → _, s.weight x • (s.wordG x).Q (s.wordG x) := by
  rw [h.weight_Q]
  simp [centeredE, Euler.word, Finset.sum_sub_distrib]

variable [C.Ab] [C.Biexact] [C.PureRects] [C.ProductLength] [Nonempty I]

omit [DecidableEq I] in
theorem power_chain [PowerService] :
    ∃ _ : LinearOrder (I → s.chain.ι), (s.fil.power I).Chain :=
  (PowerService.facts h.filters.valid).chain s.fil_chain I

omit [DecidableEq I] in
theorem power_mass [PowerService] (x : I → s.chain.ι) :
    len ((s.fil.power I).hi x) - len ((s.fil.power I).lo x) = s.weight x := by
  simp only [(PowerService.facts h.filters.valid).mass, fil_hi, fil_lo]
  rfl

theorem power_degree [PowerGradeService] (x : I → s.chain.ι) (p : I → PProbe) :
    (s.plane.words.chart p).row.deg ((s.fil.power I).hi x) -
      (s.plane.words.chart p).row.deg ((s.fil.power I).lo x) =
      s.weight x * (s.wordG x).quad (PProbe.xs p) := by
  rw [h.powers.degree, weight, wordG, Form.quad_word, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [s.letter_mass_degree, mul_right_comm, ← Finset.mul_prod_erase _ _ hi]
  simp only [fil_hi, fil_lo]
  rfl

end Valid
end OAI.NumberTheory.BSD.RADCOM.C11.Sample
