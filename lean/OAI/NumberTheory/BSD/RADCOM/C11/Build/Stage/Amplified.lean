module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Mean
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp

/-!
# Amplified power filtrations

For each graded column, we use the matching amplification with canonical
base frame. The uncentered/centered graded values are computed through
this specific filtration.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Sample
open Energy Sheet OAI.NumberTheory.HeckeWeil.AR

variable {β : Beta} {C : Sheet} [C.Tensor] [C.Ab]
  {I : Type} [Fintype I]
  (s : Sample C β) (B : (s.gr.word I).Col)

abbrev baseCol : (s.W.word I).Col :=
  (s.W.word I).colsCol B.I

abbrev slices : C.Fil (I → s.chain.ι) :=
  (s.fil.power I).toCol B

section
variable [C.Length] [C.Complete] [DecidableEq I] [Nonempty I]

omit [C.Complete] in
theorem unc_phase (q : I → UQuat) :
    (s.unc.phase q).D B =
      ((s.plane.phase q).D (s.baseCol B)).gradeFil (s.slices B) 0 :=
  ((s.plane.chart I).D (s.baseCol B)).map_gradeFil (s.slices B) 0 (LinearMap.proj q)

theorem cen_phase (q : I → UQuat) :
    (s.cen.phase q).D B =
      ((s.plane.phase q).D (s.baseCol B)).gradeFil (s.slices B) (-s.wordG) :=
  ((s.plane.chart I).D (s.baseCol B)).map_gradeFil (s.slices B)
    (fun x _ => -s.wordG x) (LinearMap.proj q)
end

variable [C.Length] [C.Complete] [C.Rectangle] [C.Linear KB]
  [C.Biexact] [C.PureRects] [C.ProductLength] [Nonempty I] {s}

namespace Valid

variable (h : s.Valid) [PowerService]
include h

theorem slices_amp :
    (s.fil.power I).Amp (s.slices B) (s.baseCol B).stack B.stack :=
  ((PowerService.facts h.filters.valid).valid I).amp_spec (fun _ => rfl) B.part

theorem slices_col :
    (s.fil.power I).ColAmp (s.slices B) (s.baseCol B) B :=
  ((PowerService.facts h.filters.valid).valid I).colAmp_toCol B

theorem slices_chain :
    ∃ _ : LinearOrder (I → s.chain.ι), (s.slices B).Chain :=
  let ⟨ord,hc⟩ := h.power_chain (I := I)
  ⟨ord, (h.slices_col B).chain hc⟩

theorem slices_mass (x) :
    len ((s.slices B).hi x) - len ((s.slices B).lo x) =
      Nat.card B.I * s.weight x := by
  let := Fintype.ofFinite (s.baseCol B).I
  have ha := h.slices_amp B
  rw [ha.hi, ha.lo, Stack.len_box _ (fun _ => ha.src.hi_le x),
    Stack.len_box _ (fun _ => ha.src.lo_le x),
    ← Finset.sum_sub_distrib]
  simp only [h.power_mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  rfl

variable [DecidableEq I] [PowerGradeService]

theorem slices_degree (x) (p : I → PProbe) :
    (s.plane.words.chart p).deg (s.baseCol B) ((s.slices B).hi x) -
      (s.plane.words.chart p).deg (s.baseCol B) ((s.slices B).lo x) =
      (len ((s.slices B).hi x) - len ((s.slices B).lo x)) *
        (s.wordG x).quad (PProbe.xs p) := by
  let := Fintype.ofFinite (s.baseCol B).I
  have l := h.plane.law.law p
  have hs := (h.plane.law.columns p).stable (s.baseCol B)
  rw [h.slices_mass, (h.slices_amp B).hi, (h.slices_amp B).lo,
    hs.deg_box l (fun _ => (h.powers.filters p).hi x),
    hs.deg_box l (fun _ => (h.powers.filters p).lo x),
    ← Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, mul_assoc, ← h.power_degree]
  rfl

theorem slices_phase (x) (q : I → UQuat) :
    (len ((s.slices B).hi x) - len ((s.slices B).lo x)) • s.wordG x =
    (s.plane.phase q).deg (s.baseCol B) ((s.slices B).hi x) -
      (s.plane.phase q).deg (s.baseCol B) ((s.slices B).lo x) := by
  apply Form.ext_quad; intro y
  rw [← β.sq_dot, ← β.sq_dot y (_ - _), map_smul, map_sub]
  simp only [β.sq_dot]
  exact (h.slices_degree B x (PProbe.arr q y)).symm

theorem filters_col :
    ((s.plane.chart I).D (s.baseCol B)).Filters (s.slices B) :=
  (h.link 0).amp_filters (h.slices_col B)

theorem filters_words (p) :
    ((s.plane.words.chart p).D (s.baseCol B)).Filters (s.slices B) :=
  (h.filters_col B).map (fun g => (g (PProbe.qs p)).quad (PProbe.xs p))

theorem filters_phase (q) :
    ((s.plane.phase q).D (s.baseCol B)).Filters (s.slices B) :=
  (h.filters_col B).map (· q)


theorem total_unc : s.unc.words.ZeroTotal := by
  intro J _ _ _ p A
  obtain ⟨ord,hc⟩ := h.slices_chain A
  have ha := h.slices_col A
  have same := (h.grades_unc.link p).same ha
  rw [show wordShift (0 : PProbe → s.chain.ι → ℝ) p = 0 by funext x; simp [wordShift]] at same
  refine (same.eq ((h.facts_unc.law.law p).full trivial)).trans ?_
  exact (Deg.gradeFil_deg_full_zero _ hc).trans
    (sub_eq_zero.mpr ((h.plane.total p _).trans ((h.plane.law.law p).deg_bot trivial).symm))

theorem total_cen : s.cen.words.ZeroTotal := by
  intro J _ _ _ p A
  have ha := h.slices_col A
  have same := (h.grades_cen.link p).same ha
  refine (same.eq ((h.facts_cen.law.law p).full trivial)).trans ?_
  refine (Deg.gradeFil_deg_full _ _ ha.valid).trans (Finset.sum_eq_zero ?_)
  intro x _
  rw [shift_word, smul_eq_mul, mul_neg]
  exact add_neg_eq_zero.mpr (h.slices_degree A x p)

end Valid

end OAI.NumberTheory.BSD.RADCOM.C11.Sample
