module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Catalog
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.SimLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Score

/-! # The generator catalog -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

private lemma gap_uniform {X : Type*} [Flags X] (f : X) (cap : InCap 0 1 f)
    (len_cut : ∀ t, 0 < t → t ≤ 1 → len (cut f t) = 1 - t)
    (u : ℝ) (hu : 0 ≤ u) :
    gap f (anchor u) = ∫ y, max (1 - (u+y)) 0 ∂Cube.law := by
  rw [← integral_gap_cut,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc u (u+1))]
  · have he : (∫ y, max (1 - (u+y)) 0 ∂Cube.law) = ∫ t in u..u+1, max (1-t) 0 := by
      rw [Cube.law, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_left (fun t => max (1-t) 0), add_zero]
    rw [he, intervalIntegral.integral_of_le (by simp)]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro t ht
    dsimp only
    rw [cut_anchor, ite_eq_right ht.1.not_ge, gap_of_ge bot_le, len_bot, sub_zero]
    rcases le_or_gt t 1 with le|gt
    · rw [len_cut t (hu.trans_lt ht.1) le, max_eq_left (sub_nonneg.mpr le)]
    rw [cap.cut_bot gt, len_bot, max_eq_right (sub_nonpos.mpr gt.le)]
  · intro t ht
    rcases le_or_gt t u with le|lt
    · rw [cut_anchor, ite_eq_left le, gap_of_le le_top]
    · have gt : u + 1 < t := lt_of_not_ge (fun e => ht ⟨lt,e⟩)
      rw [cap.cut_bot ((le_add_of_nonneg_left hu).trans_lt gt), gap_of_le bot_le]

variable {E : Curve} {g : ℕ} {W : ℝ}

private lemma target_gap (s : Stage E g) (h : s.Basic) (f : Target E g)
    (good : f.Allowed s.W) (fits : f.Fits s.depth s.n) (u : ℝ) (hu : 0 ≤ u) :
    gap (f.val s.S) (anchor u) = f.call s.W u := by
  cases f with
  | sim f =>
    exact h.sim_gap ((show f.Fixed _ from good).valid.mono (fits.1.trans h.depth_le)) hu
  | digit p =>
    change gap (s.S.digit p) _ = 1 * Cube.moment 1 Finset.univ
      (Fin.cons 1 0 : Axis g → ℝ) u
    rw [gap_uniform _ (h.prices.digit_cap p good) (h.prices.digit_level p good) u hu,
      one_mul, Cube.moment_step (Finset.mem_univ 0)]
    congr 1
    funext y
    rw [Cube.moment_congr (d := 0), Cube.moment_zero_coeff, Fin.cons_zero, one_mul, pow_one]
    intro i hi
    cases i using Fin.cases
    · exact False.elim (Finset.ne_of_mem_erase hi rfl)
    · rfl

private def trim (f : Sim E g) (I : Band) : Sim E g :=
  { f with box := f.box.withBand I }

private lemma halves (I : Band) :
    ∃ A B : Band, A ≤ I ∧ B ≤ I ∧ A.ell = I.ell / 2 ∧ B.ell = I.ell / 2 ∧
      A.lo = I.lo ∧ B.lo = A.hi ∧ B.hi = I.hi := by
  have pos := half_pos I.ell_pos
  have le : I.ell / 2 ≤ 0.54 := (half_le_self I.ell_pos.le).trans I.ell_le
  have end_eq : I.lo + I.ell / 2 + I.ell / 2 = I.hi := by unfold Band.ell; ring
  exact ⟨Band.ofEll I.lo _ pos le, Band.ofEll (I.lo + I.ell / 2) _ pos le,
    ⟨le_rfl, (le_add_of_nonneg_right pos.le).trans end_eq.le⟩,
    ⟨le_add_of_nonneg_right pos.le, end_eq.le⟩,
    Band.ell_ofEll _ _ pos le, Band.ell_ofEll _ _ pos le, rfl,rfl,end_eq⟩

private lemma trim_fixed {f : Sim E g} (good : f.Fixed W)
    {I : Band} (w : I.ell = f.box.ell / 2) : (trim f I).Fixed W := by
  refine ⟨{ good.valid with mass := le_trans ?_ good.valid.mass }, good.single⟩
  exact mul_le_mul_of_nonneg_left (w.le.trans (half_le_self f.box.ell_pos.le)) f.box.h_nonneg

private lemma sum_score {f : Sim E g} {A B : Band}
    (lo : A.lo = f.box.lo) (mid : B.lo = A.hi) (hi : B.hi = f.box.hi) (R : ℝ)
    {r} (hr : r ∈ Age.rectangle f.box (fun _ : Fin g => R)) :
    f.score R r = (trim f A).score R r + (trim f B).score R r := by
  rw [Sim.score, Sim.score, Sim.score, Set.indicator_of_mem hr]
  rcases le_or_gt r.x A.hi with le|gt
  · have ha : r ∈ Age.rectangle (trim f A).box (fun _ => R) :=
      ⟨⟨lo.le.trans_lt hr.1.1, le⟩,hr.2⟩
    have hb : r ∉ Age.rectangle (trim f B).box (fun _ => R) :=
      fun hb => hb.1.1.not_ge (le.trans mid.ge)
    rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb, add_zero]
    rfl
  · have ha : r ∉ Age.rectangle (trim f A).box (fun _ => R) :=
      fun ha => gt.not_ge ha.1.2
    have hb : r ∈ Age.rectangle (trim f B).box (fun _ => R) :=
      ⟨⟨mid.le.trans_lt gt, hr.1.2.trans hi.ge⟩,hr.2⟩
    rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb, zero_add]
    rfl

public theorem generatorCatalog : Catalog where
  call := target_gap
  halves {E g W} f good pos := by
    cases f with
    | digit => exact False.elim (lt_irrefl (0:ℝ) pos)
    | sim f =>
      change f.Fixed W at good
      obtain ⟨A,B,hA,hB,wA,wB,lo,mid,hi⟩ := halves f.box.band
      have gA := trim_fixed good wA
      have gB := trim_fixed good wB
      refine ⟨.sim (trim f A),.sim (trim f B),gA,gB,wA,wB,?_,?_⟩
      · intro u
        simp only [Target.call, Target.weight, Target.axisCoeff, trim, Box.mass,
          Box.h_withBand, Box.band_withBand, wA, wB]
        ring
      · rintro s h rfl fits
        have depth := fits.1.trans h.depth_le
        obtain ⟨U,D,hd,sc⟩ := h.own_box (good.valid.mono depth)
        have sa := hd.score _ (gA.valid.mono depth) rfl (f.box.withBand_le hA) (fun _ _ => rfl)
        have sb := hd.score _ (gB.valid.mono depth) rfl (f.box.withBand_le hB) (fun _ _ => rfl)
        refine sc.eq (sa.add sb) ?_
        filter_upwards [Age.ae_rectangle f.box (fun _ : Fin g => s.R)] with _ hr
        exact sum_score lo mid hi s.R hr

end OAI.NumberTheory.BSD.RADCOM.Find
