module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Film
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.At
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactKernel
import OAI.NumberTheory.Langlands.Profile.Fee
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-!
# Reading inequalities from tape contact laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L) (k : ℝ)

open _root_.MeasureTheory Set

def site : Site L.K := physical m.χ.good_contact m.χ.hasPeriod_stab

lemma fee_vol (f : Profile L.K) :
    ∫ z, f z ∂m.site.vol = f.fiber m.χ m.χ := by
  rw [f.fiber_self]
  exact integral_map measurable_subtype_coe.aemeasurable f.measurable.aestronglyMeasurable

lemma fee_depth {Y : Light L.K} (h : Y.Away) :
    Y.pr.fee (L.contact m.χ) = ENNReal.ofReal (m.site.depth Y) :=
  Y.pr.fee_eq (m.site.lam_int h)

lemma overlapLaw :
    Contact.OverlapLaw (L.contact m.χ) (m.tape k).mult
      (m.χ.eval.tapeOverlap (B.compact m.χ.label).canSpec (m.label k)) := by
  have h := (m.hl k).contactLaws.overlapLaw _ m.χ.eval
  rwa [m.χ.compactPt_eval] at h

lemma mixedLaw :
    Contact.MixedLaw m.χ m.χ (m.tape k).mult (L.mixedOverlap m.χ.pt (m.label k) m.χ.eval) := by
  have h := L.mixedLaw (m.hl k) _ m.χ.eval m.χ rfl
  rwa [m.χ.compactPt_eval] at h

variable {f g u : Profile L.K} {w : ℝ≥0} {t : ℝ}

lemma soak_read (t w f g) :
    soak m.χ t ((m.hl k).kernel w f) ((m.hl k).kernel w g) =
      m.χ.eval.tapeOverlap (B.compact m.χ.label).canSpec (m.label k) w t f g := by
  rw [soak_overlap,(m.hl k).onWires.incl_kernel,(m.hl k).onWires.incl_kernel]
  rfl

lemma soak_mixed (t w f g) :
    soak m.χ t ((m.hl k).kernel w f) (m.χ.residue ((m.hl k).kernel w g)) =
      L.mixedOverlap m.χ.pt (m.label k) m.χ.eval w t f g := by
  rw [soak_overlap,(m.hl k).onWires.incl_kernel, ← (m.hl k).tanKernel_eq_residue]
  rfl

lemma erode (h : Contact.Erodes f u g) (hf : f.mass ≤ w) (hg : g.mass ≤ w)
    (ht : 0 < t) (hu : ENNReal.ofReal t ≤ u.fee (L.contact m.χ)) :
    (m.χ.read t).sp ((m.hl k).kernel w g) ≤ (m.χ.read t).sp ((m.hl k).kernel w f) := by
  apply soak_full m.χ ht
  rw [soak_read,(m.overlapLaw k).erode h hf hg ht.le hu,m.mass,m.kernel_rk k hf,
    ← mul_sub,sub_sub_cancel]

lemma mixed_erode (h : Contact.Erodes f u g) (hf : f.mass ≤ w) (hg : g.mass ≤ w)
    (ht : 0 < t) (hu : t ≤ u.fiber m.χ m.χ) :
    (m.χ.read t).sp (m.χ.residue ((m.hl k).kernel w g)) ≤
      (m.χ.read t).sp ((m.hl k).kernel w f) := by
  apply soak_full m.χ ht
  rw [soak_mixed,(m.mixedLaw k).erode h hf hg ht.le hu,m.mass,m.kernel_rk k hf,
    ← mul_sub,sub_sub_cancel]

lemma mixed_bound (hf : f.mass + g.mass ≤ w) (ht : 0 ≤ t) :
    soak m.χ t ((m.hl k).kernel w f) (m.χ.residue ((m.hl k).kernel w g)) ≤
      (m.tape k).mult * ∫ z, f.crossing g z ∂m.site.vol := by
  rw [soak_mixed,fee_vol]
  exact (m.mixedLaw k).bound hf ht

lemma bound (hf : f.mass + g.mass ≤ w) (hd : Disjoint (tsupport f) (tsupport g)) (ht : 0 ≤ t) :
    soak m.χ t ((m.hl k).kernel w f) ((m.hl k).kernel w g) ≤
      (m.tape k).mult * ∫ z, f.crossing g z ∂m.site.lam := by
  rw [soak_read]
  have e := (m.overlapLaw k).length (hd.mono (subset_tsupport _) (subset_tsupport _)) hf
  rw [(f.crossing g).fee_eq
    (m.χ.good_contact.finite.integrable (f.continuous_crossing g)
      (f.crossing g).hasCompactSupport (f.one_notMem_tsupport_interaction g hd)), ← ENNReal.ofReal_mul (m.mult_pos k).le] at e
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (m.mult_pos k).le
    (integral_nonneg (f.crossing g).nonneg))).mp
    ((le_iSup₂ (f := fun t (_ : 0 ≤ t) => ENNReal.ofReal
      (m.χ.eval.tapeOverlap _ (m.label k) w t f g)) t ht).trans_eq e)

lemma beam (h : Contact.Erodes f u g) (hf : f.mass ≤ w) (hg : g.mass ≤ w)
    (ht : 0 < t) {d} (hd : 0 ≤ d) (hu : ENNReal.ofReal d ≤ u.fee (L.contact m.χ)) :
    (m.χ.read t).sp ((m.hl k).kernel w g) ≤
      (m.χ.read t).sp ((m.hl k).kernel w f) ⊔ (m.χ.read t).mark d _ := by
  rcases le_total t d with le|le
  · exact le_sup_of_le_left (m.erode k h hf hg ht ((ENNReal.ofReal_le_ofReal le).trans hu))
  let X := (m.hl k).kernel w f
  let Y := (m.hl k).kernel w g
  let V := B.R.ofN ((m.hl k).wire w)
  let i := L.D.sub.incl
  apply (m.χ.eval.overlap_prefix_full_iff (B.compact m.χ.label).canSpec (-t) 0 d V (i X) (i Y) hd
    (by simpa [width,max_eq_left ht.le])).mp
  have top : V.rank = (m.tape k).mult * w := (WinRead.rank_map_wire (F := B.R.nInclT) i _).trans (m.mass k _)
  have r : rk (i X) = (m.tape k).mult * (w - f.mass) := (i.rk_app _).trans (m.kernel_rk k hf)
  rw [top,r,← mul_sub,sub_sub_cancel]
  exact (soak_overlap m.χ d X Y).symm.trans ((m.soak_read ..).trans
    (((m.overlapLaw k).erode h hf hg hd hu).trans (by ring)))

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
