module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Gauged
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Good
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Sums
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.IntegralArr
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.StackMaps

/-! Tightness of gauged evaluations. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp

open Sheet C11EC AG

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]
variable {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
variable {V : Bundle (mp I) J} {t : S → I → Γ}
  {row : S → Matrix Unit J (mp I).Fn}

variable (P : GaugeOp W I) {e : Matrix J J P.aff.Fn}
variable {σ : Shell C} {c : Chart σ ℝ} {F B : σ.F}

section Good
variable [C.Ab] {q : σ.Shapes}
variable (good : P.Good c q F)
include good

/-- Gauges isometric to target frames give a tight evaluation. -/
theorem tight_gaugedArr (he : P.Frame V e)
    (h : Mat.rows row ∈ V.hom (Bundle.lines (fun x => torLine (t x))))
    (hm : Mat.SplitMono (Mat.rows row) ∨ Mat.SplitEpi (Mat.rows row))
    {b : S → σ.F}
    (stable : c.Stable (W.colsStack S) b B)
    (gauge : ∀ x, c.Isom (P.objL q F (torLine (t x)) (P.base (t x))) (b x) (P.arrow (t x))) :
    c.Tight (P.obj q F (W.colsStack J) V e) B (P.gaugedArr t e row) := by
  have hi := (good.stable_lines (s := W.colsStack S) (fun _ => rfl)
    (fun x => P.base_spec (t x))).isom_diag good.law stable gauge
  rw [P.gaugedArr_eq]
  exact hi.comp_mono good.law hi.iso.mono
    (good.tight (fun _ => rfl) (fun _ => rfl) he (P.base_lines t) h hm)

theorem tight_secArr [PathFacts] {L d} (h : IsTwist L d) (hd : 0 < d)
    (a w) {R : Finset Γ} (hr : d < R.card)
    (stable : c.Stable (W.colsStack R) (fun _ => F) B)
    (gauge : ∀ t, c.Isom (P.objL q F (torLine t) (P.base t)) F (P.arrow t)) :
    c.Tight (P.obj q F (W.colsStack (Fin d.toNat))
        (pathVB a w L d) (P.frame (pathVB a w L d)))
      B (P.secArr a w L d R) := by
  classical
  exact P.tight_gaugedArr good (P.frame_spec _)
    (Bundle.mem_lines_right.mpr (fun x => PathFacts.pathRow_mem h hd a w _))
    (.inl (PathFacts.pathRows_left h hd a w hr)) stable (fun _ => gauge _)

end Good

section Integral
variable {A : σ.F} (hc : c.Law) (hi : P.Integral c F)
include hc hi

theorem tight_gaugedArr_integral (he : P.Frame V e)
    (h : Mat.rows row ∈ V.hom (Bundle.lines (fun x => torLine (t x))))
    (hm : Mat.SplitMono (Mat.rows row) ∨ Mat.SplitEpi (Mat.rows row))
    (ha : c.Stable (W.colsStack J) (fun _ => F) A)
    (hb : c.Stable (W.colsStack S) (fun _ => F) B)
    (gauge : ∀ x, c.Isom F F (P.arrow (t x))) :
    c.Tight A B (P.gaugedArr t e row) := by
  have iso := hb.isom_diag hc hb gauge
  rw [P.gaugedArr_eq]
  exact iso.comp_mono hc iso.iso.mono (hi.tight_arr hc ha hb he (P.base_lines t) h hm)

theorem tight_secArr_integral [PathFacts] {L d} (h : IsTwist L d) (hd : 0 < d)
    (a w) {R : Finset Γ} (hr : d < R.card)
    (ha : c.Stable (W.colsStack (Fin d.toNat)) (fun _ => F) A)
    (hb : c.Stable (W.colsStack R) (fun _ => F) B)
    (gauge : ∀ t, c.Isom F F (P.arrow t)) :
    c.Tight A B (P.secArr a w L d R) := by
  classical
  exact P.tight_gaugedArr_integral hc hi (P.frame_spec _)
    (Bundle.mem_lines_right.mpr (fun x => PathFacts.pathRow_mem h hd a w _))
    (.inl (PathFacts.pathRows_left h hd a w hr)) ha hb (fun _ => gauge _)

end Integral
end OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp
