module

public import OAI.NumberTheory.Langlands.FRep.GlobalAPI
public import OAI.NumberTheory.Langlands.WeightsTheory
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.WD.PureTheory
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.WD.Exact

/-!
# Local WD maps for separated weights and local Frobenius semisimplicity

Using purity and Hom vanishing, devissage, and weight cuts. For semisimplicity
we assume the known globally semisimple case (P8).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

section WD

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W] {A B C D : WD k W}

private theorem left (e : WD.SES A B C)
    (ha : Subsingleton (D.Hom A)) (hc : Subsingleton (D.Hom C)) :
    Subsingleton (D.Hom B) := by
  obtain ⟨i,p,h⟩ := e
  exact ⟨fun f g => h.unique_left ha fun x => congrArg (· x) (hc.allEq (p.comp f) (p.comp g))⟩

private theorem right (e : WD.SES A B C)
    (ha : Subsingleton (A.Hom D)) (hc : Subsingleton (C.Hom D)) :
    Subsingleton (B.Hom D) := by
  obtain ⟨i,p,h⟩ := e
  refine ⟨fun f g => sub_eq_zero.mp ?_⟩
  obtain ⟨t,ht⟩ := h.factor_right (f-g) (fun x =>
    congrArg (· x) (ha.allEq ((f-g).comp i) 0))
  rw [hc.allEq t 0] at ht
  exact WD.Hom.ext fun x => (ht x).symm

private theorem glue (e : WD.SES A B C) (van : Subsingleton (C.Hom A))
    (ha : A.Fss) (hc : C.Fss) : B.Fss := by
  rw [← A.U_eq_id] at ha
  rw [← C.U_eq_id] at hc
  rw [← B.U_eq_id, ← sub_eq_zero]
  obtain ⟨i,p,e⟩ := e
  obtain ⟨f,hf⟩ := e.factor_left (B.U - .id B) (fun x => by
    rw [WD.Hom.sub_apply, map_sub, p.semiconj_U x, hc]
    exact sub_self _)
  obtain ⟨g,hg⟩ := e.factor_right f (fun x => by
    apply e.injective
    rw [hf, map_zero, WD.Hom.sub_apply, ← i.semiconj_U x, ha]
    exact sub_self _)
  rw [van.allEq g 0] at hg
  apply WD.Hom.ext
  intro x
  rw [← hf, ← hg]
  exact map_zero i

end WD

open FRep

variable [PeriodRings] [LocalWDData]
  {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]

public class Fss : Prop where
  wd {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)} (h : X.Geometric) (v : FinPlace F) : (X.wd v).Fss

variable [LocalWDTheory]
  {ι : QpBar p ≃+* ℂ} {j : ℤ}
  {X Y : FRep (QpBar p) (AbsGal F)}

private theorem wd_zero (h : X.Geometric) (d : X.dim = 0) (v : FinPlace F) :
    Subsingleton (X.wd v) :=
  Module.finrank_zero_iff.mp ((h.wd_dim v).trans d)

variable [GeoAPI] [GeoWeightPurity] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy] [WD.PureTheory]

private theorem vanish_simple (h : X.Geometric) (s : X.Simple) (g : Y.Geometric)
    (w : X.WeightsIn ι (Set.Ioi j)) (t : Y.WeightsIn ι (Set.Iic j)) (v : FinPlace F) :
    Subsingleton ((X.wd v).Hom (Y.wd v)) := by
  induction Y using ses_induction with
  | zero Y d => exact ⟨fun _ _ => WD.Hom.ext fun _ => (wd_zero g d v).allEq ..⟩
  | step A B C e sa ih =>
    obtain ⟨ga,gc⟩ := e.geometric g
    obtain ⟨ta,tc⟩ := e.weightsIn_iff.mp t
    refine left (ga.wd_SES g gc e v) ?_ (ih gc tc)
    apply WD.PureTheory.subsingleton_hom
      ((_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h v).pure s).pure
      ((_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace ga v).pure sa).pure
    obtain ⟨a,wa⟩ := h.simple_weight s ι
    obtain ⟨b,wb⟩ := ga.simple_weight sa ι
    rw [h.arithWeight_eq wa s.dim_pos, ga.arithWeight_eq wb sa.dim_pos]
    have lt : b < a := lt_of_le_of_lt (ta.mem wb sa.dim_pos) (w.mem wa s.dim_pos)
    exact_mod_cast neg_lt_neg lt

public theorem wd_vanish (h : X.Geometric) (g : Y.Geometric)
    (w : X.WeightsIn ι (Set.Ioi j)) (t : Y.WeightsIn ι (Set.Iic j)) (v : FinPlace F) :
    Subsingleton ((X.wd v).Hom (Y.wd v)) := by
  induction X using ses_induction with
  | zero X d =>
    refine ⟨fun _ _ => WD.Hom.ext fun x => ?_⟩
    rw [(wd_zero h d v).allEq x 0, map_zero, map_zero]
  | step A B C e sa ih =>
    obtain ⟨ga,gc⟩ := e.geometric h
    obtain ⟨wa,wc⟩ := e.weightsIn_iff.mp w
    exact right (ga.wd_SES h gc e v) (vanish_simple ga sa g wa t v) (ih gc wc)

public theorem fss [WeightFiltrationTheory]
    (pure : ∀ {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
      {X : FRep (QpBar p) (AbsGal F)}, X.Geometric → X.Semisimple →
      ∀ v : FinPlace F, (X.wd v).Fss) : Fss where
  wd := by
    intro p _ F _ _ X h v
    obtain ⟨ι⟩ : Nonempty (QpBar p ≃+* ℂ) := exists_padic_complex_equiv p
    obtain ⟨s,fin,w⟩ := h.finite_weights ι
    obtain ⟨a,ha⟩ := fin.bddBelow
    obtain ⟨b,hb⟩ := fin.bddAbove
    have wt := w.mono (t := Set.Icc a b) (fun _ hx => ⟨ha hx,hb hx⟩)
    clear s fin w ha hb
    induction n : (b-a).toNat using Nat.strong_induction_on generalizing a X with
    | h _ ih =>
      by_cases le : b ≤ a
      · have wa : X.HasWeight ι a := (wt.mono (by
          rintro i ⟨lo,hi⟩; exact le_antisymm (hi.trans le) lo)).hasWeight
        exact pure h (h.pure_semisimple wa) v
      have cut := (h.mixed ι).cut a
      have e := X.ses_sub_quot (X.weightFil ι a)
      obtain ⟨hl,hr⟩ := e.geometric h
      obtain ⟨wl,wr⟩ := e.weightsIn_iff.mp wt
      refine glue (hl.wd_SES h hr e v) (wd_vanish hr hl cut.high cut.low v) ?_ ?_
      · apply pure hl _ v
        apply hl.pure_semisimple (w := a)
        exact ((wl.inter cut.low).mono (fun _ hi => le_antisymm hi.2 hi.1.1)).hasWeight
      · refine ih (b - (a+1)).toNat (by omega) hr (a+1)
          ((wr.inter cut.high).mono (fun _ hi => ⟨hi.2, hi.1.2⟩)) rfl

end OAI.NumberTheory.Langlands.BlochKato.Mixed
