module

import OAI.NumberTheory.Langlands.RootsExact
public import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.Pure
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic

/-!
Continuation for mixed representations, transport and omission.
Isolate local input (`Rules`) here from WD lemmas.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders

open FRep

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ}

/-- Euler-factor identities used for normalization. -/
structure Rules (ι : QpBar p ≃+* ℂ) (F : Type) [Field F] [NumberField F] : Prop where
  iso {X Y : FRep (QpBar p) (AbsGal F)} (g : X.Geometric) (e : X.Iso Y) (v) :
    (X.eulerData ι).roots v = (Y.eulerData ι).roots v
  prod {X Y : FRep (QpBar p) (AbsGal F)} (g : X.Geometric) (h : Y.Geometric) (v) :
    ((X.prod Y).eulerData ι).roots v = (X.eulerData ι).roots v + (Y.eulerData ι).roots v
  good {X : FRep (QpBar p) (AbsGal F)} (g : X.Geometric) {v} (hv : X.Good v) :
    (X.eulerData ι).roots v = (X.gFrobRoots v).map ι
  tate {X : FRep (QpBar p) (AbsGal F)} (g : X.Geometric) (a : ℤ) (v) :
    ((X.tate a).eulerData ι).roots v = ((X.eulerData ι).translate a).roots v

variable {A B : FRep (QpBar p) (AbsGal F)} {T : Finset (FinPlace F)}

omit [LocalWDData] in
lemma good_omit (g : X.Geometric) : ∃ T : Finset (FinPlace F), ∀ v ∉ T, X.Good v := by
  have h : {v | ¬ X.Good v}.Finite := g.eventually_good
  exact ⟨h.toFinset, by simp⟩

omit [PeriodRings] [LocalWDData] in
lemma roots_omit {D E : EulerData F} (h : ∀ v ∉ T, D.roots v = E.roots v) :
    (D.omit T).roots = (E.omit T).roots := by
  funext v
  rw [EulerData.roots_omit, EulerData.roots_omit]
  split <;> [rfl; exact h v ‹_›]

variable [GeoAPI] (r : Rules ι F) (g : X.Geometric)
include r g

lemma roots_ses (e : SES A X B) (ht : ∀ v ∉ T, X.Good v) :
    ((X.eulerData ι).omit T).roots =
      ((A.eulerData ι).omit T * (B.eulerData ι).omit T).roots := by
  rw [← EulerData.omit_mul]
  refine roots_omit fun v hv => ?_
  obtain ⟨ga,gb⟩ := e.geometric g
  obtain ⟨ha,hb⟩ := e.good (ht v hv)
  rw [EulerData.roots_mul, r.good g (ht v hv), r.good ga ha, r.good gb hb]
  simp only [gFrobRoots, e.roots, Multiset.map_add]

variable [GeoWeightPurity] [PureAnalytic]

lemma continuation : (X.eulerData ι).HasContinuation := by
  induction X using ses_induction with
  | zero X hx =>
      exact continuation_pure g (hasWeight_of_dim_eq_zero (w := 0) hx)
  | step A X B e ha ih =>
      obtain ⟨ga,gb⟩ := e.geometric g
      obtain ⟨w,h⟩ := ga.simple_weight ha ι
      obtain ⟨T,ht⟩ := good_omit g
      exact EulerData.HasContinuation.of_omit T
        ((((continuation_pure ga h).omit T).mul ((ih gb).omit T)).congr_roots
          (roots_ses r g e ht).symm)

lemma ses (e : SES A X B) (ht : ∀ v ∉ T, X.Good v) :
    X.ordL ι T = A.ordL ι T + B.ordL ι T := by
  obtain ⟨ga,gb⟩ := e.geometric g
  unfold ordL FRep.L
  rw [((continuation r g).omit T).L_eq_of_roots (roots_ses r g e ht),
    ((continuation r ga).omit T).L_mul ((continuation r gb).omit T),
    MerUnits.ord_mul]

variable (T)

lemma iso (e : X.Iso Y) :
    X.ordL ι T = Y.ordL ι T := by
  unfold ordL FRep.L
  rw [((continuation r g).omit T).L_eq_of_roots
    (roots_omit fun v _ => r.iso g e v)]

lemma prod (h : Y.Geometric) :
    (X.prod Y).ordL ι T = X.ordL ι T + Y.ordL ι T := by
  unfold ordL FRep.L
  rw [← MerUnits.ord_mul,
    ← ((continuation r g).omit T).L_mul ((continuation r h).omit T),
    ← EulerData.omit_mul]
  congr 1
  apply ((continuation r (g.prod h)).omit T).L_eq_of_roots
  exact roots_omit fun v _ => r.prod g h v

lemma dim_zero (hx : X.dim = 0) : X.ordL ι T = 0 := by
  have e : X.Iso (X.prod X) :=
    ((iso_zero_iff _).mpr hx).trans (((iso_zero_iff _).mpr (by simp [hx])).symm)
  linarith [iso T r g e, prod T r g g]

lemma tate (a : ℤ) :
    (X.tate a).L ι T = (X.L ι T).translate a := by
  unfold FRep.L
  rw [← ((continuation r g).omit T).L_translate, ← EulerData.omit_translate]
  apply ((continuation r (g.tate a)).omit T).L_eq_of_roots
  exact roots_omit fun v _ => r.tate g a v

lemma increment :
    X.ordL ι T = X.ordL ι ∅ + ∑ v ∈ T, (X.oneCount v : ℤ) := by
  unfold ordL FRep.L
  rw [(continuation r g).L_omit, EulerData.omit_empty]
  simp [local_ord]

lemma central (wgt : X.HasWeight ι (-1)) : X.ordL ι T = X.ordL ι ∅ := by
  simp [increment T r g, no_one g wgt (by decide)]


end OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders
