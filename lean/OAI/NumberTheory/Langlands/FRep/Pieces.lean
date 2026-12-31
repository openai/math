module

public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WDCommon
public import OAI.NumberTheory.Langlands.FRep.TensorBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Additive extension of definition and comparison of WD
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable [LocalWDData]

variable {F : Type} [Field F] [NumberField F]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)}

variable {v : FinPlace F}

variable (X v) in
/-- Compatible with direct sums and isomorphisms on a representation. -/
structure WDSums : Prop where
  zero : ((0 : FRep (QpBar p) (AbsGal F)).wd v).Iso 0
  iso {A B} : Embeds A X → A.Iso B → (A.wd v).Iso (B.wd v)
  prod {A B} : Embeds (prod A B) X →
    ((prod A B).wd v).Iso ((A.wd v).prod (B.wd v))

omit [NumberField F] [LocalWDData] in
private lemma summands {A B} (h : Embeds (prod A B) X) : A.Embeds X ∧ B.Embeds X :=
  ⟨(ses_prod ..).embeds.trans h,
   (ses_prod ..).embeds.trans ((prod_comm ..).embeds.trans h)⟩

lemma WDSums.defined (s : X.WDSums v) (hx : X.Semisimple)
    (hs : ∀ A, Embeds A X → A.Simple → DefinedWD ι E (A.wd v)) :
    DefinedWD ι E (X.wd v) := by
  refine hx.induction (P := fun A => Embeds A X → DefinedWD ι E (A.wd v))
    ?_ ?_ ?_ (.refl X)
  · intro _ _ e ih h
    have h' := e.embeds.trans h
    exact (ih h').congr (s.iso h' e)
  · exact fun _ => DefinedWD.zero.congr s.zero.symm
  · intro A B a _ ih h
    obtain ⟨ha, hb⟩ := summands h
    exact ((hs A ha a).prod (ih hb)).congr (s.prod h).symm

lemma TensorMatch.sameWD (m : X.TensorMatch ι Y ι') (sx : X.WDSums v) (sy : Y.WDSums v)
    (hs : ∀ A B, Embeds A X → Embeds B Y → A.Simple → B.Simple → A.SameTrace ι B ι' →
      SameWD ι ι' (A.wd v) (B.wd v)) : SameWD ι ι' (X.wd v) (Y.wd v) := by
  refine m.matches_self.induction
    (P := fun A B => Embeds A X → Embeds B Y → SameWD ι ι' (A.wd v) (B.wd v))
    ?_ ?_ ?_ ?_ (.refl _) (.refl _)
  · intro _ _ _ _ e f ih ha hb
    have a := e.embeds.trans ha
    have b := f.embeds.trans hb
    exact (ih a b).congr (sx.iso a e) (sy.iso b f)
  · exact fun _ _ => SameWD.zero.congr sx.zero.symm sy.zero.symm
  · intro A B k a b ha hb
    exact hs A B ha hb a b k.sameTrace
  · intro _ _ _ _ _ _ a b hx hy
    obtain ⟨ax, bx⟩ := summands hx
    obtain ⟨ay, by'⟩ := summands hy
    exact ((a ax ay).prod (b bx by')).congr (sx.prod hx).symm (sy.prod hy).symm

lemma TraceField.rationalWD (h : X.TraceField ι E)
    (compare : ∀ j, X.SameTrace ι X j → SameWD ι j (X.wd v) (X.wd v)) :
    RationalWD ι E (X.wd v) :=
  rationalWD_iff.mpr fun σ => compare _ (h.sameTrace_of_agree fun t ht =>
    congrArg ι (σ.commutes ⟨t, ht⟩))

end OAI.NumberTheory.Langlands.FRep
