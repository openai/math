module

public import OAI.NumberTheory.Langlands.FRep.GeomBasic
public import OAI.NumberTheory.Langlands.FRep.FRepFactors

/-!
# Ramification, geometricity and labels under semisimplification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {F : Type} [Field F] [NumberField F] {v : FinPlace F}
  {p : ℕ} [Fact p.Prime]

lemma Unramified.ss {X : FRep k (AbsGal K)} (h : X.Unramified) : X.ss.Unramified :=
  ss_preserves (P := fun X => X.Unramified) SES.unramified Unramified.prod h

section
variable {X : FRep k (AbsGal F)}

lemma UnramifiedAt.ss (h : X.UnramifiedAt v) : X.ss.UnramifiedAt v :=
  ss_preserves (P := fun X => X.UnramifiedAt v) SES.unramifiedAt UnramifiedAt.prod h

lemma FinitelyRamified.ss (h : X.FinitelyRamified) : X.ss.FinitelyRamified :=
  ss_preserves (P := fun X => X.FinitelyRamified) SES.finitelyRamified FinitelyRamified.prod h

end

lemma Good.ss {X : FRep (QpBar p) (AbsGal F)} (h : X.Good v) : X.ss.Good v :=
  ss_preserves (P := fun X => X.Good v) SES.good Good.prod h


variable [PeriodRings] [GeoAPI]

lemma LocalGeometric.ss {X : FRep (QpBar p) (AbsGal K)} (h : X.LocalGeometric) : X.ss.LocalGeometric :=
  ss_preserves (P := fun X => X.LocalGeometric) SES.localGeometric LocalGeometric.prod h

lemma Geometric.ss {X : FRep (QpBar p) (AbsGal F)} (h : X.Geometric) : X.ss.Geometric :=
  ss_preserves (P := fun X => X.Geometric) SES.geometric Geometric.prod h

lemma Geometric.ht_ss {X : FRep (QpBar p) (AbsGal F)} (h : X.Geometric) :
    X.ss.ht = X.ht := by
  induction X using ses_induction with
  | zero X h0 => exact (X.ss_iso.mpr (semisimple_of_dim_zero h0)).ht
  | step X Y Z e hs ih =>
    obtain ⟨hX, hZ⟩ := e.geometric h
    funext τ
    rw [e.ss.ht, hX.ss.ht_prod hZ.ss, ih hZ, e.ht h, (X.ss_iso.mpr hs.semisimple).ht]

lemma LocalGeometric.localHT_ss {X : FRep (QpBar p) (AbsGal K)} (h : X.LocalGeometric) :
    X.ss.localHT = X.localHT := by
  induction X using ses_induction with
  | zero X h0 => exact (X.ss_iso.mpr (semisimple_of_dim_zero h0)).localHT
  | step X Y Z e hs ih =>
    obtain ⟨hX, hZ⟩ := e.localGeometric h
    funext τ
    rw [e.ss.localHT, hX.ss.localHT_prod hZ.ss, ih hZ, e.localHT h, (X.ss_iso.mpr hs.semisimple).localHT]

end OAI.NumberTheory.Langlands.FRep
