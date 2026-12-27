module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.SplitImpl.SplitImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated

/-!
# Designated sequences split on horizontal constants

Integral filtered splittings with support and joint tameness for designated sequences.
Depends on Jet and lower-cutoff split exactness on beads.

`P.desplit i p h`: `.toSplitting` on D, `.splF`, `.splJ`.
Joint support via `desplitFamily`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory

variable (C : Context) {U V W : Primary} (i : U ⟶ V) (p : V ⟶ W)

theorem exists_desplit (_h : Coeff.Designated i.hom p.hom) : Nonempty (SplitFamily C i p) := by
  exact SplitImpl.exists_splitFamily C _h

def desplitFamily (h : Coeff.Designated i.hom p.hom) : SplitFamily C i p :=
  (exists_desplit C i p h).some

variable {C} (P : Pool C)

theorem isZero_J (_h : V.obj.DRWeights 0 0) : Limits.IsZero (P.J V) := by
  exact SplitImpl.vanishJ P _h

theorem isZero_F (_h : V.obj.DRWeights 1 1) : Limits.IsZero (P.F V) := by
  exact SplitImpl.vanishF P _h

def desplit (P : Pool C) (i : U ⟶ V) (p : V ⟶ W) (h : Coeff.Designated i.hom p.hom) :
    P.FilteredSplit i p :=
  (desplitFamily C i p h).split P

theorem splitsD (h : Coeff.Designated i.hom p.hom) :
    Wide.Splits (P.mapD i) (P.mapD p) :=
  ⟨(P.desplit i p h).toSplitting⟩

theorem splitsF (h : Coeff.Designated i.hom p.hom) :
    Wide.Splits (P.mapF i) (P.mapF p) :=
  ⟨(P.desplit i p h).splF⟩

theorem splitsJ (h : Coeff.Designated i.hom p.hom) :
    Wide.Splits (P.mapJ i) (P.mapJ p) :=
  ⟨(P.desplit i p h).splJ⟩

theorem isIso_mapJ (h : Coeff.Designated i.hom p.hom) (hw : W.obj.DRWeights 0 0) :
    IsIso (P.mapJ i) := by
  let t := (P.desplit i p h).splJ
  refine ⟨t.r,t.i_r,?_⟩
  simpa only [(P.isZero_J hw).eq_of_tgt (P.mapJ p) 0, Limits.zero_comp, add_zero]
    using t.total

theorem isIso_mapF (h : Coeff.Designated i.hom p.hom) (hw : U.obj.DRWeights 1 1) :
    IsIso (P.mapF p) := by
  let t := (P.desplit i p h).splF
  refine ⟨t.s,?_,t.s_p⟩
  simpa only [(P.isZero_F hw).eq_of_src (P.mapF i) 0, Limits.comp_zero, zero_add]
    using t.total

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
