module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PackPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.PlotShows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory

variable {C : Context}

abbrev support (P : Pool C) := C.R.palette.live P.supp

abbrev ShowsObj (C : Context) (X : Pool C → Raw C.R.A) :=
  C.R.W.plotA.ShowsObj (Budget.basic 0) support X

abbrev Shows (C : Context) {X Y : Pool C → Raw C.R.A}
    (f : ∀ P, X P ⟶ Y P) :=
  C.R.W.plotA.Shows (Budget.basic 0) support f

/-- Integral horizontal series on pools. -/
structure Series (C : Context) where
  D : Pool C → Primary → Raw C.R.A
  F : Pool C → Primary → Raw C.R.A
  J : Pool C → Primary → Raw C.R.A
  N : Pool C → Primary → Raw C.R.A
  incF P V : F P V ⟶ D P V
  projJ P V : D P V ⟶ J P V
  split P V : Wide.Splitting (incF P V) (projJ P V)
  dmap (P) (V W : Primary) :
    Coeff.GeoMap V.obj W.obj →+ (D P V ⟶ D P W)
  d_id P V : dmap P V V (.id _) = 𝟙 _
  d_comp P V W T f g :
    dmap P V T (Coeff.GeoMap.comp g f) = dmap P V W f ≫ dmap P W T g
  filtered P V W f : incF P V ≫ dmap P V W f ≫ projJ P W = 0
  showsD V : ShowsObj C (fun P => D P V)
  showsF V : ShowsObj C (fun P => F P V)
  showsJ V : ShowsObj C (fun P => J P V)
  showsN V : ShowsObj C (fun P => N P V)
  shows_incF V : Shows C (fun P => incF P V)
  shows_projF V : Shows C (fun P => (split P V).r)
  shows_incJ V : Shows C (fun P => (split P V).s)
  shows_projJ V : Shows C (fun P => projJ P V)
  shows_dmap V W f : Shows C (fun P => dmap P V W f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
