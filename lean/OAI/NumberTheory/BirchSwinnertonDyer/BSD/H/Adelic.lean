module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CPlus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open BSD.Flat

variable (F : Type) [Field F] [NumberField F] [Places F]

/-- A sample index and positive mean for each finite place and temperature. -/
structure Sampling where
  Ω : FPlace F → Temp → Type
  mean : ∀ v t, Mean (Ω v t)

variable {F}
instance (s : Sampling F) (v t) : Nonempty (s.Ω v t) := (s.mean v t).nonempty

/-- Package of global and local functionals with common bound. -/
structure AdelicAtlas (s : Sampling F) (d : Type) [Fintype d] where
  geo : TF (Space Base d) F
  loc : ∀ v t, s.Ω v t → TF (Space Base d) (CPlus v.p)
  geo_realizes : geo.Realizes
  geo_triv : geo.Triv
  geo_large : geo.Large
  geo_homogeneous : geo.Homogeneous Space.dilate
  geo_invariant (g : Base → Base) (hg : Isometry g) : geo.Invariant (Space.map g)
  loc_realizes (v t i) : (loc v t i).Realizes
  loc_temp (v t i) : (loc v t i).AtTemp (t:ℝ)
  loc_large (v t i) : (loc v t i).Large
  loc_invariant (v t i) (g : Base → Base) (hg : Isometry g) :
    (loc v t i).Invariant (Space.map g)
  loc_dom (v t) (a : Ten (Space Base d) (CPlus v.p)) :
    Dom (fun i => (loc v t i).real a)
  loc_le (v t i) (a : Ten (Space Base d) F) (ha : a.BasicAt v) :
    loc v t i (a.mapCoeff (CPlus.embed v)) ≤ geo a
  formula (t : Temp) (a : Ten (Space Base d) F) (ha : a.NZ)
      (S : Finset (FPlace F)) (hS : a.GoodOutside S) :
    ∑ v ∈ S, wf v * (geo.real a - s.mean v t
      (fun i => (loc v t i).real (a.mapCoeff (CPlus.embed v)))) ≤ a.logHeight / (t:ℝ)

variable (F)

/-- A package in seven-tripod geometry for main calculations, with
arbitrarily large extensions agreeing on base-only configurations. -/
structure Supply extends Sampling F, AdelicAtlas toSampling (Fin 7) where
  extensions (d : Type) [Fintype d] :
    ∃ A : AdelicAtlas toSampling d,
      (∀ a : Ten Base F, A.geo (a.push (Space.ofBase d)) =
        geo (a.push (Space.ofBase _))) ∧
      (∀ v t i, ∀ a : Ten Base (CPlus v.p),
        A.loc v t i (a.push (Space.ofBase d)) = loc v t i (a.push (Space.ofBase _)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
