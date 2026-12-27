module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-! Compatibility of base change with relabeling, products, frames. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log
variable {R R' : Type*} [Ring R] [Ring R']

namespace Raw.Frame
variable {C : Type*} [Category* C] [Preadditive C] {W : C} {ρ : R' →+* End W}
    (f : R →+* R') {X Y : Raw R}

/-- Restriction of a frame along base change. -/
@[instance_reducible]
def restrict (S : Frame ρ ((baseChange f).obj X)) : Frame (ρ.comp f) X where
  obj := S.obj
  incl := S.incl
  proj := S.proj
  incl_proj := S.incl_proj
  total := S.total

theorem restrict_map (S : Frame ρ ((baseChange f).obj X))
    (T : Frame ρ ((baseChange f).obj Y)) (g : X ⟶ Y) :
    (restrict f S).map (restrict f T) g = S.map T ((baseChange f).map g) := rfl

theorem restrict_functor (F : ∀ X, Frame ρ X) :
    functor (fun X => restrict f (F ((baseChange f).obj X))) =
      baseChange f ⋙ functor F := rfl

end Raw.Frame

namespace Proj.Relabel

section
variable {I : Type*} {A : I → Type*} [∀ i, Ring (A i)] {C : Control A}
    {X Y X' Y' : Proj C}

/-- Naturality using matrix representatives of arrows. -/
theorem square_hom (r : Relabel X Y) (s : Relabel X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ i x y, g.mat i (s.e i x) (r.e i y) = f.mat i x y) :
    f ≫ s.hom = r.hom ≫ g := by
  simpa only [Hom.arrow_rep] using r.square s f.rep g.rep h
end

section
variable {X Y : Raw R} (r : Relabel X Y) (f : R →+* R')

def baseChange :
    Relabel ((Raw.baseChange f).obj X) ((Raw.baseChange f).obj Y) where
  e := r.e
  natural _ _ _ := congrArg f (r.natural ..)

theorem baseChange_hom :
    (Raw.baseChange f).map r.hom = (r.baseChange f).hom := rfl
end

section
variable {S : Subring R} {X Y : RawOver S}

def raw (r : Relabel X Y) : Relabel X.raw Y.raw := ⟨r.e, r.natural⟩

def ofRaw (r : Relabel X.raw Y.raw) : Relabel X Y := ⟨r.e, r.natural⟩

theorem raw_hom (r : Relabel X Y) : r.hom.raw = r.raw.hom := rfl

variable {S' : Subring R'} (r : Relabel X Y) (f : R →+* R') (hf : ∀ x ∈ S, f x ∈ S')

def baseChangeOver :
    Relabel ((RawOver.baseChange f hf).obj X) ((RawOver.baseChange f hf).obj Y) :=
  ofRaw (r.raw.baseChange f)

theorem baseChangeOver_hom :
    (RawOver.baseChange f hf).map r.hom = (r.baseChangeOver f hf).hom := rfl

def restrict :
    Relabel ((RawOver.restrict S).obj X) ((RawOver.restrict S).obj Y) :=
  ⟨r.e, fun _ _ _ => Subtype.ext (r.natural ..)⟩

def mapOver (g : S →+* S') :
    Relabel ((RawOver.map g).obj X) ((RawOver.map g).obj Y) :=
  ofRaw ((r.restrict.baseChange g).baseChange S'.subtype)

theorem mapOver_hom (g : S →+* S') :
    (RawOver.map g).map r.hom = (r.mapOver g).hom := rfl

end
end Proj.Relabel

namespace RawOver

open Proj

variable {S T U : Subring R} {S' T' U' : Subring R'}
    (K : Kronecker (ctrl S) (ctrl T) (ctrl U))
    (L : Kronecker (ctrl S') (ctrl T') (ctrl U'))
    (f : R →+* R')
    (hS : ∀ x ∈ S, f x ∈ S') (hT : ∀ x ∈ T, f x ∈ T') (hU : ∀ x ∈ U, f x ∈ U')

/-- Comparison via identity relabeling. -/
def baseChangeKron (X : RawOver S) (Y : RawOver T) :
    Relabel ((baseChange f hU).obj (K.obj X Y))
      (L.obj ((baseChange f hS).obj X) ((baseChange f hT).obj Y)) where
  e _ := Equiv.refl _
  natural _ x y := (map_mul f (X.raw.proj x.1 y.1) (Y.raw.proj x.2 y.2)).symm

@[reassoc] theorem baseChangeKron_natural
    {X X' : RawOver S} {Y Y' : RawOver T} (g : X ⟶ X') (h : Y ⟶ Y') :
    (baseChange f hU).map (K.map g h) ≫ (baseChangeKron K L f hS hT hU X' Y').hom =
      (baseChangeKron K L f hS hT hU X Y).hom ≫
        L.map ((baseChange f hS).map g) ((baseChange f hT).map h) :=
  Relabel.square_hom _ _ _ _ (fun _ x y =>
    (map_mul f (g.raw.matrix x.1 y.1) (h.raw.matrix x.2 y.2)).symm)

end RawOver
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
