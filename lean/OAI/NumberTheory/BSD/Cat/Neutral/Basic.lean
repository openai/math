module

public import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
public import OAI.NumberTheory.BSD.Cat.FiberVol
import OAI.NumberTheory.BSD.Cat.ExactCriteria

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.AC

open Bundle

variable (A : AC)

structure NMark (X : A.G.Obj) where
  obj : A.C.Obj
  link : A.η.Link obj X
  free : TF obj
  neutral : (⟨obj, X, link, free⟩ : A.Bundle).Neutral

variable {A}

@[implicit_reducible] def NMark.bundle {X} (x : A.NMark X) : A.Bundle :=
  ⟨x.obj, X, x.link, x.free⟩

theorem NMark.h {X} (x : A.NMark X) : x.bundle.Neutral := x.neutral

@[implicit_reducible] def Bundle.nmark (B : A.Bundle) (h : B.Neutral) : A.NMark B.fiber :=
  ⟨B.obj, B.link, B.free, h⟩

variable (A)

@[implicit_reducible] def nKit : A.G.FiberKit where
  Mark := A.NMark
  wire x y := {
    carrier := {g | x.bundle.Integral y.bundle g}
    zero_mem' := Integral.zero _ _
    add_mem' := Integral.add
    neg_mem' := Integral.neg
  }
  mp x y := (x.bundle ×ᵦ y.bundle).nmark (x.h.prod y.h)
  mPi x := (Bundle.pi fun i => (x i).bundle).nmark (Neutral.pi fun i => (x i).h)
  mt x e := (x.bundle.transport e).nmark (x.h.transport e)
  wid x := Integral.id x.bundle
  wcomp := Integral.comp
  winv {_ _ x y} _ a := Integral.symm a (y.h.mass_zero.trans x.h.mass_zero.symm).le
  wfst x y := (x.bundle.fst y.bundle).integral
  wsnd x y := (x.bundle.snd y.bundle).integral
  winl x y := (x.bundle.inl y.bundle).integral
  winr x y := (x.bundle.inr y.bundle).integral
  weval x i := (Bundle.eval (fun j => (x j).bundle) i).integral
  wtrans x e := (x.bundle.transportIso e).hom.integral
  ok x := x.bundle.Clear
  ms x U h := (x.bundle.sub U h.good).nmark h.sub
  mq x U h := (x.bundle.quot U h.good).nmark h.quot
  ok_ker {_ _ x y} _ a := (Integral.lift a).clear_ker x.h y.h
  ok_range {_ _ x y} _ a := (Integral.lift a).clear_range x.h y.h
  wincl x U h := (x.bundle.incl U h.good).integral
  wproj x U h := (x.bundle.proj U h.good).integral

/-- The neutral category. -/
@[implicit_reducible] def N : Stage := A.nKit.stage

instance : A.N.Full := A.nKit.full (fun _ x => (NMark.bundle x).isClosed_clear)

/-- Concrete forgetful functor to the generic stage. -/
@[implicit_reducible] def nG : AddFun A.N A.G := A.nKit.forget

instance : A.nG.Exact := inferInstanceAs A.nKit.forget.Exact
instance : A.nG.Faithful := inferInstanceAs A.nKit.forget.Faithful
instance : A.nG.Vol := inferInstanceAs A.nKit.forget.Vol

/-- Associated bundle. -/
@[implicit_reducible] def nb (X : A.N.Obj) : A.Bundle :=
  NMark.bundle (A.nKit.mark X)

theorem nb_neutral (X : A.N.Obj) : (A.nb X).Neutral := NMark.h (A.nKit.mark X)

@[simp] theorem rank_nb (X : A.N.Obj) : (A.nb X).rank = X.vol := rfl

@[simp] theorem mass_nb (X : A.N.Obj) : (A.nb X).mass = 0 := (A.nb_neutral X).mass_zero

theorem nb_fiber (X : A.N.Obj) : (A.nb X).fiber = A.nG.obj X := rfl

variable {A}

/-- Regard a neutral bundle as an object of the neutral stage. -/
@[implicit_reducible] def Bundle.nobj (B : A.Bundle) (h : B.Neutral) : A.N.Obj :=
  A.nKit.obj (B.nmark h)

@[simp] theorem Bundle.vol_nobj (B : A.Bundle) (h : B.Neutral) :
    (B.nobj h).vol = B.rank := rfl

variable (A)

@[simp] theorem nb_nobj (B : A.Bundle) (h : B.Neutral) : A.nb (B.nobj h) = B := rfl

theorem nG_obj_nobj (B : A.Bundle) (h : B.Neutral) :
    A.nG.obj (B.nobj h) = B.fiber := rfl

@[simp] theorem nobj_nb (X : A.N.Obj) :
    (A.nb X).nobj (A.nb_neutral X) = X := rfl

theorem nb_prod (X Y : A.N.Obj) :
    A.nb (X ×ₒ Y) = (A.nb X ×ᵦ A.nb Y) := rfl

theorem nb_pi {ι : Type} [Finite ι] (X : ι → A.N.Obj) :
    A.nb (A.N.pi X) = Bundle.pi (fun i => A.nb (X i)) := rfl

/-! ## Clear cuts -/

variable {X Y Z : A.N.Obj}

/-- Generic cut corresponding to a subobject in the neutral category.
Definitionally concrete version of `A.nG.cut`. -/
@[implicit_reducible] def clearCut (U : X.Cut) : (A.nb X).Cut := A.nKit.cut U

theorem clear_clearCut (U : X.Cut) : (A.nb X).Clear (A.clearCut U) := A.nKit.ok_cut U

theorem nG_cut (U : X.Cut) : A.nG.cut U = A.clearCut U := A.nKit.forget_cut U

theorem clear_nG_cut (U : X.Cut) : (A.nb X).Clear (A.nG.cut U) := by
  rw [nG_cut]
  exact A.clear_clearCut U

@[simp] theorem len_clearCut (U : X.Cut) : len (A.clearCut U) = len U := rfl

theorem clearCut_injective : Injective (A.clearCut (X := X)) := A.nKit.cut_injective

theorem isometry_clearCut : Isometry (A.clearCut (X := X)) := fun _ _ => rfl

@[simp] theorem clearCut_le_clearCut {U V : X.Cut} :
    A.clearCut U ≤ A.clearCut V ↔ U ≤ V := Iff.rfl

/-- Interpret a clear cut in the neutral category. -/
@[implicit_reducible] def ofClearCut (X : A.N.Obj) (V : (A.nb X).Cut)
    (h : (A.nb X).Clear V) : X.Cut := A.nKit.liftCut X V h

@[simp] theorem clearCut_ofClearCut (V : (A.nb X).Cut) (h : (A.nb X).Clear V) :
    A.clearCut (A.ofClearCut X V h) = V := rfl

@[simp] theorem ofClearCut_clearCut (U : X.Cut) :
    A.ofClearCut X _ (A.clear_clearCut U) = U := rfl

theorem range_nG_cut (X : A.N.Obj) :
    Set.range (A.nG.cut (X := X)) = {V | (A.nb X).Clear V} := by
  ext V
  refine ⟨?_, fun h => ⟨A.ofClearCut X V h, A.nG_cut _⟩⟩
  rintro ⟨U,rfl⟩
  exact A.clear_nG_cut U

theorem nb_sub (U : X.Cut) :
    A.nb U.sub = (A.nb X).sub _ (A.clear_clearCut U).good := rfl

theorem nb_quot (U : X.Cut) :
    A.nb U.quot = (A.nb X).quot _ (A.clear_clearCut U).good := rfl

/-! ## Maps -/

theorem integral_nG_map (f : X ⟶ₒ Y) :
    (A.nb X).Integral (A.nb Y) (A.nG.map f) := A.nKit.wire_map f

def nbMap (f : X ⟶ₒ Y) : A.nb X ⟶ᵦ A.nb Y :=
  (A.integral_nG_map f).lift

theorem nbMap_fiber (f : X ⟶ₒ Y) : (A.nbMap f).fiber = A.nG.map f := rfl

def ofNbMap (X Y : A.N.Obj) (f : A.nb X ⟶ᵦ A.nb Y) : X ⟶ₒ Y :=
  A.nKit.liftHom X Y f.fiber f.integral

@[simp] theorem nbMap_ofNbMap (f : A.nb X ⟶ᵦ A.nb Y) :
    A.nbMap (A.ofNbMap X Y f) = f := Bundle.Hom.ext_fiber rfl

@[simp] theorem ofNbMap_nbMap (f : X ⟶ₒ Y) :
    A.ofNbMap X Y (A.nbMap f) = f := rfl

@[simp] theorem nG_map_ofNbMap (f : A.nb X ⟶ᵦ A.nb Y) :
    A.nG.map (A.ofNbMap X Y f) = f.fiber := rfl

theorem nbMap_injective : Injective (A.nbMap (X := X) (Y := Y)) :=
  fun _ _ h => congrArg (A.ofNbMap X Y) h

@[simp] theorem nbMap_id (X : A.N.Obj) : A.nbMap X.id = (A.nb X).id :=
  Bundle.Hom.ext_fiber rfl

@[simp] theorem nbMap_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    A.nbMap (g.comp f) = (A.nbMap g).comp (A.nbMap f) :=
  Bundle.Hom.ext_fiber rfl

@[simp] theorem nbMap_add (f g : X ⟶ₒ Y) :
    A.nbMap (f + g) = A.nbMap f + A.nbMap g :=
  Bundle.Hom.ext_fiber rfl

@[simp] theorem nbMap_zero :
    A.nbMap (0 : X ⟶ₒ Y) = 0 := Bundle.Hom.ext_fiber rfl

theorem nbMap_incl (U : X.Cut) :
    A.nbMap U.incl = (A.nb X).incl _ (A.clear_clearCut U).good :=
  Bundle.Hom.ext_fiber rfl

theorem nbMap_proj (U : X.Cut) :
    A.nbMap U.proj = (A.nb X).proj _ (A.clear_clearCut U).good :=
  Bundle.Hom.ext_fiber rfl

/-! ## Inclusion -/

/-- Fully faithful inclusion into `C`. -/
@[implicit_reducible] def nC : AddFun A.N A.C where
  obj X := (A.nb X).obj
  map f := (A.nbMap f).obj
  map_id X := congrArg Bundle.Hom.obj (A.nbMap_id X)
  map_comp g f := congrArg Bundle.Hom.obj (A.nbMap_comp g f)
  map_add f g := congrArg Bundle.Hom.obj (A.nbMap_add f g)

theorem nb_obj (X : A.N.Obj) : (A.nb X).obj = A.nC.obj X := rfl

theorem nbMap_obj (f : X ⟶ₒ Y) : (A.nbMap f).obj = A.nC.map f := rfl

@[simp] theorem nC_map_ofNbMap (f : A.nb X ⟶ᵦ A.nb Y) :
    A.nC.map (A.ofNbMap X Y f) = f.obj :=
  congrArg Bundle.Hom.obj (A.nbMap_ofNbMap f)

theorem nC_map_incl (U : X.Cut) :
    A.nC.map U.incl = ((A.nb X).sat (A.clearCut U)).incl :=
  congrArg Bundle.Hom.obj (A.nbMap_incl U)

theorem nC_map_proj (U : X.Cut) :
    A.nC.map U.proj = ((A.nb X).sat (A.clearCut U)).proj :=
  congrArg Bundle.Hom.obj (A.nbMap_proj U)

theorem nC_cut (U : X.Cut) :
    A.nC.cut U = (A.nb X).sat (A.clearCut U) := by
  rw [AddFun.cut, nC_map_incl]
  exact Obj.Cut.range_incl _

instance : A.nC.Vol where
  vol_obj X := (A.nb X).vol_obj

instance : A.nC.Faithful where
  injective_map h := A.nbMap_injective (Bundle.Hom.ext h)

instance : A.nC.Full where
  surjective_map {X Y} f :=
    ⟨_, A.nC_map_ofNbMap ((A.nb X).ofObj (A.nb Y) f)⟩

instance : A.nC.Exact := by
  apply AddFun.Exact.of_cut
  intro X U
  rw [nC_map_incl, nC_map_proj]
  exact Obj.Cut.short _

def nIso : (A.η.comp A.nC).NatIso A.nG where
  app X := (A.nb X).link.iso
  naturality f := (A.nbMap f).comm.comm

/-! ## Isomorphisms -/

def nbIso (e : X ≅ₒ Y) : A.nb X ≅ᵦ A.nb Y where
  obj := A.nC.mapIso e
  fiber := A.nG.mapIso e
  comm := (A.nbMap e.hom).comm

theorem nbIso_obj (e : X ≅ₒ Y) : (A.nbIso e).obj = A.nC.mapIso e := rfl

theorem nbIso_fiber (e : X ≅ₒ Y) : (A.nbIso e).fiber = A.nG.mapIso e := rfl

@[simp] theorem nbIso_hom (e : X ≅ₒ Y) : (A.nbIso e).hom = A.nbMap e.hom := rfl

def ofNbIso (X Y : A.N.Obj) (e : A.nb X ≅ᵦ A.nb Y) : X ≅ₒ Y :=
  A.nKit.liftIso X Y e.fiber e.hom.integral

@[simp] theorem ofNbIso_hom (e : A.nb X ≅ᵦ A.nb Y) :
    (A.ofNbIso X Y e).hom = A.ofNbMap X Y e.hom := rfl

@[simp] theorem nbIso_ofNbIso (e : A.nb X ≅ᵦ A.nb Y) :
    A.nbIso (A.ofNbIso X Y e) = e := Bundle.Iso.ext_fiber rfl

@[simp] theorem ofNbIso_nbIso (e : X ≅ₒ Y) :
    A.ofNbIso X Y (A.nbIso e) = e := rfl

@[simp] theorem nG_mapIso_ofNbIso (e : A.nb X ≅ᵦ A.nb Y) :
    A.nG.mapIso (A.ofNbIso X Y e) = e.fiber := rfl

@[simp] theorem nC_mapIso_ofNbIso (e : A.nb X ≅ᵦ A.nb Y) :
    A.nC.mapIso (A.ofNbIso X Y e) = e.obj :=
  congrArg Bundle.Iso.obj (A.nbIso_ofNbIso e)

instance : A.N.Bounded where
  skeleton := by
    obtain ⟨ι, T, h⟩ := Stage.Bounded.skeleton (C := A.C)
    let J := {i : ι // ∃ X : A.N.Obj, Nonempty (A.nC.obj X ≅ₒ T i)}
    refine ⟨J, fun j => j.property.choose, fun X => ?_⟩
    obtain ⟨i, ⟨e⟩⟩ := h (A.nC.obj X)
    let j : J := ⟨i, X, ⟨e⟩⟩
    obtain ⟨d⟩ := j.property.choose_spec
    exact ⟨j, ⟨A.ofNbIso _ _ ((A.nb X).ofIso (A.nb _) (e.trans d.symm))⟩⟩

/-! ## Constructors from bundles -/

variable {A}
variable {B D : A.Bundle}

@[implicit_reducible] def Bundle.Clear.ncut {U : B.Cut} (h : B.Clear U) :
    (B.nobj h.neutral).Cut := A.ofClearCut _ U h

def Bundle.Hom.nhom (f : B ⟶ᵦ D) (h : B.Neutral) (k : D.Neutral) :
    B.nobj h ⟶ₒ D.nobj k := A.ofNbMap _ _ f

def Bundle.Iso.niso (e : B ≅ᵦ D) (h : B.Neutral) (k : D.Neutral) :
    B.nobj h ≅ₒ D.nobj k := A.ofNbIso _ _ e

@[simp] theorem Bundle.Iso.niso_hom (e : B ≅ᵦ D) (h : B.Neutral) (k : D.Neutral) :
    (e.niso h k).hom = e.hom.nhom h k := rfl

variable (A)

theorem nC_obj_nobj (B : A.Bundle) (h : B.Neutral) :
    A.nC.obj (B.nobj h) = B.obj := rfl

@[simp] theorem clearCut_ncut {U : B.Cut} (h : B.Clear U) :
    A.clearCut h.ncut = U := rfl

@[simp] theorem ncut_clearCut (U : X.Cut) :
    (A.clear_clearCut U).ncut = U := rfl

@[simp] theorem nG_cut_ncut {U : B.Cut} (h : B.Clear U) :
    A.nG.cut h.ncut = U := A.nG_cut h.ncut

@[simp] theorem nC_cut_ncut {U : B.Cut} (h : B.Clear U) :
    A.nC.cut h.ncut = B.sat U := A.nC_cut h.ncut

variable (h : B.Neutral) (k : D.Neutral)

@[simp] theorem nbMap_nhom (f : B ⟶ᵦ D) : A.nbMap (f.nhom h k) = f :=
  A.nbMap_ofNbMap (X := B.nobj h) (Y := D.nobj k) f

@[simp] theorem nG_map_nhom (f : B ⟶ᵦ D) : A.nG.map (f.nhom h k) = f.fiber := rfl

@[simp] theorem nC_map_nhom (f : B ⟶ᵦ D) : A.nC.map (f.nhom h k) = f.obj :=
  A.nC_map_ofNbMap (X := B.nobj h) (Y := D.nobj k) f

@[simp] theorem nbIso_niso (e : B ≅ᵦ D) : A.nbIso (e.niso h k) = e :=
  A.nbIso_ofNbIso (X := B.nobj h) (Y := D.nobj k) e

@[simp] theorem nG_mapIso_niso (e : B ≅ᵦ D) : A.nG.mapIso (e.niso h k) = e.fiber := rfl

@[simp] theorem nC_mapIso_niso (e : B ≅ᵦ D) : A.nC.mapIso (e.niso h k) = e.obj :=
  A.nC_mapIso_ofNbIso (X := B.nobj h) (Y := D.nobj k) e

end OAI.NumberTheory.BSD.AC
