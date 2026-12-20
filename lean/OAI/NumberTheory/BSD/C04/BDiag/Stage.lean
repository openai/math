module
public import OAI.NumberTheory.BSD.C04.BDiag.KernelTest
public import OAI.NumberTheory.BSD.C04.BDiag.Products
public import OAI.NumberTheory.BSD.Cat.FiberKit
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# Stage of diagrams

Builder for concrete abelian categories: objects satisfy a predicate
on bundle diagrams; all natural transformations are morphisms.
Need vertexwise exactness input and a faithful vertex (`Closed`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Function

namespace OAI.NumberTheory.BSD.BDiag

variable {A : AC} {I : Type} {E : I → I → Type}

structure Closed (P : BDiag A E → Prop) (i : I) : Prop where
  ker : KernelClosed P
  detect : Detect P i
  prod {X Y} : P X → P Y → P (X ×ᴰ Y)
  pi {ι : Type} [Finite ι] {X} : (∀ k : ι, P (X k)) → P (BDiag.pi X)

variable {P : BDiag A E → Prop} {i : I}

namespace Closed
variable (s : Closed P i)

section
variable {U V : A.G.Obj} (x : Mark P i U) (y : Mark P i V)
include s

@[implicit_reducible]
def mp : Mark P i (U ×ₒ V) :=
  ⟨_,s.prod x.good y.good, x.iso.prod y.iso⟩

theorem code_fst : (s.mp x y).code x (x.diag.fst y.diag) = U.fst V := by
  rw [Mark.code_eq_iff]; intro; rfl

theorem code_snd : (s.mp x y).code y (x.diag.snd y.diag) = U.snd V := by
  rw [Mark.code_eq_iff]; intro; rfl

theorem code_inl : x.code (s.mp x y) (x.diag.inl y.diag) = U.inl V := by
  rw [Mark.code_eq_iff]
  exact fun _ => Prod.ext rfl (map_zero y.iso)

theorem code_inr : y.code (s.mp x y) (x.diag.inr y.diag) = U.inr V := by
  rw [Mark.code_eq_iff]
  exact fun _ => Prod.ext (map_zero x.iso) rfl

variable {ι : Type} [Finite ι] {W : ι → A.G.Obj} (w : ∀ k, Mark P i (W k))

@[implicit_reducible]
def mPi : Mark P i (A.G.pi W) :=
  ⟨_,s.pi (fun k => (w k).good), Obj.Iso.pi (fun k => (w k).iso)⟩

theorem code_eval (k) :
    (s.mPi w).code (w k) (piEval (fun j => (w j).diag) k) = Obj.eval W k := by
  rw [Mark.code_eq_iff]; intro; rfl

end

@[implicit_reducible]
def wireKit : WireKit A.G where
  Mark := Mark P i
  wire := Mark.wire
  mp := s.mp
  mPi := s.mPi
  mt := Mark.transport
  wid := Mark.wid
  wcomp := Mark.wcomp _ _ _
  winv := Mark.winv _ _ s.ker s.detect
  wfst x y := ⟨_,s.code_fst x y⟩
  wsnd x y := ⟨_,s.code_snd x y⟩
  winl x y := ⟨_,s.code_inl x y⟩
  winr x y := ⟨_,s.code_inr x y⟩
  weval w k := ⟨_,s.code_eval w k⟩
  wtrans := Mark.wtrans

@[implicit_reducible]
def fiberKit : FiberKit A.G :=
  let c : s.wireKit.Closed :=
    ⟨Mark.wkernel _ _ s.ker,Mark.wcokernel _ _ s.ker⟩
  { s.wireKit.finish c with toWireKit := s.wireKit }

@[implicit_reducible]
def stage : Stage := s.fiberKit.stage

instance : s.stage.Strict := by unfold stage; infer_instance

variable (X Y : s.stage.Obj)

@[implicit_reducible]
def markOf : Mark P i (s.fiberKit.forget.obj X) := s.fiberKit.mark X

@[implicit_reducible]
def diag : BDiag A E := (s.markOf X).diag

theorem good : P (s.diag X) := (s.markOf X).good

theorem rank_eq : ((s.diag X).obj i).rank = X.vol :=
  (s.markOf X).iso.vol_eq

@[implicit_reducible]
def obj (x : BDiag A E) (hx : P x) : s.stage.Obj :=
  s.fiberKit.obj (mark i x hx)

def ofHom (f : s.diag X ⟶ᴰ s.diag Y) : X ⟶ₒ Y :=
  s.fiberKit.liftHom X Y ((s.markOf X).code (s.markOf Y) f) ⟨_,rfl⟩

theorem map_ofHom (f : s.diag X ⟶ᴰ s.diag Y) :
    s.fiberKit.forget.map (s.ofHom X Y f) =
      (s.markOf X).code (s.markOf Y) f := rfl

theorem ofHom_injective : Injective (s.ofHom X Y) := by
  intro f g h
  apply (s.markOf X).code_injective (s.markOf Y) s.ker s.detect
  exact congrArg s.fiberKit.forget.map h

theorem ofHom_surjective : Surjective (s.ofHom X Y) := by
  intro F
  obtain ⟨f,hf⟩ := s.fiberKit.wire_map F
  exact ⟨f, s.fiberKit.forget.injective_map hf⟩

variable {X Y} {Z : s.stage.Obj}

def hom (f : X ⟶ₒ Y) : s.diag X ⟶ᴰ s.diag Y :=
  (s.ofHom_surjective X Y f).choose

@[simp] theorem ofHom_hom (f : X ⟶ₒ Y) :
    s.ofHom X Y (s.hom f) = f :=
  (s.ofHom_surjective X Y f).choose_spec

@[simp] theorem hom_ofHom (f : s.diag X ⟶ᴰ s.diag Y) :
    s.hom (s.ofHom X Y f) = f := s.ofHom_injective X Y (s.ofHom_hom _)

theorem hom_injective : Injective (s.hom (X := X) (Y := Y)) := by
  intro f g h
  rw [← s.ofHom_hom f,h,ofHom_hom]

theorem code_hom (f : X ⟶ₒ Y) :
    (s.markOf X).code (s.markOf Y) (s.hom f) = s.fiberKit.forget.map f :=
  congrArg s.fiberKit.forget.map (s.ofHom_hom _)

theorem hom_id : s.hom X.id = (s.diag X).id := by
  apply (s.markOf X).code_injective (s.markOf X) s.ker s.detect
  rw [code_hom]
  exact (s.markOf X).code_id.symm

theorem hom_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    s.hom (g.comp f) = s.hom g ∘ᴰ s.hom f := by
  apply (s.markOf X).code_injective (s.markOf Z) s.ker s.detect
  rw [code_hom, Mark.code_comp _ (s.markOf Y), code_hom, code_hom]
  rfl

theorem hom_add (f g : X ⟶ₒ Y) : s.hom (f + g) = s.hom f + s.hom g := by
  apply (s.markOf X).code_injective (s.markOf Y) s.ker s.detect
  rw [code_hom, Mark.code_add, code_hom, code_hom]
  rfl

def iso (e : X ≅ₒ Y) : s.diag X ≅ᴰ s.diag Y :=
  s.ker.iso s.detect (s.good X) (s.good Y) (s.hom e.hom) (by
    constructor
    · apply ((s.markOf X).code_inj_iff (s.markOf Y) _).mp
      rw [code_hom]
      exact e.injective
    · apply ((s.markOf X).code_surj_iff (s.markOf Y) _).mp
      rw [code_hom]
      exact e.surjective)

def ofIso (X Y : s.stage.Obj) (e : s.diag X ≅ᴰ s.diag Y) : X ≅ₒ Y where
  hom := s.ofHom X Y e.hom
  bijective :=
    ⟨((s.markOf X).code_inj_iff (s.markOf Y) e.hom).mpr (e.app i).fiber.injective,
     ((s.markOf X).code_surj_iff (s.markOf Y) e.hom).mpr (e.app i).fiber.surjective⟩

instance : s.stage.Bounded where
  skeleton := by
    obtain ⟨J,d,hd,hs⟩ := BDiag.skeleton P
    refine ⟨J,fun j => s.obj (d j) (hd j), fun X => ?_⟩
    obtain ⟨j,⟨e⟩⟩ := hs (s.diag X) (s.good X)
    exact ⟨j,⟨s.ofIso _ _ e⟩⟩

section
variable (X Y)

theorem hom_fst : s.hom (X.fst Y) = (s.diag X).fst (s.diag Y) := by
  have e : s.ofHom (X ×ₒ Y) X ((s.diag X).fst (s.diag Y)) = X.fst Y :=
    s.fiberKit.forget.injective_map (s.code_fst (s.markOf X) (s.markOf Y))
  rw [← e,hom_ofHom]

theorem hom_snd : s.hom (X.snd Y) = (s.diag X).snd (s.diag Y) := by
  have e : s.ofHom (X ×ₒ Y) Y ((s.diag X).snd (s.diag Y)) = X.snd Y :=
    s.fiberKit.forget.injective_map (s.code_snd (s.markOf X) (s.markOf Y))
  rw [← e,hom_ofHom]

theorem hom_inl : s.hom (X.inl Y) = (s.diag X).inl (s.diag Y) := by
  have e : s.ofHom X (X ×ₒ Y) ((s.diag X).inl (s.diag Y)) = X.inl Y :=
    s.fiberKit.forget.injective_map (s.code_inl (s.markOf X) (s.markOf Y))
  rw [← e,hom_ofHom]

theorem hom_inr : s.hom (X.inr Y) = (s.diag X).inr (s.diag Y) := by
  have e : s.ofHom Y (X ×ₒ Y) ((s.diag X).inr (s.diag Y)) = X.inr Y :=
    s.fiberKit.forget.injective_map (s.code_inr (s.markOf X) (s.markOf Y))
  rw [← e,hom_ofHom]

theorem hom_eval {ι : Type} [Finite ι] (B : ι → s.stage.Obj) (k) :
    s.hom (Obj.eval B k) = piEval (fun j => s.diag (B j)) k := by
  have e : s.ofHom (s.stage.pi B) (B k) (piEval (fun j => s.diag (B j)) k) = Obj.eval B k :=
    s.fiberKit.forget.injective_map (s.code_eval (fun j => s.markOf (B j)) k)
  rw [← e,hom_ofHom]

end

private theorem of_lexact {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (h : ((s.hom f).app i).fiber.LExact ((s.hom g).app i).fiber) :
    f.LExact g := by
  have h' := (s.markOf X).code_lexact (s.markOf Y) (s.markOf Z) h
  rw [code_hom,code_hom] at h'
  exact ⟨h'.1,s.fiberKit.forget.reflect_exact h'.2⟩

private theorem of_rexact {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (h : ((s.hom f).app i).fiber.RExact ((s.hom g).app i).fiber) :
    f.RExact g := by
  have h' := (s.markOf X).code_rexact (s.markOf Y) (s.markOf Z) h
  rw [code_hom,code_hom] at h'
  exact ⟨s.fiberKit.forget.reflect_exact h'.1,h'.2⟩

@[implicit_reducible]
def vertexC (j : I) : AddFun s.stage A.C where
  obj X := ((s.diag X).obj j).obj
  map f := ((s.hom f).app j).obj
  map_id _ := by rw [hom_id]; rfl
  map_comp _ _ := by rw [hom_comp]; rfl
  map_add _ _ := by rw [hom_add]; rfl

@[implicit_reducible]
def vertexG (j : I) : AddFun s.stage A.G where
  obj X := ((s.diag X).obj j).fiber
  map f := ((s.hom f).app j).fiber
  map_id _ := by rw [hom_id]; rfl
  map_comp _ _ := by rw [hom_comp]; rfl
  map_add _ _ := by rw [hom_add]; rfl

variable (j : I)

instance : (s.vertexC j).Exact where
  toLExact := AddFun.LExact.of_exists <| by
    intro Y Z g
    obtain ⟨x,hx,f,h,h'⟩ := s.ker.kernel (s.good Y) (s.good Z) (s.hom g)
    let X := s.obj x hx
    refine ⟨X,s.ofHom X Y f,s.of_lexact ?_,?_⟩
    · rw [hom_ofHom]
      exact h' i
    · simp only [vertexC,hom_ofHom]
      exact h j
  toRExact := AddFun.RExact.of_exists <| by
    intro X Y f
    obtain ⟨z,hz,g,h,h'⟩ := s.ker.cokernel (s.good X) (s.good Y) (s.hom f)
    let Z := s.obj z hz
    refine ⟨Z,s.ofHom Y Z g,s.of_rexact ?_,?_⟩
    · rw [hom_ofHom]
      exact h' i
    · simp only [vertexC,hom_ofHom]
      exact h j

instance : (s.vertexG j).Exact where
  map_lexact {_ _ _ f g} h :=
    ((s.hom f).app j).comm.lexact ((s.hom g).app j).comm ((s.vertexC j).map_lexact h)
  map_rexact {_ _ _ f g} h :=
    ((s.hom f).app j).comm.rexact ((s.hom g).app j).comm ((s.vertexC j).map_rexact h)

theorem vertexG_faithful (d : Detect P j) : (s.vertexG j).Faithful where
  injective_map {X Y} _ _ h := s.hom_injective (s.ker.hom_ext d (s.good X) (s.good Y) h)

theorem vertexC_faithful (d : Detect P j) : (s.vertexC j).Faithful where
  injective_map {X Y} f g h := by
    apply s.hom_injective
    apply s.ker.hom_ext d (s.good X) (s.good Y)
    exact congrArg AC.Bundle.Hom.fiber (AC.Bundle.Hom.ext h)

end Closed
end OAI.NumberTheory.BSD.BDiag
