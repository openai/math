module

public import OAI.NumberTheory.BSD.Cat.Neutral.Basic
public import OAI.NumberTheory.BSD.C03.Strong.Map
import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# The induced functor on neutrals

For an arithmetic map preserving neutrality. We don't require degree,
rank or tensor data here.

`B.nb (F.N.obj X)` is definitionally `F.bundle (A.nb X)`. Also,
`B.nG.comp F.N` is definitionally `F.G.comp A.nG`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Map

variable {A B D : AC} (F : Map A B)

/-- Preservation of neutrality. -/
class PresNeutral : Prop where
  neutral {X} : X.Neutral → (F.bundle X).Neutral

variable [F.PresNeutral]

theorem neutral {X : A.Bundle} (h : X.Neutral) : (F.bundle X).Neutral :=
  PresNeutral.neutral h

theorem Link.neutral {F : Map A B} [F.PresNeutral] {X : A.Bundle} {Y : B.Bundle}
    (l : F.Link X Y) (h : X.Neutral) : Y.Neutral :=
  (F.neutral h).iso l.iso

/-- The functor on neutral categories. -/
@[implicit_reducible] def N : AddFun A.N B.N where
  obj X := (F.bundle _).nobj (F.neutral (A.nb_neutral X))
  map f := B.ofNbMap _ _ {
    obj := F.C.map (A.nC.map f)
    fiber := F.G.map (A.nG.map f)
    comm := ((F.root _).comm.relHom (F.root _).comm (A.nbMap f).comm
      (F.C.root_rel_map _)).mpr (F.G.root_rel_map _)
  }
  map_id X := B.nG.injective_map (F.G.map_id (A.nG.obj X))
  map_comp g f := B.nG.injective_map (F.G.map_comp (A.nG.map g) (A.nG.map f))
  map_add f g := B.nG.injective_map (F.G.map_add (A.nG.map f) (A.nG.map g))

variable {X X' : A.N.Obj} {Y Y' : B.N.Obj}

theorem nb_N_obj (X : A.N.Obj) : B.nb (F.N.obj X) = F.bundle (A.nb X) := rfl

theorem nbMap_N_map (f : X ⟶ₒ X') :
    B.nbMap (F.N.map f) = (F.root _).map (F.root _) (A.nbMap f) :=
  Bundle.Hom.ext_fiber (F.G.root_map (A.nG.map f)).symm

theorem nG_comp_N : B.nG.comp F.N = F.G.comp A.nG := rfl

theorem nC_obj_N (X : A.N.Obj) : B.nC.obj (F.N.obj X) = F.C.obj (A.nC.obj X) := rfl

theorem nG_obj_N (X : A.N.Obj) : B.nG.obj (F.N.obj X) = F.G.obj (A.nG.obj X) := rfl

@[simp] theorem nC_map_N (f : X ⟶ₒ X') : B.nC.map (F.N.map f) = F.C.map (A.nC.map f) :=
  (congrArg Bundle.Hom.obj (F.nbMap_N_map f)).trans (F.C.root_map _)

@[simp] theorem nG_map_N (f : X ⟶ₒ X') : B.nG.map (F.N.map f) = F.G.map (A.nG.map f) := rfl

def nSqC : AddFun.Square A.nC B.nC F.N F.C where
  app _ := .refl _
  naturality f := F.nC_map_N f

def nSqG : AddFun.Square A.nG B.nG F.N F.G where
  app _ := .refl _
  naturality _ := rfl

instance : F.N.Exact := by
  apply AddFun.Exact.of_comp B.nG
  rw [nG_comp_N]
  infer_instance

instance [F.G.Vol] : F.N.Vol where
  vol_obj X := F.G.vol_obj (A.nG.obj X)

instance [F.G.Faithful] : F.N.Faithful := by
  apply AddFun.Faithful.of_comp B.nG
  rw [nG_comp_N]
  infer_instance

instance [F.C.Full] : F.N.Full where
  surjective_map {X Y} f := by
    obtain ⟨g,hg⟩ := F.C.surjective_map
      (X := A.nC.obj X) (Y := A.nC.obj Y) (B.nC.map f)
    obtain ⟨k,rfl⟩ := A.nC.surjective_map g
    exact ⟨k, B.nC.injective_map ((F.nC_map_N k).trans hg)⟩

/-! ## Links -/

/-- The corresponding bundle link. -/
def nbLink (l : F.N.Link X Y) : F.Link (A.nb X) (B.nb Y) :=
  (F.root _).relink (B.nbIso l.iso)

theorem nbLink_iso (l : F.N.Link X Y) :
    (F.nbLink l).iso = B.nbIso l.iso := rfl

variable {F}

/-- Interpret a bundle link in neutrals. -/
def Link.N (X : A.N.Obj) (Y : B.N.Obj) (l : F.Link (A.nb X) (B.nb Y)) :
    F.N.Link X Y := ⟨B.ofNbIso _ _ l.iso⟩

variable (F)

@[simp] theorem nbLink_N (l : F.Link (A.nb X) (B.nb Y)) :
    F.nbLink (l.N X Y) = l := by
  apply Link.ext
  apply AddFun.Link.ext
  exact congrArg Bundle.Iso.obj (B.nbIso_ofNbIso
    (X := F.N.obj X) (Y := Y) l.iso)

@[simp] theorem N_nbLink (l : F.N.Link X Y) :
    (F.nbLink l).N X Y = l := rfl

theorem nbLink_compatG (l : F.N.Link X Y) :
    F.nSqG.Compat (A.nG.root X) (B.nG.root Y) l (F.nbLink l).fiber := by
  apply F.nSqG.compat_iff.mpr
  change _ = _ ∘ₒ F.G.map (A.nG.obj X).id ∘ₒ _
  rw [F.G.map_id]
  rfl

theorem nbLink_compatC (l : F.N.Link X Y) :
    F.nSqC.Compat (A.nC.root X) (B.nC.root Y) l (F.nbLink l).obj := by
  apply F.nSqC.compat_iff.mpr
  change _ = _ ∘ₒ F.C.map (A.nC.obj X).id ∘ₒ _
  rw [F.C.map_id]
  rfl

theorem nbLink_relHom (l : F.N.Link X Y) (m : F.N.Link X' Y')
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} (h : l.relHom m f g) :
    (F.nbLink l).relHom (F.nbLink m) (A.nbMap f) (B.nbMap g) :=
  ((F.nbLink_compatC l).relHom (F.nbLink_compatC m) (A.nC.root_rel_map f) h).mp
    (B.nC.root_rel_map g)

theorem nbLink_map (l : F.N.Link X Y) (m : F.N.Link X' Y') (f : X ⟶ₒ X') :
    (F.nbLink l).map (F.nbLink m) (A.nbMap f) = B.nbMap (l.map m f) :=
  (F.nbLink_relHom l m rfl).eq

theorem clearCut_link_cut (l : F.N.Link X Y) (U : X.Cut) :
    B.clearCut (l.cut U) = (F.nbLink l).fiber.cut (A.clearCut U) := by
  have h := (F.nbLink_compatG l).cut U
  rwa [A.nG.root_cut, B.nG.root_cut, A.nG_cut, B.nG_cut] at h

variable {F}

theorem Link.N_map (l : F.Link (A.nb X) (B.nb Y)) (m : F.Link (A.nb X') (B.nb Y'))
    (f : A.nb X ⟶ᵦ A.nb X') :
    (l.N X Y).map (m.N X' Y') (A.ofNbMap X X' f) = B.ofNbMap Y Y' (l.map m f) := by
  apply B.nbMap_injective
  rw [← F.nbLink_map, nbLink_N, nbLink_N, A.nbMap_ofNbMap, B.nbMap_ofNbMap]

theorem Link.clearCut_N_cut (l : F.Link (A.nb X) (B.nb Y)) (U : X.Cut) :
    B.clearCut ((l.N X Y).cut U) = l.fiber.cut (A.clearCut U) := by
  rw [clearCut_link_cut, nbLink_N]

theorem Link.clear {W : A.Bundle} {V : B.Bundle} (l : F.Link W V) {U : W.Cut}
    (h : W.Clear U) : V.Clear (l.fiber.cut U) := by
  have e := Link.clearCut_N_cut
    (X := W.nobj h.neutral) (Y := V.nobj (l.neutral h.neutral)) l h.ncut
  change B.clearCut (X := V.nobj (l.neutral h.neutral)) _ = l.fiber.cut U at e
  rw [← e]
  exact B.clear_clearCut (X := V.nobj (l.neutral h.neutral)) _

/-! ## Identity and composition -/

instance : (id A).PresNeutral where
  neutral h := h

@[simp] theorem N_id (A : AC) : (id A).N = AddFun.id A.N := rfl

section comp

-- The two bundle images have defeq objects and fibers; their links
-- agree because mapping respects composition.

variable (G : Map B D) (F)

omit [F.PresNeutral] in
private theorem links_comp (W : A.Bundle) :
    ((G.comp F).bundle W).link = (G.bundle (F.bundle W)).link := by
  apply AddFun.Link.ext
  apply Iso.ext_hom
  change G.G.map (F.G.map W.link.iso.hom) ∘ₒ G.G.map (F.sq.app W.obj).hom ∘ₒ
    (G.sq.app _).hom = G.G.map (_ ∘ₒ _) ∘ₒ (G.sq.app _).hom
  rw [G.G.map_comp]
  rfl

variable [G.PresNeutral]

instance : (G.comp F).PresNeutral where
  neutral h :=
    (G.neutral (F.neutral h)).viaIso (Iso.refl _)

private theorem ext_functor {S T U : Stage} (K : AddFun T U) [K.Faithful]
    {F G : AddFun S T} (h : ∀ X, F.obj X = G.obj X) (e : K.comp F = K.comp G) : F = G := by
  cases F
  cases G
  cases funext h
  simp only [AddFun.comp, AddFun.mk.injEq, true_and, heq_eq_eq] at e ⊢
  funext X Y f
  exact K.injective_map (congrFun (congrFun (congrFun e X) Y) f)

theorem N_comp (G : Map B D) (F : Map A B) [F.PresNeutral] [G.PresNeutral] :
    (G.comp F).N = G.N.comp F.N := by
  refine ext_functor D.nG ?_ ?_
  swap
  · exact (G.comp F).nG_comp_N.trans (Eq.trans
      (congrArg G.G.comp F.nG_comp_N.symm)
      (congrArg (fun K => K.comp F.N) G.nG_comp_N.symm))
  intro X
  have aux (W V : D.Bundle) (h : W = V) (k : W.Neutral) (t : V.Neutral) :
      W.nobj k = V.nobj t := by
    cases h
    rfl
  refine aux ((G.comp F).bundle (A.nb X)) (G.bundle (F.bundle (A.nb X))) ?_
    ((G.comp F).neutral (A.nb_neutral X)) (G.neutral (F.neutral (A.nb_neutral X)))
  let W := (G.comp F).bundle (A.nb X)
  exact congrArg (fun l => Bundle.mk W.obj W.fiber l W.free) (links_comp F G (A.nb X))

/-- Composition comparison with definitionally trivial fiber component.
For performance use `nG_nComp`: in rfl proofs involving this comparison,
make the common value explicit without implicit dependence on either
composite in N to avoid a failing DefEq comparison of marks. -/
def nComp (G : Map B D) (F : Map A B) [F.PresNeutral] [G.PresNeutral] :
    (G.comp F).N.NatIso (G.N.comp F.N) where
  app X := D.ofNbIso _ _ {
    obj := .refl (G.C.obj (F.C.obj (A.nC.obj X)))
    fiber := .refl (G.G.obj (F.G.obj (A.nG.obj X)))
    comm := by
      change ((G.comp F).bundle (A.nb X)).link.relIso (G.bundle (F.bundle (A.nb X))).link _ _
      rw [links_comp]
      exact (G.bundle (F.bundle (A.nb X))).link.rel_id
  }
  naturality {X Y} f := by
    apply D.nG.injective_map
    exact Eq.refl (G.G.map (F.G.map (A.nG.map f)))

theorem nG_nComp (G : Map B D) (F : Map A B) [F.PresNeutral] [G.PresNeutral] (X : A.N.Obj) :
    D.nG.mapIso ((G.nComp F).app X) = .refl (G.G.obj (F.G.obj (A.nG.obj X))) := rfl

theorem nC_nComp (G : Map B D) (F : Map A B) [F.PresNeutral] [G.PresNeutral] (X : A.N.Obj) :
    D.nC.mapIso ((G.nComp F).app X) = .refl (G.C.obj (F.C.obj (A.nC.obj X))) := by
  unfold nComp
  exact D.nC_mapIso_ofNbIso _

end comp
end OAI.NumberTheory.BSD.AC.Map
