module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Frames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextPt

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext
variable {R : Type} [CommRing R] {G H : GS R} (P : Biext G H)

/-- Scheme of frames of a biextension. -/
@[instance_reducible]
def space : Sch R where
  pt f := (P.obj f).E
  map := P.map
  representable :=
    ⟨{ obj := P.line.frames.scheme
       equiv f := P.frame.trans (P.line.frames.model.equiv f)
       naturality i h x := by
         rw [Equiv.trans_apply, frame_map]
         exact P.line.frames.model.naturality i h (P.frame x) }⟩

@[simp] theorem space_map {S T : Type} [CommRing S] [CommRing T]
    {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (x) :
    P.space.map i h x = P.map i h x := rfl

@[instance_reducible]
def fst : P.space ⟶ G.space where
  app f := (P.obj f).fst
  naturality := P.fst_map

@[instance_reducible]
def snd : P.space ⟶ H.space where
  app f := (P.obj f).snd
  naturality := P.snd_map

@[instance_reducible]
def proj : P.space ⟶ G.space.prod H.space :=
  Sch.prodLift P.fst P.snd

@[instance_reducible]
def framesIso : P.space ≅ P.line.frames where
  hom :=
    { app := fun _ => P.frame
      naturality := P.frame_map }
  inv :=
    { app := fun _ => P.frame.symm
      naturality := fun i h x => P.frame.injective (by simp [frame_map]; rfl) }
  hom_inv_id := Sch.hom_ext (fun _ x => P.frame.symm_apply_apply x)
  inv_hom_id := Sch.hom_ext (fun _ x => P.frame.apply_symm_apply x)

theorem framesIso_proj : P.framesIso.hom ≫ P.line.framesProj = P.proj :=
  Sch.hom_ext (fun _ x => P.point_frame x)

@[simp] theorem fst_app {S : Type} [CommRing S] {f : R →+* S} (x) : P.fst.app f x = (P.obj f).fst x := rfl
@[simp] theorem snd_app {S : Type} [CommRing S] {f : R →+* S} (x) : P.snd.app f x = (P.obj f).snd x := rfl

@[simp] theorem proj_app {S : Type} [CommRing S] {f : R →+* S} (x) : P.proj.app f x = ((P.obj f).fst x,(P.obj f).snd x) := rfl

theorem space_flip : P.flip.space = P.space := rfl

theorem space_bc {S : Type} [CommRing S] {f : R →+* S} : (P.bc f).space = P.space.bc f := rfl

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
