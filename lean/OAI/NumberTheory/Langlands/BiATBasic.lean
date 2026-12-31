module

public import OAI.NumberTheory.Langlands.BiAF
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Natural transformations of biadditive functors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D E C' D' E' : Ac}
  {F G H : BiAF C D E} {X X' : C} {Y Y' : D}

namespace BiAT

@[ext] theorem ext {a b : BiAT F G} (h : ∀ X Y, a.app X Y = b.app X Y) : a = b := by
  cases a; cases b
  congr
  exact funext fun X => funext (h X)

theorem natural_seq (a : BiAT F G) (f : Mor X X') (g : Mor Y Y') {Z : E} (h : Mor (G X' Y') Z) :
    F.map f g ≫ₐ a.app X' Y' ≫ₐ h = a.app X Y ≫ₐ G.map f g ≫ₐ h := by
  rw [← Mor.seq_assoc, natural, Mor.seq_assoc]

def id (F : BiAF C D E) : BiAT F F := ⟨fun _ _ => aid _, by simp⟩

def seq (a : BiAT F G) (b : BiAT G H) : BiAT F H :=
  ⟨fun X Y => a.app X Y ≫ₐ b.app X Y,
   fun _ _ => by rw [natural_seq, natural, Mor.seq_assoc]⟩

@[simp] theorem id_app (F : BiAF C D E) (X Y) : (id F).app X Y = aid _ := rfl

@[simp] theorem seq_app (a : BiAT F G) (b : BiAT G H) (X Y) :
    (a.seq b).app X Y = a.app X Y ≫ₐ b.app X Y := rfl

variable (a : BiAT F G)

def flip : BiAT F.flip G.flip :=
  ⟨fun Y X => a.app X Y, fun g f => a.natural f g⟩

def left (X) : AT (F.left X) (G.left X) :=
  ⟨a.app X, a.natural (aid X)⟩

def right (Y) : AT (F.right Y) (G.right Y) :=
  a.flip.left Y

def pre (P : AF C' C) (Q : AF D' D) : BiAT (F.pre P Q) (G.pre P Q) :=
  ⟨fun X Y => a.app (P X) (Q Y), fun f g => a.natural (P.map f) (Q.map g)⟩

def post (P : AF E E') : BiAT (F.post P) (G.post P) :=
  ⟨fun X Y => P.map (a.app X Y), fun f g => by
    dsimp [BiAF.post]
    rw [← P.map_seq, ← P.map_seq, natural]⟩

@[simp] theorem flip_app (Y X) : a.flip.app Y X = a.app X Y := rfl
@[simp] theorem left_app (X Y) : (a.left X).app Y = a.app X Y := rfl
@[simp] theorem right_app (Y X) : (a.right Y).app X = a.app X Y := rfl
@[simp] theorem pre_app (P : AF C' C) (Q : AF D' D) (X Y) :
    (a.pre P Q).app X Y = a.app (P X) (Q Y) := rfl
@[simp] theorem post_app (P : AF E E') (X Y) :
    (a.post P).app X Y = P.map (a.app X Y) := rfl

end BiAT

namespace BiAI

@[ext] theorem ext {a b : BiAI F G} (h : ∀ X Y, (a.app X Y).hom = (b.app X Y).hom) : a = b := by
  cases a; cases b
  congr
  exact funext fun X => funext fun Y => IsoA.ext (h X Y)

def hom (a : BiAI F G) : BiAT F G := ⟨fun X Y => (a.app X Y).hom, a.natural⟩

theorem natural_seq (a : BiAI F G) (f : Mor X X') (g : Mor Y Y') {Z : E} (h : Mor (G X' Y') Z) :
    F.map f g ≫ₐ (a.app X' Y').hom ≫ₐ h = (a.app X Y).hom ≫ₐ G.map f g ≫ₐ h :=
  a.hom.natural_seq f g h

theorem inv_natural (a : BiAI F G) (f : Mor X X') (g : Mor Y Y') :
    G.map f g ≫ₐ (a.app X' Y').inv = (a.app X Y).inv ≫ₐ F.map f g := by
  apply (a.app X Y).hom_isIso.cancel_left.mp
  rw [← a.natural_seq]
  simp

def refl (F : BiAF C D E) : BiAI F F :=
  ⟨fun _ _ => .refl _, (BiAT.id F).natural⟩

def symm (a : BiAI F G) : BiAI G F :=
  ⟨fun X Y => (a.app X Y).symm, a.inv_natural⟩

def trans (a : BiAI F G) (b : BiAI G H) : BiAI F H :=
  ⟨fun X Y => (a.app X Y).trans (b.app X Y), (a.hom.seq b.hom).natural⟩

def inv (a : BiAI F G) : BiAT G F := a.symm.hom

def ofEq (h : F = G) : BiAI F G := h ▸ refl F

@[simp] theorem refl_app (F : BiAF C D E) (X Y) : (refl F).app X Y = .refl _ := rfl

variable (a : BiAI F G)

@[simp] theorem symm_app (X Y) : a.symm.app X Y = (a.app X Y).symm := rfl
@[simp] theorem trans_app (b : BiAI G H) (X Y) :
    (a.trans b).app X Y = (a.app X Y).trans (b.app X Y) := rfl
@[simp] theorem hom_app (X Y) : a.hom.app X Y = (a.app X Y).hom := rfl
@[simp] theorem inv_app (X Y) : a.inv.app X Y = (a.app X Y).inv := rfl
@[simp] theorem hom_inv : a.hom.seq a.inv = .id F := by ext; simp
@[simp] theorem inv_hom : a.inv.seq a.hom = .id G := by ext; simp

def flip : BiAI F.flip G.flip :=
  ⟨fun Y X => a.app X Y, fun g f => a.natural f g⟩

def left (X) : AI (F.left X) (G.left X) :=
  ⟨a.app X, a.natural (aid X)⟩

def right (Y) : AI (F.right Y) (G.right Y) :=
  a.flip.left Y

def pre (P : AF C' C) (Q : AF D' D) : BiAI (F.pre P Q) (G.pre P Q) :=
  ⟨fun X Y => a.app (P X) (Q Y), fun f g => a.natural (P.map f) (Q.map g)⟩

def post (P : AF E E') : BiAI (F.post P) (G.post P) :=
  ⟨fun X Y => P.iso (a.app X Y), (a.hom.post P).natural⟩

@[simp] theorem flip_app (Y X) : a.flip.app Y X = a.app X Y := rfl
@[simp] theorem left_app (X Y) : (a.left X).app Y = a.app X Y := rfl
@[simp] theorem right_app (Y X) : (a.right Y).app X = a.app X Y := rfl
@[simp] theorem pre_app (P : AF C' C) (Q : AF D' D) (X Y) :
    (a.pre P Q).app X Y = a.app (P X) (Q Y) := rfl
@[simp] theorem post_app (P : AF E E') (X Y) :
    (a.post P).app X Y = P.iso (a.app X Y) := rfl

end BiAI

namespace BiAF

variable (F : BiAF C D E) {P P' : AF C' C} {Q Q' : AF D' D} {R R' : AF E E'}

def preAT (p : AT P P') (q : AT Q Q') : BiAT (F.pre P Q) (F.pre P' Q') :=
  ⟨fun X Y => F.map (p.app X) (q.app Y), fun f g => by
    dsimp [pre]
    rw [← F.map_seq, ← F.map_seq, p.natural, q.natural]⟩

def postAT (r : AT R R') : BiAT (F.post R) (F.post R') :=
  ⟨fun X Y => r.app (F X Y), fun f g => r.natural (F.map f g)⟩

def preAI (p : AI P P') (q : AI Q Q') : BiAI (F.pre P Q) (F.pre P' Q') :=
  ⟨fun X Y => F.iso (p.app X) (q.app Y), fun f g => by
    dsimp [pre, iso]
    rw [← F.map_seq, ← F.map_seq, p.natural, q.natural]⟩

def postAI (r : AI R R') : BiAI (F.post R) (F.post R') :=
  ⟨fun X Y => r.app (F X Y), fun f g => r.natural (F.map f g)⟩

@[simp] theorem preAT_app (p : AT P P') (q : AT Q Q') (X Y) :
    (F.preAT p q).app X Y = F.map (p.app X) (q.app Y) := rfl

@[simp] theorem preAI_app (p : AI P P') (q : AI Q Q') (X Y) :
    (F.preAI p q).app X Y = F.iso (p.app X) (q.app Y) := rfl

@[simp] theorem postAT_app (r : AT R R') (X Y) :
    (F.postAT r).app X Y = r.app (F X Y) := rfl

@[simp] theorem postAI_app (r : AI R R') (X Y) :
    (F.postAI r).app X Y = r.app (F X Y) := rfl

end BiAF

end OAI.NumberTheory.Langlands
