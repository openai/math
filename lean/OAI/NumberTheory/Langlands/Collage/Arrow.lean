module

public import OAI.NumberTheory.Langlands.CollageAction

/-!
# Walking-arrow extension of an additive category

A special case of collage, with both legs identities:
two copies of a shape and a natural transformation between them.
The action data extend, strictly on objects in the two copies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Collage.Arrow

open scoped Ac
open ActionA

abbrev shape (C : Ac.{0}) := cat (AF.id C) (AF.id C)

variable {C H A : Ac.{0}}

abbrev src : AF C (shape C) := left (AF.id C) (AF.id C)

abbrev tgt : AF C (shape C) := right (AF.id C) (AF.id C)

def arrow (X : C) : Mor (src X) (tgt X) := edge (AF.id C) (AF.id C) X

def eval {F G : AF C H} (p : AT F G) : AF (shape C) H :=
  lift F G p

theorem src_eval {F G : AF C H} (p : AT F G) :
    src.seq (eval p) = F := rfl

theorem tgt_eval {F G : AF C H} (p : AT F G) :
    tgt.seq (eval p) = G := rfl

theorem eval_arrow {F G : AF C H} (p : AT F G) (X) :
    (eval p).map (arrow X) = p.app X := rfl

def forget (C : Ac.{0}) : AF (shape C) C :=
  eval (AT.id (AF.id C))

def toEval {F G : AF C H} (p : AT F G) : AT ((forget C).seq F) (eval p) :=
  glue _ _ (AT.id F) p (fun X => by
    change F.map (aid X) ≫ₐ p.app X = aid _ ≫ₐ p.app X
    rw [F.map_aid])

variable [Tensor A] (S : ActionA C A)

def act : ActionA (shape C) A := action (.id S) (.id S)

theorem src_map {X Y : C} {a b : A} (f : Mor X Y) (g : Mor a b) :
    (act S).map (src.map f) g = src.map (S.map f g) := action_left (ModFun.id S) (.id S) f g

theorem tgt_map {X Y : C} {a b : A} (f : Mor X Y) (g : Mor a b) :
    (act S).map (tgt.map f) g = tgt.map (S.map f g) := action_right (ModFun.id S) (.id S) f g

theorem act_arrow (X : C) (a : A) :
    (act S).map (arrow X) (aid a) = arrow (S X a) := by
  refine (action_edge (ModFun.id S) (.id S) X a).trans ?_
  change src.map (aid _) ≫ₐ arrow _ ≫ₐ tgt.map (aid _) = _
  rw [src.map_aid, tgt.map_aid, Mor.seq_aid, Mor.aid_seq]
  rfl

variable {S} {T : ActionA H A} {F G : ModFun S T} (p : ModTrans F G)

local notation "E" => eval p.toAT

def srcMove (a : A) :
    AI (src.seq ((E).seq (T.right a))) (src.seq (((act S).right a).seq E)) where
  app X := F.move X a
  natural f := by
    change T.map (F.map f) _ ≫ₐ (F.move _ a).hom =
      (F.move _ a).hom ≫ₐ (E).map ((act S).map (src.map f) _)
    rw [src_map]
    exact F.natural f (aid a)

def tgtMove (a : A) :
    AI (tgt.seq ((E).seq (T.right a))) (tgt.seq (((act S).right a).seq E)) where
  app X := G.move X a
  natural f := by
    change T.map (G.map f) _ ≫ₐ (G.move _ a).hom =
      (G.move _ a).hom ≫ₐ (E).map ((act S).map (tgt.map f) _)
    rw [tgt_map]
    exact G.natural f (aid a)

def move (a : A) : AI ((E).seq (T.right a)) (((act S).right a).seq E) :=
  glueIso _ _ (srcMove p a) (tgtMove p a) (by
    intro X
    change T.map (p.app X) (aid a) ≫ₐ (G.move X a).hom =
      (F.move X a).hom ≫ₐ (E).map ((act S).map (arrow X) (aid a))
    rw [act_arrow]
    exact p.natural_move X a)

theorem move_src_hom (X : C) (a : A) :
    ((move p a).app (src X)).hom = (F.move X a).hom := rfl

theorem move_tgt_hom (X : C) (a : A) :
    ((move p a).app (tgt X)).hom = (G.move X a).hom := rfl

theorem move_slide {a b} (g : Mor a b) (X) :
    T.map (aid _) g ≫ₐ ((move p b).app X).hom =
      ((move p a).app X).hom ≫ₐ (E).map ((act S).map (aid X) g) := by
  have h : ((T.rightAT g).pre E).seq (move p b).hom =
      (move p a).hom.seq (((act S).rightAT g).post E) := by
    refine at_ext ?_ ?_
    · intro Z
      change T.map (aid (F Z)) g ≫ₐ (F.move _ _).hom =
        (F.move _ _).hom ≫ₐ (E).map ((act S).map (aid (src Z)) g)
      rw [← src.map_aid, src_map, ← F.map_aid]
      exact F.natural _ _
    · intro Z
      change T.map (aid (G Z)) g ≫ₐ (G.move _ _).hom =
        (G.move _ _).hom ≫ₐ (E).map ((act S).map (aid (tgt Z)) g)
      rw [← tgt.map_aid, tgt_map, ← G.map_aid]
      exact G.natural _ _
  exact congrArg (fun t => t.app X) h

theorem move_nat {X Y} {a b} (f : Mor X Y) (g : Mor a b) :
    T.map ((E).map f) g ≫ₐ ((move p b).app Y).hom =
      ((move p a).app X).hom ≫ₐ (E).map ((act S).map f g) := by
  have h : T.map ((E).map f) (aid a) ≫ₐ ((move p a).app Y).hom =
      ((move p a).app X).hom ≫ₐ (E).map ((act S).map f (aid a)) :=
    (move p a).natural f
  have e := T.map_seq ((E).map f) (aid _) (aid a) g
  rw [Mor.seq_aid, Mor.aid_seq] at e
  rw [e, Mor.seq_assoc, move_slide, ← Mor.seq_assoc, h, Mor.seq_assoc, ← AF.map_seq,
      ← BiAF.map_seq, Mor.seq_aid, Mor.aid_seq]

theorem move_assoc (a b : A) :
    ((move p a).hom.post (T.right b)).seq
      (((move p b).hom.pre ((act S).right a)).seq (((act S).assocAI a b).hom.post E)) =
    ((T.assocAI a b).hom.pre E).seq (move p (a ⊗ₒ b)).hom :=
  at_ext (fun X => F.assoc X a b) (fun X => G.assoc X a b)

theorem move_unit :
    (move p (tUnit A)).hom.seq ((act S).unitAI.hom.post E) = T.unitAI.hom.pre E :=
  at_ext (fun X => F.unit X) (fun X => G.unit X)

def evalMod : ModFun (act S) T where
  toAF := E
  move X a := (move p a).app X
  natural := move_nat p
  assoc X a b := congrArg (fun t => t.app X) (move_assoc p a b)
  unit X := congrArg (fun t => t.app X) (move_unit p)

end OAI.NumberTheory.Langlands.Collage.Arrow

