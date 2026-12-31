module

public import OAI.NumberTheory.Langlands.ActionA.CoherentOn
public import OAI.NumberTheory.Langlands.Collage
public import OAI.NumberTheory.Langlands.ActionA.ModCocone.Cocone

/-!
# The collage action

Action on an edge at X: conjugate the edge at `S X a` by the legs'
movement isomorphisms. Importantly this construction does not add
relations to the free collage; it gives structure *on* that category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

structure Curried (C A : Ac) [Tensor A] where
  shift : A → AF C C
  slide : ∀ {a a'}, Mor a a' → AT (shift a) (shift a')
  slide_id (a) : slide (aid a) = AT.id _
  slide_seq {a b c} (g : Mor a b) (h : Mor b c) :
    slide (g ≫ₐ h) = (slide g).seq (slide h)
  slide_add {a b} (g h : Mor a b) : slide (g+h) = slide g + slide h
  join : ∀ a b, AI ((shift a).seq (shift b)) (shift (a ⊗ₒ b))
  square {a a' b b'} (g : Mor a a') (h : Mor b b') :
    ((AT.pre (shift a) (slide h)).seq (((slide g).post (shift b')).seq
      (join a' b').hom)) = (join a b).hom.seq (slide (g ⊗ₐ h))
  unit : AI (shift (tUnit A)) (AF.id C)

namespace Curried

variable {C A : Ac} [Tensor A] (S : Curried C A)

theorem square_app (X : C) {a a' b b'} (g : Mor a a') (h : Mor b b') :
    (S.slide h).app _ ≫ₐ (S.shift b').map ((S.slide g).app X) ≫ₐ
      ((S.join a' b').app X).hom =
    ((S.join a b).app X).hom ≫ₐ (S.slide (g ⊗ₐ h)).app X :=
  congrArg (fun t => t.app X) (S.square g h)

@[instance_reducible]
def bi : BiAF C A C :=
  (BiAF.ofAT S.shift S.slide
    (fun a X => congrArg (fun t => t.app X) (S.slide_id a))
    (fun g h X => congrArg (fun t => t.app X) (S.slide_seq g h))
    (fun g h X => congrArg (fun t => t.app X) (S.slide_add g h))).flip

theorem bi_map {X Y : C} {a b} (f : Mor X Y) (g : Mor a b) :
    S.bi.map f g = (S.slide g).app X ≫ₐ (S.shift b).map f := rfl

theorem bi_map_id {X Y : C} (f : Mor X Y) (a) :
    S.bi.map f (aid a) = (S.shift a).map f := by
  rw [bi_map, S.slide_id]
  exact Mor.aid_seq _

@[instance_reducible]
def action : ActionA C A where
  toBiAF := S.bi
  assoc X a b := (S.join a b).app X
  unit X := S.unit.app X
  unit_nat f := by rw [S.bi_map_id]; exact S.unit.natural f
  assoc_nat {X X' a a' b b'} f g h := by
    rw [S.bi_map, S.bi_map, S.bi_map, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc]
    have e := (S.join a' b').natural f
    simp only [AF.seq_map, AF.seq_obj] at e
    rw [e, ← Mor.seq_assoc _ _ ((S.shift _).map _), ← Mor.seq_assoc, ← Mor.seq_assoc ((S.join a b).app X).hom]
    exact congrArg (· ≫ₐ (S.shift _).map f) (S.square_app X g h)

end Curried

end OAI.NumberTheory.Langlands.ActionA

namespace OAI.NumberTheory.Langlands.Collage

open scoped Ac
open ActionA

variable {A B C D : Ac.{0}} [Tensor A] {S : ActionA C A} {U : ActionA B A} {V : ActionA D A}
  (F : ModFun S U) (G : ModFun S V)

local notation "J" => cat F.toAF G.toAF
local notation "L" => left F.toAF G.toAF
local notation "R" => right F.toAF G.toAF
local notation "edge'" => edge F.toAF G.toAF

def movedEdge (X : C) (a : A) : Mor (L (U (F X) a)) (R (V (G X) a)) :=
  (L).map (F.move X a).hom ≫ₐ edge' (S X a) ≫ₐ (R).map (G.move X a).inv

theorem movedEdge_move (X : C) (a : A) :
    movedEdge F G X a ≫ₐ (R).map (G.move X a).hom =
      (L).map (F.move X a).hom ≫ₐ edge' (S X a) := by
  rw [movedEdge, Mor.seq_assoc, Mor.seq_assoc, ← (R).map_seq, IsoA.inv_hom, (R).map_aid,
    Mor.seq_aid]

theorem movedEdge_natural {X Y : C} {a b : A} (f : Mor X Y) (g : Mor a b) :
    (L).map (U.map (F.map f) g) ≫ₐ movedEdge F G Y b =
      movedEdge F G X a ≫ₐ (R).map (V.map (G.map f) g) := by
  have hi : ((R).map (G.move Y b).hom).IsIso := ((R).iso _).hom_isIso
  rw [← hi.cancel_right, Mor.seq_assoc, movedEdge_move, ← Mor.seq_assoc, ← (L).map_seq,
    F.natural, (L).map_seq, Mor.seq_assoc, edge_natural,
    Mor.seq_assoc (movedEdge ..), ← (R).map_seq, G.natural, (R).map_seq, ← Mor.seq_assoc,
    ← movedEdge_move, Mor.seq_assoc]

def shift (a : A) : AF J J :=
  lift ((U.right a).seq L) ((V.right a).seq R)
    ⟨fun X => movedEdge F G X a, fun f => movedEdge_natural F G f (aid _)⟩

theorem shift_left (a : A) {X Y : B} (f : Mor X Y) :
    (shift F G a).map ((L).map f) = (L).map (U.map f (aid a)) := rfl

theorem shift_right (a : A) {X Y : D} (f : Mor X Y) :
    (shift F G a).map ((R).map f) = (R).map (V.map f (aid a)) := rfl

theorem shift_edge (a : A) (X : C) :
    (shift F G a).map (edge' X) = movedEdge F G X a := rfl

def slide {a b : A} (g : Mor a b) : AT (shift F G a) (shift F G b) :=
  glue _ _ ((U.rightAT g).post L) ((V.rightAT g).post R) (by
    intro X
    have e := movedEdge_natural F G (aid X) g
    rw [F.map_aid, G.map_aid] at e
    exact e.symm)

theorem unit_eq (X : C) :
    movedEdge F G X (tUnit A) ≫ₐ (R).map (V.unit (G X)).hom =
      (L).map (U.unit (F X)).hom ≫ₐ edge' X := by
  rw [← F.unit, ← G.unit, (R).map_seq, ← Mor.seq_assoc, movedEdge_move, Mor.seq_assoc,
    ← edge_natural, (L).map_seq, Mor.seq_assoc]

def unit : AI (shift F G (tUnit A)) (AF.id J) :=
  glueIso _ _ (U.unitAI.post L) (V.unitAI.post R) (fun X => unit_eq F G X)

theorem assoc_eq (X : C) (a b : A) :
    (shift F G b).map (movedEdge F G X a) ≫ₐ (R).map (V.assoc (G X) a b).hom =
      (L).map (U.assoc (F X) a b).hom ≫ₐ movedEdge F G X (a ⊗ₒ b) := by
  have hi : ((R).map (G.move X (a ⊗ₒ b)).hom).IsIso := ((R).iso _).hom_isIso
  have hm := congrArg (shift F G b).map (movedEdge_move F G X a)
  rw [AF.map_seq, shift_right, AF.map_seq, shift_left, shift_edge] at hm
  let k : Mor (L (U (U (F X) a) b)) (R (V (V (G X) a) b)) :=
    (shift F G b).map (movedEdge F G X a)
  have hm' : k ≫ₐ (R).map (V.map (G.move X a).hom (aid b)) =
      (L).map (U.map (F.move X a).hom (aid b)) ≫ₐ movedEdge F G (S X a) b := hm
  change k ≫ₐ (R).map _ = (L).map _ ≫ₐ _
  rw [← hi.cancel_right, Mor.seq_assoc, ← (R).map_seq, ← G.assoc, (R).map_seq,
    (R).map_seq, ← Mor.seq_assoc, hm']
  rw [Mor.seq_assoc ((L).map (U.assoc ..).hom), movedEdge_move, ← Mor.seq_assoc _ _ (edge' _),
    ← (L).map_seq, ← F.assoc, (L).map_seq, (L).map_seq]
  rw [Mor.seq_assoc, ← Mor.seq_assoc (movedEdge ..), movedEdge_move, Mor.seq_assoc,
    ← edge_natural]
  simp only [Mor.seq_assoc]

def assoc (a b : A) :
    AI ((shift F G a).seq (shift F G b)) (shift F G (a ⊗ₒ b)) :=
  glueIso _ _ ((U.assocAI a b).post L) ((V.assocAI a b).post R)
    (fun X => assoc_eq F G X a b)


def curried : Curried J A where
  shift := shift F G
  slide := slide F G
  unit := unit F G
  join := assoc F G
  slide_id a := at_ext
    (fun x => show (L).map (U.map (aid x) (aid a)) = aid (L (U x a)) from by simp)
    (fun x => show (R).map (V.map (aid x) (aid a)) = aid (R (V x a)) from by simp)
  slide_seq g h := at_ext
    (fun x => show (L).map (U.map (aid x) (g ≫ₐ h)) =
      (L).map (U.map (aid x) g) ≫ₐ (L).map (U.map (aid x) h) from
        by rw [← (L).map_seq, ← U.map_seq, Mor.aid_seq])
    (fun x => show (R).map (V.map (aid x) (g ≫ₐ h)) =
      (R).map (V.map (aid x) g) ≫ₐ (R).map (V.map (aid x) h) from
        by rw [← (R).map_seq, ← V.map_seq, Mor.aid_seq])
  slide_add g h := at_ext
    (fun x => show (L).map (U.map (aid x) (g+h)) =
      (L).map (U.map (aid x) g) + (L).map (U.map (aid x) h) from
        by rw [U.map_add, (L).map_add])
    (fun x => show (R).map (V.map (aid x) (g+h)) =
      (R).map (V.map (aid x) g) + (R).map (V.map (aid x) h) from
        by rw [V.map_add, (R).map_add])
  square {a a' b b'} g h := by
    have e {E : Ac.{0}} (T : ActionA E A) (i : AF E J) (x : E) :
        i.map (T.map (aid _) h) ≫ₐ i.map (T.map (T.map (aid x) g) (aid _)) ≫ₐ
          i.map (T.assoc x a' b').hom =
        i.map (T.assoc x a b).hom ≫ₐ i.map (T.map (aid x) (g ⊗ₐ h)) := by
      rw [← Mor.seq_assoc, ← i.map_seq, ← T.map_seq, Mor.aid_seq, Mor.seq_aid,
        ← i.map_seq, ← i.map_seq, T.assoc_nat]
    exact at_ext (e U L) (e V R)

def action : ActionA J A := (curried F G).action

theorem action_map_aid {X Y : J} (f : Mor X Y) (a : A) :
    (action F G).map f (aid a) = (shift F G a).map f :=
  (curried F G).bi_map_id f a


theorem action_left {X Y : B} {a b : A} (f : Mor X Y) (g : Mor a b) :
    (action F G).map ((L).map f) g = (L).map (U.map f g) := by
  change (L).map (U.map (aid X) g) ≫ₐ (L).map (U.map f (aid b)) =
    (L).map (U.map f g)
  rw [← AF.map_seq, ← BiAF.map_seq, Mor.aid_seq, Mor.seq_aid]

def leftMod : ModFun U (action F G) where
  toAF := L
  move X a := .refl (L (U X a))
  natural f g := (Mor.seq_aid _).trans
    ((action_left F G f g).trans (Mor.aid_seq _).symm)
  assoc X a b := by
    have e := (action F G).map_aid (L (U X a)) b
    exact ((congrArg (· ≫ₐ aid _ ≫ₐ (L).map (U.assoc X a b).hom) e).trans
      (Mor.aid_seq _)).trans ((Mor.aid_seq _).trans (Mor.seq_aid _).symm)
  unit _ := Mor.aid_seq _

theorem action_right {X Y : D} {a b : A} (f : Mor X Y) (g : Mor a b) :
    (action F G).map ((R).map f) g = (R).map (V.map f g) := by
  change (R).map (V.map (aid X) g) ≫ₐ (R).map (V.map f (aid b)) =
    (R).map (V.map f g)
  rw [← AF.map_seq, ← BiAF.map_seq, Mor.aid_seq, Mor.seq_aid]

def rightMod : ModFun V (action F G) where
  toAF := R
  move X a := .refl (R (V X a))
  natural f g := (Mor.seq_aid _).trans
    ((action_right F G f g).trans (Mor.aid_seq _).symm)
  assoc X a b := by
    have e := (action F G).map_aid (R (V X a)) b
    exact ((congrArg (· ≫ₐ aid _ ≫ₐ (R).map (V.assoc X a b).hom) e).trans
      (Mor.aid_seq _)).trans ((Mor.aid_seq _).trans (Mor.seq_aid _).symm)
  unit _ := Mor.aid_seq _

theorem action_edge (X : C) (a : A) :
    (action F G).map (edge' X) (aid a) = movedEdge F G X a :=
  (action_map_aid F G _ _).trans (shift_edge ..)

def cocone : ModCocone F G where
  cat := J
  action := action F G
  left := leftMod F G
  right := rightMod F G
  bridge := {
    toAT := join F.toAF G.toAF
    natural_move := by
      intro X a
      let z : Mor (L (U (F X) a)) (R (V (G X) a)) :=
        (action F G).map (edge' X) (aid a)
      change z ≫ₐ aid _ ≫ₐ (R).map (G.move X a).hom =
        (aid _ ≫ₐ (L).map (F.move X a).hom) ≫ₐ edge' (S X a)
      rw [Mor.aid_seq, Mor.aid_seq, show z = movedEdge F G X a from action_edge ..,
        movedEdge_move]
  }

theorem good : (cocone F G).Good where
  span := span
  extends_diagram P Q t :=
    ⟨lift P Q t, AI.refl P, AI.refl Q, fun X =>
      (Mor.seq_aid (t.app X)).trans (Mor.aid_seq _).symm⟩


theorem coherent (hu : U.Coherent) (hv : V.Coherent) :
    (action F G).Coherent :=
  coherent_of_ext (fun _ _ _ _ h =>
    at_ext (fun X => h _ ((hu.on X).map (leftMod F G)))
      (fun X => h _ ((hv.on X).map (rightMod F G))))

theorem exists_good :
    ∃ K : ModCocone F G, K.Good ∧
      (U.Coherent → V.Coherent → K.action.Coherent) :=
  ⟨cocone F G, good F G, coherent F G⟩

end OAI.NumberTheory.Langlands.Collage
