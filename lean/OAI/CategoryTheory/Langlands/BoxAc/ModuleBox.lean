module

public import OAI.NumberTheory.Langlands.ActionA.Move
public import OAI.CategoryTheory.Langlands.BoxAc.AbelBox
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.ActionA.CoherentOn
import OAI.NumberTheory.Langlands.ActionA.Orbit

/-!
# Free module action

On C ⊠ A by acting in the second factor. Evaluation into an action S
by extending `X ⊠ a ↦ S(F(X),a)`. Compatible with action up to iso
even without coherence assumptions on S; module functor with them.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.BoxAc

open NumberTheory.Langlands

open scoped Ac

universe u

variable {C A : Ac.{u}} {D : Ac}

local notation "B" => box C A

theorem at_on {F G : AF (cat C A) D} (x y : AT F G)
    (h : ∀ X a, x.app (B X a) = y.app (B X a)) (U) :
    x.app U = y.app U := by
  rw [at_ext h]

variable [Tensor A] {X X' : C} {a b a' b' : A}

namespace Free

variable (C)

@[instance_reducible]
def right (b : A) : AF (cat C A) (cat C A) :=
  lift ((B).pre (AF.id C) (tRight b))

theorem right_map (b : A) (f : Mor X X') (g : Mor a a') :
    (right C b).map ((B).map f g) = (B).map f (g ▷ₐ b) := rfl

def move (h : Mor b b') : AT (right C b) (right C b') :=
  extend {
    app X a := (B).map (aid X) (a ◁ₐ h)
    natural {X X' a a'} f g := by
      change (B).map f (g ▷ₐ b) ≫ₐ (B).map (aid X') (a' ◁ₐ h) =
        (B).map (aid X) (a ◁ₐ h) ≫ₐ (B).map f (g ▷ₐ b')
      rw [← (B).map_seq, ← (B).map_seq, wr_seq_wl, wl_seq_wr, Mor.seq_aid, Mor.aid_seq]
  }

theorem move_box (h : Mor b b') (X : C) (a : A) :
    (move C h).app (B X a) = (B).map (aid X) (a ◁ₐ h) := rfl

variable (A)

/-- Action bifunctor. -/
@[instance_reducible]
def bi : BiAF (cat C A) A (cat C A) :=
  (BiAF.ofAT (right C) (move C)
    (fun b => at_on _ (.id _) (by
      intro X a
      rw [move_box, tMap_aid, BiAF.map_aid]
      rfl))
    (fun f g => at_on _ ((move C f).seq (move C g)) (by
      intro X a
      rw [AT.seq_app, move_box, move_box, move_box]
      erw [← (B).map_seq, Mor.aid_seq, wl_seq]))
    (fun f g => at_on _ (move C f + move C g) (by
      intro X a
      rw [AT.add_app, move_box, move_box, move_box, tMap_add, BiAF.map_add]
      rfl))).flip

theorem bi_box (X a b) : bi C A (B X a) b = B X (a ⊗ₒ b) := rfl

theorem bi_map_box (f : Mor X X') (g : Mor a a') (h : Mor b b') :
    (bi C A).map ((B).map f g) h = (B).map f (g ⊗ₐ h) := by
  change (B).map (aid X) (a ◁ₐ h) ≫ₐ (B).map f (g ▷ₐ b') = _
  erw [← (B).map_seq, Mor.aid_seq, wl_seq_wr]

def unit : AI ((bi C A).right (tUnit A)) (AF.id _) :=
  extendIso {
    app X a := (B).iso (.refl X) (tRUnit a)
    natural {X X' a a'} f g := by
      change (bi C A).map ((B).map f g) (aid (tUnit A)) ≫ₐ
          (B).map (aid X') (tRUnit a').hom =
        (B).map (aid X) (tRUnit a).hom ≫ₐ (B).map f g
      erw [bi_map_box, ← (B).map_seq, ← (B).map_seq, tRUnit_nat, Mor.aid_seq, Mor.seq_aid]
  }

variable {A}
local notation "R" => bi C A

def aa (b c : A) : AI (((R).right b).seq ((R).right c)) ((R).right (b ⊗ₒ c)) :=
  extendIso {
    app X a := (B).iso (.refl X) (tAssoc a b c)
    natural {X X' a a'} f g := by
      change (R).map ((R).map ((B).map f g) (aid b)) (aid c) ≫ₐ
          (B).map (aid X') (tAssoc a' b c).hom =
        (B).map (aid X) (tAssoc a b c).hom ≫ₐ
          (R).map ((B).map f g) (aid (b ⊗ₒ c))
      erw [bi_map_box, bi_map_box, bi_map_box, ← (B).map_seq, ← (B).map_seq, tAssoc_nat,
        tMap_aid, Mor.aid_seq, Mor.seq_aid]
  }

omit [Tensor A] in
/-- Naturality in a parameter, by checking on boxes. -/
private theorem mixed {F F' G G' : AF (cat C A) D}
    (s : AI F G) (s' : AI F' G') (x : AT F F') (y : AT G G')
    (h : ∀ X a, x.app (B X a) ≫ₐ (s'.app _).hom = (s.app _).hom ≫ₐ y.app (B X a))
    {U V} (f : Mor U V) :
    (F.map f ≫ₐ x.app V) ≫ₐ (s'.app V).hom =
    (s.app U).hom ≫ₐ G.map f ≫ₐ y.app V := by
  have h' : x.app V ≫ₐ (s'.app V).hom = (s.app V).hom ≫ₐ y.app V :=
    at_on (x.seq s'.hom) (s.hom.seq y) h V
  rw [Mor.seq_assoc, h', ← Mor.seq_assoc, s.natural, Mor.seq_assoc]

theorem assoc_nat {U V : cat C A} {c c' : A}
    (f : Mor U V) (g : Mor b b') (h : Mor c c') :
    (R).map ((R).map f g) h ≫ₐ ((aa C b' c').app V).hom =
    ((aa C b c).app U).hom ≫ₐ (R).map f (g ⊗ₐ h) := by
  let x : AT (((R).right b).seq ((R).right c)) (((R).right b').seq ((R).right c')) := {
    app W := (R).map ((R).map (aid W) g) h
    natural r := by
      change (R).map ((R).map r (aid b)) (aid c) ≫ₐ _ =
        _ ≫ₐ (R).map ((R).map r (aid b')) (aid c')
      erw [← (R).map_seq, ← (R).map_seq, ← (R).map_seq, ← (R).map_seq]
      simp
  }
  have e : ((R).map ((R).map f (aid b)) (aid c) ≫ₐ
        (R).map ((R).map (aid V) g) h) ≫ₐ ((aa C b' c').app V).hom =
      ((aa C b c).app U).hom ≫ₐ (R).map f (aid _) ≫ₐ (R).map (aid V) (g ⊗ₐ h) := by
    refine mixed C (aa C b c) (aa C b' c') x ((R).rightAT _) ?_ f
    intro X a
    change (R).map ((R).map (aid (B X a)) g) h ≫ₐ
        (B).map (aid X) (tAssoc a b' c').hom =
      (B).map (aid X) (tAssoc a b c).hom ≫ₐ (R).map (aid (B X a)) (g ⊗ₐ h)
    erw [← (B).map_aid X a, bi_map_box, bi_map_box, bi_map_box, ← (B).map_seq,
      ← (B).map_seq, tAssoc_nat]
  simpa [← (R).map_seq] using e

end Free

variable (C A)

/-- The free action on C ⊠ A. -/
@[instance_reducible]
def action : ActionA (cat C A) A where
  toBiAF := Free.bi C A
  assoc U b c := (Free.aa C b c).app U
  assoc_nat := Free.assoc_nat C
  unit := (Free.unit C A).app
  unit_nat := (Free.unit C A).natural

variable {C A}

theorem action_box (X : C) (a b : A) : action C A (B X a) b = B X (a ⊗ₒ b) := rfl

theorem action_map_box (f : Mor X X') (g : Mor a a') (h : Mor b b') :
    (action C A).map ((B).map f g) h = (B).map f (g ⊗ₐ h) :=
  Free.bi_map_box ..

theorem action_assoc_box (X : C) (a b c : A) :
    (action C A).assoc (B X a) b c = (B).iso (.refl X) (tAssoc a b c) :=
  IsoA.ext rfl

theorem action_unit_box (X : C) (a : A) :
    (action C A).unit (B X a) = (B).iso (.refl X) (tRUnit a) :=
  IsoA.ext rfl

variable (A)

/-- Insertion at X as a module functor. -/
@[instance_reducible]
def atObj (X : C) : (ActionA.regular A).ModFun (action C A) where
  toAF := (B).left X
  move a b := .refl (B X (a ⊗ₒ b))
  natural f g := by
    change (action C A).map ((B).map (aid X) f) g ≫ₐ aid _ =
      aid _ ≫ₐ (B).map (aid X) (f ⊗ₐ g)
    erw [Mor.seq_aid, Mor.aid_seq, action_map_box]
  assoc a b c := by
    change (action C A).map (aid (B X (a ⊗ₒ b))) (aid c) ≫ₐ aid _ ≫ₐ _ = _ ≫ₐ aid _
    erw [BiAF.map_aid, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid]
    rfl
  unit a := by
    change aid _ ≫ₐ _ = _
    erw [Mor.aid_seq]
    rfl

variable (C)

theorem action_coherent : (action C A).Coherent :=
  ActionA.coherent_of_ext fun _ _ _ _ h =>
    at_ext fun X a => h _
      (((ActionA.regular_coherent A).on a).map (atObj A X))

variable {C A} (S : ActionA D A) (F : AF C D)

/-- Evaluation at an additive functor. -/
@[instance_reducible]
def eval : AF (cat C A) D :=
  lift (S.pre F (AF.id A))

theorem eval_box (X : C) (a : A) : eval S F (B X a) = S (F X) a := rfl

theorem eval_map_box (f : Mor X X') (g : Mor a a') :
    (eval S F).map ((B).map f g) = S.map (F.map f) g := rfl

local notation "V" => eval S F
local notation "T" => action C A

def evalAt (b : A) : AI ((V).seq (S.right b)) (((T).right b).seq V) :=
  extendIso {
    app X a := S.assoc (F X) a b
    natural {X X' a a'} f g := by
      change S.map (S.map (F.map f) g) (aid b) ≫ₐ (S.assoc (F X') a' b).hom =
        (S.assoc (F X) a b).hom ≫ₐ (V).map ((T).map ((B).map f g) (aid b))
      erw [action_map_box, eval_map_box]
      exact S.assoc_nat _ _ _
  }

theorem eval_nat {U U'} (f : Mor U U') (h : Mor b b') :
    S.map ((V).map f) h ≫ₐ ((evalAt S F b').app U').hom =
    ((evalAt S F b).app U).hom ≫ₐ (V).map ((T).map f h) := by
  have e :
      (S.map ((V).map f) (aid b) ≫ₐ S.map (aid (V U')) h) ≫ₐ
        ((evalAt S F b').app U').hom =
      ((evalAt S F b).app U).hom ≫ₐ
        (V).map ((T).map f (aid b)) ≫ₐ (V).map ((T).map (aid U') h) := by
    refine Free.mixed C (evalAt S F b) (evalAt S F b')
      ((S.rightAT h).pre V) (((T).rightAT h).post V) ?_ f
    intro X a
    change S.map (aid (S (F X) a)) h ≫ₐ (S.assoc (F X) a b').hom =
      (S.assoc (F X) a b).hom ≫ₐ (V).map ((T).map (aid (B X a)) h)
    erw [← (B).map_aid X a, action_map_box, eval_map_box, F.map_aid,
      ← S.map_aid, S.assoc_nat]
    rfl
  simpa only [← S.map_seq, ← (V).map_seq, ← (T).map_seq, Mor.seq_aid, Mor.aid_seq] using e

def evalMove : (T).Move S V :=
  ⟨fun U b => (evalAt S F b).app U, eval_nat S F⟩

theorem evalMove_box (X : C) (a b : A) :
    (evalMove S F).app (B X a) b = S.assoc (F X) a b :=
  IsoA.ext rfl

/-- Evaluation respects associativity if S is coherent. -/
theorem eval_assoc (hS : S.Coherent) (U : cat C A) (b c : A) :
    S.map ((evalMove S F).app U b).hom (aid c) ≫ₐ
        ((evalMove S F).app (T U b) c).hom ≫ₐ (V).map ((T).assoc U b c).hom =
      (S.assoc (V U) b c).hom ≫ₐ ((evalMove S F).app U (b ⊗ₒ c)).hom := by
  let l := ((evalAt S F b).hom.post (S.right c)).seq
    (((evalAt S F c).hom.pre ((T).right b)).seq (((T).assocAI b c).hom.post V))
  let r := ((S.assocAI b c).hom.pre V).seq (evalAt S F (b ⊗ₒ c)).hom
  refine at_on l r ?_ U
  intro X a
  change S.map (S.assoc (F X) a b).hom (aid c) ≫ₐ
      (S.assoc (F X) (a ⊗ₒ b) c).hom ≫ₐ S.map (F.map (aid X)) (tAssoc a b c).hom =
    (S.assoc (S (F X) a) b c).hom ≫ₐ (S.assoc (F X) a (b ⊗ₒ c)).hom
  rw [F.map_aid]
  exact hS.pentagon ..

/-- Evaluation as a module functor. -/
@[instance_reducible]
def evalMod (hS : S.Coherent) : (T).ModFun S where
  toAF := V
  move := (evalMove S F).app
  natural := eval_nat S F
  assoc := eval_assoc S F hS
  unit := by
    exact ActionA.ModFun.unit_of_assoc (action_coherent C A) hS _ _
      (eval_nat S F) (eval_assoc S F hS)

end OAI.CategoryTheory.Langlands.BoxAc
