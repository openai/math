module
public import OAI.NumberTheory.Langlands.Ac.Quiver.AbelBasic
public import OAI.CategoryTheory.Langlands.FreeAc.FreeNat

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Free additive category on a quiver, as a presentation

`Q.free`, `Q.walk` (interpretation for any diagram `X : Q.cat C`),
`Q.stroke` (going back from a functor). Transformations and isomorphisms
in both directions. Also ranks of diagram tests.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Ac.Quiver

open CategoryTheory.Langlands

open FreeAc

universe u
variable (Q : Quiver.{u}) {C D : Ac}

/-- Surface signature of just one arrow for each edge. -/
inductive Sign (Q : Quiver.{u}) : Word Q.Vertex → Word Q.Vertex → Type u where
  | edge (e : Q.Edge) : Sign Q (.leaf (Q.src e)) (.leaf (Q.tgt e))

def Sign.eqns : Equations Q.Sign := fun _ _ _ _ => False

abbrev free : Ac := FreeAc.cat (Sign.eqns Q)

abbrev dot (v : Q.Vertex) : Q.free := leaf _ v

def jump (e : Q.Edge) : Mor (Q.dot (Q.src e)) (Q.dot (Q.tgt e)) := gen _ (.edge e)

@[instance_reducible]
def play (X : Q.cat C) : Rep Q.Sign C where
  obj i := Q.eval i X
  map g := by cases g with | edge e => exact Q.arrow e X

@[instance_reducible]
def walk (X : Q.cat C) : AF Q.free C :=
  (Q.play X).lift fun _ _ h => h.elim

@[simp] lemma walk_dot (X : Q.cat C) (v) : Q.walk X (Q.dot v) = Q.eval v X := rfl

@[simp] lemma walk_jump (X : Q.cat C) (e) : (Q.walk X).map (Q.jump e) = Q.arrow e X := rfl


@[instance_reducible]
def stroke (F : AF Q.free C) : Q.cat C :=
  Q.obj (fun i => F (Q.dot i)) (fun e => F.map (Q.jump e))

@[simp] lemma eval_stroke (F : AF Q.free C) (v) : Q.eval v (Q.stroke F) = F (Q.dot v) := rfl

@[simp] lemma arrow_stroke (F : AF Q.free C) (e) :
    Q.arrow e (Q.stroke F) = F.map (Q.jump e) := rfl

variable {F G : AF Q.free C}

def strokeMor (a : AT F G) : Mor (Q.stroke F) (Q.stroke G) :=
  Q.hom (fun i => a.app (Q.dot i)) fun e => (a.natural (Q.jump e)).symm

def strokeIso (a : AI F G) : IsoA (Q.stroke F) (Q.stroke G) :=
  Q.iso (fun i => a.app (Q.dot i)) fun e => (a.natural (Q.jump e)).symm

lemma extAT {a b : AT F G} (h : ∀ i, a.app (Q.dot i) = b.app (Q.dot i)) :
    a = b := at_ext h

def lineMor (a : Mor (Q.stroke F) (Q.stroke G)) : AT F G :=
  extend _ _ (fun i => (Q.eval i).map a) <| by
    intro _ _ e; cases e with | edge e => exact (Q.natural e a).symm

def lineIso (a : IsoA (Q.stroke F) (Q.stroke G)) : AI F G :=
  extendIso _ _ (fun i => (Q.eval i).iso a) <| by
    intro _ _ e; cases e with | edge e => exact (Q.natural e a.hom).symm


@[simp] lemma stroke_walk (X : Q.cat C) : Q.stroke (Q.walk X) = X := rfl

def walkIso {X Y : Q.cat C} (a : IsoA X Y) : AI (Q.walk X) (Q.walk Y) :=
  Q.lineIso a

def walkMap (X : Q.cat C) (K : AF C D) :
    AI (Q.walk (Q.map K X)) ((Q.walk X).seq K) :=
  Q.lineIso (.refl _)

end OAI.NumberTheory.Langlands.Ac.Quiver

namespace OAI.NumberTheory.Langlands.Ac.Quiver
universe u
variable (Q : Quiver.{u})

structure Test where
  X : Q.free
  Y : Q.free
  a : Mor X Y

def Test.here (v : Q.Vertex) : Q.Test := ⟨Q.dot v, Q.dot v, aid _⟩

variable {C D : Ac}

private def bipAF (F G : AF C D) : AF C D where
  obj X := bip (F X) (G X)
  map f := bip.map (F.map f) (G.map f)
  map_aid _ := by simp
  map_seq f g := by rw [F.map_seq, G.map_seq, bip.map_seq_map]
  map_add f g := by
    rw [F.map_add, G.map_add]
    apply bip.ext_in <;> simp [Mor.add_seq, Mor.seq_add]

variable [Abel C] [Measured C] [Abel D] [Measured D]

/-- Rank profile. -/
def ranks (X : Q.cat C) (t : Q.Test) : ℝ :=
  (len C).rk ((Q.walk X).map t.a)

@[simp] lemma ranks_here (X : Q.cat C) (v : Q.Vertex) :
    Q.ranks X (.here Q v) = len C (Q.eval v X) := by simp [ranks, Test.here]


theorem ranks_eq {X : Q.cat C} {K : AF Q.free C} (i : IsoA X (Q.stroke K)) (t : Q.Test) :
    Q.ranks X t = (len C).rk (K.map t.a) := by
  let j : AI (Q.walk X) K := Q.lineIso i
  unfold ranks
  rw [← (len C).rk_seq_monic _ (j.app _).hom_isIso.monic,
    j.natural, (len C).rk_epic_seq (j.app _).hom_isIso.epic]

lemma ranks_iso {X Y : Q.cat C} (i : IsoA X Y) :
    Q.ranks X = Q.ranks Y := funext (Q.ranks_eq (K := Q.walk Y) i)

omit [Abel C] [Measured C] in
lemma ranks_map (X : Q.cat C) (F : AF C D) (t : Q.Test) :
    Q.ranks (Q.map F X) t = (len D).rk (F.map ((Q.walk X).map t.a)) :=
  Q.ranks_eq (K := (Q.walk X).seq F) (.refl _) _

lemma ranks_scales (X : Q.cat C) {r : ℝ} {F : AF C D} (h : F.Scales r) (t : Q.Test) :
    Q.ranks (Q.map F X) t = r * Q.ranks X t := by rw [ranks_map, h.rk_mul]; rfl

@[simp] lemma ranks_bip (X Y : Q.cat C) (t : Q.Test) :
    Q.ranks (bip X Y) t = Q.ranks X t + Q.ranks Y t := by
  rw [Q.ranks_eq (X := bip X Y) (K := bipAF (Q.walk X) (Q.walk Y)) (.refl _)]
  exact (len C).rk_map _ _


omit [Abel C] [Measured C] [Abel D] [Measured D] in
private def zeroAF : AF C D where
  obj _ := 0
  map _ := 0
  map_aid _ := (Mor.aid_zero _).symm
  map_seq _ _ := by simp
  map_add _ _ := by simp

@[simp] lemma ranks_zero (t : Q.Test) :
    Q.ranks (0 : Q.cat C) t = 0 := by
  rw [Q.ranks_eq (X := 0) (K := zeroAF) (.refl _)]
  exact (len C).rk_zero _ _

end OAI.NumberTheory.Langlands.Ac.Quiver
