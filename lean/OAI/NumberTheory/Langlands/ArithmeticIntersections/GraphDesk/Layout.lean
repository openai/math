module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ordinary

/-!
# Coordinate blocks

The sorts used for step predicates; binary products suffice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk

open Function EN Digit
variable {o : OrdFrame} {p : Nat.Primes}

/-- Any replica on p-power groups. -/
structure Block (o : OrdFrame) (p : Nat.Primes) extends Replica o.labScale.family where
  [pp : ∀ i, PPower p (toReplica.seq i)]

attribute [local instance] Block.pp

variable (A B : Block o p)

abbrev Block.prod : Block o p where
  toReplica := A.toReplica.prod B.toReplica
  pp i := inferInstanceAs (PPower p (A.seq i × B.seq i))

abbrev Line := ∀ i, A.seq i →+ B.seq i

/-- SES of blocks for projection and restriction notation.
We use standard split coordinates only. -/
structure Jig (A X B : Block o p) where
  add : Line A X
  trim : Line X B
  inj (i) : Injective (add i)
  exact (i) : Exact (add i) (trim i)
  onto (i) : Surjective (trim i)

def first : Jig B (A.prod B) A where
  add _ := AddMonoidHom.inr ..
  trim _ := AddMonoidHom.fst ..
  inj _ _ _ h := congrArg Prod.snd h
  exact _ x := ⟨fun h => ⟨x.2,Prod.ext h.symm rfl⟩, by rintro ⟨_,rfl⟩; rfl⟩
  onto _ x := ⟨(x,0),rfl⟩

def second : Jig A (A.prod B) B where
  add _ := AddMonoidHom.inl ..
  trim _ := AddMonoidHom.snd ..
  inj _ _ _ h := congrArg Prod.fst h
  exact _ x := ⟨fun h => ⟨x.1,Prod.ext rfl h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩
  onto _ x := ⟨(0,x),rfl⟩

variable (C : Block o p)

/-- Copy the middle block. -/
def stepIn : Jig ((A.prod B).prod C) ((A.prod B).prod (B.prod C)) B where
  add _ := .mk' (fun ((x,y),z) => ((x,y),(y,z))) (fun _ _ => rfl)
  trim _ := .mk' (fun ((_,y),(y',_)) => y-y')
    (fun _ _ => add_sub_add_comm ..)
  inj _ _ _ h :=
    have l := congrArg Prod.fst h
    have r := congrArg Prod.snd (congrArg Prod.snd h)
    Prod.ext l r
  exact _ := by
    rintro ⟨⟨x,y⟩,y',z⟩
    constructor
    · intro h
      exact ⟨((x,y),z), Prod.ext rfl (Prod.ext (sub_eq_zero.mp h) rfl)⟩
    · rintro ⟨_,h⟩
      rw [←h]
      exact sub_self _
  onto _ y := ⟨((0,y),(0,0)), sub_zero _⟩

/-- Forget the middle block. -/
def stepOut : Jig B ((A.prod B).prod C) (A.prod C) where
  add _ := .mk' (fun y => ((0,y),0)) (fun _ _ => Prod.ext (Prod.ext (add_zero _).symm rfl) (add_zero _).symm)
  trim _ := .mk' (fun ((x,_),z) => (x,z)) (fun _ _ => rfl)
  inj _ _ _ h := congrArg Prod.snd (congrArg Prod.fst h)
  exact _ x := ⟨fun h =>
    have l := congrArg Prod.fst h.symm
    have r := congrArg Prod.snd h
    ⟨x.1.2, Prod.ext (Prod.ext l rfl) r.symm⟩,
    by rintro ⟨_,rfl⟩; rfl⟩
  onto _ x := ⟨((x.1,0),x.2),rfl⟩

/-- Copy first block. -/
def addIn : Jig ((A.prod B).prod B) ((A.prod B).prod (A.prod B)) A where
  add _ := .mk' (fun ((x,y),z) => ((x,y),(x,z))) (fun _ _ => rfl)
  trim _ := .mk' (fun ((x,_),(x',_)) => x-x') (fun _ _ => add_sub_add_comm ..)
  inj _ _ _ h :=
    have l := congrArg Prod.fst h
    have r := congrArg Prod.snd (congrArg Prod.snd h)
    Prod.ext l r
  exact _ x := ⟨fun h =>
    ⟨(x.1,x.2.2), Prod.ext rfl (Prod.ext (sub_eq_zero.mp h) rfl)⟩,
    by rintro ⟨_,rfl⟩; exact sub_self _⟩
  onto _ x := ⟨((x,0),(0,0)), sub_zero _⟩

/-- Add last two blocks. -/
def addOut : Jig B ((A.prod B).prod B) (A.prod B) where
  add _ := .mk' (fun y => ((0,y),-y)) (fun _ _ =>
    Prod.ext (Prod.ext (add_zero _).symm rfl) (neg_add ..))
  trim _ := .mk' (fun ((x,y),z) => (x,y+z)) (fun _ _ => Prod.ext rfl (add_add_add_comm ..))
  inj _ _ _ h := congrArg Prod.snd (congrArg Prod.fst h)
  exact _ x := ⟨fun h =>
    have l := congrArg Prod.fst h.symm
    have r := congrArg Prod.snd h
    ⟨x.1.2, Prod.ext (Prod.ext l rfl)
      (neg_eq_of_add_eq_zero_right r)⟩,
    by rintro ⟨_,rfl⟩; exact Prod.ext rfl (add_neg_cancel _)⟩
  onto _ x := ⟨(x,0), Prod.ext rfl (add_zero _)⟩

variable {A B}

/-- Include a difference coordinate read via f. -/
def test (f : Line A B) : Jig (A.prod B) ((A.prod B).prod B) B :=
  let d i : (A.prod B).seq i →+ B.seq i :=
    AddMonoidHom.snd _ _ - (f i).comp (AddMonoidHom.fst _ _)
  { add := fun i => .mk' (fun x => (x,d i x)) (fun _ _ => Prod.ext rfl (map_add ..))
    trim := fun i => AddMonoidHom.snd _ _ - (d i).comp (AddMonoidHom.fst _ _)
    inj := fun _ _ _ => congrArg Prod.fst
    exact := fun _ x => ⟨fun h => ⟨x.1, Prod.ext rfl (sub_eq_zero.mp h).symm⟩,
      by rintro ⟨_,rfl⟩; exact sub_self _⟩
    onto := fun i y => ⟨(0,y), by change y - d i 0 = y; rw [map_zero, sub_zero]⟩ }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk
