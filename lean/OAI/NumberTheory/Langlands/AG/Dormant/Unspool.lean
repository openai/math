module

public import OAI.NumberTheory.Langlands.AG.Dormant.Clock
public import OAI.NumberTheory.Langlands.AG.Dormant.Flag
public import OAI.NumberTheory.Langlands.AG.Dormant.Dress
import OAI.NumberTheory.Langlands.AG.Dormant.Exact

/-! # Dressing cohomology from the top -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

variable [CladAPI k] [DressAPI k]

section
variable {X Y : Room k} {P : X.Gen}

omit [CladAPI k] [DressAPI k] in
lemma Dress.above (h : Dress X P) (n) : Above X n P := fun _ _ => h _

lemma Dress.pull (u : Arrow Y X) (h : Dress X P) : Dress Y (u.gen P) :=
  fun n => Y.tailor.iso ((h.above n).iso u).some.symm ((h n).pull u)

lemma Bare.pull (u : Arrow Y X) {M} (h : Bare X P M) :
    Bare Y (u.gen P) (u.pull.obj M) where
  dress := h.dress.pull _
  iso := ⟨((h.dress.above _).iso u).some ≪≫ u.pull.mapIso h.iso.some⟩
  away n e := ((h.away n e).pull u.gd).transport ((h.dress.above n).iso u).some.symm
end

def Woven (X : Pane k) (P : X.Gen) :=
  ∀ n : ℤ, Flies X (coho P.val n)

def Spun (X : Pane k) (n : ℤ) (P : X.Gen) :=
  ∀ m > n, Flies X (coho P.val m)

section
variable {X Y : Pane k} {P : X.Gen} {n : ℤ}

omit [DressAPI k] in
lemma Woven.dress (h : Woven X P) : Dress X.toRoom P := fun m => (h m).clad

omit [DressAPI k] in
lemma Spun.above (h : Spun X n P) : Above X.toRoom n P := fun m e => (h m e).clad

lemma Woven.pull (u : Rise X Y) (h : Woven X P) : Woven Y (u.gen P) :=
  fun m => ((h m).pull u).transport ((h.dress.above m).iso u.toArrow).some.symm

lemma Spun.pull (u : Rise X Y) (h : Spun X n P) : Spun Y n (u.gen P) := by
  intro m e
  have a : Above X.toRoom m P := fun _ b => h.above _ (e.trans b)
  exact ((h m e).pull u).transport (a.iso u.toArrow).some.symm
end

variable {C : Clock k} {i j l : C.I}

def FlyNext (i : C.I) (M : i.sheaves) :=
  Next i fun j u => Flies j.atAge (u.pull.obj M)

lemma unspool (P : i.room.Gen)
    (p : ∀ j (u : Tick i j) n, Above j.room n (u.gen P) →
      FlyNext j (coho (u.gen P).val n)) :
    Next i (fun j u => Woven j.atAge (u.gen P)) := by
  obtain ⟨a,b,h⟩ := DressAPI.bound i.room P
  have aux (d : ℕ) : Next i (fun j u => Spun j.atAge (b-d) (u.gen P)) := by
    induction d with
    | zero =>
      apply Next.now
      exact fun n e => .van (h _ _ (fun q => by have := q.2; omega))

    | succ d ih =>
      refine ih.then fun j u q => ?_
      obtain ⟨l,v,w⟩ := p j u _ q.above
      refine ⟨l,v,fun n e => ?_⟩
      rcases (show b - (d : ℤ) ≤ n by omega).eq_or_lt with rfl | gt
      · exact w.transport (q.above.iso v.toArrow).some.symm
      · exact q.pull v.toRise n gt
  refine (aux (b-a+1).toNat).map fun j u q n => ?_
  by_cases lt : n < a
  · exact .van (h _ _ (fun e => lt.not_ge e.1))
  · exact q _ (by omega)

class Forge (C : Clock k) : Prop where
  fly (i : C.I) {M} (m : Coat i.room M) : FlyNext i M

lemma Forge.weave [Forge C] (P : i.room.Gen) :
    Next i (fun j u => Woven j.atAge (u.gen P)) :=
  unspool P fun j _ _ h => fly j h.coat

end OAI.NumberTheory.Langlands.AG.Dormant
