module

public import OAI.NumberTheory.Langlands.AG.Dormant.Pane

/-!
# Refinement clock

Allowed transitions form a category; need not be filtered.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

universe u

structure Clock (k : Type) [Field k] where
  I : Type u
  pane : I → Pane k
  ticks : ∀ i j, Set (Rise (pane i) (pane j))
  refl (i) : .refl _ ∈ ticks i i
  comp {i j l u v} : u ∈ ticks i j → v ∈ ticks j l → u.thenDo v ∈ ticks i l

variable {C : Clock k} {i j l : C.I}

abbrev Clock.I.atAge (i : C.I) := C.pane i
abbrev Clock.I.room (i : C.I) := i.atAge.toRoom
abbrev Clock.I.sheaves (i : C.I) := EQC i.room.gd

structure Tick (i j : C.I) extends Rise i.atAge j.atAge where
  mem : toRise ∈ C.ticks i j

def Tick.refl (i : C.I) : Tick i i := ⟨_,C.refl i⟩
def Tick.follow (u : Tick i j) (v : Tick j l) : Tick i l := ⟨_,C.comp u.mem v.mem⟩

lemma Tick.refl_follow (u : Tick i j) : (Tick.refl i).follow u = u := rfl
lemma Tick.follow_refl (u : Tick i j) : u.follow (.refl _) = u := rfl
lemma Tick.assoc {m} (u : Tick i j) (v : Tick j l) (w : Tick l m) :
    (u.follow v).follow w = u.follow (v.follow w) := rfl

def Next (i : C.I) (p : ∀ j, Tick i j → Prop) : Prop := ∃ j u, p j u

lemma Next.now {p} (h : p i (Tick.refl i)) : Next i p := ⟨i,.refl i,h⟩

lemma Next.after {p} (u : Tick i j) (h : Next j (fun l v => p l (u.follow v))) :
    Next i p :=
  let ⟨_,_,e⟩ := h; ⟨_,_,e⟩

lemma Next.then {p q} (h : Next i p)
    (f : ∀ j u, p j u → Next j (fun l v => q l (u.follow v))) : Next i q :=
  let ⟨j,u,e⟩ := h; Next.after u (f j u e)

lemma Next.map {p q} (h : Next i p) (f : ∀ j u, p j u → q j u) : Next i q :=
  let ⟨_,_,e⟩ := h; ⟨_,_,f _ _ e⟩

end OAI.NumberTheory.Langlands.AG.Dormant
