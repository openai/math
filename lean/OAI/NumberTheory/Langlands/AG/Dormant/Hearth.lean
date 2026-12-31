module

public import OAI.NumberTheory.Langlands.AG.Dormant.EngineAPI.Engine

/-!
# Finite cover heating

A variant of the detection engine enabling heat on finite covers rather
than a whole reduced support at once.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

universe u
variable {k : Type} [Field k]

class Kindle (C : Clock k) : Prop where
  principal (i : C.I) (I : QIdeal i.room.space) (h : I.FG) (e : i.room.gd.KeepsIdeal I)
    (c : I.vanishing ⊆ i.room.cap) (d : i.room.Thin I.vanishing) :
    Next i (fun j u => ∃ s, Cut j.atAge s ∧ s.ideal = I.pull u.f)

/-- Enough heat on patches covering support. -/
inductive Stoke (X : Pane k) (M : EQC X.gd) : Set X.space.Pt → Prop where
  | empty : Stoke X M ∅
  | part {s} (c : IsClosed s) (e : X.gd.Stable s) {L} (a : Seen X L) {n}
      (h : ((EQC.pull (X.gd.redMap s)).obj (M.tensor L.sheaf)).Spans n) :
      Stoke X M s
  | union {s t} : Stoke X M s → Stoke X M t → Stoke X M (s ∪ t)

class Hearth (C : Clock k) : Prop extends Kindle C where
  stoke (i : C.I) (M : i.sheaves) (h : M.val.IsFinite) :
    Next i (fun j u => Stoke j.atAge (u.pull.obj M) j.room.cap)

class HearthAPI (k : Type) [Field k] : Prop where
  detect (C : Clock.{u} k) [Hearth C] (h : Slim C ∨ Fat C)
      (s : ∀ i : C.I, Strict i.atAge) (f : ∀ i : C.I, Fair i.atAge) :
    Forge C ∧ Scissors C

variable {C : Clock k} {X : Pane k}

lemma Fuel.kindle [Fuel C] : Kindle C := ⟨Fuel.principal⟩

lemma Fuel.hearth [Fuel C] : Hearth C :=
  letI : Kindle C := Fuel.kindle
  ⟨fun i M h => (Fuel.heat i M h).map
    fun j _ ⟨_,a,_,w⟩ => .part j.room.closed j.room.stable a w⟩

lemma Stoke.thin_or {M : EQC X.gd} {s} (b : Stoke X M s) (d : Set.univ ⊆ X.cap) (h : Strict X) :
    X.Thin s ∨ ∃ L, Seen X L ∧ ∃ n, ((EQC.pull X.red).obj (M.tensor L.sheaf)).Spans n := by
  induction b with
  | empty => exact .inl ⟨∅, X.empty, Set.Subset.rfl⟩
  | @part s c e L a n w =>
    by_cases m : s = Set.univ
    · right
      refine ⟨L,a,n,?_⟩
      exact Eq.mp (congrArg (fun t => ((EQC.pull (X.gd.redMap t)).obj
        (M.tensor L.sheaf)).Spans n)
        (m.trans (d.antisymm (Set.subset_univ _)))) w
    · exact .inl (h.thin c e m)
  | union _ _ i j =>
    rcases i with p|p
    · refine j.imp_left ?_
      obtain ⟨_,v,r⟩ := p
      rintro ⟨_,w,s⟩
      exact ⟨_,X.union v w,Set.union_subset_union r s⟩
    · exact .inr p

lemma Hearth.fuel [Hearth C] (d : Fat C) (h : ∀ i : C.I, Strict i.atAge) : Fuel C where
  principal := Kindle.principal
  heat i M a := by
    refine (Hearth.stoke i M a).map ?_
    intro j u b
    rcases b.thin_or (d j) (h j) with ⟨_,w,s⟩|e
    · have := (h j).ne
      obtain ⟨p,m⟩ := (j.room.thin w).nonempty
      exact (m (s (d j trivial))).elim
    · exact e

end OAI.NumberTheory.Langlands.AG.Dormant
