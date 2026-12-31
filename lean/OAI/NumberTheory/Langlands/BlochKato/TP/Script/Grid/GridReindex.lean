module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMeet
import Mathlib.Algebra.Ring.Subring.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridPlays

/-!
# Reindexing grids

`Grid.reindex`. `Grid.onActors`: subring of restrictable actors;
`Grid.onActor` hom to actors of reindexed grid.
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
noncomputable section

open scoped Ac

variable {C : Ac.{0}} [Abel C] {P Q : Type} [Nonempty P] [Nonempty Q]

section
variable [SemilatticeSup P] [SemilatticeSup Q]
  (g : Grid C Q) (j : P → Q) (m : Monotone j)

@[expose, instance_reducible] def reindex (m : Monotone j) : Grid C P where
  obj p := g.obj (j p)
  inc h := g.inc (m h)
  monic _ := g.monic _
  trans _ _ := g.trans ..

def reindexSpace : (g.reindex j m).Space →+ g.Space :=
  (g.reindex j m).desc (fun p => g.incl (j p)) (fun _ _ => g.incl_inc ..)

@[simp]
theorem reindexSpace_incl (p x) :
    g.reindexSpace j m ((g.reindex j m).incl p x) = g.incl (j p) x :=
  (g.reindex j m).desc_incl _ (fun _ _ => g.incl_inc ..) p x

theorem reindexSpace_injective : Function.Injective (g.reindexSpace j m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨p,y,rfl⟩ := (g.reindex j m).exists_incl x
  rw [reindexSpace_incl, incl_eq_zero, incl_eq_zero]
  exact id

theorem reindexSpace_mem (x p) :
    g.reindexSpace j m x ∈ g.wire (j p) ↔ x ∈ (g.reindex j m).wire p := by
  rw [mem_wire, mem_wire]
  exact exists_congr fun y => by
    rw [← reindexSpace_incl g j m, (reindexSpace_injective ..).eq_iff]

theorem reindex_wire (p) :
    (g.reindex j m).wire p = (g.wire (j p)).comap (g.reindexSpace j m) :=
  SetLike.ext fun _ => (reindexSpace_mem ..).symm

@[expose] def onActors (m : Monotone j) : Subring g.Actor where
  carrier := {a | ∀ p, ∃ q, a.Sends (j p) (j q)}
  zero_mem' p := ⟨p,.zero⟩
  one_mem' p := ⟨p,.one⟩
  neg_mem' h p := (h p).imp fun _ e => e.neg
  add_mem' h k p := by
    obtain ⟨q,e⟩ := h p
    obtain ⟨r,f⟩ := k p
    exact ⟨q ⊔ r, (e.mono (m le_sup_left)).add (f.mono (m le_sup_right))⟩
  mul_mem' h k p := by
    obtain ⟨q,f⟩ := k p
    obtain ⟨r,e⟩ := h q
    exact ⟨r,e.mul f⟩

omit [Nonempty P] in
theorem mem_onActors {a} :
    a ∈ g.onActors j m ↔ ∀ p, ∃ q, a.Sends (j p) (j q) := Iff.rfl

private def onScore : Score (g.onActors j m) (g.reindex j m) where
  edge x _ _ f := x.val.Plays f
  total x p := (x.property p).imp fun _ h => ⟨_, h.plays⟩
  unique := Actor.Plays.unique
  inc _ := .inc _
  add := Actor.Plays.add
  mul := Actor.Plays.mul

/-- Restrict all restrictable actors. -/
def onActor : (g.onActors j m) →+* (g.reindex j m).Actor :=
  (g.onScore j m).play

theorem onActor_plays (x) {p q : P} {f : Mor (g.obj (j p)) (g.obj (j q))}
    (h : Grid.Actor.Plays (Subtype.val x) f) : (g.onActor j m x).Plays f :=
  (g.onScore j m).plays h

@[simp]
theorem reindexSpace_onActor (x y) :
    g.reindexSpace j m (g.onActor j m x y) = x.val (g.reindexSpace j m y) := by
  obtain ⟨p,z,rfl⟩ := (g.reindex j m).exists_incl y
  obtain ⟨q,h⟩ := x.property p
  rw [← onActor_plays g j m x h.plays, reindexSpace_incl, reindexSpace_incl, h.incl_mor]

theorem onActor_sends (x p q) :
    (g.onActor j m x).Sends p q ↔ x.val.Sends (j p) (j q) := by
  rw [Actor.sends_iff, Actor.sends_iff]
  exact forall_congr' fun _ => by
    rw [← reindexSpace_mem, reindexSpace_onActor, reindexSpace_incl]

omit [Nonempty P] in
theorem mem_onActors_of_cofinal (h : ∀ q, ∃ p, q ≤ j p)
    (x : g.Actor) : x ∈ g.onActors j m := by
  intro p
  obtain ⟨q,k⟩ := x.exists_sends (j p)
  obtain ⟨r,e⟩ := h q
  exact ⟨r,k.mono e⟩

variable {R : Type*} [Semiring R] (f : R →+* g.Actor)
  (k : ∀ x p, ∃ q, (f x).Sends (j p) (j q))

def reindexHom (k : ∀ x p, ∃ q, (f x).Sends (j p) (j q)) :
    R →+* (g.reindex j m).Actor :=
  (g.onActor j m).comp (f.codRestrict (g.onActors j m) k)

theorem reindexHom_sends (x p q) :
    (g.reindexHom j m f k x).Sends p q ↔ (f x).Sends (j p) (j q) :=
  g.onActor_sends j m ⟨f x,k x⟩ p q

@[simp]
theorem reindexSpace_reindexHom (x y) :
    g.reindexSpace j m (g.reindexHom j m f k x y) = f x (g.reindexSpace j m y) :=
  g.reindexSpace_onActor j m ⟨f x,k x⟩ y

end

theorem Meet.reindex [Lattice P] [Lattice Q] {g : Grid C Q} (e : g.Meet)
    (j : P → Q) (m : Monotone j) (k : ∀ p q, j (p ⊓ q) = j p ⊓ j q) :
    (g.reindex j m).Meet := by
  intro p q
  rw [reindex_wire, reindex_wire, reindex_wire, k, e]
  rfl

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
