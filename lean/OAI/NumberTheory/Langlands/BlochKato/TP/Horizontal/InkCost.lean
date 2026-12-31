module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Defect

/-!
# Charging the imprint
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Fabric


variable {J : Type} [Fintype J]
    {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric R D} {b : Dust F} {E : Set D}
    {p q t u r c : D} {d : HZ} {ok : b.Good E}

/-- A reading in the dusty Slot window. -/
def Quote (ok : b.Good E) (d : HZ) (y : F.W u) (x : b.X.slot E u) : Prop :=
  (ok.win u).Rep d (F.castZ E u y).val x

def Low (ok : b.Good E) (d : HZ) (y : F.W u) : Prop :=
  (F.castZ E u y).val ∈ (ok.ball E u).b d.intReal

/-- Challenge at a comparison chamber, for a movement of one pivot. -/
def Bill (ok : b.Good E) (d : HZ) (y : F.W u)
    (M : Op b.X b.X E r) (h : p+r ≤ u) (x : b.X.W p) : Prop :=
  Quote ok d y ((M.map h).f (b.X.castZ E p x).val)

namespace Quote

variable {x y : b.X.slot E u} {v w : F.W u}

lemma zero : Quote ok d 0 (0 : b.X.slot E u) := by
  unfold Quote
  rw [map_zero]
  exact (ok.win u).rep_zero d

lemma sub (h : Quote ok d v x) (k : Quote ok d w y) : Quote ok d (v-w) (x-y) := by
  unfold Quote
  rw [map_sub]
  exact Window.Rep.sub h k

lemma add (h : Quote ok d v x) (k : Quote ok d w y) : Quote ok d (v+w) (x+y) := by
  unfold Quote
  rw [map_add]
  exact Window.Rep.add h k

omit [Fintype J] in
lemma sum {x : J → b.X.slot E u} {v : J → F.W u} (s : Finset J)
    (h : ∀ j, Quote ok d (v j) (x j)) :
    Quote ok d (∑ j ∈ s, v j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj]; exact (h j).add ih

lemma shave (h : Quote ok d v x) (k : Low ok d (v-w)) : Quote ok d w x := by
  apply Window.Rep.change h
  apply Submodule.neg_mem_iff _ |>.mp
  rw [neg_sub]
  unfold Low at k
  rw [map_sub] at k
  exact k

lemma reclaim (h₁ : t ≤ u) (h₂ : c ≤ u) (g : F.W t) (w : F.W c)
    (read : Quote ok d v x) (low : Low ok d (v - (F.Wup h₁ g + F.Wup h₂ w))) :
    (ok.win u).Rep d
      ((F.up E h₁).f (F.castZ E _ g).val + (F.up E h₂).f (F.castZ E _ w).val)
      x := by
  have k := read.shave low
  unfold Quote at k
  rw [map_add] at k
  exact k

end Quote

lemma Patch.by_bill (nn : 0 ≤ r) (hp : p+r ≤ u)
    {M : Option J → Op b.X b.X E r}
    (one : M none = (1 : Op b.X b.X E 0).pay nn)
    {x : b.X.W p} {y : J → b.X.W q} {g : F.W t}
    (w : F.W (u-c)) (z : Option J → F.W u)
    (root : Bill ok d (z none) (M none) hp x)
    (leaf : ∀ j hq, Bill ok d (z (some j)) (M (some j)) hq (y j))
    (low : ∀ h₁ h₂, Low ok d
      (z none - (∑ j, z (some j)) - (F.Wup h₁ g + F.Wup h₂ w))) :
    Patch ok (fun j => M (some j)) d g u c x y := by
  rw [one] at root
  refine ⟨w, fun h₁ h₂ _ hq => Quote.reclaim h₁ h₂ g w ?_ (low h₁ h₂)⟩
  exact Quote.sub root (Quote.sum Finset.univ (fun j => leaf j hq))

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
