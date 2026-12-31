module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorFrame

/-!
# Flattening — all arrows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open scoped Ac SG

namespace Floor

variable {D : Type} [Finite D] {C : Ac.{0}} [Tensor C]
variable {L : LabelCat C (Shelf D)} (R : LabelCat C Floor)
variable {X Y Z W : L.cat}

namespace Board
variable {R} (x : Board R X) (y : Board R Y) (z : Board R Z) (w : Board R W)

def Trace (f : Mor X Y) (g : Mor (mat R X) (mat R Y)) : Prop :=
  ∀ a b, gloss R (x.c a).hv (y.c b).hv ((x.c a).i ≫ₐ f ≫ₐ (y.c b).p) =
    (x.c a).j ≫ₐ g ≫ₐ (y.c b).q

variable {x y} in
lemma Trace.unique {f : Mor X Y} {g g' : Mor (mat R X) (mat R Y)}
    (h : x.Trace y f g) (h' : x.Trace y f g') : g = g' := by
  have e (a) (b) := (h a b).symm.trans (h' a b)
  rw [← Mor.aid_seq g, ← Mor.aid_seq g', ← x.sum',
      Mor.sum_seq, Mor.sum_seq]
  apply Finset.sum_congr rfl
  intro a _
  rw [Mor.seq_assoc, Mor.seq_assoc]
  congr 1
  rw [← Mor.seq_aid g, ← Mor.seq_aid g', ← y.sum']
  simp only [Mor.seq_sum]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [Mor.seq_assoc] using congrArg (· ≫ₐ (y.c b).j) (e a b)

lemma trace_id : x.Trace x (aid X) (aid _) := fun a b => by simpa using x.corner a b

variable {x y} in
lemma Trace.add {f f' : Mor X Y} {g g' : Mor (mat R X) (mat R Y)}
    (h : x.Trace y f g) (h' : x.Trace y f' g') : x.Trace y (f+f') (g+g') :=
  fun a b => by simp only [Mor.add_seq, Mor.seq_add, map_add, h a b, h' a b]

lemma cut (x : Board R X) (a : Mor Y X) (b : Mor X Z) :
    a ≫ₐ b = ∑ i, (a ≫ₐ (x.c i).p) ≫ₐ (x.c i).i ≫ₐ b := by
  conv => lhs; rw [← Mor.aid_seq b, ← x.sum, Mor.sum_seq, Mor.seq_sum]
  simp only [Mor.seq_assoc]

lemma cut' (x : Board R X) {Y Z : R.cat} (a : Mor Y (mat R X)) (b : Mor (mat R X) Z) :
    a ≫ₐ b = ∑ i, (a ≫ₐ (x.c i).q) ≫ₐ (x.c i).j ≫ₐ b := by
  conv => lhs; rw [← Mor.aid_seq b, ← x.sum', Mor.sum_seq, Mor.seq_sum]
  simp only [Mor.seq_assoc]

variable [L.Law] [R.Law]

variable {x y z} in
lemma Trace.seq {f : Mor X Y} {g} {a : Mor Y Z} {b}
    (h : x.Trace y f g) (k : y.Trace z a b) : x.Trace z (f ≫ₐ a) (g ≫ₐ b) := by
  intro i j
  rw [Mor.seq_assoc f, Mor.seq_assoc g, ← Mor.seq_assoc, y.cut,
    ← Mor.seq_assoc _ g, y.cut', map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [gloss_seq _ _ (y.c t).hv, Mor.seq_assoc, h, k]
  simp only [Mor.seq_assoc]

lemma exists_trace (f : Mor X Y) : ∃ g, x.Trace y f g := by
  refine ⟨∑ a, (x.c a).q ≫ₐ ∑ b,
    gloss R (x.c a).hv (y.c b).hv ((x.c a).i ≫ₐ f ≫ₐ (y.c b).p) ≫ₐ (y.c b).j, ?_⟩
  intro i j
  rw [x.cut, map_sum, Mor.sum_seq, Mor.seq_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [gloss_seq _ _ (x.c a).hv, x.corner, Mor.seq_assoc (x.c a).q,
      ← Mor.seq_assoc (x.c i).j]
  congr 1
  rw [← Mor.seq_assoc, y.cut, map_sum, Mor.sum_seq]
  apply Finset.sum_congr rfl
  intro b _
  rw [gloss_seq _ _ (y.c b).hv, y.corner, Mor.seq_assoc, Mor.seq_assoc]

variable {x y z w} in
lemma Trace.tensor {f : Mor X Y} {g} {a : Mor Z W} {b}
    (h : x.Trace y f g) (k : z.Trace w a b) :
    (x.tensor z).Trace (y.tensor w) (f ⊗ₐ a) (g ⊗ₐ b) := by
  rintro ⟨i,s⟩ ⟨j,t⟩
  dsimp [Board.tensor]
  rw [← tMap_seq, ← tMap_seq,
    gloss_tensor R (x.c i).hv (y.c j).hv (z.c s).hv (w.c t).hv, h, k,
    tMap_seq, tMap_seq]
  rfl

lemma trace_pure (hx : L.Pure X) (hy : L.Pure Y) (f : Mor X Y) :
    x.Trace y f (gloss R hx hy f) :=
  fun a b => by rw [gloss_seq _ _ hx, gloss_seq _ _ hy,
    (x.c a).match_i hx, (y.c b).match_p hy]

end Board

variable [L.Law] [R.Law]

def imprint (f : Mor X Y) :=
  ((basis R X).exists_trace (basis R Y) f).choose

lemma track (f : Mor X Y) :
    (basis R X).Trace (basis R Y) f (imprint R f) :=
  ((basis R X).exists_trace (basis R Y) f).choose_spec

lemma imprint_tensor (f : Mor X Y) (g : Mor Z W) :
    imprint R (f ⊗ₐ g) = imprint R f ⊗ₐ imprint R g :=
  (track _ _).unique ((track R f).tensor (track R g))

lemma imprint_pure (x : L.Pure X) (y : L.Pure Y) (f : Mor X Y) :
    imprint R f = gloss R x y f :=
  (track _ _).unique (Board.trace_pure _ _ x y f)

@[instance_reducible] def negative (L : LabelCat C (Shelf D)) [L.Law]
    (R : LabelCat C Floor) [R.Law] : AF L.cat R.cat where
  obj := mat R
  map := imprint R
  map_aid _ := (track _ _).unique (Board.trace_id _)
  map_seq _ _ := (track _ _).unique ((track _ _).seq (track _ _))
  map_add _ _ := (track _ _).unique ((track _ _).add (track _ _))

end Floor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
