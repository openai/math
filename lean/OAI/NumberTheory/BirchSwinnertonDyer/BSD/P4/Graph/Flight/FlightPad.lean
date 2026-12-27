module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Flight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Pad

/-!
# Reduction and augmentation

The degree-zero head is retained (`start`). The quotient map of complexes
in degree one (`mapOne`) depends only on lane data, not the differential.
Thus augmentation by marks commutes with reduction.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Paired

namespace BSD.P4.Graph.Flight

noncomputable section

variable {C : Type*} [Category C] [Preadditive C] {X S N : ℤ → C}
  (G : Flight X S N)
  (x : Blocks X) (s : Sums X) (t : Sums S) (n : Sums N)

structure AtStart : Prop where
  deep : ∀ i, i ≤ 0 → IsZero (G.D i)
  aux : ∀ i, i ≤ 0 → IsZero (G.Z i)
  finite : Nonneg G.F

def start : N 0 ⟶ X 0 :=
  (G.core 0).fst ≫ (G.base 0).inr

def mapAt (i : ℤ) : (s i).pt ⟶ (n i).pt :=
  (s i).map (n i)
    ((G.plus (i-1)).inl ≫ (G.echo (i-1)).snd)
    ((G.plus i).inl ≫ (G.head i).snd)

def mapOne : (s 1).pt ⟶ (n 1).pt :=
  G.mapAt s n 1

lemma start_eq :
    G.start = (G.head 0).inr ≫ (G.plus 0).fst := by
  change _ = (G.both 0).inr ≫ _
  apply (G.core 0).hom_ext' <;> simp [start, both, SumFrame.assoc_inr]

namespace AtStart

private lemma zero {A B T : C} (a : SumFrame A B T) (ha : IsZero A) (hb : IsZero B) :
    IsZero T := by
  rw [IsZero.iff_id_eq_zero]
  exact a.hom_ext (ha.eq_of_tgt _ _) (hb.eq_of_tgt _ _)

private lemma iso {A B T : C} (a : SumFrame A B T) (ha : IsZero A) :
    IsIso a.inr ∧ IsIso a.snd := by
  have h : a.snd ≫ a.inr = 𝟙 _ := by
    apply a.hom_ext (ha.eq_of_tgt _ _)
    simp
  exact ⟨⟨a.snd, a.inr_snd, h⟩, ⟨a.inr, h, a.inr_snd⟩⟩

variable {G}

lemma nonneg (b : G.AtStart) : Nonneg X :=
  fun i hi => zero (G.base i) (b.deep i hi.le) (b.finite i hi)

lemma nonnegStable (b : G.AtStart) : Nonneg S :=
  fun i hi => zero (G.plus i) (b.nonneg i hi) (b.aux i hi.le)

lemma nonnegRed (b : G.AtStart) : Nonneg N :=
  fun i hi => zero (G.core i) (b.finite i hi) (b.aux i hi.le)

lemma isIso (b : G.AtStart) : IsIso G.start := by
  have : IsIso (G.core 0).fst := (iso (G.core 0).swap (b.aux 0 le_rfl)).2
  have : IsIso (G.base 0).inr := (iso (G.base 0) (b.deep 0 le_rfl)).1
  unfold start
  infer_instance

variable (hx : IsDiff x) (g : G.Fits x)

lemma h_zero (b : G.AtStart) (i : ℤ) (hi : i ≤ 0) :
    G.h t i = 0 := by
  rw [h_def, (b.deep i hi).eq_of_tgt (G.echo i).fst 0]
  simp

lemma left_zero (b : G.AtStart) (i : ℤ) (hi : i ≤ 0) :
    (G.move x s t n hx g).left i = 0 := by
  rw [move_left, b.h_zero t i hi]
  simp

lemma right_zero (b : G.AtStart) (i : ℤ) (hi : i ≤ 0) :
    (G.move x s t n hx g).right i = 0 := by
  rw [move_right, first_h, (b.aux i hi).eq_of_tgt (G.plus i).snd 0]
  simp

lemma hom_zero (b : G.AtStart) (i : ℤ) (hi : i ≤ 0) :
    (G.move x s t n hx g).hom (i+1) = G.mapAt s n (i+1) := by
  rw [move_hom, second_q, b.h_zero t i hi, zero_comp, sub_zero,
    first_j, drop, BinSum.map_map]
  rfl

lemma hom_one (b : G.AtStart) :
    (G.move x s t n hx g).hom 1 = G.mapOne s n :=
  b.hom_zero x s t n hx g 0 le_rfl

lemma fits_augment (b : G.AtStart) (g' : G.Fits x) (m : X 0 ⟶ (s 1).pt) :
    G.Fits (augment x s m) := by
  intro i
  by_cases h : i = 0
  · subst i
    exact (b.deep 0 le_rfl).eq_of_src _ _
  · simpa [augment, h] using g' i

lemma red_d_small (b : G.AtStart) (i : ℤ) (hi : i ≤ 0) (t : Sums S) :
    (G.red x).d n i =
      (n i).map (s i)
        ((G.echo (i-1)).inr ≫ (G.plus (i-1)).fst)
        ((G.head i).inr ≫ (G.plus i).fst) ≫
      x.d s i ≫ G.mapAt s n (i+1) := by
  rw [G.red_d x t, b.h_zero t i hi, zero_comp, comp_zero, sub_zero,
    G.stable_d x s, (b.aux i hi).eq_of_tgt (G.plus i).snd 0,
    zero_comp, comp_zero, add_zero]
  simp [embed, drop, mapAt, BinSum.map_map, BinSum.map_map_assoc]

lemma padded (b : G.AtStart) (hp : Padded x) (s : Sums X) (t : Sums S) (n : Sums N) :
    Padded (G.red x) := by
  refine (padded_iff _ n).mpr ⟨b.nonnegRed, ?_⟩
  rw [b.red_d_small x s n 0 le_rfl t, hp.d, zero_comp, comp_zero]

/-- Adding a mark column and then reducing amounts to adding the
projected mark column on the reduction. -/
lemma red_augment (b : G.AtStart) (m : X 0 ⟶ (s 1).pt) (t : Sums S) :
    G.red (augment x s m) =
      augment (G.red x) n (G.start ≫ m ≫ G.mapOne s n) := by
  apply eq_augment _ _ _ _ b.nonnegRed
  · rw [b.red_d_small _ s n 0 le_rfl t, augment_d_zero _ _ _ b.nonneg]
    erw [Category.assoc, BinSum.map_snd_assoc, start_eq]
    rfl
  · intro i hi
    rw [G.red_d _ t, G.red_d _ t, G.stable_d _ s, G.stable_d _ s,
      augment_d_ne _ _ _ _ hi.ne']

end AtStart

end

end BSD.P4.Graph.Flight

end OAI.NumberTheory.BirchSwinnertonDyer
