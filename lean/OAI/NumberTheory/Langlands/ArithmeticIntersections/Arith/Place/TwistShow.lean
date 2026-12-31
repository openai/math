module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.AtLShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove

/-!
# Showing a bounded generic arrow locally

`v.showing` renders a bounded generic arrow in bounded local arrows.
For a budget split with coefficient a this costs at most a (signed).
`v.showT` is the tensor functor on bounded generic arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place)

private theorem map_unit_inv (A : R.Bundle) :
    A.map (A.shift v 0) (v.shiftUnit A.obj).inv = aid _ := by
  change A.map (A.shift v 0) ((tRUnit _).inv ≫ₐ aid _ ⊗ₐ v.lineUnit.inv) = _
  unfold Bundle.shift
  rw [Bundle.map_to_reframe, A.map_seq (A.tensor R.unit), Bundle.map_tensor,
    v.map_lineUnit_inv, Bundle.map_aid, A.map_tRUnit_inv]
  erw [tMap_aid, Mor.seq_aid, IsoA.inv_hom]

private theorem map_on_raise (A : R.Bundle) {t : ℝ} (ht : 0 ≤ t) :
    A.map (A.shift v t) (v.raise t A.obj) = aid _ := by
  rw [raise, A.map_seq (A.shift v 0), map_unit_inv, v.map_trans ht, Mor.aid_seq]
  rfl

private theorem grow_path (A : R.Bundle) {t : ℝ} (ht : 0 ≤ t) :
    A.grow (v.twist_nonneg ht) = v.raise t A.obj := by
  apply A.map_injective (A.twist _)
  rw [Bundle.map_grow]
  exact (v.map_on_raise A ht).symm

variable [v.Central]

open Rendering

abbrev showing (A B : R.Bundle) (f : Mor A.gen B.gen) :
    Mor (v.atL A.inB) (v.atL B.inB) :=
  showArrow v.atL A B f

abbrev Visible (A B : R.Bundle) (f : Mor A.gen B.gen) : Prop :=
  Can v.atL A B f

variable {A B C : R.Bundle} {D : R.Twist} {t : ℝ} {f : Mor A.gen B.gen}

private theorem read_path (A : R.Bundle) (ht : 0 ≤ t) :
    read v.atL A (A.twist (v.twist t)) (A.grow (v.twist_nonneg ht)) =
      (v.atLShift A t).hom := by
  rw [v.grow_path A ht, v.atLShift_hom A ht]
  rfl

theorem opens_path (ht : 0 ≤ t) : Opens v.atL (v.twist t) := by
  refine ⟨v.twist_nonneg ht, fun A => ?_⟩
  rw [v.read_path A ht]
  exact (v.atLShift A t).hom_isIso

private theorem read_away (A : R.Bundle) (d : D.Away v) :
    let u := read v.atL A (A.twist D) (A.grow d.nonneg)
    ∃ g, u ≫ₐ g = aid _ ∧ g ≫ₐ u = aid _ ∧ v.HasBound g 0 :=
  v.inv_of_tail _ (fun _ => d.iso ..)

theorem opens_away (d : D.Away v) : Opens v.atL D := by
  refine ⟨d.nonneg, fun A => ?_⟩
  obtain ⟨_, p, q, -⟩ := v.read_away A d
  exact ⟨_, p, q⟩

theorem showing_map (A B : R.Bundle) (u : Mor A.obj B.obj) :
    v.showing A B (A.map B u) = read v.atL A B u :=
  showArrow_integral ..

@[simp] theorem showing_aid (A : R.Bundle) :
    v.showing A A (aid _) = aid _ := by
  rw [← A.map_aid, showing_map]
  exact v.atL.map_aid _

@[simp] theorem showing_zero (A B : R.Bundle) :
    v.showing A B 0 = 0 := by
  rw [← A.map_zero B, showing_map]
  exact v.atL.map_zero ..

theorem showing_seq {g : Mor B.gen C.gen} (h : v.Visible A B f) (k : v.Visible B C g) :
    v.showing A C (f ≫ₐ g) = v.showing A B f ≫ₐ v.showing B C g :=
  showArrow_seq h k

theorem visible_of_split (h : A.Budget B f D) (d : D.Split v t) :
    v.Visible A B f := by
  obtain ⟨E, e, le⟩ := d.cover
  exact ⟨_, (v.opens_path (le_max_right t 0)).add (v.opens_away e),
    h.mono (le.trans (add_le_add_left (v.twist_mono (le_max_left ..)) E))⟩

/-- The local identification of twist with original. -/
def showingTwist (A : R.Bundle) (d : D.Split v t) :
    IsoA (v.atL A.inB) (v.atL (A.twist D).inB) where
  hom := v.showing A (A.twist D) (aid _)
  inv := v.showing (A.twist D) A (aid _)
  hom_inv := by
    rw [← v.showing_seq (v.visible_of_split (A.to_twist _) d.neg)
      (v.visible_of_split (A.from_twist _) d), Mor.aid_seq]
    exact showing_aid ..
  inv_hom := by
    rw [← v.showing_seq (v.visible_of_split (A.from_twist _) d)
      (v.visible_of_split (A.to_twist _) d.neg), Mor.aid_seq]
    exact showing_aid ..

theorem showingTwist_grow (A : R.Bundle) (d : D.Split v t) (hd : 0 ≤ D) :
    (v.showingTwist A d).hom = read v.atL A (A.twist D) (A.grow hd) := by
  change v.showing _ _ _ = _
  exact (A.map_grow hd) ▸ (v.showing_map A (A.twist D) (A.grow hd))

theorem opens_split (d : D.Split v t) (hd : 0 ≤ D) : Opens v.atL D := by
  refine ⟨hd, fun A => ?_⟩
  rw [← v.showingTwist_grow A d hd]
  exact (v.showingTwist A d).hom_isIso

private theorem showingTwist_path (A : R.Bundle) (ht : 0 ≤ t) :
    v.showingTwist A (Twist.split_path t) = v.atLShift A t := by
  apply IsoA.ext
  exact (v.showingTwist_grow A _ _).trans (v.read_path A ht)

/-! ## Cost -/

private theorem hasBound_away (h : A.Budget B f D) (d : D.Away v) :
    v.HasBound (v.showing A B f) 0 := by
  obtain ⟨g, p, -, hg⟩ := v.read_away B d
  have r : v.HasBound (read v.atL A (B.twist D) h.lift) 0 := v.hasBound_atL _
  have h' := r.seq hg
  rwa [← post_grow (v.opens_away d) h, Mor.seq_assoc, p, Mor.seq_aid, zero_add] at h'

theorem hasBound_showing (h : A.Budget B f D) (d : D.Split v t) :
    v.HasBound (v.showing A B f) t := by
  obtain ⟨E, e, le⟩ := d.cover
  rcases le_total 0 t with ht|ht
  · -- Pay nonnegative final cost to remove target twist.
    let T := v.twist t
    have ht' : T.Split v t := Twist.split_path t
    have h' : A.Budget (B.twist T) f E := Bundle.budget_twist_right.mpr
      (h.mono (by rwa [add_comm]))
    have hb : v.HasBound (v.showingTwist B ht').inv t := by
      rw [v.showingTwist_path B ht]
      exact v.hasBound_atLShift_inv ..
    change v.HasBound (v.showing (B.twist T) B (aid _)) t at hb
    have k := (v.hasBound_away h' e).seq hb
    rwa [← v.showing_seq (v.visible_of_split h' e.split)
      (v.visible_of_split (B.from_twist T) ht'), Mor.seq_aid, zero_add] at k
  · -- Precede by growing source (nonpositive cost).
    let T := v.twist (-t)
    have ht' : T.Split v (-t) := Twist.split_path _
    have h' : (A.twist T).Budget B f E := Bundle.budget_twist_left.mpr
      (h.mono (by rwa [show T = _ from v.twist_neg t, sub_neg_eq_add, add_comm]))
    have hb : v.HasBound (v.showingTwist A ht').hom (- -t) := by
      rw [v.showingTwist_path A (neg_nonneg.mpr ht)]
      exact v.hasBound_atLShift_hom ..
    change v.HasBound (v.showing A (A.twist T) (aid _)) _ at hb
    have k := hb.seq (v.hasBound_away h' e)
    rwa [← v.showing_seq (v.visible_of_split (A.to_twist T) ht'.neg)
      (v.visible_of_split h' e.split), Mor.aid_seq, add_zero, neg_neg] at k

theorem hasBound_showingTwist_hom (A : R.Bundle) (d : D.Split v t) :
    v.HasBound (v.showingTwist A d).hom (-t) :=
  v.hasBound_showing (A.to_twist D) d.neg

theorem hasBound_showingTwist_inv (A : R.Bundle) (d : D.Split v t) :
    v.HasBound (v.showingTwist A d).inv t :=
  v.hasBound_showing (A.from_twist D) d

/-! ## Showing as a strict functor out of bounded generic arrows -/

variable {W : Set R.Place}

theorem visible_of_inBounds (hv : v ∈ W) (h : Bundle.InBounds W A B f) :
    v.Visible A B f := by
  obtain ⟨_, _, -, k, d⟩ := h.split v hv
  exact v.visible_of_split k d

variable [SlopeTensor R]

theorem showing_tensor {H : R.Bundle} {g : Mor C.gen H.gen}
    (h : v.Visible A B f) (k : v.Visible C H g) :
    v.showing (A.tensor C) (B.tensor H) (f ⊗ₐ g) =
      v.showing A B f ⊗ₐ v.showing C H g := by
  have q : aid _ ≫ₐ v.showing _ _ _ = v.showing A B f ⊗ₐ v.showing C H g ≫ₐ aid _ :=
    (showArrow_tensor v.atLT h k).symm
  rwa [Mor.aid_seq, Mor.seq_aid] at q

@[instance_reducible]
def showT (hv : v ∈ W) : TFun (R.boundCat W) v.L :=
  Rendering.lift v.atLT (R.bound W) (fun _ _ _ => v.visible_of_inBounds hv)

theorem showT_incl (hv : v ∈ W) {X Y : R.B} (f : Mor X Y) :
    (v.showT hv).map ((R.bound W).incl.map f) = v.atL.map f :=
  v.showing_map X Y f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
