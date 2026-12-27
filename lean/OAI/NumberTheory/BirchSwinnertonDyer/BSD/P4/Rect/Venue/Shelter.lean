module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Venue.VenueStable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Keep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tiles

/-!
# Stowing many copies at once

For a venue canopy and a subblock, we arrange a payload in an
augmented pane, consisting of arbitrarily many copies of the
augmentation term stowed at the last cell:

* Choose disjoint sufficiently wide subslabs Uⱼ and W.
* Using any combination of Uⱼ across the axes,
  the last cell contains a copy by augmenting. Pad by zero.
  The copies obtained at the last cell of the big slab are
  independent summands, by projecting to the combinations of subslabs.
* To see independence of their classes in top cohomology, use W:
  there are removals on the whole
  cube via W, so that each removal at the last cell factors through
  projecting to a thinner cell along that axis (via W). It kills
  these copies. Thus they survive as a summand in top cohomology
  (see `Fort.Stows`).

The resulting theorem is for venue frames, assuming a common
augmentation term on different faces, as furnished separately in
nominal placement.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect.Venue
open SharedCat Sharp Category
open Seat

attribute [local instance] Abelian.hasFiniteBiproducts

/-! Choosing the subslabs -/

private abbrev Enough (I : Slabs) := ∀ i, (I i).Ample

private lemma bands {I : Slab} {k : ℕ}
    (h : b₀ * (k + 1 : ℝ) < Real.exp I.hi - Real.exp I.lo) :
    ∃ U : ℕ → Slab, (∀ i, (U i).Ample) ∧ (∀ i, i ≤ k → I ≤ U i) ∧
      ∀ i j, i ≠ j → Disjoint (U i).set (U j).set := by
  let δ := (Real.exp I.hi - Real.exp I.lo) / (k + 1 : ℝ)
  have hd : b₀ < δ := (lt_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr h
  have hp := b₀_pos.trans hd
  let t (n : ℕ) := Real.log (Real.exp I.lo + δ * n)
  have e (n : ℕ) : Real.exp (t n) = Real.exp I.lo + δ * n :=
    Real.exp_log (by positivity)
  have mono : Monotone t := by
    intro i j hij
    rw [← Real.exp_le_exp, e, e]
    gcongr
  refine ⟨fun i => ⟨t i, t (i+1)⟩, fun i => ?_, fun i hi => ?_, fun i j h => ?_⟩
  · change b₀ < Real.exp (t (i+1)) - Real.exp (t i)
    rw [e,e]
    push_cast
    linarith
  · have hi' : t (k+1) = I.hi := by
      apply Real.exp_injective
      rw [e]
      push_cast
      rw [show δ * (k + 1 : ℝ) = _ from div_mul_cancel₀ (Real.exp I.hi - Real.exp I.lo) (by positivity : (k : ℝ) + 1 ≠ 0)]
      ring
    have lo : I.lo = t 0 := by simp [t]
    exact ⟨lo.le.trans (mono (Nat.zero_le i)), (mono (Nat.succ_le_succ hi)).trans hi'.le⟩
  · rw [Set.disjoint_left]
    intro _ a b
    rcases lt_or_gt_of_ne h with l|l
    · exact a.2.not_ge ((mono (show i+1 ≤ j from l)).trans b.1)
    · exact b.2.not_ge ((mono (show j+1 ≤ i from l)).trans a.1)

/-! Staging a fort with removal via W -/

variable {C : Context} {p : Site} {Y : Primary} {A : Set ℝ} {D E : Backdrop C}
variable {cat : Type*} [Category* cat] [Abelian cat]
variable {X : Raw p.cfg cat} {y : p.Admits Y} {g : Venue D E A y X}
variable {J K : Finset ℝ} {Z : cat}

namespace Canopy

variable (c : Canopy g K)
open Chair

section
variable {W : Slab}

private lemma edge {a : Seat} {B : Plate} {i : ℝ}
    (d : Drop i (D.slab i W) a (.placed (D.plate B))) :
    Drop i (D.slab i W) a (.placed (D.plate (B.replace i W))) := by
  rw [Lens.plate_replace]
  refine ⟨d.fresh, d.face, fun j hj => ?_, by simp⟩
  have ne : j ≠ i := fun e => d.fresh (e ▸ hj)
  simpa only [slab_placed, Plate.replace_slab_ne _ ne] using d.fixed j hj

private lemma narrow {M N M' L : c.Chair} {i : ℝ} (h : W.Ample)
    (e : L.pos ≤ M.pos) (e' : M.pos ≤ M'.pos)
    (d : Drop i (D.slab i W) N.pos M.pos) (d' : Drop i (D.slab i W) N.pos M'.pos) :
    up L M e ≫ undo N M h d = up L M' (e.trans e') ≫ undo N M' h d' := by
  rw [← Chair.comp _ _ _ e e', assoc, ← natural _ _ h d _ _ d' le_rfl e', Chair.id, comp_id]

end

variable {I W : Slabs}
variable (k : J ⊆ K) (iw : I ≤ W) (hw : Enough W)
include iw

private lemma dropW {s t : Subsets J} {i} (e : AddsFr i s t) :
    Drop i (D.slab i (W i)) (c.row k I s).pos (c.row k I t).pos :=
  (c.drop k I e).mono ((D.slab_le_slab _).mpr (iw i))

include hw

@[instance_reducible]
private def stage : Fort g.stable.valid J I where
  cube := c.roomCube k I
  side := c.wall k I
  rem := {
    r e := undo _ _ (hw _) (c.dropW k iw e)
    retract _ := retract ..
    naturality e e' _ :=
      (natural _ _ (hw _) (c.dropW k iw e) _ _ (c.dropW k iw e') _ _).symm
  }

variable (n : J.Nonempty)

omit iw hw in
private def last (I) :
    X.sight.cell (I.plate J n) ≅ (c.roomCube k I).obj (peak J) :=
  iso _ _ (c.open_pos k I ⟨J, le_rfl, n⟩)

/-- Last removals via thinner plates. -/
private lemma gate {i} {s} (e : AddsFr i s (peak J)) :
    ∃ f, (c.last k n I).hom ≫ (c.stage k iw hw).rem.r e =
      X.sight.act ((I.plate J n).le_replace (i := i) (iw i)) ≫ f := by
  let B := I.plate J n
  let B' := B.replace i (W i)
  let N := c.row k I s
  let L := c.cell B k
  let M := c.row k I (peak J)
  let M' := c.cell B' k
  have t : L.pos = M.pos := c.open_pos k I ⟨J, le_rfl, n⟩
  have le : B ≤ B' := B.le_replace (iw i)
  have l : L.pos ≤ M'.pos := c.cell_le le
  have d := c.dropW k iw e
  have d₀ : Drop i (D.slab i (W i)) N.pos L.pos := by rw [t]; exact d
  have d' : Drop i (D.slab i (W i)) N.pos M'.pos := edge d₀
  refine ⟨undo N M' (hw i) d', ?_⟩
  rw [c.act_up k k le]
  exact narrow c (hw i) t.le (t.ge.trans l) d d'

/-! Stowing -/

include k n

omit iw hw in
private lemma subroom (z : Z ≅ c.front.obj) (U) (h : Enough U) :
    ∃ (i : Z ⟶ X.sight.cell (U.plate J n)), ∃ p, i ≫ p = 𝟙 _ := by
  let f := z ≪≫ c.head k U
  have l : (⟨∅, Finset.empty_subset _⟩ : Subsets J) ≤ peak J := Finset.empty_subset _
  obtain ⟨r, hr⟩ := wall_split (c.stage k le_rfl h).rem l
  let w := c.last k n U
  refine ⟨f.hom ≫ (c.roomCube k U).map (homOfLE l) ≫ w.inv, w.hom ≫ r ≫ f.inv, ?_⟩
  erw [assoc f.hom, assoc _ w.inv, w.inv_hom_id_assoc, ← assoc _ r, hr, id_comp, f.hom_inv_id]

private lemma store (z : Z ≅ c.front.obj) {m : ℕ} (U : Fin m → Slabs)
    (long : ∀ j, Enough (U j)) (incl : ∀ j, I ≤ U j)
    (miss : ∀ j, ∀ a ∈ J, Disjoint (U j a).set (W a).set)
    (apart : ∀ {i j}, i ≠ j → ∃ a ∈ J, Disjoint (U i a).set (U j a).set) :
    (c.stage k iw hw).Stows (copies Z m) := by
  choose f q fq using fun j => c.subroom k n z (U j) (long j)
  have l j : I.plate J n ≤ (U j).plate J n := ⟨le_rfl, fun a _ => incl j a⟩
  let pad j := f j ≫ g.sight.inset (l j) rfl
  let see j := X.sight.act (l j) ≫ q j
  have mates : biproduct.desc pad ≫ biproduct.lift see = 𝟙 _ := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    rw [biproduct.ι_desc_assoc, assoc, biproduct.lift_π, comp_id, biproduct.ι_π]
    split
    · subst j
      simpa [pad, see, g.sight.inset_act_assoc] using fq i
    · obtain ⟨r, hr, ap⟩ := apart (i := i) (j := j) ‹_›
      have dis : Disjoint ((U i).plate J n).set ((U j).plate J n).set :=
        Set.disjoint_left.mpr fun _ u v => Set.disjoint_left.mp ap (u r hr) (v r hr)
      dsimp only [pad, see]
      rw [assoc, g.sight.inset_act_off_assoc (dis := dis), zero_comp, comp_zero]
  let e := c.last k n I
  refine ⟨biproduct.desc pad ≫ e.hom, e.inv ≫ biproduct.lift see,
    by rw [assoc, e.hom_inv_id_assoc, mates], fun {i s} d => ?_⟩
  obtain ⟨r, hr⟩ := c.gate k iw hw n d
  apply biproduct.hom_ext'
  intro j
  have dis : Disjoint ((U j).plate J n).set ((I.plate J n).replace i (W i)).set := by
    rw [Set.disjoint_left]
    intro x u v
    exact Set.disjoint_left.mp (miss j i d.mem_base) (u i d.mem_base) (by simpa using v i d.mem_base)
  rw [comp_zero, assoc, hr, biproduct.ι_desc_assoc]
  dsimp only [pad]
  rw [assoc, g.sight.inset_act_off_assoc (dis := dis), zero_comp, comp_zero]

end Canopy

variable (g) [fl : Flooring p.cfg]

/-- Coface concentration on panes. -/
public theorem cofaces_A : Sharp.Cofaces g.stable.valid.A A := by
  refine Fort.cofaces_A fun h I hi => ?_
  obtain ⟨c⟩ := g.canopy h
  exact ⟨c.stage le_rfl le_rfl (fun i => ample_of_long p (hi i))⟩

omit fl in
/-- Sharpness payload with a common augmentation term. -/
public theorem payload
    (front : ∀ K : Finset ℝ, ↑K ⊆ A → ∃ c : Canopy g K, Nonempty (Z ≅ c.front.obj)) :
    Payload g.stable.valid A Z := by
  intro J K n l h I m air
  classical
  obtain ⟨c, ⟨z⟩⟩ := front K h
  obtain ⟨U, long, incl, dis⟩ := bands air
  have iw : I.flat ≤ (U m).flat := fun _ => incl m le_rfl
  have hw : Enough (U m).flat := fun _ => long m
  refine ⟨c.stage le_rfl iw hw, ⟨z ≪≫ c.head le_rfl _⟩, ?_⟩

  let e : Fin (m ^ J.card) ≃ (J → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let pick (i : Fin (m ^ J.card)) (a : ℝ) : ℕ :=
    if h : a ∈ J then (e i ⟨a,h⟩).val else m
  refine c.store l.1 iw hw n z (fun i a => U (pick i a)) (fun _ _ => long _)
    (fun i a => incl _ ?_) (fun i a ha => dis _ m ?_) (fun {i j} d => ?_)
  · dsimp [pick]
    split
    · exact (Fin.isLt _).le
    · exact le_rfl
  · simp only [pick, dite_eq_left ha]
    exact (Fin.isLt _).ne
  · obtain ⟨a,h⟩ := Function.ne_iff.mp (e.injective.ne d)
    refine ⟨a, a.property, dis _ _ ?_⟩
    simp only [pick, dite_eq_left a.property]
    exact fun b => h (Fin.ext b)

end BSD.P4.Rect.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
