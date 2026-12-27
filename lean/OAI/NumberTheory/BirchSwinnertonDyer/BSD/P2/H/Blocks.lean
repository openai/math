module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted sums in arithmetic categories

* Block sums of cuts and specialization
* The triple gap (`Depth.miss`)
* Weighting by tensoring on the right
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.P2.H
open SharedCat

variable {A : Arith.{0}} {ι : Type} [Fintype ι]

private theorem sum_size
    {X : ι → Type} [∀ i, Lattice (X i)] [∀ i, BoundedOrder (X i)]
    [∀ i, MetricSpace (X i)] [∀ i, LengthLattice (X i)]
    {Y : Type} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
    (f : ∀ i, X i → Y)
    (bot : ∀ i, f i ⊥ = ⊥)
    (top : Finset.univ.sup (fun i => f i ⊤) = ⊤)
    (lip : ∀ i a b, dirDist (f i a) (f i b) ≤ dirDist a b)
    (vol : size (⊤ : Y) = ∑ i, size (⊤ : X i))
    (x : ∀ i, X i) :
    size (Finset.univ.sup fun i => f i (x i)) = ∑ i, size (x i) := by
  have g (u v : ∀ i, X i) :
      dirDist (Finset.univ.sup fun i => f i (u i)) (Finset.univ.sup fun i => f i (v i)) ≤
      ∑ i, dirDist (u i) (v i) :=
    (dirDist_finset_sup_le ..).trans (Finset.sum_le_sum fun i _ => lip i _ _)
  refine le_antisymm ?_ ?_
  · simpa [bot, dirDist] using g x (fun _ => ⊥)
  · have h := g (fun _ => ⊤) x
    rw [top] at h
    simp only [dirDist, top_inf_eq, vol, Finset.sum_sub_distrib, sub_le_sub_iff_left] at h
    exact h

open Subobject in
private theorem block_top {D : Type} [Category D] [Abelian D]
    (F : A.C ⥤ D) [F.Additive] (X : ι → A.C) :
    Finset.univ.sup (fun i => push (F.map (biproduct.ι X i)) ⊤) = ⊤ := by
  apply top_unique
  rw [← push_id (⊤ : Subobject (F.obj _)), ← F.map_id, ← biproduct.total, F.map_sum]
  refine Finset.sum_induction _ (fun g => push g ⊤ ≤ _) ?_ ?_ ?_
  · exact fun _ _ hi hj => (push_add_le ..).trans (sup_le hi hj)
  · simp
  · intro i hi
    rw [F.map_comp,push_comp]
    exact (push_mono _ le_top).trans (Finset.le_sup (f := fun j =>
      push (F.map (biproduct.ι X j)) ⊤) hi)

variable {X : ι → A.C}

/-- The join of cuts supported on their respective blocks. -/
def blocks (U : ∀ i, Cut (X i)) : Cut (⨁ X) :=
  Finset.univ.sup fun i => pushCut (biproduct.ι X i) (U i)

@[simp] lemma blocks_top (X : ι → A.C) : blocks (X := X) (fun _ => ⊤) = ⊤ :=
  block_top A.η X

lemma blocks_mono : Monotone (blocks (X := X)) :=
  fun _ _ h => Finset.sup_mono_fun (fun i _ => pushCut_mono _ (h i))

lemma blocks_sup (U V : ∀ i, Cut (X i)) :
    blocks (fun i => U i ⊔ V i) = blocks U ⊔ blocks V := by
  simp only [blocks, pushCut_sup]
  rw [← Finset.sup_sup]; rfl

lemma size_blocks (U : ∀ i, Cut (X i)) : size (blocks U) = ∑ i, size (U i) :=
  sum_size (fun i => pushCut (biproduct.ι X i))
    (fun _ => pushCut_bot _) (blocks_top _)
    (fun _ => dirDist_pushCut_le _) (by simp_rw [size_top]; exact mass_biproduct X) U

lemma pushCut_le_blocks (U : ∀ i, Cut (X i)) (i : ι) :
    pushCut (biproduct.ι X i) (U i) ≤ blocks U :=
  Finset.le_sup (f := fun j => pushCut (biproduct.ι X j) (U j)) (Finset.mem_univ _)

lemma rational_blocks {U : ∀ i, Cut (X i)} (hu : ∀ i, Rational (U i)) :
    Rational (blocks U) :=
  Finset.sup_induction (rational_bot _) (fun _ hx _ hy => hx.sup hy) (fun i _ => (hu i).push _)

lemma blocks_inf (U V : ∀ i, Cut (X i)) :
    blocks (fun i => U i ⊓ V i) = blocks U ⊓ blocks V := by
  refine eq_of_le_of_size_eq (le_inf (blocks_mono fun _ => inf_le_left)
    (blocks_mono fun _ => inf_le_right)) ?_
  rw [← add_left_inj (size (blocks U ⊔ blocks V)), LengthLattice.isSize.modular,
      ← blocks_sup, size_blocks, size_blocks, size_blocks, size_blocks,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => LengthLattice.isSize.modular _ _)

omit [Fintype ι] in
private theorem deg_sup {Y : A.C} [Neutral Y] (x : ι → Cut Y) (h : ∀ i, Rational (x i))
    (s : Finset ι) :
    Rational (s.sup x) ∧ ∑ i ∈ s, cutDeg (x i) ≤ cutDeg (s.sup x) := by
  induction s using Finset.cons_induction with
  | empty => simp [rational_bot]
  | cons i s hi ih =>
    rw [Finset.sup_cons,Finset.sum_cons]
    refine ⟨(h i).sup ih.1, ?_⟩
    linarith [(h i).supermodular ih.1,cutDeg_nonpos (x i ⊓ s.sup x), ih.2]

lemma le_cutDeg_blocks [∀ i, Neutral (X i)] {U : ∀ i, Cut (X i)}
    (hu : ∀ i, Rational (U i)) :
    ∑ i, cutDeg (U i) ≤ cutDeg (blocks U) :=
  le_trans (Finset.sum_le_sum fun i _ => (hu i).cutDeg_le_push _)
    (deg_sup _ (fun i => (hu i).push _) _).2

namespace Depth
variable (d : Depth A)

private def redBlocks (x : ∀ i, Subobject (d.red (X i))) : Subobject (d.red (⨁ X)) :=
  Finset.univ.sup fun i => (x i).push (d.redMap (biproduct.ι X i))

section
variable [∀ i, Neutral (X i)]

private lemma size_redBlocks (x : ∀ i, Subobject (d.red (X i))) :
    size (d.redBlocks x) = ∑ i, size (x i) := by
  refine sum_size (fun i => Subobject.push (d.redMap (biproduct.ι X i)))
    (fun _ => Subobject.push_bot _) (block_top d.R X)
    (fun _ => Torsion.dirDist_push_le _) ?_ x
  simp_rw [size_top_red,mass_biproduct]
  rw [Finset.sum_mul]

private lemma spec_blocks {U : ∀ i, Cut (X i)} (hu : ∀ i, Rational (U i)) :
    d.spec (blocks U) = d.redBlocks (fun i => d.spec (U i)) := by
  symm
  refine eq_of_le_of_size_eq (Finset.sup_le fun i _ => (d.spec_push_le (hu i) _).trans
    (d.spec_mono ((hu i).push _) (rational_blocks hu) (pushCut_le_blocks ..))) ?_
  simp_rw [d.size_redBlocks,fun i => d.size_spec (hu i),d.size_spec (rational_blocks hu),size_blocks]
  rw [Finset.sum_mul]

end

variable {Y : A.C}

/-- Triple specialization gap; zero iff spanning. -/
def miss (K U V : Cut Y) : ℝ :=
  dirDist (d.spec K) (d.spec U ⊔ d.spec V)

lemma miss_nonneg (K U V : Cut Y) : 0 ≤ d.miss K U V := dirDist_nonneg ..

lemma miss_zero (K U V : Cut Y) :
    d.miss K U V = 0 ↔ sat K ≤ sat U ⊔ sat V ⊔ d.down Y := by
  rw [miss,dirDist_eq_zero,spec,spec,spec,← Subobject.push_sup,
      Subobject.push_le_iff_le_pull, Subobject.pull_push,kernel_π,sup_comm]

lemma miss_pull {Z : A.C} (f : Z ⟶ Y) [Epi f] {K U V : Cut Y}
    (hk : Rational K) (hu : Rational U) (hv : Rational V) :
    d.miss (pullCut f K) (pullCut f U) (pullCut f V) = d.miss K U V := by
  rw [miss, ← d.spec_pull_epi f hk, ← d.spec_pull_epi f hu, ← d.spec_pull_epi f hv,
    ← Subobject.pull_sup,Torsion.dirDist_pull_epi,miss]

lemma miss_push [Neutral Y] {Z : A.C} [Neutral Z] (f : Y ⟶ Z) [Mono f] {K U V : Cut Y}
    (hk : Rational K) (hu : Rational U) (hv : Rational V) :
    d.miss (pushCut f K) (pushCut f U) (pushCut f V) = d.miss K U V := by
  have hs := saturated_image f
  have := d.mono_redMap f hs
  rw [miss, ← d.spec_push_mono f hs hk, ← d.spec_push_mono f hs hu,
    ← d.spec_push_mono f hs hv, ← Subobject.push_sup,Torsion.dirDist_push_mono,miss]

lemma miss_blocks [∀ i, Neutral (X i)] {K U V : ∀ i, Cut (X i)}
    (hk : ∀ i, Rational (K i)) (hu : ∀ i, Rational (U i)) (hv : ∀ i, Rational (V i)) :
    d.miss (blocks K) (blocks U) (blocks V) = ∑ i, d.miss (K i) (U i) (V i) := by
  have sup (x y : ∀ i, Subobject (d.red (X i))) :
      d.redBlocks x ⊔ d.redBlocks y = d.redBlocks (fun i => x i ⊔ y i) := by
    simp_rw [redBlocks,← Finset.sup_sup,Subobject.push_sup]
    rfl
  simp_rw [miss, dirDist_eq_size_sup_sub, d.spec_blocks hk, d.spec_blocks hu,
    d.spec_blocks hv, sup, d.size_redBlocks, Finset.sum_sub_distrib]

lemma miss_tensor_top {K U V : Cut Y} (Z : A.C) [Bundle Z]
    (hk : Rational K) (hu : Rational U) (hv : Rational V) :
    d.miss (K ⊗ₖ (⊤ : Cut Z)) (U ⊗ₖ ⊤) (V ⊗ₖ ⊤) = d.miss K U V * mass Z := by
  rw [miss, ← Torsion.dirDist_push_mono (d.redLeft Y Z).hom, Subobject.push_sup,
    d.redLeft_spec hk, d.redLeft_spec hu, d.redLeft_spec hv,
    ← Subobject.sup_tensor, dirDist_tensor_top, miss]

end Depth

variable (W : ι → A.C)

/-- Weighted block sum. -/
def pack (U : ∀ i, Cut (X i)) : Cut (⨁ fun i => X i ⊗ W i) :=
  blocks (fun i => U i ⊗ₖ ⊤)

lemma pack_top (X : ι → A.C) : pack W (X := X) (fun _ => ⊤) = ⊤ := by simp [pack]

lemma pack_sup (U V : ∀ i, Cut (X i)) :
    pack W (fun i => U i ⊔ V i) = pack W U ⊔ pack W V := by
  simp_rw [pack,sup_tensorCut,blocks_sup]

lemma pack_inf (U V : ∀ i, Cut (X i)) :
    pack W (fun i => U i ⊓ V i) = pack W U ⊓ pack W V := by
  simp_rw [pack,inf_tensorCut,blocks_inf]

lemma pack_mono : Monotone (pack W (X := X)) :=
  fun _ _ h => blocks_mono (fun i => tensorCut_mono (h i) le_rfl)

lemma size_pack (U : ∀ i, Cut (X i)) :
    size (pack W U) = ∑ i, size (U i) * mass (W i) := by
  simp_rw [pack,size_blocks,size_tensorCut,size_top]; rfl

lemma rational_pack {U : ∀ i, Cut (X i)} (hu : ∀ i, Rational (U i)) :
    Rational (pack W U) :=
  rational_blocks (fun i => (hu i).tensor (rational_top _))

variable [∀ i, Neutral (X i)] [∀ i, Neutral (W i)]

lemma le_cutDeg_pack {U : ∀ i, Cut (X i)} (hu : ∀ i, Rational (U i)) :
    ∑ i, cutDeg (U i) * mass (W i) ≤ cutDeg (pack W U) := by
  refine le_trans ?_ (le_cutDeg_blocks (fun i => (hu i).tensor (rational_top _)))
  exact Finset.sum_le_sum fun i _ => by
    rw [(hu i).cutDeg_tensor_top,deg_eq_zero, mul_zero, zero_add]

lemma Depth.miss_pack (d : Depth A) {K U V : ∀ i, Cut (X i)}
    (hk : ∀ i, Rational (K i)) (hu : ∀ i, Rational (U i)) (hv : ∀ i, Rational (V i)) :
    d.miss (pack W K) (pack W U) (pack W V) =
      ∑ i, d.miss (K i) (U i) (V i) * mass (W i) := by
  rw [pack, pack, pack,
    d.miss_blocks (fun i => (hk i).tensor (rational_top _))
      (fun i => (hu i).tensor (rational_top _)) (fun i => (hv i).tensor (rational_top _))]
  exact Finset.sum_congr rfl (fun i _ => d.miss_tensor_top _ (hk i) (hu i) (hv i))

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
