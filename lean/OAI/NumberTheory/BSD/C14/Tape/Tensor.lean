module

public import OAI.NumberTheory.BSD.C04.BDiag.Tensor
public import OAI.NumberTheory.BSD.C14.Tape.Values
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
public import OAI.NumberTheory.BSD.C14.Dual.Rect
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Painting

Tensor extension of a loom; inert extension of flags.
Using a sector system, put flags onto the tensor-extended slots (`Sector.paint`).
This file covers the generic properties: levels, mean. Good-flag and early
results later.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom


/-! ## Gluing equal blocks of a rectangle -/

namespace Mosaic

variable {ι L M P : Type*} [RankLat L] [RankLat M] [RankLat P] [Fintype ι]
  (R : Rect L M P) (b : Blocks L ι)

/-- Blocks tensored with the full right side. -/
def blocks : Blocks P ι where
  block i := R.left (b.block i)
  cover := by
    have e := map_finset_sup R.left Finset.univ b.block
    rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup, b.cover] at e
    exact e.symm.trans R.left.map_top'
  mass := by
    simp_rw [Rect.len_left]
    rw [← Finset.sum_mul, b.mass]
    exact R.len_top.symm

theorem len_boxes (f : ι → M) :
    len (⨆ i, R.box (b.block i) (f i)) = ∑ i, len (b.block i) * len (f i) := by
  rw [(blocks R b).len_iSup (fun i => R.box_le_left _ _)]
  simp_rw [Rect.len_box]

/-- Product with unit weights. -/
abbrev Palette (ι M : Type*) :=
  WProd (fun _ : ι => M) (fun _ => ⟨1, one_pos⟩)

def stamp (x : Palette ι M) : P :=
  ⨆ i, R.box (b.block i) (x i)

variable {c : ℝ} (hc : 0 ≤ c) (he : ∀ i, len (b.block i) = c)
include hc he

set_option backward.isDefEq.respectTransparency false in
theorem stamp_embed : Embed c (stamp R b) where
  nonneg := hc
  top := by
    change (⨆ i, R.box _ ⊤) = ⊤
    simp_rw [R.box_top_right]
    exact (blocks R b).cover
  mono := fun _ _ h => iSup_mono fun i => R.box_mono le_rfl (h i)
  len_eq x := by
    rw [stamp, len_boxes, WProd.len_eq]
    simp_rw [he, one_mul, Finset.mul_sum]
  inf x y := by
    unfold stamp
    rw [(blocks R b).iSup_inf (fun _ => R.box_le_left ..) (fun _ => R.box_le_left ..)]
    exact iSup_congr fun _ => R.box_inf_right ..

/-- Joint realization. -/
theorem exists_flag (x : ι → F M) :
    ∃ y : F P, (∀ s, cut y s = ⨆ i, R.box (b.block i) (cut (x i) s)) ∧
    len y = c * ∑ i, len (x i) := by
  let z : F (Palette ι M) := WProd.join x
  refine ⟨push (X := F (Palette ι M)) (stamp R b) z, fun s => ?_, ?_⟩
  · rw [(stamp_embed R b hc he).toPush.cut_push (Y := F P) z, WProd.cut_join]
    rfl
  · rw [(stamp_embed R b hc he).toGrade.len_push (Y := F P) z, WProd.len_get, WProd.get_join]
    simp_rw [one_mul]

end Mosaic

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}

/-- Generic rectangle for the tape, slot etc tensored. -/
def grid (M N : A.Bundle) :
    Rect M.DCut N.DCut (M ⊗ᵦ N).DCut :=
  (M.fiber.rect N.fiber).dual

theorem grid_box (M N : A.Bundle) (x y) : (grid M N).box x y = x ⊗ᵈ y := rfl

theorem cylinder_embed (M N : A.Bundle) :
    Embed N.rank (fun x : M.DCut => (x ⊗ᵈ ⊤ : (M ⊗ᵦ N).DCut)) where
  nonneg := N.rank_nonneg
  top := ((grid M N).box_top_right ⊤).trans (grid M N).left.map_top'
  mono := fun _ _ h => (grid M N).box_mono h le_rfl
  len_eq x := by
    rw [← grid_box M N, Rect.len_box, DCut.len_top]
    exact mul_comm _ _
  inf x y := (grid M N).box_inf_left ..

/-! ## Tensor extension -/

section Tensor

variable (X) (N : A.Bundle)

/-- Tensor extension of a loom. -/
@[implicit_reducible]
def tensor : Loom V p r := ⟨X.rten N⟩

@[simp] theorem rho_tensor : (X.tensor N).rho = X.rho * N.rank :=
  BDiag.rho_rten X.toBDiag N

/-- Rectangle systems of cuts. -/
def box (u : X.Cuts) (v : N.DCut) : (X.tensor N).Cuts :=
  fun B => u B ⊗ᵈ v

theorem box_apply (u : X.Cuts) (v : N.DCut) (B : Box) :
    X.box N u v B = u B ⊗ᵈ v := rfl

/-- Inert flag extension. -/
def extend (f : X.Flags) : (X.tensor N).Flags :=
  fun B => pushF (· ⊗ᵈ ⊤) (f B)

theorem cut_extend (f : X.Flags) (B : Box) (s : ℝ) :
    cut (X.extend N f B) s = cut (f B) s ⊗ᵈ ⊤ := by
  have h := (cylinder_embed (X.slot B 0) N).toPush.cut_push
    (Y := F (X.slot B 0 ⊗ᵦ N).DCut) (f B) s
  exact h

theorem level_extend (f : X.Flags) (s : ℝ) :
    (X.tensor N).level (X.extend N f) s = X.box N (X.level f s) ⊤ :=
  funext fun B => X.cut_extend N f B s

theorem len_extend (f : X.Flags) (B : Box) :
    len (X.extend N f B) = N.rank * len (f B) := by
  have h := (cylinder_embed (X.slot B 0) N).toGrade.len_push
    (Y := F (X.slot B 0 ⊗ᵦ N).DCut) (f B)
  exact h

theorem mean_extend (hn : 0 < N.rank) (f : X.Flags) :
    (X.tensor N).mean (X.extend N f) = X.mean f := by
  rw [mean, mean, len_extend, rho_tensor, mul_comm X.rho N.rank, mul_assoc,
    mul_div_mul_left _ _ hn.ne']

theorem simple_extend (f : X.Flags) (B : Box) (h : Simple (f B)) :
    Simple (X.extend N f B) := by
  let g (u : X.Core B) : (X.tensor N).Core B := u ⊗ᵈ ⊤
  rw [Simple, show cut (X.extend N f B) = g ∘ cut (f B) from funext (X.cut_extend N f B),
    Set.range_comp]
  exact h.image g

theorem extend_mono : Monotone (X.extend N) := by
  intro f g h B
  refine le_iff_cut.mpr fun s => ?_
  rw [cut_extend, cut_extend]
  exact (cylinder_embed (X.slot B 0) N).mono (cut_mono (h B) s)

theorem extend_raise (f : X.Flags) (s : ℝ) :
    X.extend N (X.raise f s) = (X.tensor N).raise (X.extend N f) s := by
  funext B
  refine cut_ext fun t => ?_
  rw [cut_extend, raise_eq, cut_shift, raise_eq, cut_shift, cut_extend]

variable {X} {f : X.Flags} {s : ℝ}

theorem Below.extend (h : X.Below f s) : (X.tensor N).Below (X.extend N f) s := by
  intro B
  refine le_anchor_iff.mpr fun t ht => ?_
  rw [cut_extend, le_anchor_iff.mp (h B) t ht]
  exact (cylinder_embed (X.slot B 0) N).toGrade.bot

theorem Above.extend (h : X.Above f s) : (X.tensor N).Above (X.extend N f) s := by
  intro B
  rw [anchor_le_iff, cut_extend, anchor_le_iff.mp (h B)]
  exact (cylinder_embed (X.slot B 0) N).top

theorem extend_nonneg (h : 0 ≤ f) : 0 ≤ X.extend N f := by
  rw [← above_zero] at *
  exact h.extend N

end Tensor

/-! ## Paint -/

namespace Sector

variable {ι κ : Type*}

/-- Painting. On each slot, augment the sector score by the input flag
of the corresponding key. -/
def paint (S : X.Sector ι κ) (N : A.Bundle) (f : κ → F N.DCut) : (X.tensor N).Flags :=
  fun B => assemble _ fun s =>
    ⨆ i, S.cell B i ⊗ᵈ cut (f (S.key i)) (s - S.score i)

namespace OK

variable [Fintype ι] [Fintype κ] {S : X.Sector ι κ}
variable (ok : X.OK) (hs : S.OK) (N : A.Bundle) (f : κ → F N.DCut)
include ok hs

private theorem paint_spec (B : Box) :
    (∀ s, cut (S.paint N f B) s = ⨆ i, S.cell B i ⊗ᵈ cut (f (S.key i)) (s - S.score i)) ∧
    len (S.paint N f B) =
      X.rho * B.m / Fintype.card ι * ∑ i, len (shift (f (S.key i)) (S.score i)) := by
  obtain ⟨y, hy, hlen⟩ := Mosaic.exists_flag (grid (X.slot B 0) N) (hs.cells ok B)
    (div_nonneg (ok.core_pos B).le (Nat.cast_nonneg _)) (hs.len_eq B)
    (fun i => shift (f (S.key i)) (S.score i))
  simp_rw [cut_shift] at hy
  have e : S.paint N f B = y :=
    (congrArg (assemble _) (funext hy).symm).trans (assemble_cut y)
  rw [e]
  exact ⟨hy, hlen⟩

theorem cut_paint (B : Box) (s : ℝ) :
    cut (S.paint N f B) s = ⨆ i, S.cell B i ⊗ᵈ cut (f (S.key i)) (s - S.score i) :=
  (paint_spec ok hs N f B).1 s

theorem len_paint (B : Box) :
    len (S.paint N f B) =
      X.rho * B.m / Fintype.card ι * ∑ i, len (f (S.key i)) := by
  rw [(paint_spec ok hs N f B).2]
  simp_rw [len_shift]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs.center, mul_zero, add_zero]

theorem mean_paint :
    (X.tensor N).mean (S.paint N f) =
      (∑ i, len (f (S.key i)) / N.rank) / Fintype.card ι := by
  rw [mean, hs.len_paint ok, rho_tensor, mul_right_comm _ N.rank, ← Finset.sum_div,
    div_right_comm _ N.rank, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_mul_left _ _ (ok.core_pos _).ne']

theorem len_cut_paint (B : Box) (s : ℝ) :
    len (cut (S.paint N f B) s) =
      X.rho * B.m / Fintype.card ι *
        ∑ i, len (cut (f (S.key i)) (s - S.score i)) := by
  rw [hs.cut_paint ok]
  have h := Mosaic.len_boxes (grid (X.slot B 0) N) (hs.cells ok B)
    (fun i => cut (f (S.key i)) (s - S.score i))
  simp_rw [cells_block, hs.len_eq, ← Finset.mul_sum] at h
  exact h

theorem simple_paint (hf : ∀ k, Simple (f k)) (B : Box) : Simple (S.paint N f B) := by
  let g (x : ι → N.DCut) : (X.tensor N).Core B := ⨆ i, S.cell B i ⊗ᵈ x i
  have h : {x : ι → N.DCut | ∀ i, x i ∈ Set.range (cut (f (S.key i)))}.Finite :=
    Set.Finite.pi' fun i => hf _
  refine (h.image g).subset ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨fun i => cut (f (S.key i)) (s - S.score i), fun _ => ⟨_, rfl⟩,
    (hs.cut_paint ok N f B s).symm⟩

theorem paint_mono : Monotone (S.paint N) := by
  intro x y h B
  refine le_iff_cut.mpr fun s => ?_
  rw [hs.cut_paint ok, hs.cut_paint ok]
  exact iSup_mono fun i => (grid (X.slot B 0) N).box_mono le_rfl (cut_mono (h _) _)

theorem paint_shift (s : ℝ) :
    S.paint N (fun k => shift (f k) s) = (X.tensor N).raise (S.paint N f) s := by
  funext B
  refine cut_ext fun t => ?_
  rw [raise_eq, cut_shift, hs.cut_paint ok, hs.cut_paint ok]
  refine iSup_congr fun i => ?_
  rw [cut_shift, sub_right_comm]

theorem below_paint {s : ℝ} (h : ∀ i, f (S.key i) ≤ anchor (s - S.score i)) :
    (X.tensor N).Below (S.paint N f) s := by
  intro B
  refine le_anchor_iff.mpr fun t ht => ?_
  rw [hs.cut_paint ok]
  refine bot_unique (iSup_le fun i => ?_)
  rw [le_anchor_iff.mp (h i) _ (sub_lt_sub_right ht _)]
  exact ((grid (X.slot B 0) N).box_bot_right _).le

theorem above_paint {s : ℝ} (h : ∀ i, anchor (s - S.score i) ≤ f (S.key i)) :
    (X.tensor N).Above (S.paint N f) s := by
  intro B
  rw [anchor_le_iff, hs.cut_paint ok]
  simp_rw [fun i => anchor_le_iff.mp (h i)]
  have e := (Mosaic.blocks (grid (X.slot B 0) N) (hs.cells ok B)).cover
  refine Eq.trans (iSup_congr fun i => ?_) e
  exact (grid (X.slot B 0) N).box_top_right _

theorem slice_le_paint (k : κ) (a s : ℝ) :
    X.box N (S.slice k a) (cut (f k) (s - a)) ≤ (X.tensor N).level (S.paint N f) s := by
  intro B
  rw [box_apply, level_eq, hs.cut_paint ok, ← grid_box (X.slot B 0) N, slice]
  simp_rw [Rect.box_iSup_left]
  refine iSup₂_le fun i hi => iSup_le fun h => le_iSup_of_le i ?_
  subst k
  exact (grid (X.slot B 0) N).box_mono le_rfl (antitone_cut _ (sub_le_sub_left h s))

/-- Formula on generating rectangles, using just the upper slices (finite
join). -/
theorem level_paint (s : ℝ) :
    (X.tensor N).level (S.paint N f) s =
      ⨆ i, X.box N (S.slice (S.key i) (S.score i))
        (cut (f (S.key i)) (s - S.score i)) := by
  refine le_antisymm ?_ (iSup_le fun i => hs.slice_le_paint ok N f _ _ _)
  intro B
  rw [level_eq, hs.cut_paint ok, iSup_apply]
  refine iSup_le fun i => le_iSup_of_le i ?_
  exact (grid (X.slot B 0) N).box_mono (S.cell_le_slice i le_rfl B) le_rfl

end OK

end Sector

end OAI.NumberTheory.BSD.C14.Loom
