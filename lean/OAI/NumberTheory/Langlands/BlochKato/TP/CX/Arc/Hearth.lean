module

public import Mathlib.Basic.Real.Basic

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

/-!
# Heating and cooling a tree at stage warps (TP END)

A hearth is the set of assumptions we'll use around a support U. Uncharged
spectators outside U are hot, and Loom tests apply. The support may be made
larger to include any axis shifted for modification.
-/

@[expose] public section

noncomputable section

open Function
open OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open scoped DC
open Twist

variable {R P S : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]

/-- Level-one thermal data, plus tower exactness, positivity and marked regularity. -/
structure Hearth (p : ℕ) (W : Warp R (Twist P S)) (t : Bed P S ℝ) (a : Roads S)
    (U : Finset ℕ) : Prop where
  flat : W.Flat p
  pos (m) : (W.F m).Pos
  reg {k} : Forest a k → ∀ m, (W.F m).Reg k
  loom : (W.F 1).Loom t a
  away (x) : x ∉ U → t.rug x ≤ t.b x

namespace Hearth

variable {p : ℕ} {W : Warp R (Twist P S)} {t : Bed P S ℝ} {a : Roads S}
  {U : Finset ℕ} {k : Set (Twist P S)} {x : ℕ}
  (h : Hearth p W t a U)
include h

theorem slot_flat (hk : Forest a k) (d) :
    (W.slot k d).Flat p :=
  h.flat.slot hk.finite (h.reg hk) d


variable [Fabric.ForestTheorem]

theorem upper {Y : Finset ℕ} (hk : Spindle a U Y k) {d : Twist P S}
    (hd : d.2 = 0) (hw : ∀ i ∉ U, t.w d i = t.b i)
    (I : Finset ℕ) (hi : U ⊆ I ∪ Y) (m) :
    ((W.F m).slot k d).AtMost I.card := by
  intro i hi'
  apply (h.slot_flat hk.forest d).van_of_one i _ m
  obtain ⟨l, hl, rfl, hu, rfl⟩ := hk
  refine h.loom.bounds.beside_upper hl (d := d) I (hu.trans hi)
    (σ := 0) ?_ ?_ i hi'
  · rw [hd]
    exact ⟨le_rfl, fun _ _ => h.loom.ok.free⟩
  · intro i ha hb
    have hni : i ∉ U := fun he => (Finset.mem_union.mp (hi he)).elim ha hb
    rw [Bed.due_zero,hw i hni]
    exact h.away i hni

theorem paid {d : Twist P S} (hk : Spindle a U U k)
    (hd : d.2 = 0) (hw : ∀ i ∉ U, t.w d i = t.b i) (m) :
    ((W.F m).slot k d).AtMost 0 := by
  simpa only [Finset.card_empty, Nat.cast_zero] using
    h.upper hk hd hw ∅ (by simp) m

/-- Deep-root conclusions needed here. -/
structure Frost (p : ℕ) (W : Warp R (Twist P S)) (k : Set (Twist P S)) (d : Twist P S) :
    Prop where
  cold (m) : Subsingleton (((W.F m).slot k d).cycles 0)
  flat : ((W.slot k d).H 1).Flat p

theorem freeze (hk : LoomTree a U k) (hx : x ∈ U) :
    ∃ C : ℝ, ∀ q, t.pole q ≤ C → Frost p W k (mark x q) := by
  have spin := hk.root hx
  have van (q : P) : ((W.F 1).slot k (mark x q)).Van 2 := by
    apply h.upper spin (d := mark x q) rfl _ {x} _ 1
    · simp
    · intro i hi
      simp [Bed.w, Finsupp.single_eq_of_ne (show i ≠ x by rintro rfl; contradiction)]
    · simp [Finset.insert_erase hx]
  suffices ∃ C : ℝ, ∀ q, t.pole q ≤ C → ((W.F 1).slot k (mark x q)).Van 0 by
    obtain ⟨C,hC⟩ := this
    refine ⟨C,fun q hq => ?_⟩
    have cold := hC q hq
    have flat := h.slot_flat hk.forest (mark x q)
    refine ⟨fun m => ?_, flat.H_flat 1 cold (van q)⟩
    have h0 := ((h.pos m).slot k (mark x q)).cycle_zero (flat.van_of_one 0 cold m)
    exact ⟨fun u v => (h0 u).trans (h0 v).symm⟩
  obtain ⟨l,hl,rfl,_,he⟩ := spin
  obtain ⟨r,hr⟩ := h.loom.bounds.threshold hl 0 (fun i => t.rug i + t.b i)
  refine ⟨-(t.rug x + r x) - t.b x, ?_⟩
  intro q hq
  refine hr.lower (d := mark x q) rfl {x} (by simp [he]) (σ := 0)
    ⟨le_rfl, fun _ _ => h.loom.ok.free⟩ ?_ ?_ 0 (by simp)
  · intro i hi
    rw [he] at hi
    simp [Bed.w, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1]
  · simpa [Bed.w] using (le_sub_iff_add_le'.mp hq)

end Hearth

/-! A free negative-Pole seam test for a tree of slots.
Works both for stages and hyper fabrics. -/

open Fabric

omit [Turn S] in
theorem cut_inj {F : Fabric R (Twist P S)} {k : Set (Twist P S)} {c d}
    (hm : F.Monic k c) (hv : (F.slot k (d-c)).Van 1) :
    Injective ((F.cut k c d).H 1) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := ((hm.short d).exact_H _ _).mp hy
  rw [hv.elim x 0, map_zero]

section
variable {B : Type} [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]

/-- Baseline cold credit. -/
def icicle (t : Bed P S B) : ℕ → B := headroom t false 0

theorem chill {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}
    (hb : F.Bounds t a) (ok : t.OK)
    {k leaves x y price s u}
    (h : F.Stock t a false Set.univ (icicle t) x k 0 leaves leaves price)
    (hne : x ≠ y) (hy : y ∉ leaves)
    (bid : Bid t false Set.univ x y (-s) u (icicle t y))
    {p : P} (hx : price + u ≤ headroom t false (mark x p) x) :
    (F.slot k (mark x p - seam x y s)).Van 1 := by
  have hf := h.add_free (Stock.free ok hne bid (fun _ => le_rfl)) hy
  rw [zero_add,map_neg] at hf
  rw [sub_eq_add_neg]
  refine hf.lower hb (mark x p) rfl (insert x (insert y leaves)) (Set.subset_univ _) 2
    ?_ hx ?_ ?_ 1 (by decide)
  · rw [Finset.card_insert_of_notMem hf.fresh, Finset.card_insert_of_notMem hy]; omega
  · intro i _ hi
    have ni : i ≠ x := by rintro rfl; exact hf.fresh hi
    simp [icicle,headroom,Bed.w,Finsupp.single_eq_of_ne ni]
  · intro i hi nx ni
    exact False.elim (ni ((Finset.mem_insert.mp hi).resolve_left nx))

end

theorem Hearth.ice {p : ℕ} {W : Warp R (Twist P S)} {t : Bed P S ℝ} {a : Roads S}
    [Fabric.ForestTheorem] {U : Finset ℕ} (h : Hearth p W t a U)
    {x y} (hne : x ≠ y) {s u} (hs : 0 ≤ s)
    (bid : Bid t false Set.univ x y (-s) u (icicle t y)) :
    ∃ C : ℝ, ∀ q, t.pole q ≤ C → ∀ m,
      Injective (((W.F m).cut ∅ (seam x y s) (mark x q)).H 1) := by
  refine ⟨-(u + t.rug x) - t.b x, fun q hq m => ?_⟩
  apply cut_inj ((W.F m).monic_empty (seam_nonneg hs))
  have ft : Forest a (∅ : Set (Twist P S)) := (LoomTree.nil x).forest
  apply (h.slot_flat ft _).van_of_one 1 _ m
  refine chill h.loom.bounds h.loom.ok (Stock.nil h.loom.ok) hne (by simp) bid ?_
  change 0 + u ≤ - t.w _ x - _
  rw [zero_add, le_sub_iff_add_le, ← neg_le_neg_iff, neg_neg]
  simpa [Bed.w] using (le_sub_iff_add_le'.mp hq)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
