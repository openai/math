module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Reach
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Pool

/-!
# Splitting by colors, and more generally by disjoint profiles

We formulate local splitting as well: for disjoint requests which remain
apart in orbit space, even on every window the duals of the restrictions
present the slot as a direct sum. Works for all widths (even variable width
and offset, decreasing in dual direction as with other shuttles).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed Price
open scoped Ac

set_option autoImplicit false

namespace Yoke

open ArithmeticGeometry.Langlands

variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
  {W : o.Width}
local notation "K" => T.K n

variable {I : Type} [Fintype I] (c : I → Chart (T.K n)) (d : Chart (T.K n))

/-- Dual arrow for splitting, assembled from the shuttles. -/
def crease : Mor (y.train c) (y.slot d) :=
  bipro.desc fun i => y.shuttle (c i) d 0

theorem incl_crease (i : I) :
    bipro.incl (fun i => y.slot (c i)) i ≫ₐ y.crease c d = y.shuttle (c i) d 0 :=
  bipro.incl_desc _ i

variable {c d}
variable (hw : ∀ i, d.w ≤ (c i).w) (ha : ∀ i, d.a ≤ (c i).a)
variable (he : (Finset.univ.sup fun i => (c i).p.f) = d.p.f)

private lemma lengths (hd : Pairwise fun i j => Disjoint (c i).p.f (c j).p.f)
    (he : (Finset.univ.sup fun i => (c i).p.f) = d.p.f) :
    y.L.spanLen (y.train c) = y.L.spanLen (y.slot d) := by
  rw [y.train_length, y.slot_size, ← mass_hull _ hd, he]

include hw ha he

lemma crease_move (i : I) : Move (c i) d 0 :=
  ⟨.zero (hw i),
    (Finset.le_sup (f := fun i => (c i).p.f) (Finset.mem_univ i)).trans_eq he,
    ha i⟩

private lemma epic (r : Seat K) (hm : d.p.f.mass ≤ W.w)
    (hs : (Finset.univ.sup fun i => (y.coord r (c i) W).range) =
      (y.coord r d W).range) :
    ((y.see r).map (y.crease c d)).Epic := by
  apply Mor.epic_iff_range.mpr
  apply (y.coord_monic r hm).push_injective
  rw [Mor.push_top, ← Mor.range_seq]
  apply le_antisymm (Mor.range_seq_le ..)
  rw [← hs]
  refine Finset.sup_le (fun i _ => ?_)
  -- Each component factors through the crease by the coordinate square.
  have eq := y.coord_step r (crease_move hw ha he i) (W := W) (V := W) (.zero le_rfl)
  rw [y.rod_id, AF.map_aid, Mor.seq_aid] at eq
  erw [eq, ← y.incl_crease, AF.map_seq, Mor.seq_assoc]
  exact Mor.range_seq_le ..

/-- Splitting into disjoint profiles gives an isogeny. -/
theorem crease_generic
    (hd : Pairwise fun i j => Disjoint (c i).p.f (c j).p.f) :
    (y.L.gen.map (y.crease c d)).IsIso := by
  obtain ⟨W, hm⟩ := higher o d.p.f.mass
  refine AR.iso_span_epic (y.lengths hd he) (y.epic hw ha he .gen hm ?_)
  change (Finset.univ.sup fun i => (y.sea (c i) W).range) = (y.sea d W).range
  simp only [sea_range, cut]
  rw [y.hull_cut W _ (fun i => (c i).p.step), he]

/-- If also apart orbitally, the splitting map is an iso on windows. -/
theorem crease_local [BoxBranchAPI] (v : FinPlace K)
    (hd : Pairwise fun i j => Away v (c i).p.f (c j).p.f) (a b : ℝ) :
    ((y.L.winAt v a b).map (y.crease c d)).IsIso := by
  have h := y.lengths (disjoint_of_away hd) he
  apply AR.iso_span_epic (y.L.span_eq_win h v a b)
  rcases le_total b a with h'|h'
  · exact y.epic_empty v h' _
  obtain ⟨W, hm⟩ := higher o d.p.f.mass
  apply y.epic hw ha he (.seg v a b h') hm
  change (Finset.univ.sup fun i => (y.pool v h' (c i) W).range) =
    (y.pool v h' d W).range
  rw [y.pool_strip v h' hm]
  simp only [pool_range, cut]
  rw [y.span v hd _ h', he]
  rwa [he]

omit he

/-- Color splitting: pieces of a partition give an isogeny, locally an
isomorphism wherever they are distinguished by unramified components
(for bands no longer than one period). -/
theorem split_colors [BoxBranchAPI] {x z t : ℝ}
    {B : Set (T.K n).G} {A : I → Set (T.K n).G}
    (big : d.p.f = .colored x z B t)
    (part : ∀ i, (c i).p.f = .colored x z (A i) t)
    (cover : (⋃ i, A i) = B)
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    (∀ i, Move (c i) d 0) ∧
    (y.L.gen.map (y.crease c d)).IsIso ∧
    ∀ v : FinPlace K, z - x ≤ logPrime v.p →
      (Pairwise fun i j => RowsApart v (A i) (A j)) →
      ∀ a b : ℝ, ((y.L.winAt v a b).map (y.crease c d)).IsIso := by
  have he : (Finset.univ.sup fun i => (c i).p.f) = d.p.f := by
    simp only [part, big]
    exact colored_union x z cover t
  refine ⟨crease_move hw ha he, y.crease_generic hw ha he ?_,
    fun v h hr => y.crease_local hw ha he v ?_⟩
  · intro i j hij
    rw [part, part]
    intro f h₁ h₂ p
    change f p ≤ 0
    by_contra! hn
    exact Set.disjoint_left.mp (hd hij)
      (colored_mem (hn.trans_le (h₁ p)).ne').2
      (colored_mem (hn.trans_le (h₂ p)).ne').2
  · intro i j hij
    rw [part, part]
    exact (hr hij).away h t t

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
