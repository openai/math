module

import Mathlib.Data.Fintype.BigOperators

public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Extent
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Factor and diagonal bounds

Compare one block matrix at two places.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {ι : Type} [fin : Fintype ι] {X Y : ι → R.C}


private theorem fold (P : R.C → ℝ → Prop) (iso : ∀ {X Y r}, IsoA X Y → P X r → P Y r)
    (zero : P 0 0)
    (both : ∀ {X Y r s}, P X r → P Y s → P (bip X Y) (r+s))
    (r : ι → ℝ) (h : ∀ i, P (X i) (r i)) : P (bipro X) (∑ i, r i) := by
  revert X r
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ {X : ι → R.C} (r : ι → ℝ), (∀ i, P (X i) (r i)) → P (bipro X) (∑ i, r i))
    ?_ ?_ ?_ _
  · intro α β _ e ih X r h
    let := Fintype.ofEquiv _ e.symm
    rw [← Equiv.sum_comp e]
    exact iso (bipro.reindex X e) (ih _ fun i => h (e i))
  · intro X r h; rw [Fintype.sum_empty]; exact iso (BiproData.empty X).iso zero
  · intro α _ ih X r h
    rw [Fintype.sum_option]
    exact iso (BiproData.option X (biproData _)).iso (both (h none) (ih _ fun i => h (some i)))

theorem deg_bipro (X : ι → R.C) : R.deg (bipro X) = ∑ i, R.deg (X i) :=
  fold (fun X r => R.deg X = r) (fun e => (R.deg_iso e).symm.trans) R.deg_zero
    (fun h k => (R.deg_bip ..).trans (congr($(h)+$(k)))) _ fun _ => rfl

theorem bundle_bipro (h : ∀ i, IsBundle (X i)) : IsBundle (bipro X) :=
  fold (fun X _ => IsBundle X) (fun e _ => IsBundle.of_iso e.symm)
    (by infer_instance) (fun _ _ => by infer_instance) (fun _ => 0) h


theorem neutral_bipro (h : ∀ i, R.NeutralObj (X i)) : R.NeutralObj (bipro X) :=
  fold (fun X _ => R.NeutralObj X) (fun e h => h.of_iso e.symm)
    (.zero R) .bip (fun _ => 0) h

theorem generated_bipro (h : ∀ i, Generated (X i)) : Generated (bipro X) := by
  choose Z hz f hf using fun i => h i
  exact ⟨_, neutral_bipro hz, bipro.map f, (bipro.epic_map_iff _).mpr hf⟩

theorem deg_bipro_range (f : ∀ i, Mor (X i) (Y i)) :
    R.deg (bipro.map f).range.obj = ∑ i, R.deg (f i).range.obj := by
  let g := bipro.map (fun i => (f i).factor)
  let h := bipro.map (fun i => (f i).range.incl)
  have e : bipro.map f = g ≫ₐ h := by simp [g,h,bipro.map_seq_map]
  have hg : g.Epic := (bipro.epic_map_iff _).mpr (fun i => (f i).factor_epic)
  have hh : h.Monic := (bipro.monic_map_iff _).mpr (fun i => Sb.incl_monic _)
  rw [e,hg.range_seq,← deg_bipro]
  exact R.deg_iso (h.range.incl_monic.iso hh h.range.range_incl)


private theorem deg_range_comp {A B C : R.C} (f : Mor A B) {g : Mor B C} (h : g.Monic) :
    R.deg f.range.obj = R.deg (f ≫ₐ g).range.obj :=
  R.deg_iso ((f.range.incl_monic.seq h).iso (Sb.incl_monic _) (by
    rw [Sb.range_incl,← f.factor_epic.range_seq,← Mor.seq_assoc,Mor.factor_incl]))

variable (v : R.Place) (s : ℝ) (a : ∀ j i, Mor (X i) (Y j))

theorem extent_matrix :
    extent v s (bipro.matrix a) =
    R.deg (bipro.matrix (fun j i => (v.reduce (-s) 0).map (a j i))).range.obj := by
  let F := v.reduce (-s) 0
  rw [extent, deg_range_comp _ (F.biproIso Y).hom_monic,
    F.biproIso_matrix, (F.biproIso X).hom_epic.range_seq]

theorem extent_matrix_diag
    (h : ∀ j i, j ≠ i → (v.reduce (-s) 0).map (a j i) = 0) :
    extent v s (bipro.matrix a) = ∑ i, extent v s (a i i) := by
  rw [extent_matrix]
  unfold extent
  rw [← deg_bipro_range]
  congr 3
  refine bipro.ext fun j i => ?_
  rw [bipro.entry_matrix]
  rcases eq_or_ne j i with rfl | ne
  · rw [bipro.entry_map]
  rw [h j i ne,bipro.entry_map_ne _ ne]


private theorem via {A B C : R.C} [IsTorsion B] (f : Mor A B) (g : Mor B C) :
    R.deg (f ≫ₐ g).range.obj ≤ R.deg B := by
  let i := f.range.incl ≫ₐ g
  have e : f ≫ₐ g = f.factor ≫ₐ i := by rw [show i = f.range.incl ≫ₐ g from rfl,← Mor.seq_assoc,Mor.factor_incl]
  rw [e,f.factor_epic.range_seq,R.deg_exact f.range.short,R.deg_exact i.short_factor]
  exact (le_add_of_nonneg_left (R.deg_nonneg _)).trans (le_add_of_nonneg_right (R.deg_nonneg _))

theorem extent_matrix_via {Z : R.C} [IsTorsion Z]
    (lo : ∀ i, Mor (v.reduce (-s) 0 (X i)) Z)
    (hi : ∀ j, Mor Z (v.reduce (-s) 0 (Y j)))
    (fact : ∀ j i, (v.reduce (-s) 0).map (a j i) = lo i ≫ₐ hi j) :
    extent v s (bipro.matrix a) ≤ R.deg Z := by
  have e : bipro.matrix (fun j i => (v.reduce (-s) 0).map (a j i)) =
      bipro.desc lo ≫ₐ bipro.lift hi :=
    bipro.ext fun j i => by rw [bipro.entry_matrix,fact,bipro.entry]; simp
  rw [extent_matrix,e]
  exact via _ _


variable {s}

/-- One matrix, one diagonal bound and one off-site bound. -/
theorem blocks (hx : ∀ i, Generated (X i)) (hy : ∀ j, Generated (Y j))
    (hb : ∀ j, IsBundle (Y j))
    (hs : 0 ≤ s)
    (diag : ∀ j i, j ≠ i → (v.reduce (-s) 0).map (a j i) = 0)
    (u : R.Place) {d : ℝ} (hd : 0 ≤ d) {Z : R.C} [IsTorsion Z]
    (lo : ∀ i, Mor (u.reduce (-d) 0 (X i)) Z)
    (hi : ∀ j, Mor Z (u.reduce (-d) 0 (Y j)))
    (fact : ∀ j i, (u.reduce (-d) 0).map (a j i) = lo i ≫ₐ hi j) :
    u.weight * d * (∑ i, extent v s (a i i)) ≤
    v.weight * s * (R.deg Z + ∑ j, R.deg (Y j)) := by
  let f := bipro.matrix a
  let := bundle_bipro hb
  rw [← extent_matrix_diag v s a diag, ← deg_bipro]
  refine (mul_le_mul_of_nonneg_left (extent_le v hs f) (mul_nonneg u.weight_pos.le hd)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg v.weight_pos.le hs)
  calc
    _ ≤ extent u d f + (R.deg (bipro Y) - R.deg f.range.obj) :=
      sub_le_iff_le_add'.mp (deficit_le u hd f (generated_bipro hy))
    _ ≤ _ := add_le_add (extent_matrix_via u d a lo hi fact)
      (sub_le_self _ ((generated_bipro hx).range f).nonneg)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
