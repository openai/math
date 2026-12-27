module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Distance
import Mathlib.MeasureTheory.Group.Integral

/-!
# Offsets

A real value on each block gives a simple score (`b.score`).
Adding this to a splitting score shifts that score on each block by the
assigned value; distances for two splitting scores are unchanged, even
when tested on any subset of blocks.

Also `Split.size`, `Split.dist` (sums over projections), and versions
projected to any subset of blocks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open SharedCat P2 _root_.CategoryTheory CategoryTheory
open SimpleScore

attribute [-simp] End.one_def End.mul_def

variable {ι : Type*} [Fintype ι]
variable {C : Type*} [Category* C] [Abelian C] {X : C}
variable (b : Blocks ι (End X))

def score (w : ι → ℝ) : SimpleScore (Subobject X) :=
  .atoms Finset.univ w (fun i ↦ b.sub {i}) b.sup_sub


theorem level_score (w : ι → ℝ) (t) :
    (b.score w).level t = b.sub {i | t ≤ w i} :=
  eq_of_forall_ge_iff fun _ ↦ by rw [score, level_atoms_le_iff, sub_le_iff]; simp

theorem score_mono : Monotone b.score := fun _ _ h t ↦ by
  rw [level_score, level_score]
  exact b.sub_mono (fun i hi ↦ le_trans hi (h i))

@[simp] theorem score_const (c) : b.score (fun _ ↦ c) = .const c := by
  apply SimpleScore.ext
  intro t
  rw [level_score,level_const]
  split <;> rename_i h <;> simp [h]

@[simp] theorem score_zero : b.score 0 = 0 := b.score_const 0

theorem score_shift (w : ι → ℝ) (c) :
    (b.score w).shift c = b.score (fun i ↦ w i + c) := by
  apply SimpleScore.ext
  intro t
  simp [level_score]

theorem score_scale (w : ι → ℝ) {c} (hc : 0 ≤ c) :
    (b.score w).scale c = b.score (fun i ↦ c * w i) := by
  obtain hc | rfl := hc.lt_or_eq
  · apply SimpleScore.ext
    intro t
    rw [level_scale _ hc,level_score,level_score]
    simp [div_le_iff₀' hc]
  · simp; rfl


def Splits (f : SimpleScore (Subobject X)) : Prop := ∀ t, b.Split (f.level t)

theorem splits_score (w) : b.Splits (b.score w) := fun _ ↦ by
  rw [level_score]
  exact b.split_sub _

theorem splits_const (c) : b.Splits (.const c) := b.score_const c ▸ b.splits_score _

variable {b} {f g : SimpleScore (Subobject X)}

theorem Splits.add (hf : b.Splits f) (hg : b.Splits g) : b.Splits (f+g) := by
  intro t i
  rw [Subobject.mapsTo_iff_le_pull, level_add_le_iff]
  intro u v huv
  exact Subobject.push_le_iff_le_pull.mp
    ((((hf u).inf (hg v)) i).push_le.trans (inf_le_level_add huv))

/-- To recover the offset score, shift each component separately. -/
theorem Splits.push_p_add_score (hf : b.Splits f) (w : ι → ℝ) (t) (i) :
    ((f + b.score w).level t).push (b.p i).coeHom =
      (f.level (t - w i)).push (b.p i).coeHom := by
  apply le_antisymm
  · rw [Subobject.push_le_iff_le_pull, level_add_le_iff]
    intro u v huv
    classical
    rw [← Subobject.push_le_iff_le_pull, (hf u).push_p_inf (b.splits_score w v),
      level_score, push_p_sub]
    split
    · rename_i h
      change v ≤ w i at h
      exact inf_le_left.trans (Subobject.push_mono _ (f.antitone (by linarith)))
    · simp
  · rw [((hf.add (b.splits_score _)) _).push_p]
    rw [(hf _).push_p]
    refine le_inf ?_ inf_le_right
    apply le_trans _ (inf_le_level_add (show t ≤ t - w i + w i by simp))
    rw [level_score]
    exact inf_le_inf le_rfl (b.sub_mono (Set.singleton_subset_iff.mpr (by simp)))

theorem Splits.level_add_score (hf : b.Splits f) (w : ι → ℝ) (t) :
    (f + b.score w).level t =
      Finset.univ.sup (fun i ↦ (f.level (t - w i)).push (b.p i).coeHom) := by
  conv_lhs => rw [← ((hf.add (b.splits_score w)) t).sup_push]
  simp_rw [hf.push_p_add_score]

theorem Splits.add_score_add (hf : b.Splits f) (w v : ι → ℝ) :
    f + b.score w + b.score v = f + b.score (w+v) := by
  have hw := hf.add (b.splits_score w)
  apply SimpleScore.ext
  intro t
  refine ((hw.add (b.splits_score v)) t).ext ((hf.add (b.splits_score _)) _) ?_
  intro i
  rw [hw.push_p_add_score,hf.push_p_add_score,hf.push_p_add_score,Pi.add_apply,add_comm,
    ← sub_add_eq_sub_sub]

theorem Splits.add_score_neg (hf : b.Splits f) (w) : f + b.score w + b.score (-w) = f := by
  rw [hf.add_score_add, add_neg_cancel, score_zero, add_zero]

variable (b)

theorem score_add (w v) : b.score (w+v) = b.score w + b.score v := by
  have h0 : b.Splits 0 := b.splits_const _
  simpa using (h0.add_score_add w v).symm

variable {b} {U V : Subobject X}

variable [MetricSpace (Subobject X)] [LengthLattice (Subobject X)]

/-- Size after selecting blocks is sum of sizes after projecting onto each. -/
theorem Split.size_sel_finset (h : b.Split U) (s : Finset ι) :
    size (U.push (b.sel s).coeHom) = ∑ i ∈ s, size (U.push (b.p i).coeHom) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let A := U.push (b.p i).coeHom
    let B := U.push (b.sel s).coeHom
    have d : Disjoint ({i} : Set ι) (s : Set ι) := by simpa
    have d' : Disjoint A B :=
      (b.sub_disjoint d).mono (b.push_p_le_sub _) (b.push_sel_le_sub _)
    have e : U.push (b.sel (↑(insert i s) : Set ι)).coeHom = A ⊔ B := by
      apply (h.push_sel_split _).ext ((b.split_push_p i).sup (h.push_sel_split s))
      intro j
      rw [Subobject.push_sup, ← sel_singleton b i]
      simp_rw [push_p_push_sel]
      by_cases e : j = i
      · subst j; simp [hi]
      · simp [e]
    rw [e, Finset.sum_insert hi, ← ih]
    simpa only [d'.eq_bot, size_bot, zero_add] using size_inf_add_size_sup A B

theorem Split.size_sel (h : b.Split U) (s : Set ι) [Fintype s] :
    size (U.push (b.sel s).coeHom) = ∑ i ∈ s.toFinset, size (U.push (b.p i).coeHom) := by
  simpa only [Set.coe_toFinset] using h.size_sel_finset s.toFinset

theorem Split.size (h : b.Split U) :
    size U = ∑ i, size (U.push (b.p i).coeHom) := by
  simpa using h.size_sel_finset Finset.univ

omit [MetricSpace (Subobject X)] [LengthLattice (Subobject X)] in
theorem Split.push_sel_inf (h : b.Split U) (k : b.Split V) (s) :
    (U ⊓ V).push (b.sel s).coeHom =
      U.push (b.sel s).coeHom ⊓ V.push (b.sel s).coeHom := by
  rw [h.push_sel, k.push_sel, (h.inf k).push_sel, inf_inf_inf_comm U _ V, inf_idem]

theorem Split.dist_sel (h : b.Split U) (k : b.Split V) (s : Set ι) [Fintype s] :
    dist (U.push (b.sel s).coeHom) (V.push (b.sel s).coeHom) =
      ∑ i ∈ s.toFinset, dist (U.push (b.p i).coeHom) (V.push (b.p i).coeHom) := by
  simp_rw [LengthLattice.dist_eq, ← Subobject.push_sup]
  rw [← h.push_sel_inf k,(h.inf k).size_sel,(h.sup k).size_sel]
  simp_rw [h.push_p_inf k, Finset.sum_sub_distrib]

theorem Split.dist (h : b.Split U) (k : b.Split V) :
    dist U V = ∑ i, dist (U.push (b.p i).coeHom) (V.push (b.p i).coeHom) := by
  simpa using h.dist_sel k Set.univ

open MeasureTheory

omit [LengthLattice (Subobject X)] in
private theorem integrable_push (f g : SimpleScore (Subobject X)) (p : X ⟶ X) :
    Integrable (fun t ↦ dist ((f.level t).push p) ((g.level t).push p)) :=
  (f.prod g).integrable_level (fun u ↦ dist (u.1.push p) (u.2.push p)) (dist_self _) (dist_self _)

theorem Splits.d₁_sel (hf : b.Splits f) (hg : b.Splits g) (s : Set ι) [Fintype s] :
    (∫ t, dist ((f.level t).push (b.sel s).coeHom) ((g.level t).push (b.sel s).coeHom)) =
      ∑ i ∈ s.toFinset,
        ∫ t, dist ((f.level t).push (b.p i).coeHom) ((g.level t).push (b.p i).coeHom) := by
  simp_rw [fun t ↦ (hf t).dist_sel (hg t) s]
  exact integral_finsetSum _ fun _ _ ↦ integrable_push ..

theorem Splits.d₁_add_score_sel (hf : b.Splits f) (hg : b.Splits g) (w) (s) :
    (∫ t, dist (((f+b.score w).level t).push (b.sel s).coeHom)
        (((g+b.score w).level t).push (b.sel s).coeHom)) =
      ∫ t, dist ((f.level t).push (b.sel s).coeHom) ((g.level t).push (b.sel s).coeHom) := by
  classical
  rw [(hf.add (b.splits_score _)).d₁_sel (hg.add (b.splits_score _)), hf.d₁_sel hg]
  simp_rw [hf.push_p_add_score,hg.push_p_add_score]
  exact Finset.sum_congr rfl fun i _ ↦ integral_sub_right_eq_self
    (fun t ↦ dist ((f.level t).push _) ((g.level t).push _)) _

theorem Splits.d₁ (hf : b.Splits f) (hg : b.Splits g) :
    f.d₁ g = ∑ i, ∫ t, dist ((f.level t).push (b.p i).coeHom) ((g.level t).push (b.p i).coeHom) := by
  simpa [SimpleScore.d₁] using hf.d₁_sel hg Set.univ

theorem Splits.d₁_add_score (hf : b.Splits f) (hg : b.Splits g) (w) :
    (f+b.score w).d₁ (g+b.score w) = f.d₁ g := by
  simpa [SimpleScore.d₁] using hf.d₁_add_score_sel hg w Set.univ

theorem Splits.d₁_both (hf : b.Splits f) (hg : b.Splits g) (s) :
    f.d₁ g =
      (∫ t, dist ((f.level t).push (b.sel s).coeHom) ((g.level t).push (b.sel s).coeHom)) +
      (∫ t, dist ((f.level t).push (b.sel sᶜ).coeHom) ((g.level t).push (b.sel sᶜ).coeHom)) := by
  classical
  rw [hf.d₁ hg, hf.d₁_sel hg, hf.d₁_sel hg, Set.toFinset_compl, Finset.sum_add_sum_compl]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks
