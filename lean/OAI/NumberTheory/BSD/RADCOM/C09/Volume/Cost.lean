module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Basic
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# Actual widths and profile costs
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Filter
open scoped Topology Classical

variable {ι κ : Type} {G : QGroup} {a : ℕ}

namespace Edges

lemma rev_flip (E : Edges ι (Profile G)) (i j : ι) : (E i j).rev = E j i := E.flip i j

lemma cost_eq [Fintype ι] (B : Edges ι (Profile G)) (i : ι) :
    B.cost i = ∑ j, (B j i).mass := finsum_eq_sum_of_fintype _

lemma cost_eq_comass [Fintype ι] (B : Edges ι (Profile G)) (i : ι) :
    B.cost i = ∑ j, (B i j).comass := by
  simp only [cost_eq, ← Profile.mass_rev, rev_flip]

@[simp] lemma cost_zero : (0 : Edges ι (Profile G)).cost = 0 := by
  funext; simp [cost]

lemma cost_nonneg [Finite ι] (B : Edges ι (Profile G)) (i : ι) : 0 ≤ B.cost i := by
  let := Fintype.ofFinite ι
  exact cost_eq B i ▸ Finset.sum_nonneg (fun _ _ => Profile.mass_nonneg _)

@[simp] lemma cost_add [Finite ι] (B B' : Edges ι (Profile G)) :
    (B+B').cost = B.cost + B'.cost := by
  let := Fintype.ofFinite ι
  funext
  simp [cost_eq, Finset.sum_add_distrib]

lemma cost_reindex [Finite ι] [Finite κ] (B : Edges ι (Profile G)) (f : κ ≃ ι) :
    (B.submatrix f).cost = B.cost ∘ f := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  funext i
  simp only [Function.comp_apply, cost_eq]
  exact f.sum_comp fun j => (B j (f i)).mass

lemma cost_erase [Finite ι] (B : Edges ι (Profile G)) (x : ι) (i : {j // j ≠ x}) :
    (B.erase x).cost i = B.cost i - (B x i).mass := by
  classical
  let := Fintype.ofFinite ι
  rw [eq_sub_iff_add_eq, cost_eq, cost_eq]
  exact sum_verase x (fun j => (B j i).mass)

lemma cost_block_inl [Finite ι] [Fintype κ] (B : Edges ι (Profile G)) (C : Edges κ (Profile G))
    (g : ι → κ → Profile G) (i : ι) :
    (B.block C g).cost (.inl i) = B.cost i + ∑ j, (g i j).comass := by
  let := Fintype.ofFinite ι
  simp [cost_eq, Fintype.sum_sum_type]

lemma cost_block_inr [Fintype ι] [Finite κ] (B : Edges ι (Profile G)) (C : Edges κ (Profile G))
    (g : ι → κ → Profile G) (j : κ) :
    (B.block C g).cost (.inr j) = C.cost j + ∑ i, (g i j).mass := by
  let := Fintype.ofFinite κ
  simp [cost_eq, Fintype.sum_sum_type, add_comm]

@[simp] lemma cost_aug_inl [Finite ι] (B : Edges ι (Profile G)) (p : ι → Profile G) (i : ι) :
    (B.aug p).cost (.inl i) = B.cost i + (p i).comass := by
  simp [aug, cost_block_inl]

lemma cost_aug_inr [Fintype ι] (B : Edges ι (Profile G)) (p : ι → Profile G) (u : Unit) :
    (B.aug p).cost (.inr u) = ∑ i, (p i).mass := by
  simp [aug, cost_block_inr]

lemma cost_single [Finite ι] {i j : ι} (h : i ≠ j) (p : Profile G) :
    (single i j p).cost = atOne i p.comass + atOne j p.mass := by
  classical
  let := Fintype.ofFinite ι
  funext a
  by_cases h₁ : a = i
  · subst a
    rw [Pi.add_apply, atOne_self, atOne_other h, add_zero, cost_eq,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [h]
    · intro x _ h'
      simp [single_apply, h, h']
  by_cases h₂ : a = j
  · subst a
    rw [Pi.add_apply, atOne_self, atOne_other h₁, zero_add, cost_eq,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [h]
    · intro x _ h'
      simp [single_apply, h, h', h₁]
  simp [cost_eq, single_apply, h, h₁, h₂]

lemma cost_mono [Finite ι] {E F : Edges ι (Profile G)} (h : ∀ i j, E i j ≤ F i j) :
    E.cost ≤ F.cost := by
  let := Fintype.ofFinite ι
  intro i
  rw [cost_eq, cost_eq]
  exact Finset.sum_le_sum fun j _ => Profile.mass_mono (h j i)

lemma cost_block_zero [Finite ι] [Finite κ] (E : Edges ι (Profile G)) (F : Edges κ (Profile G)) :
    (E.block F 0).cost = Sum.elim E.cost F.cost := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  funext i
  cases i <;> simp [cost_block_inl, cost_block_inr]

lemma cost_aug [Fintype ι] (E : Edges ι (Profile G)) (p : ι → Profile G) :
    (E.aug p).cost = vaug (E.cost + fun i => (p i).comass) (∑ i, (p i).mass) := by
  funext i
  cases i <;> simp [cost_aug_inr]

lemma tendsto_cost [Finite ι] {α : Type*} {l : Filter α}
    {E : α → Edges ι (Profile G)} {F : Edges ι (Profile G)}
    (h : ∀ i j, Tendsto (fun n => E n i j) l (𝓝 (F i j))) :
    Tendsto (fun n => (E n).cost) l (𝓝 F.cost) := by
  let := Fintype.ofFinite ι
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp_rw [cost_eq]
  exact tendsto_finsetSum _ fun j _ => Profile.continuous_mass.continuousAt.tendsto.comp (h j i)

@[simp] lemma lsc_zero : (0 : Edges ι (Profile G)).Lsc := fun _ _ => Profile.lsc_zero

lemma Lsc.add {E F : Edges ι (Profile G)} (h : E.Lsc) (g : F.Lsc) : (E+F).Lsc :=
  fun i j => (h i j).add (g i j)

lemma Lsc.block {E : Edges ι (Profile G)} {F : Edges κ (Profile G)}
    (h : E.Lsc) (g : F.Lsc) {p : ι → κ → Profile G} (hp : ∀ i j, (p i j).Lsc) :
    (E.block F p).Lsc := by
  rintro (i|i) (j|j)
  · exact h _ _
  · exact hp _ _
  · exact (hp j i).rev
  · exact g _ _

lemma Lsc.aug {E : Edges ι (Profile G)} (h : E.Lsc)
    {p : ι → Profile G} (hp : ∀ i, (p i).Lsc) : (E.aug p).Lsc :=
  h.block lsc_zero (fun i _ => hp i)

lemma lsc_single (i j : ι) {P : Profile G} (h : P.Lsc) : (single i j P).Lsc := by
  intro x y
  rw [single_apply]
  split_ifs <;> first | exact Profile.lsc_zero | exact h | exact h.rev

end Edges

namespace Sky

variable (S : Sky G a)

@[simp] lemma raw_add_cost [Finite ι] (E : Edges ι (Profile G)) (k : ι → ℝ) :
    S.raw E (k + E.cost) = S.vol E k := by rw [raw, add_sub_cancel_right]

lemma raw_aug [Fintype ι] (E : Edges ι (Profile G)) (p : ι → Profile G) (w : ι → ℝ) (W : ℝ) :
    S.raw (E.aug p) (vaug w W) =
      S.vol (E.aug p) (vaug (w - E.cost - fun i => (p i).comass) (W - ∑ i, (p i).mass)) := by
  rw [raw, Edges.cost_aug, ← vaug_sub, sub_add_eq_sub_sub]

lemma raw_erase [Finite ι] (E : Edges ι (Profile G)) (w : ι → ℝ) (i : ι) :
    S.raw (E.erase i) (verase w i - fun j : {j // j ≠ i} => (E i j).mass) =
      S.vol (E.erase i) (verase (w - E.cost) i) := by
  unfold raw
  congr 1
  funext j
  simp only [Pi.sub_apply, verase_apply, Edges.cost_erase]
  abel

variable [S.Basic] [Finite ι] [Finite κ] {E : Edges ι (Profile G)}

lemma raw_vanish (h : E.Lsc) {w : ι → ℝ} {i : ι} (hw : w i ≤ E.cost i) :
    S.raw E w = 0 := S.vol_vanish h (i := i) (sub_nonpos.mpr hw)

lemma raw_reindex (h : E.Lsc) (f : κ ≃ ι) (w : ι → ℝ) :
    S.raw (E.submatrix f) (w ∘ f) = S.raw E w := by
  unfold raw
  rw [Edges.cost_reindex]
  exact Basic.reindex h f (w - E.cost)

lemma raw_mono (h : E.Lsc) : Monotone (S.raw E) := by
  intro _ _ hw
  exact (S.widthFn_vol h).mono (sub_le_sub_right hw _)

lemma widthFn_raw (h : E.Lsc) : WidthFn (S.raw E) where
  vanish hw := S.raw_vanish h (hw.trans (E.cost_nonneg _))
  secant w i s hs := by
    unfold raw
    rw [add_sub_right_comm]
    have z := (S.widthFn_vol h).secant (w-E.cost) i hs
    refine ⟨z.1, z.2.trans (mul_le_mul_of_nonneg_left (budget_mono ?_) hs)⟩
    exact fun j => sub_le_self _ (E.cost_nonneg j)

open MeasureTheory

lemma integrable_raw (h : E.Lsc) (w : ι → ℝ) (i : ι)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    Integrable (fun x => S.raw E (w + atOne i x)) μ := by
  have hc : Continuous (fun x => S.raw E (w + atOne i x)) :=
    (S.continuous_raw h).comp (continuous_const.add (continuous_atOne _))
  refine ((integrable_const (S.raw E w)).add
    (hμ.abs.mul_const (budget (verase w i)))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (S.raw_nonneg _ _)]
  have z := (S.widthFn_raw h).secant_abs w i x 0
  rw [atOne_zero, add_zero, sub_zero] at z
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans z)

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
