module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Prefix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-!
# Comparing readings on the two sides

Clipped energy and pairing stability. Copy readings from opposite sides
to their edges; the integrated level gaps are small by erasure/dimension.
Readings with one-way lists on these edges have pairing near output variance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy

open Obs P2 SharedCat MeasureTheory
open scoped BigOperators

section
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {h : ℝ}

lemma inner_gap {f g f' g' : Score L}
    (hf : Box h f) (hg : Box h g) (hf' : Box h f') (hg' : Box h g') :
    |f.inner g - f'.inner g'| ≤ h * (f.d₁ f' + g.d₁ g') := by
  apply (abs_sub_le _ (f'.inner g) _).trans
  rw [mul_add]
  refine add_le_add (Score.abs_inner_sub_le_d₁ hf.l2 hf'.l2 hg.lo hg.hi) ?_
  rw [Score.inner_comm f', Score.inner_comm f']
  exact Score.abs_inner_sub_le_d₁ hg.l2 hg'.l2 hf'.lo hf'.hi

variable {I : Type*} [Fintype I] [Nonempty I] (E F : Ensemble L I h)

private lemma energy_step {δ : ℝ} (hd : ∀ i, (E.f i).d₁ (F.f i) ≤ δ) :
    E.energy - F.energy ≤ 2 * h * δ := by
  have g : E.cross E.mean - F.cross E.mean ≤ h * δ := by
    rw [Ensemble.cross, Ensemble.cross, ← Finset.expect_sub_distrib]
    refine Finset.expect_le Finset.univ_nonempty fun i _ => ?_
    apply (le_abs_self _).trans
    exact (Score.abs_inner_sub_le_d₁ (E.box i).l2 (F.box i).l2 E.mean_box.lo E.mean_box.hi).trans
      (mul_le_mul_of_nonneg_left (hd i) E.nonneg)
  rw [E.energy_sq, F.energy_sq]
  linarith only [g, F.maximal E.mean_l2, E.cross_mean, F.cross_mean]

theorem energy_gap {δ : ℝ} (hd : ∀ i, (E.f i).d₁ (F.f i) ≤ δ) :
    |E.energy - F.energy| ≤ 2 * h * δ :=
  abs_sub_le_iff.mpr ⟨energy_step E F hd, energy_step F E fun i =>
    (Score.d₁_comm ..).trans_le (hd i)⟩

end

/-- Uniform pairing error for testing between opposite sides.
a is normalized log list size. -/
def pairError (V δ h a : ℝ) :=
  25 * h ^ 2 * δ + 2 * (loss V a + tail V h) + 2 * δ * V

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    {α β : Type} {q d : ℕ} {n V h δ : ℝ}

namespace Session
variable (R : Session X α β q n V)

section
variable {I : Type} [Fintype I]

/-- Change kernel per block. Compare integrated levels by intersecting
the block comparisons. -/
theorem change_kernel (hh : 0 ≤ h) {K K' : I → X} (hk : K ≤ K') (o) :
    (R.read h K o).d₁ (R.read h K' o) ≤
      2 * h * ∑ i, (codim (K i) - codim (K' i)) := by
  let d := ∑ i, (codim (K i) - codim (K' i))
  have b := R.box hh K o
  have b' := R.box hh K' o
  calc
    _ ≤ ∫ t, (Set.Ioc (-h) h).indicator (fun _ => d) t := by
      refine integral_mono (Score.integrable_gap b.l2.l1 b'.l2.l1)
        ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))) ?_
      intro t
      dsimp only
      rcases le_or_gt t (-h) with ht | ht
      · rw [Score.level_top_of_le b.lo ht, Score.level_top_of_le b'.lo ht, dist_self,
          Set.indicator_of_notMem (fun e => ht.not_gt e.1)]
      rw [R.levels, R.levels]
      split
      next ht' =>
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc _ _ from ⟨ht, ht'⟩)]
        apply (dist_finset_inf_le ..).trans
        refine Finset.sum_le_sum fun i _ => ?_
        rw [R.toPlane.block_dist_left]
        apply (mul_le_of_le_one_left dist_nonneg
          (sub_le_self 1 (size_nonneg _))).trans
        rw [LengthLattice.dist_eq, inf_eq_left.mpr (hk i), sup_eq_right.mpr (hk i)]
        unfold codim; linarith
      next ht' =>
        rw [dist_self, Set.indicator_of_notMem (fun e => ht' e.2)]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
        (neg_le_self hh), intervalIntegral.integral_const, smul_eq_mul]
      rw [sub_neg_eq_add, ← two_mul]

/-- A list in either direction controls the pairing by that listed
observation's variance. -/
def OneWay (d : ℕ) (v : ℝ) (o p : Obs α) :=
  (o.ListBound p d ∧ R.variance o.fst = v) ∨
    (p.ListBound o d ∧ R.variance p.fst = v)

lemma oneWay_pair {v} {o p} (hw : R.OneWay d v o p) :
    |(R.digit o.fst).inner (R.digit p.fst) - v| ≤ loss V (charge q n d) := by
  rcases hw with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
  · exact R.list_pair hw.fst
  · rw [Score.inner_comm]
    exact R.list_pair hw.fst

lemma output_pair (hh : 0 < h) (K : I → X) (o p : I → Obs α)
    {v} (hw : ∀ i, K i ≠ ⊤ → R.OneWay d v (o i) (p i)) :
    |(R.read h K (fun i => (o i).fst)).inner (R.read h K (fun i => (p i).fst)) -
      (∑ i, codim (K i)) * v| ≤
      3 * h ^ 2 * deficit K + (∑ i, codim (K i)) * (loss V (charge q n d) + tail V h) := by
  refine (abs_sub_le ..).trans (add_le_add (R.mosaic.inner hh.le K
    (fun _ => clip_box _ hh.le) (fun _ => clip_box _ hh.le)) ?_)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (codim_nonneg _)]
  by_cases e : K i = ⊤
  · simp [e, codim_top]
  apply mul_le_mul_of_nonneg_left _ (codim_nonneg _)
  rw [add_comm]
  exact (abs_sub_le ..).trans (add_le_add (R.clip_pair hh _ _) (R.oneWay_pair (hw i e)))

/-- Domain-to-output kernel and mass under control. -/
def Thin (δ : ℝ) (K : I → X) :=
  1 - codim (Finset.univ.inf K) ≤ 2 * δ ∧ ∑ x, codim (K x) ≤ 1 + δ

lemma Thin.error (hX : size (⊤ : X) = 1) {K : I → X} (h : Thin δ K) :
    deficit K ≤ 5 * δ := by
  obtain ⟨lb, mass⟩ := h
  rw [codim, hX] at lb
  unfold deficit
  linarith

lemma Thin.of_bot (hX : size (⊤ : X) = 1) (hδ : 0 ≤ δ) {K : I → X}
    (hk : Finset.univ.inf K = ⊥) (hm : ∑ x, codim (K x) ≤ 1 + δ) : Thin δ K := by
  refine ⟨?_, hm⟩
  rw [hk, codim_bot, hX, sub_self]
  positivity

lemma compare_pair (hh : 0 < h) (hδ : δ < 1 / 2) (K : I → X) (s t : I → Obs α)
    (thin : Thin δ K)
    {f g : Score R.Z} (hf : Box h f) (hg : Box h g)
    (hs : f.d₁ (R.read h K (fun x => (s x).fst)) ≤ 4 * h * δ)
    (ht : g.d₁ (R.read h K (fun x => (t x).fst)) ≤ 6 * h * δ)
    {v} (list : ∀ x, K x ≠ ⊤ → R.OneWay d v (s x) (t x)) :
    |f.inner g - v| ≤ pairError V δ h (charge q n d) := by
  let m := ∑ x, codim (K x)
  have hd := thin.error R.topX
  have ub : m ≤ 1 + δ := thin.2
  have lb := thin.1
  have ml : 1 - 2 * δ ≤ m := by
    have : codim (Finset.univ.inf K) ≤ m := codim_finset_inf_le _ _
    linarith
  have mv : |m - 1| ≤ 2 * δ := abs_le.mpr (by constructor <;> linarith)
  have hv : |v| ≤ V := by
    obtain ⟨x, hx⟩ : ∃ x, K x ≠ ⊤ := by
      by_contra! he
      have : m = 0 := by simp [m, he, codim_top]
      linarith
    rcases list x hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rw [abs_of_nonneg (R.var_pos _)] <;> exact R.var_le _
  rw [pairError, show 25 * h ^ 2 * δ = h * (4 * h * δ + 6 * h * δ) + 3 * h ^ 2 * (5 * δ) by ring]
  refine (abs_sub_le _ (m * v) _).trans (add_le_add ?_ ?_)
  · rw [add_assoc]
    refine (abs_sub_le ..).trans (add_le_add ?_ ((R.output_pair hh K s t list).trans ?_))
    · apply (inner_gap hf hg (R.box hh.le K _) (R.box hh.le K _)).trans
      exact mul_le_mul_of_nonneg_left (add_le_add hs ht) hh.le
    · exact add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
        (mul_le_mul_of_nonneg_right (show m ≤ 2 by linarith)
          (add_nonneg (loss_nonneg _ (charge_nonneg R.n_pos)) (tail_nonneg _ hh.le)))
  · rw [← sub_one_mul, abs_mul]
    exact mul_le_mul mv hv (abs_nonneg _) ((abs_nonneg _).trans mv)

end

/-- The reading on a single block with zero kernel. -/
def solo (h) (p : Obs α) := R.read h (fun _ : Unit => ⊥) (fun _ => p.fst)

lemma solo_exact (hh : 0 < h) (p) :
    R.solo h p = raise R.toPlane (clip h (R.digit p.fst)) :=
  R.mosaic.play_const (by simp) (clip_box _ hh.le)

lemma solo_box (hh : 0 < h) (p) : Box h (R.solo h p) := R.box hh.le _ _

/-! ## Diagram comparisons -/

variable {I J A B : Type} [Fintype A] [Fintype B] {g : Bip I J A B δ}
  (D : Diagram g X)

def source (hh : 0 < h) (o : I × A → Obs α) : Ensemble R.Z I h where
  f i := R.read h (fun a => D.S (i, a)) (fun a => (o (i, a)).fst)
  box _ := R.box hh.le _ _
  nonneg := hh.le

def target (h : ℝ) (j : J) (p : B → Obs α) : Score R.Z :=
  R.read h (fun b => D.T (j, b)) (fun b => (p b).fst)

lemma target_box (hh : 0 < h) (j p) : Box h (R.target D h j p) :=
  R.box hh.le _ _

lemma source_price [Fintype I] (hh : 0 < h) (o t) :
    (R.source D hh o).price t = cost h t (R.arena.bySide h D.S (fun y => (o y).fst)) := by
  unfold Ensemble.price
  congr 1
  exact funext fun i => R.reads hh.le (D.inf_S i) _

def refined (hh : 0 < h) (j : J) (o : I × A → Obs α) : Ensemble R.Z I h where
  f i := R.read h (D.edges i j) (fun x => (o (i,x.1)).fst)
  box _ := R.box hh.le _ _
  nonneg := hh.le

lemma refined_price [Fintype I] (hh : 0 < h) (j : J) (o t) :
    (R.refined D hh j o).price t = R.arena.edgeCost h t D j (fun y => (o y).fst) := by
  unfold Ensemble.price Arena.edgeCost cost
  refine iInf_congr (fun U => ?_)
  unfold objective
  congr 1
  refine Finset.expect_congr rfl (fun i _ => intervalIntegral.integral_congr (fun s hs => ?_))
  rw [Set.uIcc_of_le (neg_le_self hh.le)] at hs
  simp only [refined, R.levels, _root_.ite_eq_left hs.2]
  rfl

lemma thin_edges (i : I) (j : J) : Thin δ (D.edges i j) := by
  constructor
  · rw [← Finset.univ_product_univ, Finset.inf_product_left]
    exact D.inf_E_codim i j
  · rw [Fintype.sum_prod_type]
    exact D.sum_E_le i j

section
variable {ι : Type} (base : DigitCode α ι q) (time : ι → ℕ)

lemma solo_emits (hδ : 0 ≤ δ) {p s} (hp : DigitEncoded base time p s) :
    R.Emits base time δ h s (R.solo h p) :=
  ⟨Unit, inferInstance, fun _ => ⊥, fun _ => p,
    by simpa [deficit, codim_bot, R.topX], fun _ => hp, rfl⟩

lemma refined_emits (hh : 0 < h) (j : J) (o : I × A → Obs α) (i : I) {s}
    (ho : ∀ a, DigitEncoded base time (o (i, a)) s) :
    R.Emits base time (5 * δ) h s ((R.refined D hh j o).f i) :=
  ⟨A × B, inferInstance, _, _, (thin_edges D i j).error R.topX, fun x => ho x.1, rfl⟩

lemma target_emits (hδ : 0 ≤ δ) (j : J) (p : B → Obs α) {s}
    (hp : ∀ b, DigitEncoded base time (p b) s) :
    R.Emits base time (5 * δ) h s (R.target D h j p) :=
  ⟨B, inferInstance, _, p,
    (Thin.of_bot R.topX hδ (D.inf_T j) (D.sum_T_le j)).error R.topX, hp, rfl⟩

end

theorem compatible [Fintype I] [Nonempty I] (hh : 0 < h)
    {J' B' : Type} [Fintype B'] {δ' : ℝ} {g' : Bip I J' A B' δ'}
    (D' : Diagram g' X) (hle : D.S ≤ D'.S) (o) :
    |(R.source D hh o).energy - (R.source D' hh o).energy| ≤ 4 * h ^ 2 * δ := by
  rw [show 4 * h ^ 2 * δ = 2 * h * (2 * h * δ) by ring]
  exact energy_gap _ _ fun i =>
    (R.change_kernel hh.le (fun a => hle (i, a)) _).trans
      (mul_le_mul_of_nonneg_left (D.sum_S_diff D' i) (by positivity))

variable (i : I) (j : J)

local notation "K" => D.edges i j

lemma copy_source (hh : 0 < h) (o) :
    ((R.source D hh o).f i).d₁
      (R.read h K (fun x => (o (i, x.1)).fst)) ≤ 4 * h * δ := by
  let F a := Finset.univ.inf fun b => K (a, b)
  have eq : R.read h K (fun x => (o (i, x.1)).fst) =
      R.read h F (fun a => (o (i, a)).fst) := by
    ext t
    simp only [levels, Arena.reading, F, ← Finset.univ_product_univ, Finset.inf_product_left,
      Plane.block_finset_inf_left]
  rw [eq]
  have step : (fun a => D.S (i, a)) ≤ F := fun _ => Finset.le_inf fun _ _ => D.S_le_E _ _
  apply (R.change_kernel hh.le step _).trans
  exact (mul_le_mul_of_nonneg_left (D.sum_erasure i j) (by positivity)).trans_eq (by ring)

theorem refine_energy [Fintype I] [Nonempty I] (hh : 0 < h) (o) :
    |(R.source D hh o).energy - (R.refined D hh j o).energy| ≤ 8 * h ^ 2 * δ :=
  (energy_gap _ _ (fun i => R.copy_source D i j hh o)).trans_eq (by ring)

lemma copy_target (hh : 0 < h) (p) :
    (R.target D h j p).d₁
      (R.read h K (fun x => (p x.2).fst)) ≤ 6 * h * δ := by
  let F b := Finset.univ.inf fun a => K (a, b)
  have eq : R.read h K (fun x => (p x.2).fst) =
      R.read h F (fun b => (p b).fst) := by
    ext t
    simp only [levels, Arena.reading, F, ← Finset.univ_product_univ, Finset.inf_product_right,
      Plane.block_finset_inf_left]
  rw [eq]
  have step : (fun b => D.T (j, b)) ≤ F := fun _ => Finset.le_inf fun _ _ => D.T_le_E _ _
  have gap : ∑ b, (codim (D.T (j, b)) - codim (F b)) ≤ 3 * δ := by
    rw [Finset.sum_sub_distrib]
    have lb := codim_finset_inf_le Finset.univ F
    have er : 1 - codim (Finset.univ.inf F) ≤ 2 * δ := by
      unfold F
      rw [Finset.inf_comm]
      exact D.inf_E_codim i j
    linarith [D.sum_T_le j]
  apply (R.change_kernel hh.le step _).trans
  exact (mul_le_mul_of_nonneg_left gap (by positivity)).trans_eq (by ring)

/-- Pairing estimate via copying to edges and comparing on outputs. -/
theorem pair (hh : 0 < h) (hδ : δ < 1 / 2) (o : I × A → Obs α) (p : B → Obs α)
    {v} (hw : ∀ a b, 0 < g.f (i, a) (j, b) → R.OneWay d v (o (i, a)) (p b)) :
    |((R.source D hh o).f i).inner (R.target D h j p) - v| ≤
      pairError V δ h (charge q n d) := by
  refine R.compare_pair hh hδ K _ _ (thin_edges D i j) ((R.source D hh o).box i)
    (R.target_box D hh j p) (R.copy_source D i j hh o) (R.copy_target D i j hh p) ?_
  exact fun x hx => hw _ _ (by_contradiction fun hn => hx (D.E_eq_top _ _ hn))

/-- Comparing with a single observation read directly: copy
that observation to the source side. -/
lemma pair_solo (hh : 0 < h) (hδ : δ < 1 / 2) (o : I × A → Obs α) (p : Obs α)
    {v} (hw : ∀ a, R.OneWay d v (o (i, a)) p) :
    |((R.source D hh o).f i).inner (R.solo h p) - v| ≤
      pairError V δ h (charge q n d) := by
  have : 0 ≤ δ := by linarith [D.sum_S_le i, D.ge_one_sum_S i]
  refine R.compare_pair hh hδ (fun a => D.S (i, a)) (fun a => o (i, a)) (fun _ => p) ?_
    ((R.source D hh o).box i) (R.solo_box hh p) ?_ ?_ (fun a _ => hw a)
  · exact Thin.of_bot R.topX this (D.inf_S i) (D.sum_S_le i)
  · rw [show (R.source D hh o).f i = R.read _ _ _ from rfl, Score.d₁_self]
    positivity
  · rw [R.solo_exact hh, read, R.mosaic.play_const (D.inf_S i) (clip_box _ hh.le), Score.d₁_self]
    positivity

end Session

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
