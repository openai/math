module

public import OAI.NumberTheory.BSD.C10.Sec.Centering
public import OAI.NumberTheory.BSD.C09.Spread.Defs
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Center.Properties
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open C09 Filter Topology Real

theorem centering_sub_spike {N : Numerics} {ι α : Type} [DecidableEq ι]
    {l : Filter α} {ord : ι → ℕ} {A : α → WGraph ι} {k : α → ι → ℝ} {D : QHerm ι}
    (h : N.Centering l ord A k D) (i : ι) (t : ℝ) :
    N.Centering l ord A (fun n => k n - Pi.single i t) (D - .spike i (t / N.a)) := by
  have hw : (fun j => N.a * (Pi.single i (-(t / N.a)) : ι → ℝ) j) =
      -(Pi.single i t : ι → ℝ) := by
    funext j
    by_cases he : j = i
    · subst j
      rw [Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_same, mul_neg,
        mul_div_cancel₀ _ N.a_pos.ne']
    · simp [he]
  have hh := h.add_diagonal (Pi.single i (-(t / N.a)))
  rw [hw, QHerm.diagonal_single, neg_smul] at hh
  simp only [QHerm.spike_eq, QHerm.diagonal_single, sub_eq_add_neg]
  exact hh

namespace Config

variable (c : Cfg)

/-- Net multiplier in volume at the post-expansion scaling. -/
def multiplier (a : ℕ) : ℝ := ∏ j, c.auxDiag j ^ a

theorem multiplier_pos (a : ℕ) : 0 < c.multiplier a :=
  Finset.prod_pos fun _ _ => pow_pos (c.auxDiag_pos _) _

theorem spreadFactor_sq (j : c.aux.ix) :
    c.spreadFactor (.inr j) ^ 2 = (c.auxDiag j)⁻¹ := by
  rw [spreadFactor_aux, inv_pow, sq_sqrt (c.auxDiag_pos _).le]

theorem prod_spreadFactor (a : ℕ) :
    (∏ j, c.spreadFactor j ^ 2) ^ a = (c.multiplier a)⁻¹ := by
  simp only [Fintype.prod_sum_type, spreadFactor_anc, one_pow, Finset.prod_const_one,
    one_mul, spreadFactor_sq, Finset.prod_inv_distrib, inv_pow, multiplier]
  rw [Finset.prod_pow]

theorem postFactor_sq {n : ℕ} (a : ℕ) (j : c.aux.ix) (k : Fin n) :
    c.postFactor a (.inr (.inr j,k)) ^ 2 =
      AuxClone.baseLen a (c.auxDiag j) k := by
  rw [postFactor_aux, sq_sqrt (AuxClone.baseLen_pos _ (c.auxDiag_pos _) _).le]

theorem prod_postFactor {n : ℕ} (a : ℕ) (hn : 0 < n) :
    ∏ z : c.NodeAll n, c.postFactor a z ^ 2 = c.multiplier a := by
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, postFactor_ord,
    postFactor_anc, one_pow, Finset.prod_const_one, one_mul, postFactor_sq,
    AuxClone.prod_baseLen _ _ hn, multiplier]

theorem postFactor_bg (P : WGraph c.Vert) {n : ℕ} (a : ℕ) (z y : c.NodeAll n)
    (h : c.postFactor a z ≠ 1) :
    P.join 0 z y = 0 := by
  cases z with
  | inl v => exact (h rfl).elim
  | inr x => cases y <;> rfl

theorem preFactor_tendsto {α : Type} {D : α → QHerm c.Axis} {D₀} {l : Filter α}
    (hD : Tendsto D l (𝓝 D₀)) :
    Tendsto (fun i => (D i).weight c.preFactor) l (𝓝 (D₀.weight c.preFactor)) := by
  rw [tendsto_qherm_iff] at *
  intro i j
  simp only [QHerm.weight_apply]
  exact (hD i j).const_smul _

variable (N : Numerics)

section
variable [N.CenterBasic] (P : WGraph c.Vert)

theorem multiplier_mixedV (D : QHerm c.Axis) :
    c.multiplier N.a * N.mixedV P (D.weight c.preFactor) = N.mixedV P D := by
  rw [preFactor,
      N.mixedV_weight_spread P D (fun j => (c.spreadFactor_pos j).ne'),
      prod_spreadFactor, mul_inv_cancel_left₀ (c.multiplier_pos N.a).ne']

theorem multiplier_exitBound (D : QHerm c.Axis) (j : c.aux.ix) (r x : ℝ) :
    c.multiplier N.a *
        N.exitBound P (D.weight c.preFactor) (.inr j) (r / c.auxDiag j) x =
      N.exitBound P D (.inr j) r x := by
  rw [div_eq_inv_mul, ← spreadFactor_sq, preFactor,
      N.exitBound_weight P D _ _ _ c.spreadFactor_pos, prod_spreadFactor,
      mul_inv_cancel_left₀ (c.multiplier_pos N.a).ne']

theorem V_expanded (D : QHerm c.Axis) {n : ℕ} (hn : 0 < n) :
    N.V (P.join 0) (c.expanded N.a n D) =
      c.multiplier N.a * N.V (P.join 0) ((D.weight c.preFactor).expand N.a n) := by
  rw [expanded, N.V_weight _ _ (c.postFactor_pos N.a) (c.postFactor_bg P N.a),
    prod_postFactor _ _ hn]

/-- Expanded-volume convergence with our scaling. -/
theorem V_expanded_tendsto [N.SpreadBase] {α : Type}
    {D : α → QHerm c.Axis} {D₀} {n : α → ℕ} {l : Filter α}
    (hD : Tendsto D l (𝓝 D₀)) (hn : Tendsto n l atTop) :
    Tendsto (fun i => N.V (P.join 0) (c.expanded N.a (n i) (D i)))
      l (𝓝 (N.mixedV P D₀)) := by
  rw [← multiplier_mixedV c]
  refine ((N.V_tendsto_expand P (c.preFactor_tendsto hD) hn).const_mul _).congr' ?_
  exact (hn.eventually (eventually_gt_atTop 0)).mono fun i h => (c.V_expanded N P (D i) h).symm

end

/-- Finite volume of a section. -/
def secVol (i : Ind) : ℝ := N.vol (c.graph N.a i) (c.eff N.a i)

theorem eff_node_le_fullWidth (a : ℕ) (i : Ind) (x) :
    c.eff a i (c.viaNode x) ≤ c.fullWidth a x := by
  cases x with
  | inl v => rw [eff_node_ord]; exact c.le_fullLen a v
  | inr j => rw [eff_node_aux, Pack.fullWidth_inr]

theorem eff_anc_le (a : ℕ) (i : Ind) (y) :
    c.eff a i (c.viaAnc y) ≤ 1 := by
  rw [eff_anc]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => WaveSum.mass_nonneg _)

/-- A fixed bound across all indices. -/
theorem secVol_le [N.Basic] (i : Ind) :
    c.secVol N i ≤ (Exit.full N.a c.toPack).weight N.a := by
  refine (N.vol_le _ _).trans ?_
  rw [← Exit.prod_portion _ _ (spanN_pos i)]
  simp only [Exit.portion_full_len]
  rw [← (c.viaPartition _).equiv.prod_comp, Fintype.prod_sum_type]
  rw [← mul_one (∏ x : c.Node (spanN i), c.fullWidth N.a x)]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => le_max_left _ _)
    (Finset.prod_nonneg fun _ _ => (c.fullWidth_pos N.pos _).le)
  · refine Finset.prod_le_prod₀ (fun _ _ => le_max_left _ _) fun x _ => ?_
    exact max_le (c.fullWidth_pos N.pos x).le (c.eff_node_le_fullWidth N.a i x)
  · refine Finset.prod_le_one₀ (fun _ _ => le_max_left _ _) fun y _ => ?_
    exact max_le zero_le_one (c.eff_anc_le N.a i y)

theorem secVol_inner [N.CenterLimit] (n : ℕ) :
    Tendsto (fun w => c.secVol N (n,w)) free
      (𝓝 (N.V (c.bg.join 0) (c.centered N.a n))) :=
  N.V_tendsto (c.bg.join 0) (c.centering N n)

theorem secVol_outer [N.CenterBasic] [N.SpreadBase] :
    Tendsto (fun n => N.V (c.bg.join 0) (c.centered N.a n))
      free (𝓝 (N.mixedV c.bg c.mat)) :=
  c.V_expanded_tendsto N c.bg c.tendsto_matFix tendsto_spanN

theorem secVol_tendsto [N.CenterLimit] [N.CenterBasic] [N.SpreadBase] :
    Tendsto (c.secVol N) indFilter (𝓝 (N.mixedV c.bg c.mat)) :=
  tendsto_indFilter (c.secVol_inner N) (c.secVol_outer N)

theorem shorten_ord_tendsto [N.CenterLimit] [N.CenterBasic] [N.SpreadBase]
    (v : c.Vert) (t : ℝ) :
    Tendsto
      (fun i => N.vol (c.graph N.a i) (c.eff N.a i - Pi.single (.inl v) t))
      indFilter
      (𝓝 (N.mixedV c.bg (c.mat - .spike (.inl v) (t / N.a)))) := by
  have hD : Tendsto (fun n => c.matFix n - .spike (.inl v) (t / N.a))
      free (𝓝 (c.mat - .spike (.inl v) (t / N.a))) :=
    c.tendsto_matFix.sub tendsto_const_nhds
  refine tendsto_indFilter ?_ (c.V_expanded_tendsto N c.bg hD tendsto_spanN)
  intro n
  rw [expanded_sub_ord]
  exact N.V_tendsto (c.bg.join 0) (centering_sub_spike (c.centering N n) (.inl v) t)

end Config
end OAI.NumberTheory.BSD.C10
