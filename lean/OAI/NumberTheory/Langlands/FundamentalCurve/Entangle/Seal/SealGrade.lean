module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal.SealClamp
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.Paid
import OAI.NumberTheory.Langlands.FuelChain

/-! # Finite-energy grading survives sealing -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal

open Combinatorics.Langlands Topology.Langlands

open Filter _root_.Topology Chart
open scoped Matrix.Norms.Elementwise ENNReal

variable {ι : Type} [Fintype ι] {f : Filter ℕ}

omit [Fintype ι] in
public lemma touch_eq {X : Test ι} (hx : X ∈ interior (tests ι))
    {a b : Test ι →ₗ[ℝ] ℝ} (le : ∀ Y ∈ tests ι, a Y ≤ b Y)
    (eq : a X = b X) : a = b := by
  have g (Y) : a Y ≤ b Y := by
    have t : Tendsto (fun r : ℝ => X + r • Y) (𝓝[>] 0) (𝓝 X) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (tendsto_id (x := 𝓝 (0:ℝ)) |>.smul_const Y).const_add X
    obtain ⟨r,hr,(pos : 0 < r)⟩ :=
      ((t.eventually (mem_interior_iff_mem_nhds.mp hx)).and self_mem_nhdsWithin).exists
    have v := le _ hr
    simp only [map_add,map_smul,smul_eq_mul,eq] at v
    apply le_of_mul_le_mul_left _ pos
    linarith
  apply LinearMap.ext
  intro Y
  exact (g Y).antisymm (by simpa using g (-Y))

public lemma pi {J : Type*} [Fintype J] {L : J → Type*}
    [∀ j, CompleteLattice (L j)] [∀ j, Ranked (L j)]
    {c d : ∀ j, Chart (L j) ι} (h : ∀ j, Seal f (c j) (d j)) :
    Seal f (Chart.pi c) (Chart.pi d) where
  reg g j := (h j).reg (g j)
  total := Finset.sum_congr rfl fun j _ => (h j).total
  upper X hx x g a ha v := by
    have r j := (h j).upper X hx _ (g j) _ (fun n => ha n j)
      (squeeze_zero (fun _ => rdist_nonneg ..) (fun _ => rdist_apply_le ..) v)
    simp only [Chart.d,Chart.pi,LinearMap.sum_apply]
    exact Ceiling.sum _ r
  get x g := by
    choose a ha v t using fun j => (h j).get (x j) (g j)
    refine ⟨fun n j => a j n,fun n j => ha j n,?_,?_⟩
    · simp only [rdist_pi]
      simpa using tendsto_finsetSum Finset.univ (fun j _ => v j)
    · simp only [Chart.d,Chart.pi,LinearMap.sum_apply]
      exact fun X => tendsto_finsetSum _ (fun j _ => t j X)

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

private lemma endpoint [MetricSpace L] [RankMetric L] {p d} (h : Paid (L := L) p d)
    {x : L} (e : x = ⊥ ∨ x = ⊤) {a : ℕ → L} (ha : ∀ i, p (a i))
    (v : Tendsto a f (𝓝 x)) : Ceiling (fun n => d (a n)) f (d x) := by
  intro b hb
  let B := billRaw p d
  have b0 : 0 ≤ B := ENNReal.toReal_nonneg
  let N := (B+1)/(b-d x)
  have n0 : 0 < N := div_pos (by linarith) (by linarith)
  have eq : N * (b-d x) = B+1 := div_mul_cancel₀ _ (by linarith)
  have t : Tendsto (fun i => rdist (a i) x) f (𝓝 0) := by
    simpa only [dist_eq_rdist] using tendsto_iff_dist_tendsto_zero.mp v
  filter_upwards [(t.const_mul (N^2)).eventually (gt_mem_nhds (a := (1:ℝ)) (by simp))]
    with i hi
  have r : 2*N*(d (a i)-d x)-N^2*rdist (a i) x ≤ B := by
    rcases e with e|e
    · rw [e,h.zero,rdist_comm,rdist_of_le bot_le,rk_bot,sub_zero,sub_zero]
      exact h.cash (ha _) n0.le
    · rw [e,rdist_of_le le_top]
      exact h.cash_dual (ha _) n0.le
  apply lt_of_mul_lt_mul_left _ n0.le
  linarith

variable {n : ℕ} (G : FlagChain L n)
    {c d : Chart L ι} (hg : c.IsGrade G) {X : Test ι}

include hg in
private lemma endpoint_grade [MetricSpace L] [RankMetric L]
    (hx : X ∈ tests ι) (hw : c.gW G X ≠ ∞) (k)
    {a : ℕ → L} (ha : ∀ i, c.reg (a i))
    (v : Tendsto a f (𝓝 (G.cut k))) :
    Ceiling (fun i => c.d X (a i)) f (c.d X (G.cut k)) := by
  let x := G.cut k
  have step (j) : Ceiling (fun i => cellD (c.d X) (G.le j) (RankIcc.cut _ (a i))) f
      (c.d X (x ⊓ G.hi j) - c.d X (x ⊓ G.lo j)) := by
    have hp : Paid (cellP c.reg (G.le j)) (cellD (c.d X) (G.le j)) :=
      ⟨(c.raw hx).cell _ (hg _) (hg _),ne_top_of_le_ne_top hw
        (Finset.single_le_sum (f := fun j => cellFuel c.reg (c.d X) (G.le j))
          (fun _ _ => zero_le) (Finset.mem_univ j))⟩
    have t := ((RankIcc.continuous_cut (G.le j)).tendsto x).comp v
    have ht i : cellP c.reg (G.le j) (RankIcc.cut _ (a i)) :=
      c.reg_sup (c.reg_inf (ha _) (hg _)) (hg _)
    rcases le_or_gt k j.castSucc with l|l
    · have e : x ≤ G.lo j := G.mono l
      have e' := e.trans (G.le j)
      have u : RankIcc.cut (G.le j) x = ⊥ := RankIcc.val_injective (by
        rw [RankIcc.val_cut,RankIcc.val_bot,inf_eq_left.mpr e',sup_eq_right.mpr e])
      rw [u] at t
      rw [inf_eq_left.mpr e',inf_eq_left.mpr e,sub_self,← hp.zero]
      exact endpoint hp (.inl rfl) ht t
    · have e : G.hi j ≤ x := G.mono l
      have e' := (G.le j).trans e
      have u : RankIcc.cut (G.le j) x = ⊤ := RankIcc.val_injective (by
        rw [RankIcc.val_cut,RankIcc.val_top,inf_eq_right.mpr e,sup_eq_left.mpr (G.le j)])
      rw [u] at t
      rw [inf_eq_right.mpr e,inf_eq_right.mpr e']
      exact endpoint hp (.inr rfl) ht t
  have v' := Ceiling.sum Finset.univ step
  simp only [G.sum_sub (fun y => c.d X (x ⊓ y)),inf_bot_eq,inf_top_eq,d_bot,sub_zero] at v'
  exact v'.mono (.of_forall fun i => G.le_sum_cellD (c.goodRaw hx) hg (ha i))

include hg
variable (h : Seal f c d)
include h

omit [CutOK L] in
public lemma isGrade : d.IsGrade G := fun j => h.reg (hg j)

variable [f.NeBot]

public lemma cut_deg (hx : X ∈ interior (tests ι)) (hw : c.gW G X ≠ ∞) (k) :
    c.deg (G.cut k) = d.deg (G.cut k) := by
  let := Ranked.metricSpace L
  obtain ⟨a,ha,v,r⟩ := h.get _ (h.reg (hg k))
  have eq := (h.le (interior_subset hx) (hg k)).antisymm
    ((endpoint_grade G hg (interior_subset hx) hw k ha
      (tendsto_iff_dist_tendsto_zero.mpr v)).le (r X) (.of_forall fun _ => le_rfl))
  exact touch_eq hx (fun Y hy => h.le hy (hg k)) eq

public lemma grade (hx : X ∈ interior (tests ι)) (hw : c.gW G X ≠ ∞) :
    Seal f (c.grade G hg) (d.grade G (h.isGrade G hg)) :=
  pi (fun j => h.slice (G.le j) (hg _) (hg _)
    (h.cut_deg G hg hx hw _) (h.cut_deg G hg hx hw _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal
