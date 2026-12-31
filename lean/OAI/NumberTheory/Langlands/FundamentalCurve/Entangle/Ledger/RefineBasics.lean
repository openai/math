module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Ledger
public import OAI.NumberTheory.Langlands.FuelChainDefs

/-! Fuel and scalar books on flattenings. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Ledger

open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L]

private lemma via_surj {M : Type*} [CompleteLattice M] [Ranked M]
    {p : L → Prop} {q : M → Prop} {d : L → ℝ} {e : M → ℝ}
    (f : L → M) (hs : Function.Surjective f) (ht : f ⊤ = ⊤)
    (hk : ∀ x, rk (f x) = rk x)
    (hp : ∀ x, q (f x) ↔ p x) (he : ∀ x, e (f x) = d x) :
    fuel p d = fuel q e := by
  let F : Subtype p → Subtype q := fun x => ⟨f x.val,(hp _).mpr x.property⟩
  have hs' : Function.Surjective F := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨⟨x,(hp x).mp hy⟩,rfl⟩
  have h : fuelKernel p d = fuelKernel q e := by
    funext t
    unfold fuelKernel rawProfit
    rw [←hs'.iSup_comp, ←ht]
    simp only [F, he, hk]
  unfold fuel; rw [h]

variable [CutOK L]

lemma cell_cell (p : L → Prop) (d : L → ℝ)
    {a b : L} {h : a ≤ b} {x y : RankIcc h} (hxy : x ≤ y) :
    cellFuel (fun z => p z.val) (fun z => d z.val - d a) hxy =
      cellFuel p d (show x.val ≤ y.val from hxy) := by
  apply via_surj (fun z => ⟨z.val.val,z.lower,z.upper⟩)
  · intro z
    exact ⟨⟨⟨z.val,x.lower.trans z.lower, z.upper.trans y.upper⟩,z.lower,z.upper⟩,rfl⟩
  · rfl
  · intro z
    rw [RankIcc.rk_eq,RankIcc.rk_eq,RankIcc.rk_eq,RankIcc.rk_eq,
      sub_sub_sub_cancel_right]
  · intro z; rfl
  · intro z
    exact (sub_sub_sub_cancel_right _ _ _).symm

variable {n} (G : FlagChain L n) {m : Fin n → ℕ}
  (F : ∀ i, FlagChain (G.Cell i) (m i))

lemma chain_flatten (p : L → Prop) (d : L → ℝ) :
    (G.flatten F).chainFuel p d =
      ∑ i, (F i).chainFuel (dom G p i) (part G d i) := by
  unfold FlagChain.chainFuel
  rw [FlagChain.sum_finSigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (cell_cell p d ((F i).le j)).symm
  congr 1
  · rw [G.flatten_lo]
  · rw [G.flatten_hi]

omit [CutOK L] in
lemma chain_cells (p : L → Prop) (d : L → ℝ) :
    G.chainFuel p d = ∑ i, fuel (dom G p i) (part G d i) := rfl

/-- Rates equal the means at every cell of positive mass. -/
def Adapts (d : L → ℝ) (s : Fin n → ℝ) :=
  Antitone s ∧ ∀ i, 0 < G.mass i → s i = avg G d i

omit [CutOK L] in
lemma Adapts.readout {G : FlagChain L n} {d s} (hs : Adapts G d s) (f) :
    G.readout f s = gram G d f := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←mul_avg]
  rcases (G.mass_nonneg i).eq_or_lt with h|h
  · simp [←h]
  · rw [hs.2 i h]
    ring

omit [CutOK L] in
lemma Adapts.normSq {G : FlagChain L n} {d s} (hs : Adapts G d s) :
    G.normSq s = gram G d d := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (G.mass_nonneg i).eq_or_lt with h|h
  · simp [←h]
  · rw [hs.2 i h]; ring

lemma Adapts.reward {G : FlagChain L n} {d s} (hs : Adapts G d s)
    (f) (t c : ℝ) :
    G.reward f (fun i => t * s i + c) =
      2*t * gram G d f - t^2 * gram G d d +
      (2*c * (f ⊤ - f ⊥) - 2*c*t * (d ⊤ - d ⊥) - c^2 * rk (⊤:L)) := by
  rw [←G.sum_sub f, ←G.sum_sub d, ←G.sum_mass]
  simp only [FlagChain.reward, FlagChain.readout, FlagChain.normSq, gram,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [←mul_avg]
  rcases (G.mass_nonneg i).eq_or_lt with h|h
  · simp [←h]
  · rw [hs.2 i h]
    ring

omit [CutOK L] in
private lemma shift_term (d f : L → ℝ) (t : ℝ) (i) :
    let c := avg G f i - t * avg G d i
    2*c * (part G f i ⊤ - part G f i ⊥) -
      2*c*t * (part G d i ⊤ - part G d i ⊥) - c^2 * rk (⊤:G.Cell i)
      = G.mass i * c^2 := by
  simp only [part,RankIcc.val_top,RankIcc.val_bot,sub_self,sub_zero,
    ←mul_avg,G.rk_top_cell]
  ring

lemma reward_flatten (d f) {s : ∀ i, Fin (m i) → ℝ} (hs : ∀ i, Adapts (F i) (part G d i) (s i)) (t : ℝ) :
    (∑ i, (F i).reward (part G f i) (fun j => t * s i j + (avg G f i - t * avg G d i))) =
      2*t*(gram (G.flatten F) d f - gram G d f) -
      t^2*(gram (G.flatten F) d d - gram G d d) + gram G f f := by
  simp_rw [(hs _).reward, shift_term, gram_flatten]
  simp only [gram.eq_def G, ←Finset.sum_sub_distrib,Finset.mul_sum, ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Scores bumped on the first piece of a binary chain. -/
def twoRate (a t : ℝ) (i : Fin 2) := if i = 0 then a + t else a

lemma anti_twoRate (a) {t} (ht : 0 ≤ t) : Antitone (twoRate a t) := by
  intro i j hij
  by_cases hj : j = 0
  · have : i = j := hij.antisymm (by rw [hj]; exact Fin.zero_le _)
    rw [this]
  simp [twoRate,hj]
  split <;> linarith

private lemma reward_major (d) (i) (x : G.Cell i) (t) :
    (FlagChain.two x).reward (part G d i) (twoRate (avg G d i) t) =
      G.mass i * (avg G d i * avg G d i) +
      2*t*(part G d i x - avg G d i * rk x) - t^2 * rk x := by
  have hz : rk (⊥:G.Cell i) = 0 := sub_self _
  simp only [FlagChain.reward, FlagChain.readout, FlagChain.normSq, Fin.sum_univ_two,
    twoRate,FlagChain.mass,FlagChain.lo_two_zero,FlagChain.lo_two_one,
    FlagChain.hi_two_zero,FlagChain.hi_two_one,hz,G.rk_top_cell]
  have hb : part G d i ⊥ = 0 := sub_self _
  have ht : part G d i ⊤ = G.mass i * avg G d i := (mul_avg ..).symm
  rw [hb,ht]
  simp [FlagChain.mass]; ring

lemma reward_project (d) (x) (t) :
    (∑ i, (FlagChain.two (RankIcc.cut (G.le i) x)).reward
      (part G d i) (twoRate (avg G d i) t)) =
      gram G d d +
      2*t*((∑ i, part G d i (RankIcc.cut (G.le i) x)) - gram G d (ticket x)) -
      t^2 * rk x := by
  simp_rw [reward_major]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib, ←Finset.mul_sum,
    ←Finset.mul_sum,G.sum_rk_cut,Finset.sum_sub_distrib]
  have h : ∑ i, avg G d i * rk (RankIcc.cut (G.le i) x) =
      gram G d (ticket x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm (G.mass i),mul_avg,G.rk_cut_cell]
    simp only [ticket,inf_comm x]
  rw [h]
  rfl
