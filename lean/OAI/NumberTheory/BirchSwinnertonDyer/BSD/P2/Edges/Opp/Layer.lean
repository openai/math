module

public import OAI.NumberTheory.BirchSwinnertonDyer.BV

/-!
# Layering a nonnegative staircase

We peel off the layers, last-added first. Charge every increment to the left
endpoint of its component; thus the exact sum is upward variation of squares.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

section
/-! Preliminary staircase lemmas. -/

open Set Filter MeasureTheory
open scoped Topology

namespace BSD.P2.Edges.Opp
open BSD.P1

structure StairGrid where
  n : ℕ
  pt : ℕ → ℝ
  strict : StrictMonoOn pt (Iic n)

namespace StairGrid

variable (G : StairGrid) {i j k : ℕ} {x y a b : ℝ}

def cell (i : ℕ) : Set ℝ := Ico (G.pt i) (G.pt (i + 1))

def span : Set ℝ := Ico (G.pt 0) (G.pt G.n)

lemma pt_lt (hij : i < j) (hj : j ≤ G.n) : G.pt i < G.pt j :=
  G.strict (hij.le.trans hj) hj hij

lemma pt_le (hij : i ≤ j) (hj : j ≤ G.n) : G.pt i ≤ G.pt j :=
  G.strict.monotoneOn (hij.trans hj) hj hij

lemma pt_mem (hi : i < G.n) : G.pt i ∈ G.cell i :=
  ⟨le_rfl, G.pt_lt (Nat.lt_succ_self i) hi⟩

lemma cell_subset (hi : i < G.n) : G.cell i ⊆ G.span :=
  Ico_subset_Ico (G.pt_le (Nat.zero_le _) hi.le) (G.pt_le hi le_rfl)

lemma index_le (hi : i < G.n) (hx : x ∈ G.cell i) (hy : y ∈ G.cell j) (hxy : x ≤ y) :
    i ≤ j := by
  by_contra! h
  exact ((hy.2.trans_le (G.pt_le h hi.le)).trans_le hx.1).not_ge hxy

lemma disjoint_cell (hi : i < G.n) (hj : j < G.n) (h : i ≠ j) :
    Disjoint (G.cell i) (G.cell j) :=
  disjoint_left.mpr fun _ hx hy ↦
    h ((G.index_le hi hx hy le_rfl).antisymm (G.index_le hj hy hx le_rfl))

lemma exists_cell_Ico (hx : x ∈ Ico (G.pt i) (G.pt j)) (hij : i ≤ j) :
    ∃ k, i ≤ k ∧ k < j ∧ x ∈ G.cell k := by
  induction j, hij using Nat.le_induction with
  | base => exact absurd hx.1 hx.2.not_ge
  | succ j hij ih =>
    rcases lt_or_ge x (G.pt j) with h | h
    · obtain ⟨k, h₁, h₂, h₃⟩ := ih ⟨hx.1, h⟩
      exact ⟨k, h₁, by omega, h₃⟩
    · exact ⟨j, hij, by omega, h, hx.2⟩

lemma exists_cell (hx : x ∈ G.span) : ∃ i < G.n, x ∈ G.cell i := by
  obtain ⟨i, _, hi, h⟩ := G.exists_cell_Ico hx (Nat.zero_le _)
  exact ⟨i, hi, h⟩

/-! ## Staircase -/

variable {E : Type*}

section

variable [AddCommMonoid E]

def step (c : ℕ → E) (x : ℝ) : E :=
  ∑ i ∈ Finset.range G.n, (G.cell i).indicator (fun _ ↦ c i) x

lemma step_eq_zero (c : ℕ → E) (hx : x ∉ G.span) : G.step c x = 0 :=
  Finset.sum_eq_zero fun _ hi ↦ indicator_of_notMem
    (fun h ↦ hx (G.cell_subset (Finset.mem_range.mp hi) h)) _

lemma step_eq (c : ℕ → E) (hi : i < G.n) (hx : x ∈ G.cell i) : G.step c x = c i := by
  unfold step
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · exact indicator_of_mem hx _
  · intro j hj h
    exact indicator_of_notMem
      (fun hx' ↦ disjoint_left.mp (G.disjoint_cell (Finset.mem_range.mp hj) hi h) hx' hx) _

lemma support_step (c : ℕ → E) : Function.support (G.step c) ⊆ G.span :=
  fun _ hx ↦ by_contra fun h ↦ hx (G.step_eq_zero c h)

lemma compact_step (c : ℕ → E) : HasCompactSupport (G.step c) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((G.support_step c).trans Ico_subset_Icc_self)

end

lemma step_nonneg {c : ℕ → ℝ} (hc : ∀ i < G.n, 0 ≤ c i) (x : ℝ) : 0 ≤ G.step c x :=
  Finset.sum_nonneg fun i hi ↦ indicator_nonneg (fun _ _ ↦ hc i (Finset.mem_range.mp hi)) _

lemma variationBound_step_sample [NormedAddCommGroup E] {f : ℝ → E} {C : ℝ}
    (hf : VariationBound f univ C) (hs : Function.support f ⊆ G.span)
    (p : ℕ → ℝ) (hp : ∀ i < G.n, p i ∈ Icc (G.pt i) (G.pt (i + 1))) :
    VariationBound (G.step (fun i ↦ f (p i))) univ C := by
  classical
  choose idx hi hcell using fun x ↦ G.exists_cell (x := x)
  let u := fun x ↦ if h : x ∈ G.span then p (idx x h) else x
  have hm : Monotone u := by
    intro x y hxy
    unfold u
    split_ifs with hx hy hy
    · rcases (G.index_le (hi x hx) (hcell x hx) (hcell y hy) hxy).eq_or_lt with h | h
      · exact (congrArg p h).le
      · exact (hp _ (hi x hx)).2.trans
          ((G.pt_le h (hi y hy).le).trans (hp _ (hi y hy)).1)
    · have : G.pt G.n ≤ y := le_of_not_gt (fun h ↦ hy ⟨hx.1.trans hxy, h⟩)
      exact (hp _ (hi x hx)).2.trans ((G.pt_le (hi x hx) le_rfl).trans this)
    · have : x ≤ G.pt 0 := le_of_not_gt (fun h ↦ hx ⟨h.le, hxy.trans_lt hy.2⟩)
      exact this.trans ((G.pt_le (Nat.zero_le _) (hi y hy).le).trans (hp _ (hi y hy)).1)
    · exact hxy
  refine (hf.comp_mono hm).congr ?_
  intro x _
  dsimp [u]
  split_ifs with hx
  · exact (G.step_eq (fun i ↦ f (p i)) (hi x hx) (hcell x hx)).symm
  · rw [G.step_eq_zero _ hx]
    exact by_contra fun h ↦ hx (hs h)

/-! ## Uniform grids -/

def uniform (hab : a < b) (n : ℕ) : StairGrid where
  n := n + 1
  pt i := a + (i : ℝ) * ((b - a) / (n + 1 : ℝ))
  strict := by
    intro i _ j _ hij
    have := sub_pos.mpr hab
    dsimp
    gcongr

variable (hab : a < b) (n : ℕ)

@[simp] lemma n_uniform : (uniform hab n).n = n + 1 := rfl

@[simp] lemma pt_zero_uniform : (uniform hab n).pt 0 = a := by simp [uniform]

@[simp] lemma pt_last_uniform : (uniform hab n).pt (n + 1) = b := by
  simp [uniform]
  field_simp
  ring

@[simp] lemma span_uniform : (uniform hab n).span = Ico a b := by simp [span]

lemma mesh_uniform (i : ℕ) :
    (uniform hab n).pt (i + 1) - (uniform hab n).pt i = (b - a) / (n + 1 : ℝ) := by
  simp only [uniform, Nat.cast_add, Nat.cast_one]
  ring

lemma tendsto_mesh_uniform (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ (b - a) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  simpa only [← mul_div_assoc, mul_one, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b - a))

end StairGrid
end BSD.P2.Edges.Opp
end

/-! ## Layers -/

open Finset
open Set (univ mem_univ)

namespace BSD.P2.Edges.Opp.StairGrid

open BSD.P1
variable (G : StairGrid) {C : ℝ}

def jump (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => c 0 ^ 2
  | k+1 => (c (k+1) ^ 2 - c k ^ 2)⁺

def ascent (c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range G.n, jump c k

lemma ascent_le (c : ℕ → ℝ)
    (h : VariationBound (fun x => G.step c x ^ 2) univ C) : G.ascent c ≤ C := by
  obtain ⟨v,hm,hv,hd⟩ := h.exists_control
  obtain ⟨x,hx⟩ := exists_lt (G.pt 0)
  let p : ℕ → ℝ := fun | 0 => x | k+1 => G.pt k
  refine le_trans (b := ∑ k ∈ range G.n, (v (p (k+1)) - v (p k))) ?_ ?_
  · refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    have hi : p k ≤ G.pt k := by
      cases k
      · exact hx.le
      · exact (G.pt_lt (Nat.lt_succ_self _) hk.le).le
    have e : jump c k = (G.step c (G.pt k)^2 - G.step c (p k)^2)⁺ := by
      rw [G.step_eq c hk (G.pt_mem hk)]
      cases k with
      | zero =>
        rw [jump,G.step_eq_zero c (fun h => hx.not_ge h.1)]
        simp [posPart_of_nonneg (sq_nonneg (c 0))]
      | succ k =>
        have hl : k < G.n := by omega
        rw [jump, show p (k+1) = G.pt k from rfl,G.step_eq c hl (G.pt_mem hl)]
    rw [e]
    exact max_le ((le_abs_self _).trans (hd _ (mem_univ _) _ (mem_univ _) hi))
      (sub_nonneg.mpr (hm hi))
  · rw [Finset.sum_range_sub (fun i => v (p i))]
    exact (sub_le_self _ (hv _).1).trans (hv _).2

private lemma ascent_diff (c d : ℕ → ℝ) (hc : ∀ k < G.n, 0 ≤ c k)
    {i j : ℕ} (hij : i < j) (hj : j ≤ G.n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (run : ∀ k, i ≤ k → k < j → c k = t)
    (start : ∀ k < i, c k ≤ s) (stop : j < G.n → c j ≤ s)
    (hd : ∀ k, d k = if i ≤ k ∧ k < j then s else c k) :
    G.ascent c - G.ascent d = t^2 - s^2 := by
  have hi := hij.trans_le hj
  have L k (hk : k < i) : c k^2 ≤ s^2 := pow_le_pow_left₀ (hc k (hk.trans hi)) (start k hk) _
  have R (hk : j < G.n) : c j^2 ≤ s^2 := pow_le_pow_left₀ (hc j hk) (stop hk) _
  have M k (h : i ≤ k ∧ k < j) : c k^2 = t^2 := by rw [run k h.1 h.2]
  have st := pow_le_pow_left₀ hs hst 2
  rw [ascent,ascent,← sum_sub_distrib]
  calc
    _ = ∑ k ∈ range G.n, if k = i then t^2-s^2 else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      cases k <;> simp only [jump,hd,ite_pow,posPart_def] <;> grind
    _ = _ := by simp [hi]

lemma layers (c : ℕ → ℝ) (hc : ∀ k < G.n, 0 ≤ c k)
    (P : (ℝ → ℝ) → ℝ → Prop) (zero : P 0 0)
    (more : ∀ f w, P f w →
      ∀ i j, i < j → j ≤ G.n → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (∀ x ∈ Set.Ico (G.pt i) (G.pt j), f x = s) →
      P (f ⊔ (Set.Ico (G.pt i) (G.pt j)).indicator (fun _ ↦ t)) (w + (t ^ 2 - s ^ 2))) :
    P (G.step c) (G.ascent c) := by
  suffices ∀ L : Finset ℝ, 0 ∈ L → ∀ m, ∀ c : ℕ → ℝ,
      (∀ k < G.n, 0 ≤ c k) → (∀ k < G.n, c k ∈ L) →
      (∑ k ∈ range G.n, #{s ∈ L | s < c k}) ≤ m →
      P (G.step c) (G.ascent c) by
    exact this (insert 0 ((range G.n).image c)) (by simp) _ c hc
      (fun k hk => mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hk))) le_rfl
  clear c hc
  intro L hL m
  induction m using Nat.strong_induction_on with | h m ih =>
  intro c hc mem hm
  by_cases z : ∀ k < G.n, c k = 0
  · have e : G.step c = 0 := by
      funext x
      by_cases h : x ∈ G.span
      · obtain ⟨i,hi,h⟩ := G.exists_cell h
        exact (G.step_eq c hi h).trans (z i hi)
      exact G.step_eq_zero _ h
    have w : G.ascent c = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [mem_range] at hk
      cases k
      · simp [jump,z _ hk]
      · simp [jump,z _ hk,z _ (Nat.lt_of_succ_lt hk)]
    rwa [e,w]
  push Not at z
  obtain ⟨k,hk,zk⟩ := z
  obtain ⟨l,hl,max⟩ := (range G.n).exists_max_image c ⟨k,mem_range.mpr hk⟩
  let t := c l
  have pos : 0 < t := ((hc _ hk).lt_of_ne zk.symm).trans_le (max _ (mem_range.mpr hk))
  obtain ⟨s,Ls,hLs⟩ := {s ∈ L | s < t}.exists_max_image id ⟨0,mem_filter.mpr ⟨hL,pos⟩⟩
  obtain ⟨sL,hst⟩ := mem_filter.mp Ls
  have hs : 0 ≤ s := hLs _ (mem_filter.mpr ⟨hL,pos⟩)
  have small k (hk : k < G.n) (h : c k ≠ t) : c k ≤ s :=
    hLs _ (mem_filter.mpr ⟨mem k hk,(max _ (mem_range.mpr hk)).lt_of_ne h⟩)
  have ei : ∃ k, c k = t := ⟨l,rfl⟩
  let i := Nat.find ei
  have ci : c i = t := Nat.find_spec ei
  have hi : i < G.n := (Nat.find_min' ei (m := l) rfl).trans_lt (mem_range.mp hl)
  have ej : ∃ k, i < k ∧ (k < G.n → c k ≠ t) :=
    ⟨G.n,hi,fun h => (lt_irrefl _ h).elim⟩
  let j := Nat.find ej
  have hij : i < j := (Nat.find_spec ej).1
  have hj : j ≤ G.n := Nat.find_min' ej ⟨hi,fun h => (lt_irrefl _ h).elim⟩
  have run k (f : i ≤ k) (g : k < j) : c k = t := by
    rcases f.eq_or_lt with rfl|f
    · exact ci
    by_contra h
    exact Nat.find_min ej g ⟨f,fun _ => h⟩
  let d k := if i ≤ k ∧ k < j then s else c k
  have hd k (hk : k < G.n) : 0 ≤ d k := by unfold d; split; exact hs; exact hc _ hk
  have dw : G.ascent c - G.ascent d = t^2-s^2 :=
    G.ascent_diff c d hc hij hj hs hst.le run
      (fun k hk => small k (hk.trans hi) (Nat.find_min ei hk))
      (fun h => small j h ((Nat.find_spec ej).2 h)) (fun _ => rfl)
  have sub k : {x ∈ L | x < d k} ⊆ {x ∈ L | x < c k} := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨a,b.trans_le ?_⟩
    unfold d
    split
    · rename_i h
      rw [run k h.1 h.2]
      exact hst.le
    · exact le_rfl
  have g : P (G.step d) (G.ascent d) := by
    refine ih _ ?_ d hd ?_ le_rfl
    · refine (sum_lt_sum (fun k _ => card_le_card (sub k)) ⟨i,mem_range.mpr hi,?_⟩).trans_le hm
      refine card_lt_card ⟨sub i, fun e => ?_⟩
      have w : s ∈ {x ∈ L | x < c i} := by simp [ci,sL,hst]
      simpa [d,hij] using e w
    · intro k hk; unfold d; split; exact sL; exact mem k hk
  have plateau (x) (hx : x ∈ Set.Ico (G.pt i) (G.pt j)) :
      G.step c x = t ∧ G.step d x = s := by
    obtain ⟨k,f,e,w⟩ := G.exists_cell_Ico hx hij.le
    have h := e.trans_le hj
    rw [G.step_eq _ h w,G.step_eq _ h w]
    exact ⟨run k f e,_root_.ite_eq_left ⟨f,e⟩⟩
  have e : G.step c = G.step d ⊔ (Set.Ico (G.pt i) (G.pt j)).indicator (fun _ => t) := by
    funext x
    rw [Pi.sup_apply]
    by_cases hx : x ∈ Set.Ico (G.pt i) (G.pt j)
    · rw [Set.indicator_of_mem hx,(plateau _ hx).1,(plateau _ hx).2,max_eq_right hst.le]
    rw [Set.indicator_of_notMem hx,max_eq_left (G.step_nonneg hd x)]
    by_cases w : x ∈ G.span
    · obtain ⟨k,hk,y⟩ := G.exists_cell w
      rw [G.step_eq _ hk y,G.step_eq _ hk y]
      exact (_root_.ite_eq_right (fun h => hx ((Set.Ico_subset_Ico
        (G.pt_le h.1 hk.le) (G.pt_le h.2 hj)) y))).symm
    · rw [G.step_eq_zero _ w,G.step_eq_zero _ w]
  rw [e,sub_eq_iff_eq_add'.mp dw]
  exact more _ _ g _ _ hij hj _ _ hs hst.le (fun x h => (plateau x h).2)

end BSD.P2.Edges.Opp.StairGrid

end OAI.NumberTheory.BirchSwinnertonDyer
