module

public import OAI.NumberTheory.BSD.C06.Pair.Normalize
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Diagonal width tricks for paired modules

* Spectator corners: under nonnegativity, find a choice of nearly extreme
  diagonal widths for each spectator pair, summing to one, with polynomial
  value no bigger than at default. Asymptotic comparison.
* Diagonal interpolation and limit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Pair
open EP Filter Topology
open scoped ComplexOrder

variable {c : Color} {ι : Type} {δ : ℚ}

def halfs : ι → ℚ := fun _ => 1 / 2

def Span.center (S : Span c ι) : Width := S.diag halfs halfs

/-! ## Spectator corners -/

/-- The smaller endpoint proposed for each spectator. -/
def tip (δ : ℚ) : ℚ := δ * (1 + 4 * δ)

/-- Contribution of an idle spectator at its corner. -/
def impact (δ : ℚ) : ℝ := (1 + 4 * (δ : ℝ)) * (1 - tip δ)

/-- Endpoints at spectators `M`, default elsewhere. -/
structure Corner (δ : ℚ) (M : Finset ι) (a b : ι → ℚ) : Prop where
  sum : ∀ i, a i + b i = 1
  ends : ∀ i ∈ M, a i = tip δ ∨ b i = tip δ
  half : ∀ i ∉ M, a i = 1 / 2 ∧ b i = 1 / 2


theorem Tiny.fits_tip (h : Tiny δ) : Fits δ (tip δ) (1 - (tip δ : ℝ)) := by
  have hd := h.1
  have hd' := h.2
  unfold tip
  push_cast
  have z : (1 + (δ : ℝ))^2 < (1 + 4 * δ) * (1 - δ * (1 + 4 * δ)) := by
    have : 0 < 1 - 9 * (δ : ℝ) - 16 * (δ : ℝ)^2 := by nlinarith
    nlinarith only [mul_pos hd this]
  refine ⟨by positivity, by nlinarith, ?_⟩
  nlinarith only [mul_lt_mul_of_pos_left z hd]

namespace Corner
variable {M : Finset ι} {a b : ι → ℚ}

theorem cases_mem (h : Corner δ M a b) {i} (hi : i ∈ M) :
    a i = tip δ ∧ b i = 1 - tip δ ∨ a i = 1 - tip δ ∧ b i = tip δ := by
  rcases h.ends i hi with e | e
  · exact .inl ⟨e, by linarith only [h.sum i, e]⟩
  · exact .inr ⟨by linarith only [h.sum i, e], e⟩

theorem ready (h : Corner δ M a b) (hd : Tiny δ) (A) : Ready δ A a b := by
  apply Ready.of_fits
  intro i
  by_cases hi : i ∈ M
  · rcases h.cases_mem hi with ⟨e, f⟩ | ⟨e, f⟩ <;> rw [e, f, Rat.cast_sub, Rat.cast_one]
    · exact hd.fits_tip
    · exact hd.fits_tip.symm
  · obtain ⟨e, f⟩ := h.half i hi
    rw [e, f]
    push_cast
    exact hd.fits_default


theorem idle_eq (h : Corner δ M a b) (hd : Tiny δ) :
    idle δ M a b = impact δ ^ M.card := by
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := hd.1.ne'
  rw [div_eq_iff this]
  rcases h.cases_mem hi with ⟨e, f⟩ | ⟨e, f⟩ <;>
    rw [e, f, impact, tip] <;> push_cast <;> ring

theorem empty : Corner δ (∅ : Finset ι) halfs halfs :=
  ⟨fun _ => add_halves 1, by simp, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem edit [DecidableEq ι] (h : Corner δ M a b)
    {i} (hi : i ∉ M) {x y} (s : x + y = 0)
    (e : 1 / 2 + x = tip δ ∨ 1 / 2 + y = tip δ) :
    Corner δ (insert i M) (a + Pi.single i x) (b + Pi.single i y) where
  sum j := by
    by_cases hj : j = i
    · simp only [hj, Pi.add_apply, Pi.single_eq_same]
      rw [add_add_add_comm, h.sum, s, add_zero]
    · simp [hj, h.sum]
  ends j hj := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa [(h.half _ hi).1, (h.half _ hi).2] using e
    · have : j ≠ i := fun e => hi (e ▸ hj)
      simpa [this] using h.ends j hj
  half j hj := by
    simp only [Finset.mem_insert, not_or] at hj
    simpa [hj.1] using h.half j hj.2

end Corner

private theorem axisSq (i : Axis) : SqRow i.row := .inr ⟨i, 1, (one_smul _ _).symm⟩

private theorem axisAffine (P : Poly) (W : Width) (i : Axis) (t : ℝ) :
    P (W + t • i.sq) = P W + t * (P (W + i.sq) - P W) :=
  P.affine (axisSq i) W t

private theorem slope {a b : ℝ} (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ a + x * b) : 0 ≤ b := by
  by_contra! hb
  have ha : 0 ≤ a := by simpa using h 0 le_rfl
  have : 0 < -b := neg_pos.mpr hb
  specialize h ((a + 1) / -b) (by positivity)
  cash

private theorem lower_corner {P : Poly} {W : Width} (hp : P.Nonneg W)
    (i j : Axis) (t : ℝ) :
    P (W + (t • i.sq + (-t) • j.sq)) ≤ P W ∨
    P (W + ((-t) • i.sq + t • j.sq)) ≤ P W := by
  let a := P (W + i.sq) - P W
  let b := P (W + j.sq) - P W
  let c := P (W + j.sq + i.sq) - P W - a - b
  have e (x y : ℝ) : P (W + (x • i.sq + y • j.sq)) =
      (P W + x * a) + y * (b + x * c) := by
    rw [← add_assoc, axisAffine, add_right_comm W _ j.sq, axisAffine, axisAffine]
    dsimp only [c, a, b]; ring
  have hc : 0 ≤ c := by
    apply slope (a := b)
    intro x hx
    apply slope (a := P W + x * a)
    intro y hy
    rw [← e]
    exact hp (.add (i.realWidth.smul _) (j.realWidth.smul _))
      (add_nonneg (smul_nonneg hx (FMat.outer_nonneg _))
        (smul_nonneg hy (FMat.outer_nonneg _)))
  rw [e, e]
  generalize P W = r
  generalize a = u
  generalize b = v
  generalize c = w at hc ⊢
  by_contra! h
  linarith only [h.1, h.2, mul_nonneg (sq_nonneg t) hc]

/-- Corners are more stringent tests of lower bounds. -/
theorem exists_corner (S : Span c ι) (hd : Tiny δ) (P : Poly)
    (A : Finset ι) (h : ∀ {a b}, Ready δ A a b → P.Nonneg (S.diag a b))
    (M : Finset ι) :
    ∃ a b, Corner δ M a b ∧ P (S.diag a b) ≤ P S.center := by
  classical
  induction M using Finset.induction_on with
  | empty => exact ⟨_, _, .empty, le_rfl⟩
  | @insert i M hi ih =>
    obtain ⟨a, b, hc, he⟩ := ih
    let t : ℚ := tip δ - 1 / 2
    have et : 1 / 2 + t = tip δ := add_sub_cancel _ _
    rcases lower_corner (h (hc.ready hd A)) (S.y i) (S.z i) t with hl | hl
    · refine ⟨_, _, hc.edit hi (add_neg_cancel t) (.inl et), ?_⟩
      rw [S.diag_add, Span.diag, Span.diag, Row.diag_single, Row.diag_single, Rat.cast_neg]
      exact hl.trans he
    · refine ⟨_, _, hc.edit hi (neg_add_cancel t) (.inr et), ?_⟩
      rw [S.diag_add, Span.diag, Span.diag, Row.diag_single, Row.diag_single, Rat.cast_neg]
      exact hl.trans he

/-! ## Length comparison at corners, raised active widths -/

/-- Diagonal bump used where we have two focus edges. -/
def bump (A : Finset ι) : ι → ℚ :=
  (A : Set ι).indicator (fun _ => 2)

theorem bump_mem {A : Finset ι} {i} (hi : i ∈ A) : bump A i = 2 :=
  Set.indicator_of_mem (show i ∈ (A : Set ι) from hi) _

theorem bump_notMem {A : Finset ι} {i} (hi : i ∉ A) : bump A i = 0 :=
  Set.indicator_of_notMem (show i ∉ (A : Set ι) from hi) _

theorem bump_nonneg (A : Finset ι) : 0 ≤ bump A := by
  intro i
  by_cases h : i ∈ A
  · rw [bump_mem h, Pi.zero_apply]
    norm_num
  · rw [bump_notMem h]
    exact le_rfl

section Bump
variable [Fintype ι] [DecidableEq ι] {A : Finset ι} {a b : ι → ℚ}

/-- The transfer loss. -/
def loss (δ : ℚ) (A : Finset ι) : ℝ :=
  ((1 + 4 * (δ : ℝ)) ^ A.card * (5 ^ A.card * impact δ ^ (Aᶜ).card)) -
     (1 - 4 * (δ : ℝ)) ^ (Finset.univ (α := ι)).card * (5 ^ A.card)

private theorem Corner.busy_focus (h : Corner δ (Aᶜ) a b) :
    busy A (a + bump A) (b + bump A) = 5 ^ A.card := by
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨e, f⟩ := h.half i (by simpa)
  norm_num [e, f, bump_mem hi]

private theorem Corner.busy_rest (h : Corner δ (Aᶜ) a b) :
    busy (Aᶜ) (a + bump A) (b + bump A) = 1 := by
  refine Finset.prod_eq_one fun i hi => ?_
  simp [bump_notMem (Finset.mem_compl.mp hi), ← Rat.cast_add, h.sum]

private theorem Corner.busy_all (h : Corner δ (Aᶜ) a b) :
    busy Finset.univ (a + bump A) (b + bump A) = 5 ^ A.card := by
  rw [← h.busy_focus, ← mul_one (busy A _ _), ← h.busy_rest]
  exact (Finset.prod_mul_prod_compl _ _).symm

private theorem Corner.signal_focus (h : Corner δ (Aᶜ) a b) (hd : Tiny δ) :
    signal δ A (a + bump A) (b + bump A) = 5 ^ A.card * impact δ ^ (Aᶜ).card := by
  have e (x : ι → ℚ) : ∀ i ∈ Aᶜ, (x + bump A) i = x i := by
    intro i hi
    simp [bump_notMem (Finset.mem_compl.mp hi)]
  rw [signal, h.busy_focus, idle_congr δ (e a) (e b), h.idle_eq hd]

/-- Difference estimate at a bumped corner, for any polynomials obeying
the length law. -/
theorem Corner.compare {S : Span c ι} {P Q : Poly}
    (h : Corner δ (Aᶜ) a b) (hd : Tiny δ)
    (half : DiagLaw S δ A P) (full : DiagLaw S δ Finset.univ Q) :
    (P - Q) (S.diag a b + S.diag (bump A) (bump A)) ≤ loss δ A := by
  have hr (B) : Ready δ B (a + bump A) (b + bump A) :=
    (h.ready hd B).mono Finset.Subset.rfl (le_add_of_nonneg_right (bump_nonneg A))
      (le_add_of_nonneg_right (bump_nonneg A))
  rw [← S.diag_add, Poly.sub_apply]
  apply le_trans (sub_le_sub (half.high (hr _)) (full.low (hr _)))
  rw [h.signal_focus hd, signal_univ, h.busy_all]
  exact le_rfl

end Bump

/-! ## Diagonal extension -/

section Interpolation
variable [Fintype ι]

/-- If the product law holds when the entries in a row are positive
rationals, they can instead be arbitrary reals. -/
private theorem extend (P : Poly) (r : Row c ι) (W : Width) (b : ι → ℝ)
    (h : ∀ a : ι → ℚ, (∀ i, 0 < a i) →
      P (r.diag a + W) = ∏ i, ((a i : ℝ) + b i)) (x : ι → ℝ) :
    P (r.diagR x + W) = ∏ i, (x i + b i) := by
  classical
  let ok (t : ℝ) := t = 1 ∨ t = 2
  suffices H : ∀ A : Finset ι, ∀ a : ι → ℝ, (∀ i ∉ A, ok (a i)) →
      P (r.diagR a + W) = ∏ i, (a i + b i) by
    exact H Finset.univ x (by simp)
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro a ha
    have rat (i) : ∃ q : ℚ, 0 < q ∧ a i = q := by
      rcases ha i (by simp) with e | e
      · exact ⟨1, zero_lt_one, by rw [e, Rat.cast_one]⟩
      · exact ⟨2, by decide, by rw [e, Rat.cast_ofNat]⟩
    choose q hq he using rat
    rw [funext he]
    exact h q hq
  | @insert i A hi ih =>
    intro a ha
    let T := ∏ j ∈ Finset.univ.erase i, (a j + b j)
    let R := P (r.diagR a + W + (r i).sq) - P (r.diagR a + W)
    have e (t : ℝ) (ht : ok t) :
        P (r.diagR a + W) + (t - a i) * R = (t + b i) * T := by
      let z := a + Pi.single i (t - a i)
      have zi : z i = t := by simp [z]
      have zj (j) (hj : j ≠ i) : z j = a j := by simp [z, hj]
      dsimp only [R]
      rw [← axisAffine, ← r.diagR_single, add_right_comm, ← r.diagR_add]
      rw [ih z]
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), zi]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [zj j (Finset.ne_of_mem_erase hj)]
      · intro j hj
        rcases eq_or_ne j i with rfl | ne
        · rwa [zi]
        · rw [zj j ne]
          exact ha j (by simpa [ne])
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    change _ = _ * T
    linear_combination (2 - a i) * e 1 (.inl rfl) + (a i - 1) * e 2 (.inr rfl)

def Target (S : Span c ι) (P : Poly) : Prop :=
  ∀ a b, P (S.diagR a b) = ∏ i, (a i + b i)

theorem target_of_posQ (S : Span c ι) (P : Poly)
    (h : ∀ a b : ι → ℚ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      P (S.diag a b) = busy Finset.univ a b) :
    Target S P := by
  intro a b
  apply extend P S.y (S.z.diagR b) b
  intro a ha
  have hz (z : ι → ℚ) (hz : ∀ i, 0 < z i) :
      P (S.z.diag z + S.y.diag a) = ∏ i, ((z i : ℝ) + (a i : ℝ)) := by
    rw [add_comm]
    exact (h a z ha hz).trans (Finset.prod_congr rfl fun _ _ => add_comm _ _)
  rw [add_comm, extend P S.z (S.y.diag a) (fun i => a i) hz]
  exact Finset.prod_congr rfl fun _ _ => add_comm _ _

end Interpolation

/-! ## Limit -/

variable {J : Type} {l : Filter J}

/-- Series of trials getting finer. -/
structure Fine (l : Filter J) (d : J → ℚ) : Prop where
  small : ∀ j, Tiny (d j)
  lim : Tendsto (fun j => (d j : ℝ)) l (𝓝 0)

namespace Fine
variable {d : J → ℚ} (h : Fine l d)
include h

theorem tendsto_plus : Tendsto (fun j => 1 + 4 * (d j : ℝ)) l (𝓝 1) := by
  simpa using (h.lim.const_mul 4).const_add 1

theorem tendsto_minus : Tendsto (fun j => 1 - 4 * (d j : ℝ)) l (𝓝 1) := by
  simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h.lim.const_mul 4)

theorem tendsto_tip : Tendsto (fun j => (tip (d j) : ℝ)) l (𝓝 0) := by
  simpa [tip] using h.lim.mul h.tendsto_plus

theorem tendsto_impact : Tendsto (fun j => impact (d j)) l (𝓝 1) := by
  simpa [impact] using h.tendsto_plus.mul ((tendsto_const_nhds (x := 1)).sub h.tendsto_tip)

variable [Fintype ι]

theorem ready {a b : ι → ℚ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (A) :
    ∀ᶠ j in l, Ready (d j) A a b := by
  have ht : Tendsto (fun j => 3 * (d j : ℝ)) l (𝓝 0) := by simpa using h.lim.const_mul 3
  have e {x : ι → ℚ} (hx : ∀ i, 0 < x i) : ∀ᶠ j in l, ∀ i, 3 * d j ≤ x i := by
    rw [eventually_all]
    intro i
    filter_upwards [ht.eventually_le_const (Rat.cast_pos.mpr (hx i))] with j hj
    exact_mod_cast hj
  filter_upwards [e ha, e hb] using fun j => Ready.big (h.small j)

variable [DecidableEq ι]

theorem tendsto_loss (A : Finset ι) : Tendsto (fun j => loss (d j) A) l (𝓝 0) := by
  let z : ℝ := 5 ^ A.card
  simpa [loss] using
    ((h.tendsto_plus.pow A.card).mul
      ((h.tendsto_impact.pow (Aᶜ).card).const_mul z)).sub
      ((h.tendsto_minus.pow (Fintype.card ι)).mul_const z)

variable {S : Span c ι} {P : J → Poly}

theorem tendsto_diag (hlaw : ∀ j, DiagLaw S (d j) Finset.univ (P j))
    {a b} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Tendsto (fun j => P j (S.diag a b)) l (𝓝 (busy Finset.univ a b)) := by
  let n := (Finset.univ (α := ι)).card
  rw [← one_mul (busy ..), ← one_pow n (M := ℝ)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((h.tendsto_minus.pow n).mul_const _) ((h.tendsto_plus.pow n).mul_const _)
  · filter_upwards [h.ready ha hb Finset.univ] with j hj
    simpa only [signal_univ] using (hlaw j).low hj
  · filter_upwards [h.ready ha hb Finset.univ] with j hj
    simpa only [signal_univ] using (hlaw j).high hj

theorem target [l.NeBot] (hlaw : ∀ j, DiagLaw S (d j) Finset.univ (P j))
    {Q : Poly} (ht : Tendsto P l (𝓝 Q)) : Target S Q :=
  target_of_posQ S Q fun _ _ ha hb =>
    tendsto_nhds_unique (Poly.tendsto_iff.mp ht _) (h.tendsto_diag hlaw ha hb)

end Fine
end OAI.NumberTheory.BSD.C06.Pair
