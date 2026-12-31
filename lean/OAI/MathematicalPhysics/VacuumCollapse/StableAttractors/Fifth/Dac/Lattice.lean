module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Moment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitCommands
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall.FifthPlotOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPolarSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# DAC lattice readout and encoding

Superpose single-site output contributions to realize the effective token.
* Sparse hyperfinite sums from halo-localized contributions: no loss,
  also through a linear-in-powers transfer.
* Cubical grids. Fine spacing tiles with the trial tents.
* Readout: weighted sum of blurred site responses on the fine grid.
  Sharp bound by commuting blur back out. Nonzero at nominal input using
  the trial-error aggregate estimate and near-one transfer.
* For smooth-enough payloads the sum is invariant to lattice offsets
  (periodic plot). Dually this lets us (1) prove moving-label plot
  covariance, and (2) replace by a coarse-grid sum.
* Prescribing an array to realize this sum by ternary site responses,
  using a one-dimensional coding oracle along short rows anchored at the
  coarse grid sites (`Moment.lean`, `exists_oracle`).
* For general separated signed arrays, a central pilot and corresponding
  pared cut fields, using locality. Then full feedback and comparison on
  low LF. The closed output matches the corresponding sum of blurred
  site responses.
* Certify DAC oscillator and realize token via encoded arrays. Assemble
  payload contract for all installed hardware.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

open scoped Dominance Price

open Scale
open Ep (K RefTime)
open scoped Accelerate FastAdditive

private theorem negl_trans {E : Type} [NormedAddCommGroup E] {x y z : ℋ E}
    (h : K.Negl (x - y)) (h' : K.Negl (y - z)) : K.Negl (x - z) := by
  simpa only [sub_add_sub_cancel] using h.add h'

/-!
## Sparse hyperfinite sums

Localized contributions can be summed over moderately many sites at no
cost when only subpower-many are in any one halo. We use this for both
dense and separated arrays. Slice at a threshold so that even in bulk the
smaller terms contribute at most the desired bound; then only a thin set
exceeds threshold. This gives pointwise bounds (`Sparse.pays`); the upgrade
to caps (`Sparse.rapid`) is by coarse estimates for the higher derivatives
and then renewing.
-/

section
open scoped Classical

variable {ι : Type} {d b a : ℝ}

abbrev count (s : Finset ι) : ℝ := s.card

abbrev Small (s : ℋ (Finset ι)) : Prop := K.Modt (count s)

/-- No more than subpower-many sites in any given halo. -/
structure Sparse (d : ℝ) (s : ℋ (Finset (X 3))) : Prop where
  small : Small s
  thin {t : ℋ (Finset (X 3))} (ht : Ev (t ⊆ s)) (z : ℋ (X 3))
    (hz : ∀ i : ℋ (X 3), Ev (i ∈ t) → Halo d z i) :
    K.Bd 0 (count t)

variable {s t : ℋ (Finset (X 3))}

theorem count_mono (hs : K.Bd b (count s)) (ht : Ev (t ⊆ s)) : K.Bd b (count t) :=
  hs.mono_left (by
    evt [ht]
    simp only [count, Real.norm_natCast, Nat.cast_le]
    exact Finset.card_le_card ht)

theorem Small.mono (hs : Small s) (ht : Ev (t ⊆ s)) : Small t :=
  hs.elim (fun b hb => ⟨b, count_mono hb ht⟩)

theorem mem_subset (ht : Ev (t ⊆ s)) {i : ℋ (X 3)} (hi : Ev (i ∈ t)) : Ev (i ∈ s) := by
  evt [ht, hi]
  exact ht hi

theorem Sparse.mono (hs : Sparse d s) (ht : Ev (t ⊆ s)) : Sparse d t :=
  ⟨hs.small.mono ht, fun hu => hs.thin (by evt [ht, hu]; exact hu.trans ht)⟩

variable {E : Type} [NormedAddCommGroup E] {z : ℋ (X 3)}

theorem Sparse.bd (hs : Sparse d s) {x : ℋ (X 3 → E)}
    (hx : ∀ i : ℋ (X 3), Ev (i ∈ s) → K.Bd b (x i)) (z : ℋ (X 3))
    (hz : ∀ i : ℋ (X 3), Ev (i ∈ s) → ¬ Halo d z i → K.Negl (x i)) :
    K.Bd b (∑ i ∈ s, x i) := by
  obtain ⟨a, ha⟩ := hs.small
  let t : ℋ (Finset (X 3)) := s.filter fun i => K.val ^ (b - a) ≤ ‖x i‖
  let t' : ℋ (Finset (X 3)) := s.filter fun i => ¬ K.val ^ (b - a) ≤ ‖x i‖
  have ht : Ev (t ⊆ s) := Ev.all (fun hi => Finset.filter_subset _ _ hi)
  have ht' : Ev (t' ⊆ s) := Ev.all (fun hi => Finset.filter_subset _ _ hi)
  have hb := hs.thin ht z fun i hi => by
    by_contra h
    have hL : K.Lo (b - a) (x i) := .of_ge (hi.mono fun hi => (Finset.mem_filter.mp hi).2)
    exact hL.not_negl (hz i (mem_subset ht hi) h)
  have h₁ := Bd.hsum_zero hb (fun i hi => hx i (mem_subset ht hi))
  have h₂ := Bd.hsum (count_mono ha ht') (b := b - a) (f := x)
    (fun i hi => .of_le (hi.mono fun hi => le_of_not_ge (Finset.mem_filter.mp hi).2))
  rw [add_sub_cancel] at h₂
  exact (h₁.add h₂).congr (Ev.all (Finset.sum_filter_add_sum_filter_not ..))

theorem Sparse.pays (hs : Sparse d s) {x : ℋ (X 3 → X 3 → E)}
    (hx : ∀ i : ℋ (X 3), Ev (i ∈ s) → K.Pays b (x i))
    (hl : ∀ i : ℋ (X 3), Ev (i ∈ s) → Localized d i (x i)) :
    K.Pays b (∑ i ∈ s, x i) := by
  intro z
  simp only [Finset.sum_apply]
  exact hs.bd (fun i hi => hx i hi z) z (fun i hi => hl i hi z)

theorem Sparse.rapid [NormedSpace ℝ E] (hs : Sparse d s) {x : ℋ (X 3 → X 3 → E)}
    (hx : ∀ i : ℋ (X 3), Ev (i ∈ s) → K.Rapid a b (x i))
    (hl : ∀ i : ℋ (X 3), Ev (i ∈ s) → Localized d i (x i)) :
    K.Rapid a b (∑ i ∈ s, x i) := by
  obtain ⟨_, hh⟩ := hs.small
  exact (Rapid.hsum hh hx).renew (hs.pays (fun _ hi => (hx _ hi).pays) hl)

/-- View a negligible value as a vanishing profile for reading
its socket components. -/
theorem Localized.away {x : ℋ Profile} (hx : Localized d z x) {y : ℋ (X 3)}
    (hy : ¬ Halo d y z) : K.Vanish (fun _ : X 3 => x y) :=
  fun _ => hx y hy

theorem Localized.smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {x : ℋ (X 3 → E)} (hx : Localized d z x) {k : ℋ 𝕜} (hk : K.Modt k) :
    Localized d z (k • x) :=
  fun y hy => hk.smul_negl (hx y hy)

section
variable [Epoch] [Ep.SplitGood]

namespace Sparse
variable (hs : Sparse d s) {x : ℋ (X 3 → Profile)} {δ : ℝ} {p : ℋ Socket}
  (hx : ∀ i : ℋ (X 3), Ev (i ∈ s) → Fit p δ a b (x i))
  (hl : ∀ i : ℋ (X 3), Ev (i ∈ s) → Localized d i (x i))
include hs hx hl

theorem fit : Fit p δ a b (∑ i ∈ s, x i) := by
  refine ⟨⟨?_, ?_, ?_⟩, hs.rapid (fun i hi => (hx i hi).rapid) hl⟩
  all_goals simp only [map_sum]
  · exact hs.pays (fun i hi => (hx i hi).pos) (fun i hi y hy => ((hl i hi).away hy).pos p y)
  · exact hs.pays (fun i hi => (hx i hi).neg) (fun i hi y hy => ((hl i hi).away hy).negRead p y)
  · exact hs.pays (fun i hi => (hx i hi).debris) (fun i hi y hy => ((hl i hi).away hy).debris p y)

theorem smul_fit {k : ℋ (X 3 → ℂ)} (hk : ∀ i : ℋ (X 3), K.Bd 0 (k i)) :
    Fit p δ a b (∑ i ∈ s, k i • x i) :=
  hs.fit (fun i hi => (hx i hi).smul_zero (hk i))
    (fun i hi => (hl i hi).smul (hk i).modt)

end Sparse

variable {q r v : ℝ} {m : ℋ Machine} {f : ℋ LF}

/-- Commute blur through sparse sums of pre-blur site responses. All
sub-sums fit, so we can use linearity even on hyperfinite sums. -/
theorem Live.blur_sum [Ladder] (h : Live q r m) (hf : Sharp v f) (n : ℋ ℤ)
    (hs : Sparse Ep.m s) (hc : ∀ i : ℋ (X 3), Ev (i ∈ s) → Ev (‖i‖ ≤ r))
    {k : ℋ (X 3 → ℂ)} (hk : ∀ i : ℋ (X 3), K.Bd 0 (k i)) :
    let x : ℋ Profile := ∑ i ∈ s, k i • m.before q i f n
    PUnit m.via x ∧ K.Similar (m.blur f n x) (∑ i ∈ s, k i • m.after q i f n) := by
  have fit (t : ℋ (Finset (X 3))) (ht : Ev (t ⊆ s)) := (hs.mono ht).smul_fit
    (x := fun i => m.before q i f n)
    (fun i hi => h.before_fit hf (hc i (mem_subset ht hi)) n)
    (fun i hi => h.before_loc hf (hc i (mem_subset ht hi)) n) hk
  refine ⟨fit s (by simp), fun z => ?_⟩
  simp only [Pi.sub_apply, Finset.sum_apply]
  exact map_hsum_of_add_on (f := fun x => m.blur f n x z) hs.small
    ((h.hw.blur.loc hf n).zero z) (fun t ht i hi _ =>
      h.hw.blur_linear hf.low hf.good n (h.before_fit hf (hc i hi) n) (fit t ht) (hk i) z)

end

/-!
## Cubical grids

Counting and sparsity; dividing into residues; constancy of periodic plots;
exact tiling with the trial tents.
-/

abbrev Z3 := Fin 3 → ℤ

def cell (h : ℝ) : Z3 →+ X 3 where
  toFun i := fun j => h * i j
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [mul_add]

theorem cell_apply (h : ℝ) (i : Z3) (j : Fin 3) : cell h i j = h * i j := rfl

def lattice (h : ℝ) : AddSubgroup (X 3) := (cell h).range

variable {h r : ℝ} {x y : X 3}

theorem cell_injective (hh : 0 < h) : Function.Injective (cell h) := by
  intro i j he
  funext k
  exact Int.cast_injective (α := ℝ) (mul_left_cancel₀ hh.ne' (congrFun he k))

theorem lattice_norm_ge (hx : x ∈ lattice h) (hx' : x ≠ 0) (hh : 0 < h) :
    h ≤ ‖x‖ := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨k, hk⟩ : ∃ k, i k ≠ 0 := by
    by_contra! he
    exact hx' (by rw [show i = 0 from funext he, map_zero])
  have h₁ : (1 : ℝ) ≤ |(i k : ℝ)| := by
    exact_mod_cast Int.one_le_abs hk
  apply le_trans _ (norm_le_pi_norm (cell h i) k)
  rw [cell_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
  exact le_mul_of_one_le_right hh.le h₁

def zRange (a b : ℝ) : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋

def box (h r : ℝ) (x : X 3) : Finset Z3 :=
  Fintype.piFinset fun k => zRange ((-r - x k) / h) ((r - x k) / h)

/-- Grid of sites, step `h`, crop radius `r`, grid offset `x`. -/
def grid (h r : ℝ) (x : X 3) : Finset (X 3) :=
  (box h r x).image (fun i => cell h i + x)

theorem mem_box (hh : 0 < h) (i : Z3) :
    i ∈ box h r x ↔ ‖cell h i + x‖ ≤ r := by
  rw [box, Fintype.mem_piFinset, pi_norm_le_iff_of_nonempty]
  refine forall_congr' (fun k => ?_)
  rw [zRange, Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀' hh, le_div_iff₀' hh,
    Pi.add_apply, cell_apply, Real.norm_eq_abs, abs_le, sub_le_iff_le_add, le_sub_iff_add_le]

theorem mem_grid (hh : 0 < h) :
    y ∈ grid h r x ↔ y - x ∈ lattice h ∧ ‖y‖ ≤ r := by
  rw [grid, Finset.mem_image]
  simp only [mem_box hh]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, (add_sub_cancel_right ..).symm⟩, hi⟩
  · rintro ⟨⟨i, he⟩, hy⟩
    rw [eq_sub_iff_add_eq] at he
    exact ⟨i, by rwa [he], he⟩

theorem zRange_count (hle : a ≤ b) : count (zRange a b) ≤ 1 + (b - a) := by
  rw [count, zRange, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg]
  · push_cast
    price only [Int.floor_le b, Int.le_ceil a]
  · rw [sub_nonneg, Int.ceil_le]
    push_cast
    exact hle.trans (Int.lt_floor_add_one b).le

theorem grid_count (hh : 0 < h) (hr : 0 ≤ r) :
    count (grid h r x) ≤ (1 + 2 * r / h) ^ 3 := by
  rw [count, grid]
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  rw [box, Fintype.card_piFinset, Nat.cast_prod,
    show (1 + 2 * r / h) ^ 3 = ∏ _i : Fin 3, (1 + 2 * r / h) by simp]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => ?_)
  exact (zRange_count (by price only [hr, hh])).trans (by price only)

theorem grid_count_loc (hh : 0 < h) {b : ℝ} (hb : 0 ≤ b)
    {t : Finset (X 3)} (ht : t ⊆ grid h r x) (hy : ∀ z ∈ t, ‖y - z‖ ≤ b) :
    count t ≤ (1 + 2 * b / h) ^ 3 := by
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (· - y) ?_
    (sub_left_injective.injOn))) (grid_count (x := x - y) hh hb)
  intro z hz
  refine (mem_grid hh).mpr ?_
  rw [sub_sub_sub_cancel_right, norm_sub_rev]
  exact ⟨((mem_grid hh).mp (ht hz)).1, hy z hz⟩

theorem grid_sparse {h : ℋ ℝ} (hh : Ev (0 < h)) (hl : K.Lo (-d) h)
    (hr : 0 ≤ r) (x : ℋ (X 3)) :
    Sparse d (grid h r x) := by
  constructor
  · have he : Ev (‖count (grid h r x)‖ ≤ (1 + 2 * r / h) ^ 3) := by
      evt [hh]
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact grid_count hh hr
    unfold Small
    dominance only [hl, he]
  · intro t ht y hy
    -- All points chosen from t are in the halo of y.
    -- Put them all in one ball with a subpower loss.
    obtain ⟨c, hc, he⟩ := Gauge.Dom.uniform (x := fun z => y - z)
      (a := fun _ => K.val ^ (-d)) (fun z hz => (hy z hz).dom)
    have hle : Ev (‖count t‖ ≤ (1 + 2 * (c * |K.val ^ (-d)|) / h) ^ 3) := by
      evt [hh, ht, he]
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact grid_count_loc hh (mul_nonneg (zero_le_one.trans he.1) (abs_nonneg _)) ht he.2
    dominance only [hc, hl, hle]

theorem grid_offset (hh : 0 < h) (hy : y ∈ lattice h) :
    grid h r (x + y) = grid h r x := by
  ext z
  rw [mem_grid hh, mem_grid hh, ← sub_sub, sub_eq_add_neg (z - x),
    (lattice h).add_mem_cancel_right (neg_mem hy)]

/-- Moving the argument versus moving the grid. -/
theorem grid_sum_move {A : Type} [AddCommMonoid A] {f : X 3 → A}
    (hf : ∀ z, f z ≠ 0 → ‖z‖ ≤ a) (hh : 0 < h) (hr : a + ‖y‖ ≤ r) :
    ∑ z ∈ grid h r x, f (z + y) = ∑ z ∈ grid h r (x + y), f z := by
  refine Finset.sum_bij_ne_zero (fun z _ _ => z + y) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro z hz hn
    rw [mem_grid hh, add_sub_add_right_eq_sub]
    exact ⟨((mem_grid hh).mp hz).1, (hf _ hn).trans (by price only [hr])⟩
  · exact fun _ _ _ _ _ _ he => add_right_cancel he
  · intro z hz hn
    refine ⟨z - y, ?_, by rwa [sub_add_cancel], sub_add_cancel ..⟩
    rw [mem_grid hh, sub_right_comm, sub_sub]
    exact ⟨((mem_grid hh).mp hz).1,
      (norm_sub_le ..).trans (by price only [hf z hn, hr])⟩

def residues (p : ℕ) : Finset Z3 :=
  Fintype.piFinset fun _ => Finset.Ico 0 p

theorem residues_card (p : ℕ) : (residues p).card = p ^ 3 := by
  simp [residues, Fintype.card_piFinset]

theorem mem_residues {p : ℕ} {j : Z3} :
    j ∈ residues p ↔ ∀ k, 0 ≤ j k ∧ j k < p := by
  simp only [residues, Fintype.mem_piFinset, Finset.mem_Ico]

theorem cell_div (p : ℕ) (i j : Z3) :
    cell (p * h) i + cell h j = cell h (fun k => p * i k + j k) := by
  funext k
  simp only [cell_apply, Pi.add_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

theorem lattice_mul_add {p : ℕ} (hx : x ∈ lattice (p * h)) (j : Z3) :
    x + cell h j ∈ lattice h := by
  obtain ⟨i, rfl⟩ := hx
  exact ⟨_, (cell_div ..).symm⟩

/-- Decomposition of a fine grid point into coarse + residue is unique. -/
theorem residue_unique (hh : 0 < h) {p : ℕ} {i j : Z3}
    (hx : x ∈ lattice (p * h)) (hy : y ∈ lattice (p * h))
    (hi : i ∈ residues p) (hj : j ∈ residues p)
    (he : x + cell h i = y + cell h j) :
    i = j := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  rw [cell_div, cell_div] at he
  funext k
  have hi := mem_residues.mp hi k
  have hj := mem_residues.mp hj k
  simpa only [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hi.1 hi.2, Int.emod_eq_of_lt hj.1 hj.2]
    using congrArg (· % (p : ℤ)) (congrFun (cell_injective hh he) k)

/-- Decompose fine-grid sum into coarse subgrid sums. -/
theorem grid_sum_residues {A : Type} [AddCommMonoid A] (f : X 3 → A)
    (hh : 0 < h) {p : ℕ} (hp : 0 < p) :
    ∑ j ∈ residues p, ∑ z ∈ grid (p * h) r (cell h j), f z =
      ∑ z ∈ grid h r 0, f z := by
  have hh' : 0 < p * h := by positivity
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have he : ((residues p).biUnion fun j => grid (p * h) r (cell h j)) = grid h r 0 := by
    ext z
    simp only [Finset.mem_biUnion, mem_residues, mem_grid hh, mem_grid hh', sub_zero]
    constructor
    · rintro ⟨j, -, hj, hz⟩
      exact ⟨by simpa only [sub_add_cancel] using lattice_mul_add hj j, hz⟩
    · rintro ⟨⟨i, rfl⟩, hz⟩
      refine ⟨(fun k => i k % p), (fun k => ⟨Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩),
        ⟨(fun k => i k / p), ?_⟩, hz⟩
      rw [eq_sub_iff_add_eq, cell_div]
      exact congrArg _ (funext fun k => Int.mul_ediv_add_emod ..)
  rw [← he, Finset.sum_biUnion]
  intro j hj j' hj' hne
  refine Finset.disjoint_left.mpr (fun z hz hz' => hne ?_)
  exact residue_unique hh ((mem_grid hh').mp hz).1 ((mem_grid hh').mp hz').1 hj hj'
    ((sub_add_cancel ..).trans (sub_add_cancel ..).symm)

end

def step (h : ℝ) (i : Fin 3) : X 3 := h • (Pi.single i 1 : X 3)

theorem cell_single (h : ℝ) (i : Fin 3) (n : ℤ) :
    cell h (Pi.single i n) = (n : ℝ) • step h i := by
  funext k
  by_cases he : k = i <;> simp [cell_apply, step, he, mul_comm]

theorem lattice_step (h : ℝ) (i : Fin 3) (n : ℤ) :
    (n : ℝ) • step h i ∈ lattice h :=
  ⟨_, cell_single ..⟩

theorem sum_steps {h : ℝ} (hh : 0 < h) (y : X 3) :
    ∑ i, (y i / h) • step h i = y := by
  simp only [step, div_mul_cancel₀ _ hh.ne', ← Pi.single_smul, smul_eq_mul,
    mul_one, Finset.univ_sum_single]

/-- Constancy (in powers) on a torus, given plots on every coordinate loop.
Note that `h` too is internal. -/
theorem periodic_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℋ (X 3 → E)} {h : ℋ ℝ} (hh : Ev (0 < h))
    (period : Ev (∀ x y, y ∈ lattice h → g (x + y) = g x))
    (hp : ∀ x : ℋ (X 3), ∀ i : Fin 3, K.Plot .arc (fun t => g (x + t • step h i))) :
    ∀ y : ℋ (X 3), K.Negl (g y - g 0) := by
  have he (x : ℋ (X 3)) (i : Fin 3) (t : ℋ ℝ) :
      K.Negl (g (x + t • step h i) - g x) := by
    have h₁ := K.const_mag (one_ne_zero (α := ℝ))
    have ht : K.Bd 0 (Int.fract t) := by
      refine Bd.of_le ?_
      evt []
      rw [Real.rpow_zero, Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    refine ((hp x i).period h₁.bd h₁.lo.not_negl ?_ ht).congr ?_
    · intro s _
      refine Negl.zero.congr ?_
      evt [period]
      have hl := lattice_step h i 1
      rw [Int.cast_one] at hl
      rw [add_smul, ← add_assoc, period _ _ hl, sub_self]
    · evt [period]
      rw [zero_smul, add_zero]
      have he := period (x + Int.fract t • step h i) _ (lattice_step h i ⌊t⌋)
      rw [add_assoc, ← add_smul, Int.fract_add_floor] at he
      rw [he]
  intro y
  have hy (s : Finset (Fin 3)) :
      K.Negl (g (∑ i ∈ s, (y i / h) • step h i) - g 0) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, sub_self]
      exact .zero
    | @insert i s hi ih =>
      refine (negl_trans (he _ i (y i / h)) ih).congr ?_
      evt []
      rw [Finset.sum_insert hi, add_comm]
  refine (hy Finset.univ).congr ?_
  evt [hh]
  rw [sum_steps hh]

section
open Grating

private def hat (x : ℝ) (i : ℤ) := tent (0.01 * (x - i))

private theorem hat_sum {x r : ℝ} (hr : |x| + 1 ≤ r) :
    ∑ i ∈ zRange (-r) r, hat x i = 100 := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  have hs : ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ) ⊆ zRange (-r) r := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, zRange, Finset.mem_Icc,
      Int.ceil_le, Int.le_floor, Int.cast_add, Int.cast_one]
    price only [hl, hu, hr]
  rw [← Finset.sum_subset hs, Finset.sum_pair (by omega)]
  · rw [hat, hat, Int.cast_add, Int.cast_one, ← sub_sub, mul_sub _ _ 1, mul_one]
    exact tent_add (by price only [hl]) (by price only [hu])
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    apply tent_zero
    by_contra! h
    have hi₁ : ⌊x⌋ < i + 1 := Int.floor_lt.mpr (by push_cast; price only [h])
    have hi₂ : i - 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; price only [h])
    omega

variable [Epoch]

/-- Fine averaging grid: the trial tent spacing. -/
def fine : ℋ ℝ := 0.01 * σ

theorem fine_pos [Cur] : 0 < fine := mul_pos (by norm_num) σ_pos

variable [Cur]

private theorem trial_grid_value (i : Z3) (x : X 3) :
    bump (rel (cell fine i) x) = ∏ k, hat (x k / fine) (i k) := by
  unfold bump
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [rel, Pi.smul_apply, Pi.sub_apply, cell_apply, smul_eq_mul, hat]
  congr 1
  unfold fine
  price only [σ_pos]

theorem bump_grid_sum {x : X 3} {r : ℝ} (hr : ‖x‖ + fine ≤ r) :
    ∑ c ∈ grid fine r 0, bump (rel c x) = 100 ^ 3 := by
  simp only [grid, add_zero, box, Pi.zero_apply, sub_zero]
  rw [Finset.sum_image (cell_injective fine_pos).injOn]
  simp only [trial_grid_value]
  rw [← Finset.prod_univ_sum (f := fun k => hat (x k / fine))]
  rw [show (100 : ℝ) ^ 3 = ∏ _k : Fin 3, (100 : ℝ) by simp]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [neg_div]
  exact hat_sum (by price only [fine_pos, hr, norm_le_pi_norm x k])

/-- Exact tiling on the fine grid. -/
theorem trial_grid_sum {x : X 3} {r : ℝ} (hr : ‖x‖ + fine ≤ r) :
    ∑ c ∈ grid fine r 0, trial c x = 100 ^ 3 := by
  unfold trial
  rw [← Complex.ofReal_sum, bump_grid_sum hr, Complex.ofReal_pow, Complex.ofReal_ofNat]

theorem trial_grid_bound (x : X 3) (r : ℝ) :
    ∑ c ∈ grid fine r 0, ‖trial c x‖ ≤ 100 ^ 3 := by
  have he (c) : ‖trial c x‖ = bump (rel c x) := by
    rw [trial, Complex.norm_real, Real.norm_of_nonneg (bump_mem _).1]
  simp only [he]
  rw [← bump_grid_sum (le_max_right r (‖x‖ + fine))]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (bump_mem _).1)
  intro c hc
  rw [mem_grid fine_pos] at hc ⊢
  exact ⟨hc.1, hc.2.trans (le_max_left ..)⟩

end

/-!
## Smooth crop
-/

private def cropBump (r : ℝ) : ContDiffBump (0 : X 3) :=
  if h : 0 < r then ⟨r / 4, r / 2, by price only [h], by price only [h]⟩
  else ⟨1, 2, one_pos, by norm_num⟩

/-- Fixed bump to crop payloads, including fine volume factor.
Fallback parameters if radius isn't positive. -/
@[no_expose] def crop (r : ℝ) (x : X 3) : ℂ := 0.01 ^ 3 * cropBump r x

section
variable {r : ℝ}

theorem crop_le (x : X 3) : ‖crop r x‖ ≤ 0.01 ^ 3 := by
  have h : ‖(0.01 : ℂ)‖ = 0.01 := by norm_num
  rw [crop, norm_mul, norm_pow, h, Complex.norm_real, Real.norm_of_nonneg (cropBump r).nonneg]
  exact mul_le_of_le_one_right (by positivity) (cropBump r).le_one

theorem crop_const (hr : 0 < r) {x : X 3} (hx : ‖x‖ ≤ r / 4) : crop r x = 0.01 ^ 3 := by
  rw [crop, (cropBump r).one_of_mem_closedBall _, Complex.ofReal_one, mul_one]
  rwa [Metric.mem_closedBall, dist_zero_right, cropBump, dite_eq_left hr]

theorem crop_zero (hr : 0 < r) {x : X 3} (hx : r / 2 ≤ ‖x‖) : crop r x = 0 := by
  rw [crop, (cropBump r).zero_of_le_dist _, Complex.ofReal_zero, mul_zero]
  rwa [dist_zero_right, cropBump, dite_eq_left hr]

theorem crop_sym (x : ℋ (X 3)) : K.Sym 0 0 (crop r) x :=
  K.sym_cutoff (((cropBump r).hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (cropBump r).contDiff)) x

theorem crop_bd (x : ℋ (X 3)) : K.Bd 0 (crop r x) :=
  (crop_sym x).kval

/-!
## Readout

The token on any payload is the sum on a fine grid of site contributions
`after` with coefficients the cropped payload samples (including volume
factor). We also form the same sum on other grids for use in the coding
interface; volume-ratio adjustments are external to `quad`.
-/

/-- Crop the finite grid a little farther out than the payload mask,
leaving room to vary lattice offset continuously. -/
def net (r h : ℝ) (x : X 3) : Finset (X 3) := grid h (3 * r / 4) x

def sample (r : ℝ) (F : Scalar) (c : X 3) : ℂ :=
  crop r c * F c

variable [Epoch]

namespace Machine

variable [Cur] (m : Machine)

/-- Quadrature on the given grid with fine volume factor. -/
def quad (q r h : ℝ) (x : X 3) (f : LF) (n : ℤ) : Scalar →ₗ[ℂ] Profile where
  toFun F := ∑ c ∈ net r h x, sample r F c • m.after q c f n
  map_add' _ _ := by simp only [sample, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [sample, Pi.smul_apply, mul_smul_comm, RingHom.id_apply, Finset.smul_sum, smul_assoc]

/-- Effective linear readout of a DAC machine. -/
def readout (q r : ℝ) : Token := m.quad q r fine 0

/-- Companion sum of pre-blur profiles. -/
def earlySum (q r : ℝ) (f : LF) (n : ℤ) (F : Scalar) : Profile :=
  ∑ c ∈ net r fine 0, sample r F c • m.before q c f n

theorem quad_eq (q r h : ℝ) (x : X 3) (f : LF) (n : ℤ) (F : Scalar) :
    m.quad q r h x f n F = ∑ c ∈ net r h x, sample r F c • m.after q c f n := rfl

end Machine

theorem fine_mag : K.Mag (-Ep.m) fine := by
  simpa only [zero_add] using! (K.const_mag (by norm_num : (0.01 : ℝ) ≠ 0)).mul σ_mag

variable {v q b : ℝ} {m : ℋ Machine} {f g : ℋ LF} {F : ℋ Scalar}
  {h : ℋ ℝ} {x c u : ℋ (X 3)}

section
omit [Epoch]

theorem sample_bd (hF : K.Pays b F) (c : ℋ (X 3)) : K.Bd (-b) (sample r F c) := by
  simpa only [zero_add] using! (crop_bd (r := r) c).mul (hF c)

theorem sample_unit (hF : K.Pays 0 F) (c : ℋ (X 3)) : K.Bd 0 (sample r F c) := by
  simpa only [neg_zero] using sample_bd (r := r) hF c

theorem tiny_quarter (hr : 0 < r) (hu : K.Fine 0 u) : Ev (‖u‖ ≤ r / 4) := by
  obtain ⟨e, he, hu⟩ := hu.exists_bd
  dominance only [he, hu, hr]

end

/-- Suitable quadrature spacing: gives sparsity at site scale, is tiny on blur scale. -/
structure Mesh (h : ℋ ℝ) : Prop where
  pos : Ev (0 < h)
  lo : K.Lo (-Ep.m) h
  tiny : K.Fine M h

namespace Mesh

variable (mesh : Mesh h)
include mesh

theorem sparse (hr : 0 < r) (x : ℋ (X 3)) : Sparse Ep.m (net r h x) :=
  grid_sparse mesh.pos mesh.lo (by price only [hr]) x

theorem bound (hc : Ev (c ∈ net r h x)) : Ev (‖c‖ ≤ 3 * r / 4) := by
  evt [mesh.pos, hc] with hh hc
  exact ((mem_grid hh).mp hc).2

theorem along (hr : 0 < r) (hc : Ev (c ∈ net r h x))
    (hu : K.Fine 0 u) : Along r c u := by
  intro t ht
  evt [mesh.bound hc, tiny_quarter hr (hu.smul ht)] with hc hu
  exact (norm_add_le ..).trans ((add_le_add hc hu).trans (by price only))

theorem step_fine (i : Fin 3) : K.Fine M (step h i) := by
  simpa only [sub_zero] using! mesh.tiny.smul_bd (K.const_bd (Pi.single i 1 : X 3))

end Mesh

theorem fine_mesh : Mesh fine :=
  ⟨Ev.all fine_pos, fine_mag.lo,
    fine_mag.bd.fine (by price only [show 0 < Ep.ε from Epoch.tiny_pos _])⟩

theorem fine_mem (hc : Ev (c ∈ net r fine 0)) : Ev (‖c‖ ≤ r) := by
  evt [fine_mesh.bound hc] with hc
  price only [hc]

namespace Live

variable (hm : Live q r m)
include hm

theorem sparse : Sparse Ep.m (net r fine 0) :=
  fine_mesh.sparse hm.cal.radius 0

variable [Ep.SplitGood] [Ladder]

theorem early (hf : Sharp v f) (hF : K.Pays 0 F) (n : ℋ ℤ) :
    PUnit m.via (m.earlySum q r f n F) ∧
      K.Similar (m.blur f n (m.earlySum q r f n F)) (m.readout q r f n F) :=
  hm.blur_sum hf n hm.sparse (fun _ hc => fine_mem hc) (sample_unit hF)

/-- No loss in powers. Combine a crude sum estimate for high derivatives
with sharp value bound via pre-blur sparse sum and commuting through blur. -/
theorem readout_unit (hf : Sharp v f) (hF : K.Pays 0 F) (n : ℋ ℤ) :
    Fit m.dst 0.95 M 0 (m.readout q r f n F) := by
  obtain ⟨a, ha⟩ := hm.sparse.small
  have hz : Fit m.dst 0.95 M (0 - a) (m.readout q r f n F) :=
    Fit.hsum ha (fun c hc =>
      (hm.after_fit hf (fine_mem hc) n).smul_zero (sample_unit hF c))
  obtain ⟨he, he'⟩ := hm.early hf hF n
  have hu := hm.hw.blur.fit hf.low hf.good n he
  have hs := (Split.of_vanish he'.symm.vanish).add hu.toSplit
  simp only [sub_add_cancel] at hs
  exact hz.renew (by norm_num) hs

theorem readout_fit (hf : Sharp v f) (hF : K.Pays b F) (n : ℋ ℤ) :
    Fit m.dst 0.95 M b (m.readout q r f n F) := by
  have hu := hF.smul (K.pow_mag b).bd
  rw [sub_self] at hu
  have he := (hm.readout_unit hf hu n).smul (K.pow_mag b).inv.bd
  rw [zero_sub, neg_neg] at he
  refine he.congr ?_
  evt []
  rw [LinearMap.map_smul_of_tower, inv_smul_smul₀ (Real.rpow_pos_of_pos K.pos b).ne']

theorem readout_zero (hf : Sharp v f) (hF : K.Pays b F) (n : ℋ ℤ) (x : ℋ (X 3))
    (hx : ∀ y : ℋ (X 3), Halo M y x → K.Negl (F y)) :
    K.Negl (m.readout q r f n F x) := by
  simp only [Machine.readout, Machine.quad_eq, Finset.sum_apply, Pi.smul_apply]
  refine Negl.hsum hm.sparse.small (fun c hc => ?_)
  by_cases h : Halo M x c
  · intro a
    unfold sample
    dominance only [crop_bd (r := r) c, hx c h.symm,
      (hm.after_fit hf (fine_mem hc) n).pays x]
  · exact (hm.after_loc hf (fine_mem hc) n).smul (sample_bd hF c).modt x h

theorem readout_sync (hf : Sharp v f) (hg : Sharp v g)
    (τ : RefTime) (he : τ.Agrees Ep.lfView f g) (n : ℋ ℤ) (hn : τ.has (Ep.mark n))
    (hF : K.Pays b F) :
    K.Similar (m.readout q r f n F) (m.readout q r g (n + τ.epochs) F) := by
  simp only [Machine.readout, Machine.quad_eq]
  exact Similar.hsum hm.sparse.small (fun c hc =>
    (hm.after_sync hf hg (fine_mem hc) τ he hn).smul (sample_bd hF c).modt)

theorem readout_plot {k : PlotKind} {f : ℋ (ℝ → LF)} {F : ℋ (ℝ → Scalar)}
    (hf : Family k v f) (n : ℋ ℤ)
    (hF : ∀ t : ℋ ℝ, K.PlotDom k t → K.Pays b (F t)) (x : ℋ (X 3))
    (hp : ∀ y : ℋ (X 3), Halo M y x → K.Plot k (fun t => F t y)) :
    K.Plot k (fun t => m.readout q r (f t) n (F t) x) := by
  simp only [Machine.readout, Machine.quad_eq, Finset.sum_apply, Pi.smul_apply]
  obtain ⟨_, hs⟩ := hm.sparse.small
  refine Plot.hsum hs (f := fun c t => sample r (F t) c • m.after q c (f t) n x) (fun c hc => ?_)
  by_cases h : Halo M x c
  · exact ((Plot.const_bd (crop_bd c)).mul (hp c h.symm)).smul
      (hm.after_plots hf (fine_mem hc) n x)
  · refine Plot.zero.congr_negl (fun t ht => ?_)
    simp only [zero_sub]
    exact ((hm.after_loc (hf.sharp ht) (fine_mem hc) n).smul (sample_bd (hF t ht) c).modt x h).neg

end Live

/-!
## All-offset invariance

To prove fine/comparable grid sums invariant under fractional offsets, use
periodicity of a plot with period one, in grid units. The `after` profiles
still plot along these fine center motions even viewed in *fixed* labels:
their cap lets us move labels through this short distance.
-/

omit [Epoch] in
theorem Moving.unshift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : 0 ≤ d) {p : ℋ (ℝ → X 3 → E)}
    (hp : Moving u p) (hu : K.Fine d u)
    (hb : ∀ t : ℋ ℝ, K.Bd 0 t → Band d b (p t)) :
    K.Plots .arc p := by
  intro x
  let g : ℋ (ℝ → X 3 → E) := fun t y => p t (y + t • u)
  have hs (t : ℋ ℝ) (ht : K.PlotDom .arc t) : Band d b (g t) :=
    (hb t ht).translate (fun _ _ => ⟨trivial, .refl⟩)
  have h := plot_eval (x := x) (z := fun t => x - t • u)
    (fun t ht y _ => band_all_iff_sym.mp (hs t ht) y) (fun y _ => hp y)
  simp only [g, sub_right_comm, sub_self, zero_sub, sub_add_cancel, max_eq_left hd] at h
  exact h ((K.plot_id .arc).smul (.const_bd hu.bd)).neg
    (fun _ ht => (hu.smul ht).neg)

variable [Ep.SplitGood] [Ladder]

namespace Live

variable (hm : Live q r m)
include hm

theorem after_still {f : ℋ (ℝ → LF)} (hf : Family .arc v f)
    (hu : K.Fine M u) (hc : Along r c u) (n : ℋ ℤ) :
    K.Plots .arc (fun t => m.after q (c + t • u) (f t) n) :=
  (hm.after_moving hf (hu.mono (by price only [hf.low.2])) hc n).unshift (by price only) hu
    (fun _ ht => (hm.after_fit (hf.sharp ht) (hc _ ht) n).rapid.band)

omit [Ep.SplitGood] [Ladder] in
/-- Shift the whole grid: a plot when payload and site responses plot
along this shift. -/
theorem quad_plot (mesh : Mesh h) {f : ℋ (ℝ → LF)} {F : ℋ (ℝ → Scalar)}
    (hu : K.Fine 0 u) (hF : Moving u F)
    (n : ℋ ℤ) (x : ℋ (X 3)) (y : ℋ (ℝ → X 3))
    (hp : ∀ c : ℋ (X 3), Along r c u →
      K.Plot .arc (fun t => m.after q (c + t • u) (f t) n (y t))) :
    K.Plot .arc (fun t => m.quad q r h (x + t • u) (f t) n (F t) (y t)) := by
  have hr := hm.cal.radius
  let term : ℋ (ℝ → X 3 → ER.Ten ℂ) := fun t c =>
    sample r (F t) c • m.after q c (f t) n (y t)
  have hz (c : ℋ (X 3)) (hc : Ev (c ∈ net r h x)) :
      K.Plot .arc (fun t => term t (c + t • u)) :=
    ((plot_shift (fun z _ => crop_sym z) hu).mul (hF c)).smul
      (hp c (mesh.along hr hc hu))
  obtain ⟨_, hs⟩ := (mesh.sparse hr x).small
  refine (Plot.hsum hs (f := fun c t => term t (c + t • u)) hz).congr ?_
  intro t ht
  evt [mesh.pos, tiny_quarter hr (hu.smul ht)] with hh hb
  simp only [Machine.quad_eq, Finset.sum_apply, Pi.smul_apply]
  refine grid_sum_move (f := term t) (a := r / 2) ?_ hh
    ((add_le_add le_rfl hb).trans (by price only))
  intro z hn
  by_contra! hz
  exact hn (by simp only [term, sample, crop_zero hr hz.le, zero_mul, zero_smul])

/-- Offset invariance in powers. -/
theorem quad_offset (hf : Sharp v f) (mesh : Mesh h) (n : ℋ ℤ)
    (hF : ∀ c : ℋ (X 3), K.Sym M b F c) (x : ℋ (X 3)) :
    K.Similar (m.quad q r h x f n F) (m.quad q r h 0 f n F) := by
  intro y
  refine periodic_constant (g := fun z => m.quad q r h z f n F y) mesh.pos ?_ ?_ x
  · evt [mesh.pos] with hh
    intro x z hz
    rw [Machine.quad_eq, Machine.quad_eq, net, grid_offset hh hz]
    rfl
  · intro z i
    have hu := mesh.step_fine i
    exact hm.quad_plot mesh (f := fun _ => f) (F := fun _ => F) (hu.mono (by price only))
      (fun _ => plot_shift (fun c _ => hF c) hu) n z (fun _ => y)
      (fun _ hc => hm.after_still hf.family hu hc n y)

/-- Plot compatibility along moving labels, by moving the whole grid
and then coming back via offset invariance. -/
theorem translate {f : ℋ (ℝ → LF)} {F : ℋ (ℝ → Scalar)}
    (hf : Family .arc v f) (n : ℋ ℤ)
    (hF : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ x : ℋ (X 3), K.Sym M b (F t) x)
    (hu : K.Fine v u) (hp : Moving u F) :
    Moving u (fun t => m.readout q r (f t) n (F t)) := by
  intro y
  refine (hm.quad_plot fine_mesh (hu.mono hf.low.1) hp n 0 (fun t => y + t • u)
    (fun _ hc => hm.after_moving hf hu hc n y)).congr_negl ?_
  intro t ht
  exact hm.quad_offset (hf.sharp ht) fine_mesh n (hF t ht) (0 + t • u) (y + t • u)

end Live

/-- Mesh for the coarse imprint. -/
def stride : ℋ ℝ := slots * H

/-- Ratio of coarse to fine spacing. -/
def factor : ℋ ℕ := slots * J * 400

/-- Volume ratio for coarse payload samples. -/
def volume : ℋ ℂ := Nat.cast (factor ^ 3)

section
omit [Ep.SplitGood] [Ladder]

theorem stride_pos [Cur] : 0 < stride :=
  mul_pos (Nat.cast_pos.mpr slots_pos) H_pos

theorem stride_mag : K.Mag (3 * Ep.ε / 4 - Ep.m) stride := by
  unfold stride
  dominance only [slots_mag, H_mag]

theorem factor_pos [Cur] : 0 < factor :=
  mul_pos (mul_pos slots_pos J_pos) (by decide)

theorem factor_step [Cur] : factor * fine = stride := by
  simp only [stride, factor, fine, H, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem factor_mag : K.Mag (3 * Ep.ε / 4) (factor : ℋ ℝ) := by
  have e : Ev ((factor : ℝ) * fine = stride) := Ev.all factor_step
  dominance only [e, fine_mag, stride_mag]

theorem volume_mag : K.Mag (9 * Ep.ε / 4) volume := by
  unfold volume
  simp only [Nat.cast_pow, ← Complex.ofReal_natCast]
  dominance only [factor_mag]

theorem stride_mesh : Mesh stride := by
  have he : 0 < Ep.ε := Epoch.tiny_pos _
  exact ⟨Ev.all stride_pos, stride_mag.lo.mono (by price), stride_mag.bd.fine (by price)⟩

end

/-- Coarse formula for smooth-enough payloads. Write the fine sum as a sum of
coarse quadratures, all equivalent by offset invariance. -/
theorem Live.coarse (hm : Live q r m) (hf : Sharp v f) (n : ℋ ℤ) (hF : Payload F) :
    K.Similar (m.readout q r f n F)
      (∑ c ∈ net r stride 0, (volume * sample r F c) • m.after q c f n) := by
  have hs : Small (residues factor) := by
    simp only [Small, count, residues_card, Nat.cast_pow]
    exact (factor_mag.pow 3).bd.modt
  have he := Similar.hsum hs
    (u := fun j => m.quad q r stride (cell fine j) f n F)
    (v := fun _ => m.quad q r stride 0 f n F)
    (fun j _ => hm.quad_offset hf stride_mesh n hF (cell fine j))
  refine he.congr ?_ ?_
  · evt []
    simp only [Machine.readout, Machine.quad_eq, net]
    rw [← factor_step]
    exact grid_sum_residues _ fine_pos factor_pos
  · evt []
    rw [Finset.sum_const, residues_card, ← Nat.cast_smul_eq_nsmul ℂ,
      Machine.quad_eq, Finset.smul_sum]
    simp only [volume, mul_smul]

end

/-!
## Nonvanishing of nominal readout

We prove nonvanishing by testing near zero where we have ordinary
calibration. The sum of central sites is near one by comparison with
trial tents and their exact tiling property, using the aggregate error
bound. Propagate through column (commuting through the sum), pre-blur
comparison (via sparsity), and post smoother.
-/

section
variable {a b d : ℝ} {f g : ℋ Scalar}

/-- Value approaches the closed disk about 1 at all infinitesimal points. -/
def NearOne (a : ℝ) (f : ℋ Scalar) : Prop :=
  ∀ x : ℋ (X 3), Cv x 0 → ∃ z ∈ Metric.closedBall 1 a, Cv (f x) z

private def clip (a : ℝ) (z : ℂ) := (a / max a ‖z‖) • z

private theorem clip_cont (ha : 0 < a) : Continuous (clip a) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (ha.trans_le (le_max_left ..)).ne')).smul continuous_id

private theorem clip_le (ha : 0 < a) (z : ℂ) : ‖clip a z‖ ≤ a := by
  rw [clip, norm_smul, Real.norm_eq_abs]
  price

private theorem clip_eq (ha : 0 < a) {z : ℂ} (hz : ‖z‖ ≤ a) : clip a z = z := by
  rw [clip, max_eq_left hz, div_self ha.ne', one_smul]

theorem NearOne.replace (hf : NearOne a f) (hd : 0 < d) (hp : K.Pays d (g - f)) :
    NearOne a g := by
  intro x hx
  obtain ⟨z, hz, h⟩ := hf x hx
  exact ⟨z, hz, h.perturb_bd (hp x) (neg_neg_of_pos hd)⟩

/-- Transfer through smoothing: constant term by calibration, error through
sup bound (clip first, using halo locality). -/
theorem Central.Smoother.nearOne {L : ℋ (Scalar →ₗ[ℂ] Scalar)}
    (h : Central.Smoother d L) (hd : 0 < d)
    (hc : Ev (Continuous f)) (hf : NearOne a f) (ha : 0 < a) (hb : 2 * a < b) :
    NearOne b (L f) := by
  intro x hx
  have h₁ := h.near x 1 hx (Ev.all continuous_const)
    ⟨1, Ev.all (fun _ => (norm_one (α := ℂ)).le)⟩
  simp only [gauss_one, Pi.one_apply] at h₁
  have hr : 0 < b / 2 := by price only [ha, hb]
  let u : ℋ Scalar := fun y => clip (b / 2) (f y - 1)
  have he : Ev (L u x = L (f - 1) x) := by
    refine h.halo_eq fun y hy => ?_
    obtain ⟨z, hz, h⟩ := hf y (hx.perturb_bd hy (neg_neg_of_pos hd))
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hb' : Ev (‖f y - 1‖ ≤ b / 2) :=
      (h.sub_const 1).norm.eventually (eventually_le_nhds (hz.trans_lt (by price only [hb])))
    exact hb'.mono fun h => clip_eq hr h
  have hb : Ev (L (f - 1) x + 1 ∈ Metric.closedBall 1 b) := by
    evt [hc, he, h.bound] with hc he hl
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, ← he]
    exact (hl u _ ((clip_cont hr).comp (hc.sub continuous_const)) (fun _ => clip_le hr _) x).trans
      (by price only)
  obtain ⟨z, hz, h⟩ := exists_cv_mem (isCompact_closedBall ..) hb
  refine ⟨z, hz, ?_⟩
  simpa only [map_sub, Pi.sub_apply, add_add_sub_cancel, sub_add_cancel, add_zero] using h.add h₁

variable [Epoch]

/-- Cropped fine lattice sum of central sites on payload 1. -/
def Central.siteSum [Cur] (S : Central) (r : ℝ) : Scalar :=
  ∑ c ∈ net r fine 0, sample r 1 c • S.site c

theorem Central.Micro.sum_near [Cur] {S : Central} {r l : ℝ}
    (h : Central.Micro S r l) (hr : 0 < r)
    (x : X 3) (hx : ‖x‖ + fine ≤ r / 4) :
    ‖S.siteSum r x - 1‖ ≤ 0.001 := by
  let t := net r fine 0
  have hc (c : X 3) (hc : c ∈ t) : ‖c‖ ≤ r :=
    ((mem_grid fine_pos).mp hc).2.trans (by price only [hr])
  have hb := h.sum t (fun c => c) hc (fun y => trial_grid_bound y _) x
  have hc (c) : crop r c * trial c x = 0.01 ^ 3 * trial c x := by
    rcases le_or_gt ‖c‖ (r / 4) with hc | hc
    · rw [crop_const hr hc]
    · rw [trial_off, mul_zero, mul_zero]
      change fine < _
      rw [dist_comm, dist_eq_norm]
      linarith only [hc, hx, norm_le_norm_sub_add c x]
  have hu : ∑ c ∈ t, crop r c * trial c x = 1 := by
    simp only [t, net, hc]
    rw [← Finset.mul_sum, trial_grid_sum (by price only [hr, hx])]
    norm_num
  simp only [siteSum, sample, Pi.one_apply, mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hu, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c ∈ t, (0.01 : ℝ) ^ 3 * ‖S.site c x - trial c x‖ := by
      refine norm_sum_le_of_le _ fun c _ => ?_
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (crop_le c) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [hb]

omit [Epoch] in
theorem pays_one : K.Pays 0 (1 : ℋ Scalar) := by
  intro y
  simp only [neg_zero, Pi.one_apply]
  exact K.const_bd _

namespace Live

variable {m : ℋ Machine} {q r : ℝ} (hm : Live q r m)
include hm

theorem siteSum_cont : Ev (Continuous (m.central.siteSum r)) := by
  obtain ⟨_, hs⟩ := hm.sparse.small
  unfold Central.siteSum
  refine ev_cont (Rapid.hsum (d := Ep.m) (c := 0) hs (fun c hc => ?_))
  exact (hm.cal.site_rapid (fine_mem hc)).smul_zero (sample_unit pays_one c)

theorem column_near :
    NearOne 0.01 (m.central.columnLin (m.central.siteSum r)) := by
  have h₀ : NearOne 0.001 (m.central.siteSum r) := by
    obtain ⟨_, _, h⟩ := hm.cal.micro
    intro x hx
    have hr := hm.cal.radius
    have hf := fine_mag.bd.cv_of_neg (neg_neg_of_pos (Epoch.tiny_pos _))
    have hb : Ev (‖x‖ + fine ≤ r / 4) :=
      (hx.norm.add hf).eventually (eventually_le_nhds (by rw [norm_zero, add_zero]; positivity))
    refine exists_cv_mem (isCompact_closedBall ..) ?_
    evt [hb, h]
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h.sum_near hr _ hb
  have h₁ : NearOne 0.01 (m.central.pre (m.central.siteSum r)) :=
    hm.cal.good.pre.nearOne (Epoch.tiny_pos _) hm.siteSum_cont h₀ (by norm_num) (by norm_num)
  intro x hx
  obtain ⟨z, hz, h⟩ := h₁ x hx
  exact ⟨z, hz, by simpa only [one_mul] using! (hm.cal.good.weight_near x hx).mul h⟩

variable [Ep.SplitGood] [Ladder]

/-- Nominal test before blur. Both comparison error and localization
are needed here, to sum with no loss. -/
theorem early_near {v : ℝ} {f : ℋ LF} (hf : Sharp v f) (n : ℋ ℤ) :
    NearOne 0.01 (m.via.pos (m.earlySum q r f n 1)) := by
  refine hm.column_near.replace hm.pos ?_
  simp only [Machine.earlySum, Central.siteSum, map_sum, map_smul,
    ← Finset.sum_sub_distrib, ← smul_sub]
  refine hm.sparse.pays ?_ ?_
  · intro c hc
    exact (hm.before_compare hf (fine_mem hc) n).smul_zero (sample_unit pays_one c)
  · intro c hc
    refine Localized.smul ?_ (sample_unit pays_one c).modt
    intro z hz
    exact (((hm.before_loc hf (fine_mem hc) n).away hz).pos m.via z).sub
      (Negl.zero.congr ((hm.cal.column_off hz).mono Eq.symm))

theorem readout_near {v : ℝ} {f : ℋ LF} (hf : Sharp v f) (n : ℋ ℤ) :
    NearOne 0.1 (m.dst.pos (m.readout q r f n 1)) := by
  obtain ⟨hx, he⟩ := hm.early hf pays_one n
  have h₀ : NearOne 0.1 _ := hm.hw.central.post.nearOne (by price only) (ev_cont hx.rapid_pos)
    (hm.early_near hf n) (by norm_num) (by norm_num)
  have h₁ := (hm.hw.blur.approx hf.low hf.good n hx).pos
  simp only [map_sub, Socket.pos_liftPos] at h₁
  have h₂ := he.symm.pos m.dst
  refine h₀.replace (by price only [hm.pos] : 0 < 2 * q) ?_
  simpa only [sub_add_sub_cancel] using (h₂.vanish.pays _).add h₁

/-- Conclusion for the effective linear readout. -/
theorem goodToken : GoodToken m.dst (m.readout q r) where
  fit hv hf n _ hF := hm.readout_fit ⟨hv, hf⟩ hF n
  local_zero hv hf n _ hF := hm.readout_zero ⟨hv, hf⟩ hF n
  plot hv hf hp n _ hF := hm.readout_plot ⟨hv, hf, hp⟩ n hF
  translate hv hf hp n _ hF _ := hm.translate ⟨hv, hf, hp⟩ n hF
  sync hv hf hg τ he n hn _ := hm.readout_sync ⟨hv, hf⟩ ⟨hv, hg⟩ τ he n hn
  nonzero n x hx := by
    have hv : Low 0 := ⟨le_rfl, by price only⟩
    obtain ⟨z, hz, h⟩ := hm.readout_near (.zero hv) n x hx
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hz
    have hb := norm_le_norm_sub_add 1 z
    rw [norm_one] at hb
    have hl : 1 / 2 < ‖z‖ := by linarith only [hz, hb]
    exact h.norm.eventually (eventually_ge_nhds hl)

end Live
end

/-!
## Encoding slots

A solution of the one-dimensional coding problem (`Oracle`) prescribes rows
of sites to match the readout. Each coarse grid site gets one row.
-/

/-- Generic array of sites with ternary keys. Keys are indexed by
payload delivery epoch. -/
structure Pattern where
  sites : Finset (X 3)
  sign : ℤ → X 3 → ℂ

variable [Epoch]

namespace Pattern

/-- Separation and grating compatibility. -/
structure Good (r : ℝ) (p : ℋ Pattern) : Prop where
  radius : 0 < r
  sub : Ev (p.sites ⊆ grid H r 0)
  ternary (k : ℋ ℤ) (c : ℋ (X 3)) : Ev (Ternary (p.sign k c))
  exists_mem : ∃ c : ℋ (X 3), Ev (c ∈ p.sites)

/-- Superposition of site responses for epoch `n` with signs indexed by `k`.
This is what we realize by an actual DAC (`Stage.readback`). -/
def response [Cur] (p : Pattern) (q : ℝ) (m : Machine) (f : LF) (n k : ℤ) : Profile :=
  decode • ∑ i ∈ p.sites, (p.sign k i * tilt i) • m.after q i f n

section
variable [Cur]

/-- The site in slot `j` of the row at `x`. -/
def slot (x : X 3) (j : ℕ) : X 3 :=
  x + cell H (Pi.single 0 (j : ℤ))

/-- Mass target. Undo decoding factor and row-base tilt, leaving
the within-row relative tilt for the oracle to use. -/
def target (r : ℝ) (F : Scalar) (x : X 3) : ℂ :=
  (decode⁻¹ • (volume * sample r F x)) / tilt x

def rows (r : ℝ) : Finset (X 3 × ℕ) :=
  net r stride 0 ×ˢ Finset.range slots

/-- Array of rows designed to realize the linear readout on payloads `F`. -/
def encoded (code : Coder) (r : ℝ) (F : ℤ → Scalar) : Pattern where
  sites := (rows r).image (Function.uncurry slot)
  sign k c :=
    let i := Function.invFunOn (Function.uncurry slot) (rows r) c
    code (target r (F k) i.1) i.2

theorem tilt_norm (x : X 3) : ‖tilt x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem tilt_add (x y : X 3) : tilt (x + y) = tilt x * tilt y := by
  simp only [tilt, Pi.add_apply, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem tilt_slot (x : X 3) (j : ℕ) : tilt (slot x j) = tilt x * root j := by
  rw [slot, tilt_add, cell_single, Int.cast_natCast]
  congr 1
  simp only [tilt, step, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, root]
  rw [show τ * (j * H) = Real.pi * j / (2 * J) by
    unfold τ
    field_simp [H_pos.ne']]

theorem slot_eq (x : X 3) (j : ℕ) :
    slot x j = x + posn j • step stride 0 := by
  simp only [slot, cell_single, Int.cast_natCast, step, smul_smul]
  rw [posn, stride, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr slots_pos).ne']

theorem decode_target (r : ℝ) (F : Scalar) (x : X 3) :
    decode • (tilt x * target r F x) = volume * sample r F x := by
  have ht : tilt x ≠ 0 := Complex.exp_ne_zero _
  have hd : decode ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'
  rw [target, mul_div_cancel₀ _ ht, smul_inv_smul₀ hd]

variable {r : ℝ} {x : X 3}

theorem net_lattice (hx : x ∈ net r stride 0) : x ∈ lattice stride := by
  simpa only [sub_zero] using ((mem_grid stride_pos).mp hx).1

theorem slot_inj : Set.InjOn (Function.uncurry slot) (rows r) := by
  rintro ⟨x, j⟩ h ⟨x', j'⟩ h' he
  simp only [Finset.mem_coe, rows, Finset.mem_product, Finset.mem_range] at h h'
  simp only [Function.uncurry_apply_pair, slot] at he
  have hr {j : ℕ} (hj : j < slots) : Pi.single 0 (j : ℤ) ∈ residues slots := by
    refine mem_residues.mpr fun k => ?_
    rw [Pi.single_apply]
    split <;> omega
  have hu := residue_unique H_pos (net_lattice h.1) (net_lattice h'.1) (hr h.2) (hr h'.2) he
  rw [hu] at he
  exact Prod.ext (add_right_cancel he) (by simpa using congrFun hu 0)

theorem grate_period (hx : x ∈ lattice H) (j : Fin grating.n) (y : X 3) :
    grate j (y - x) = grate j y := by
  have hu : grate j x = 1 := by
    obtain ⟨i, rfl⟩ := hx
    have he : σ⁻¹ • cell H i = (fun k => 4 * ((J * i k : ℤ) : ℝ)) := by
      funext k
      simp only [Pi.smul_apply, cell_apply, smul_eq_mul, H, Int.cast_mul, Int.cast_natCast]
      price only [σ_pos]
    rw [grate, he]
    exact Grating.good.lattice j _
  simpa only [hu, div_one] using
    (show grate j (y - x) = grate j y / grate j x by
      simp only [grate, Grating.phase, smul_sub, dotProduct_sub, Complex.ofReal_sub,
        sub_mul, Complex.exp_sub])

theorem encoded_sum {E : Type} [AddCommMonoid E]
    (code : Coder) (r : ℝ) (F : ℤ → Scalar) (g : X 3 → ℂ → E) (k : ℤ) :
    ∑ c ∈ (encoded code r F).sites, g c ((encoded code r F).sign k c) =
    ∑ i ∈ rows r, g (slot i.1 i.2) (code (target r (F k) i.1) i.2) := by
  simp only [encoded]
  rw [Finset.sum_image slot_inj]
  exact Finset.sum_congr rfl (fun i h => by rw [slot_inj.leftInvOn_invFunOn h]; rfl)

end

theorem tilt_mag (x : ℋ (X 3)) : K.Mag 0 (tilt x) := by
  refine Mag.of_norm ?_
  simp only [tilt_norm]
  exact K.const_mag one_ne_zero

theorem decode_mag : K.Mag (4 * Ep.ε) decode := K.pow_mag _

variable [Ladder] {r : ℝ} {code : ℋ Coder} {F : ℋ (ℤ → Scalar)}

theorem slotstep_along (hr : 0 < r) {x : ℋ (X 3)} (hx : Ev (x ∈ net r stride 0)) :
    Along r x (step stride 0) :=
  stride_mesh.along hr hx ((stride_mesh.step_fine 0).mono (by price only))

theorem encoded_good (h : Oracle code) (hr : 0 < r) :
    Good r (encoded code r F) := by
  refine ⟨hr, ?_, fun _ _ => h.signs.mono (fun h => h ..), slot 0 0, ?_⟩
  · simp only [encoded, Finset.image_subset_iff, Prod.forall, rows, Finset.mem_product,
      Function.uncurry_apply_pair, mem_grid, H_pos, sub_zero, Ev.forall_iff, Ev.imp_iff, Ev.and_iff]
    rintro x j ⟨hx, hj⟩
    refine ⟨hx.mono (fun hx => lattice_mul_add (net_lattice hx) _), ?_⟩
    simp only [slot_eq]
    exact slotstep_along hr hx _ (posn_bd hj)
  · evt []
    refine Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr
      ⟨(mem_grid stride_pos).mpr ?_, Finset.mem_range.mpr slots_pos⟩, rfl⟩
    simp only [sub_zero, zero_mem, norm_zero, true_and]
    positivity

omit [Ladder] in
theorem target_bd {f : ℋ Scalar} (hf : Payload f) (x : ℋ (X 3)) :
    K.Bd 0 (target r f x) := by
  have hpay : K.Pays 0 f := by
    intro y
    rw [neg_zero]
    exact (hf y).kval
  unfold target
  dominance only [tilt_mag x, decode_mag, volume_mag, sample_unit (r := r) hpay x,
    show 0 < Ep.ε from Epoch.tiny_pos _]

omit [Ladder] in
/-- Test one coded row on a profile sample plotting in row units. -/
theorem row (h : Oracle code) {f : ℋ Scalar} (hf : Payload f) (x : ℋ (X 3))
    {p : ℋ (X 3 → ER.Ten ℂ)}
    (hp : K.Plot .arc (fun t => p (x + t • step stride 0))) :
    K.Negl (decode • (∑ j ∈ Finset.range slots,
      (code (target r f x) j * tilt (slot x j)) • p (slot x j)) -
      (volume * sample r f x) • p x) := by
  refine (decode_mag.bd.modt.smul_negl ((tilt_mag x).bd.modt.smul_negl
    (h.test (target_bd (r := r) hf x) hp))).congr ?_
  evt []
  rw [zero_smul, add_zero, smul_sub, smul_sub,
    ← mul_smul (tilt x) (target r f x), ← smul_assoc decode (tilt x * target r f x),
    decode_target]
  rw [Finset.smul_sum (r := tilt x)]
  congr 2
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [tilt_slot, slot_eq, ← mul_smul, mul_left_comm]

/-- The superposed response for an encoded array matches the token. Use
the coarse-grid readout formula; each row matches its term by the oracle test. -/
theorem encoded_matches [Ep.SplitGood] {m : ℋ Machine} {q v : ℝ}
    (hm : Live q r m) (h : Oracle code)
    {f : ℋ LF} (hf : Sharp v f) (n k : ℋ ℤ) (hF : Payload (F k)) :
    K.Similar ((encoded code r F).response q m f n k) (m.readout q r f n (F k)) := by
  refine Similar.trans ?_ (hm.coarse hf n hF).symm
  intro y
  have he [Cur] := encoded_sum code r F (fun c z => (z * tilt c) • m.after q c f n) k
  simp only [response, he,
    Pi.sub_apply, Pi.smul_apply, rows, Finset.sum_product, Finset.sum_apply]
  -- Move the real decode factor only through the outer sum.
  simp only [← Finset.sum_sub_distrib, Finset.smul_sum (s := net _ _ _)]
  exact Negl.hsum (stride_mesh.sparse hm.cal.radius 0).small (fun x hx =>
    row (p := fun z => m.after q z f n y) h hF x
      (hm.after_still hf.family (stride_mesh.step_fine 0) (slotstep_along hm.cal.radius hx) n y))

end Pattern

/-!
## Array locality

For separated sites, odd halo-local operations distribute across signed
arrays in powers. Similarly precise central operations can be read off
at just one site. For simplicity work with nonempty arrays (always true
for encoded arrays, since the net includes zero).
-/

variable {r : ℝ}

namespace Pattern

/-- Signed superposition with the pattern at key index `k`. -/
def signed {E : Type} [AddCommMonoid E] [SMul ℂ E]
    (p : Pattern) (k : ℤ) (f : X 3 → E) : E :=
  ∑ i ∈ p.sites, p.sign k i • f i

/-- An anchor covers the only possible neighboring site. -/
structure Anchor (p : ℋ Pattern) (z : ℋ (X 3)) (i : ℋ (X 3)) : Prop where
  mem : Ev (i ∈ p.sites)
  far {j : ℋ (X 3)} (hj : Ev (j ∈ p.sites)) (hne : Ev (j ≠ i)) :
    ¬ Halo Ep.m z j

namespace Good
variable {p : ℋ Pattern} (h : Good r p)
include h

variable {z i : ℋ (X 3)}

theorem lattice_mem (hi : Ev (i ∈ p.sites)) : Ev (i ∈ lattice H) := by
  evt [mem_subset h.sub hi] with hi
  simpa only [sub_zero] using ((mem_grid H_pos).mp hi).1

theorem separated {j : ℋ (X 3)} (hi : Ev (i ∈ p.sites)) (hj : Ev (j ∈ p.sites))
    (hh : Halo Ep.m i j) : Ev (i = j) := by
  have he : Ev (‖i - j‖ < H) := by
    unfold Halo at hh
    dominance only [hh, H_mag, Ev.all H_pos, show 0 < Ep.ε from Epoch.tiny_pos _]
  evt [he, h.lattice_mem hi, h.lattice_mem hj] with he hi hj
  by_contra hn
  exact he.not_ge (lattice_norm_ge (sub_mem hi hj) (sub_ne_zero.mpr hn) H_pos)

theorem anchor (z : ℋ (X 3)) : ∃ i : ℋ (X 3), Anchor p z i := by
  by_cases hz : ∃ i : ℋ (X 3), Ev (i ∈ p.sites) ∧ Halo Ep.m z i
  · obtain ⟨i, hi, hzi⟩ := hz
    exact ⟨i, hi, fun hj hne hzj =>
      Ev.not_iff.mp hne (h.separated hj hi (hzj.symm.trans hzi))⟩
  · obtain ⟨i, hi⟩ := h.exists_mem
    exact ⟨i, hi, fun hj _ hzj => hz ⟨_, hj, hzj⟩⟩

theorem sparse : Sparse Ep.m p.sites := by
  refine (grid_sparse (Ev.all H_pos) (H_mag.lo.mono ?_) h.radius.le 0).mono h.sub
  price only [show 0 < Ep.ε from Epoch.tiny_pos _]

theorem sign_bd (k : ℋ ℤ) (i : ℋ (X 3)) : K.Bd 0 (p.sign k i) :=
  Ternary.bd (h.ternary ..)

theorem center (hi : Ev (i ∈ p.sites)) : Ev (‖i‖ ≤ r) := by
  evt [mem_subset h.sub hi] with hi
  exact ((mem_grid H_pos).mp hi).2

theorem period (hi : Ev (i ∈ p.sites)) :
    Ev (∀ j y, grate j (y - i) = grate j y) :=
  (h.lattice_mem hi).mono (fun h => grate_period h)

omit h in
/-- Exact anchor formula. -/
theorem signed_anchor {x : ℋ (X 3 → Scalar)} (k : ℋ ℤ) (hi : Anchor p z i)
    (hx : ∀ j : ℋ (X 3), Ev (j ∈ p.sites) → ¬ Halo Ep.m z j → Ev (x j z = 0)) :
    Ev (p.signed k x z = p.sign k i * x i z) := by
  have hh : Ev (∀ j ∈ p.sites, j ≠ i → x j z = 0) :=
    Ev.forall_iff.mpr (fun j => Ev.imp_iff.mpr fun hj => Ev.imp_iff.mpr fun hne =>
      hx j hj (hi.far hj hne))
  evt [hi.mem, hh] with hi hh
  simp only [signed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_single_of_mem i hi (fun j hj hne => by rw [hh j hj hne, mul_zero])

variable {s : ℋ Socket} {x : ℋ (X 3 → Profile)}

theorem signed_fit [Ep.SplitGood] {b : ℝ} (k : ℋ ℤ)
    (hx : ∀ j : ℋ (X 3), Ev (j ∈ p.sites) → Fit s 0.95 Ep.m b (x j))
    (hl : ∀ j : ℋ (X 3), Ev (j ∈ p.sites) → Localized Ep.m j (x j)) :
    Fit s 0.95 Ep.m b (p.signed k x) :=
  h.sparse.smul_fit hx hl (h.sign_bd k)

/-- Anchor approximation throughout a halo. -/
theorem near_anchor (k : ℋ ℤ) (hi : Anchor p z i)
    (hl : ∀ j : ℋ (X 3), Ev (j ∈ p.sites) → Localized Ep.m j (x j))
    (y : ℋ (X 3)) (hy : Halo Ep.m y z) :
    K.Negl (p.signed k x y - p.sign k i • x i y) := by
  simp only [signed, Finset.sum_apply, Pi.smul_apply]
  refine Negl.isolated h.sparse.small ?_ (fun ha => (Ev.not_iff.mp ha hi.mem).elim)
  intro j hj hne
  exact (h.sign_bd k j).modt.smul_negl (hl j hj y (fun he => hi.far hj hne (hy.symm.trans he)))

theorem sign_op {op : ℋ (Profile → Profile)} (ho : LocalOdd s Ep.m op)
    (k : ℋ ℤ) (i : ℋ (X 3))
    {u : ℋ Profile} (hu : PUnit s u) :
    K.Similar (op (p.sign k i • u)) (p.sign k i • op u) := by
  have ht := h.ternary k i
  simp only [Ternary, Ev.or_iff] at ht
  rcases ht with ht | ht | ht
  · intro y
    exact (ho.zero y).congr (by evt [ht]; rw [ht, zero_smul, zero_smul, sub_zero])
  · exact .of_eq (by evt [ht]; rw [ht, one_smul, one_smul])
  · apply (ho.odd hu).congr <;> evt [ht] <;> rw [ht, neg_one_smul]

/-- On localized unit inputs, odd local operators distribute over signed sums. -/
theorem signed_op [Ep.SplitGood] (k : ℋ ℤ)
    (hx : ∀ j : ℋ (X 3), Ev (j ∈ p.sites) → PUnit s (x j))
    (hl : ∀ j : ℋ (X 3), Ev (j ∈ p.sites) → Localized Ep.m j (x j)) :
    PUnit s (p.signed k x) ∧ ∀ {op : ℋ (Profile → Profile)}, LocalOdd s Ep.m op →
      K.Similar (op (p.signed k x)) (p.signed k fun j => op (x j)) := by
  have hs := h.signed_fit k hx hl
  refine ⟨hs, ?_⟩
  intro op ho z
  obtain ⟨i, hi⟩ := h.anchor z
  refine negl_trans (ho.loc hs
    ((hx i hi.mem).smul_zero (h.sign_bd k i)) z (h.near_anchor k hi hl)) ?_
  refine negl_trans (h.sign_op ho k i (hx i hi.mem) z) ?_
  have he := h.near_anchor k hi (x := fun j => op (x j))
    (fun j hj => ho.localized (hx j hj) (hl j hj)) z .refl
  simpa only [neg_sub] using! he.neg

end Good
end Pattern

/-!
## Central pilot and pared array

Use nonempty separated ternary patterns as the keys for DAC feedback. The seed is the
signed sum of central sites; it gives a pilot and thus the bridge data. Site signs
are keyed by delivery epoch (modulo batch) so unchanged on feedback delay.

For comparison at low LF: choir (signed sum of pulses) gives closed pared feedback
and its output agrees with superposition of decoded site responses. Here separation
ensures no interaction for the return or even for output before blur; final blur
is linear in powers so again commutes through the sum.
-/

namespace Central
variable [Cur] (S : Central) {c : X 3} {a : ℂ}

theorem poly_sign (ha : Ternary a) (hc : ∀ j y, grate j (y - c) = grate j y)
    (y : X 3) (z : ℂ) : S.poly 0 y (a * z) = a * S.poly c y z := by
  rcases ha with rfl | rfl | rfl
  · simp only [zero_mul, poly_zero]
  · simp only [one_mul, poly, sub_zero, hc]
  · simp only [neg_one_mul, poly, sub_zero, hc, (grating.odd _).neg_pow, mul_neg,
      Finset.sum_neg_distrib]

theorem dpoly_sign (ha : Ternary a) (hc : ∀ j y, grate j (y - c) = grate j y)
    (y : X 3) (z : ℂ) : ‖S.dpoly 0 y (a * z)‖ ≤ ‖S.dpoly c y z‖ := by
  have he j : Even (grating.power j - 1) := Nat.Odd.sub_odd (grating.odd j) odd_one
  rcases ha with rfl | rfl | rfl
  · simp only [zero_mul, dpoly_zero, norm_zero, norm_nonneg]
  · simp only [one_mul, dpoly, sub_zero, hc, le_refl]
  · simp only [neg_one_mul, dpoly, sub_zero, hc, (he _).neg_pow, le_refl]

end Central

namespace Machine
variable [Cur] (m : Machine) (p : Pattern)

/-- Current site signs at the cut are indexed by the corresponding
payload delivery epoch. -/
def key (n : ℤ) : ℤ := (n + m.ahead) % Ep.B

/-- Array central seed. -/
def seed : ScalarSeq :=
  fun n => p.signed (m.key n) (fun i => m.central.site i)

/-- Bridge data for array feedback. -/
def rig : Bridge where
  S := m.central
  s := m.s
  c := 0
  k := m.back
  p := m.seed p
  v := 0

theorem pilot_rig (n : ℤ) :
    (m.rig p).pilot n = fundamental (p.signed (m.key n) (fun i => m.base i)) := by
  simp only [Bridge.pilot, up_apply, rig, seed, neg_zero, shift_zero, base,
    Pattern.signed, Socket.liftPos_sum, Socket.liftPos_smul]

theorem image_rig (x : Tape) :
    (m.rig p).image x = m.centralRet m.s x := by
  funext n
  simp only [Bridge.image, up_apply, dn_apply, rig, neg_zero, shift_zero]
  rfl

theorem key_shift (n : ℤ) {k : ℤ} (hk : Ep.B ∣ k) : m.key (n + k) = m.key n := by
  obtain ⟨_, rfl⟩ := hk
  rw [key, key, add_right_comm, Int.add_mul_emod_self_left]

theorem seed_shift {k : ℤ} (hk : Ep.B ∣ k) (n : ℤ) : m.seed p (n + k) = m.seed p n := by
  rw [seed, seed, m.key_shift _ hk]

theorem key_out (n : ℤ) : m.key (n - m.ahead) = n % Ep.B := by
  rw [key, sub_add_cancel]

/-- Pared array cut fields. -/
def choir (q : ℝ) (f : LF) : PStream :=
  fun n => p.signed (m.key n) (fun i => m.pulse q i f n)

end Machine

/-- Suitable calibration radius, machine, and site pattern. -/
structure Stage (q r : ℝ) (m : ℋ Machine) (p : ℋ Pattern) : Prop where
  live : Live q r m
  pat : Pattern.Good r p

open Pattern

variable {q d v : ℝ} {m : ℋ Machine} {p : ℋ Pattern}

namespace Stage
variable (h : Stage q r m p)
include h

theorem shifts : Ev (Ep.B ∣ -m.back) :=
  h.live.hw.timing.mono fun ht => dvd_neg.mpr ht.2.1

theorem seed_rapid (n : ℋ ℤ) : K.Rapid Ep.m 0 (m.seed p n) := by
  refine h.pat.sparse.rapid (fun i hi =>
    (h.live.cal.site_rapid (h.pat.center hi)).smul_zero (h.pat.sign_bd _ i)) ?_
  exact fun _ _ => Localized.smul
    (fun _ hz => Negl.zero.congr ((h.live.cal.site_off hz).mono Eq.symm)) (h.pat.sign_bd _ _).modt

/-- Read nonlinear return and derivative bound off the single anchor site. -/
theorem seed_at (n : ℋ ℤ) (z : ℋ (X 3)) :
    K.Negl (m.central.ret 0 (m.seed p n) z - m.seed p n z) ∧
    Ev (‖m.central.mult 0 (m.seed p n) z‖ ≤ 1 / 4) := by
  obtain ⟨i, hi⟩ := h.pat.anchor z
  let a : ℋ ℂ := p.sign (m.key n) i
  have hs : Ev (m.seed p n z = a * m.central.site i z) :=
    Good.signed_anchor _ hi (fun _ _ => h.live.cal.site_off)
  have hp : Ev (m.central.pre (m.seed p n) z =
      a * m.central.pre (m.central.site i) z) := by
    simp only [Machine.seed, signed, map_sum, map_smul]
    exact Good.signed_anchor (m.key n) hi (fun _ _ => h.live.cal.site_pre_off)
  have ha : Ev (Ternary a) := h.pat.ternary ..
  have hc := h.pat.period hi.mem
  have pilot := h.live.cal.site_pilot (h.pat.center hi.mem) 0
  constructor
  · refine ((Ternary.bd ha).modt.smul_negl (pilot.ret n z)).congr ?_
    evt [hs, hp, ha, hc]
    rw [smul_eq_mul, Pi.sub_apply, mul_sub, Central.ret_eq, Central.ret_eq, hp, hs,
      m.central.poly_sign ha hc]
  · have hd := pilot.derivative
    evt [hp, ha, hc, hd]
    rw [Central.mult, hp]
    exact (m.central.dpoly_sign ha hc ..).trans (hd n z)

theorem pilot : Central.Pilot m.central 0 m.back (m.seed p) := by
  refine ⟨h.live.hw.central, h.seed_rapid, ?_, fun n z => (h.seed_at n z).1, ?_⟩
  · exact h.shifts.mono (fun hb => m.seed_shift p hb)
  · simp only [Ev.forall_iff]
    exact fun n z => (h.seed_at n z).2

theorem rig (hd : Ep.m ≤ d) : Bridge.Good (m.rig p) d :=
  ⟨hd, h.live.back, h.pilot, K.const_bd _⟩

variable [Ladder] [Ep.SplitGood] {f : ℋ LF} (hf : Sharp v f)
include hf

theorem choir (n : ℋ ℤ) :
    PUnit m.s (m.choir p q f n) ∧ ∀ {op : ℋ (Profile → Profile)}, LocalOdd m.s Ep.m op →
      K.Similar (op (m.choir p q f n)) (p.signed (m.key n) fun i => op (m.pulse q i f n)) :=
  h.pat.signed_op _
    (fun _ hi => h.live.pulse_fit hf (h.pat.center hi) n)
    (fun _ hi => h.live.pulse_loc hf (h.pat.center hi) n)

/-- Choir within small ball of the pilot (by sparsity). -/
theorem choir_close : FitTape m.s 0.95 Ep.m q (asTape (m.choir p q f) - (m.rig p).pilot) := by
  intro n
  let x : ℋ (X 3 → Profile) := fun i => m.pulse q i f n - m.base i
  have hx : Fit m.s 0.95 Ep.m q (p.signed (m.key n) x) := by
    apply h.pat.signed_fit
    · exact fun i hi => h.live.pulse_close hf (h.pat.center hi) n
    · intro i hi y hy
      have hc := h.pat.center hi
      exact (h.live.pulse_loc hf hc n y hy).sub
        (Negl.zero.congr ((h.live.base_off hy).mono (·.symm)))
  simpa only [Pi.sub_apply, asTape, Machine.pilot_rig, Machine.choir, x, signed, smul_sub,
    Finset.sum_sub_distrib, fundamental_sub] using hx.fundamental

/-- Choir gives closed pared feedback. Distribute over the signed pulses;
sitewise use return property (key unchanged; compatible grating). -/
theorem choir_ret (n : ℋ ℤ) :
    K.Similar (m.paredRet 0 f (m.choir p q f) n) (m.choir p q f n) := by
  refine ((h.choir hf (n - m.back)).2 (h.live.act_loc hf 0 n)).trans ?_
  refine Similar.hsum h.pat.sparse.small fun i hi => ?_
  refine Similar.trans (.of_eq ?_)
    ((h.live.pulse_ret hf (h.pat.center hi) n).symm.smul (h.pat.sign_bd _ i).modt)
  evt [h.shifts, h.pat.period hi] with hb hc
  rw [sub_eq_add_neg n, m.key_shift _ hb]
  simp only [Machine.act, sub_zero, hc]

/-- Pared output matches the superposition. -/
theorem choir_out (n : ℋ ℤ) :
    K.Similar (m.paredOut f (m.choir p q f) n) (p.response q m f n (n % Ep.B)) := by
  let k : ℋ ℤ := n % Ep.B
  let x : ℋ Profile := times tilt (m.column f n (m.choir p q f (n - m.ahead)))
  let w : ℋ (X 3 → ℂ) := fun i => p.sign k i * tilt i
  have hw (i : ℋ (X 3)) : K.Bd 0 (w i) :=
    ((h.pat.sign_bd k i).mul (tilt_mag _).bd).mono (le_of_eq (add_zero _))
  have ht : Band Ep.m 0 tilt := by simpa only [sub_zero] using tilt_band 0
  have hx : PUnit m.via x := fit_times ht
    (h.live.hw.column.fit hf.low hf.good n (h.choir hf _).1)
  -- Rewrite the pre-blur contribution by distributing and factoring tilt.
  have hs : K.Similar x (∑ i ∈ p.sites, w i • m.before q i f n) := by
    have ho := (h.live.hw.column.loc hf n).times ht.pays
    refine ((h.choir hf (n - m.ahead)).2 ho).trans (.of_eq ?_)
    evt []
    rw [Machine.key_out, signed]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    funext z
    simp only [k, w, Machine.before, Pi.smul_apply, times, ← mul_smul]
    rw [mul_assoc, ← tilt_add, add_sub_cancel]
  -- Blur both and distribute; finally decode.
  obtain ⟨hy, he⟩ := h.live.blur_sum hf n h.pat.sparse (fun _ hi => h.pat.center hi) hw
  have hbl := ((h.live.hw.blur.loc hf n).respects hx hy hs).trans he
  exact hbl.smul decode_mag.bd.modt

end Stage

/-!
## Actual feedback on the array

Return solves on the loose split ball by comparison with the central
array pilot. The same internal solution works for every cap. On the low
LF regime, stability compares it with the pared choir.
-/

theorem High.le (hd : High d) : d ≤ roughCap :=
  le_sub_iff_add_le.mpr hd.2

theorem high_rough [Ladder] : High roughCap := by
  constructor <;> price

theorem high_zone [Ladder] (hd : Zone.dac.wcap d) : High (d - Ep.a) := by
  obtain ⟨hlo, hhi⟩ := hd
  constructor <;> price

section
variable {f : ℋ LF}

theorem full_rough (hf : FGood f) : FullLF roughCap f := by
  simpa only [FullLF, roughCap, sub_add_cancel] using! hf

theorem FullLF.good (hf : FullLF d f) (hd : d + Ep.a ≤ 0.051) : FGood f :=
  View.Band.mono hf le_rfl hd le_rfl

theorem FullLF.sharp [Ladder] (hf : FullLF v f) (hv : Low v) : Sharp v f :=
  ⟨hv, View.Band.mono hf le_rfl le_rfl (by change -(0.01 * Ep.b) ≤ -1.008; price)⟩

theorem Low.test [Ladder] (hv : Low v) : v + Ep.a ≤ 0.051 := by
  obtain ⟨_, hv⟩ := hv
  price

/-- Actual DAC feedback tape for the given pattern. -/
def Machine.feedback [Cur] (m : Machine) (p : Pattern) (q : ℝ) (f : LF) : Tape :=
  solve q (m.rig p) (m.ret f)

namespace Stage
variable [Ep.SplitGood] (h : Stage q r m p)
include h

theorem loop (hd : High d) (hf : FullLF d f) :
    Loop q 0 d (m.rig p) (m.ret f) (m.feedback p q f) := by
  have hg := hf.good hd.2
  have hw := h.live.hw
  have rig := h.rig hd.1
  refine Loop.of_solve rig zero_le_one hd.le
    (rig.hensel le_rfl h.live.pos (fun _ hx => (hw.bounds hd hf hx).1) ?_ ?_) ?_
  · intro x hx hxp
    exact (hw.plots (k := .arc) (fun _ _ => hg) (lfConst hg)
      (fun t ht => (hx t ht).mono hd.le le_rfl) hxp).1
  · intro x hx n
    simp only [Machine.image_rig]
    exact hw.approx hg (hx.mono hd.le le_rfl) n
  · intro n y z hy hz he
    exact hw.through hg n (hy.mono hd.le le_rfl) (hz.mono hd.le le_rfl) he

variable [Ladder]

theorem coarse (hf : FGood f) :
    Loop q 0 roughCap (m.rig p) (m.ret f) (m.feedback p q f) :=
  h.loop high_rough (full_rough hf)

theorem feedback_plots {k : PlotKind} {g : ℋ (ℝ → LF)}
    (hg : ∀ t : ℋ ℝ, K.PlotDom k t → FGood (g t)) (hp : Ep.lfView.Plot k g) :
    K.TPlots k (fun t => m.feedback p q (g t)) :=
  Loop.plots (fun t ht => h.coarse (hg t ht)) (fun _ hy hpy =>
    (h.live.hw.plots hg hp hy hpy).1)

theorem feedback_sync {g : ℋ LF} (hf : FGood f) (hg : FGood g)
    (t : RefTime) (ht : t.Batch) (he : Zone.Agrees .dac t f g) :
    t.TSync (m.feedback p q f) (m.feedback p q g) :=
  (h.coarse hf).sync (h.coarse hg) t (ht.mono (fun hk => m.seed_shift p hk)) (fun _ _ =>
    h.live.hw.sync hf hg t ht he)

end Stage

variable [Ep.SplitGood] [Ladder] {x y : ℋ Tape}

/-- Coarse Lipschitz bound on hardware output. -/
theorem Live.out_lip (hm : Live q r m) (hf : FGood f)
    (hx : FUnit m.s x) (hy : FUnit m.s y) {a : ℝ}
    (he : K.TPays a (x - y)) :
    K.TPays (a - 1 - runBudget) (m.out f x - m.out f y) := by
  have hxy := (hx.sub hy).renew_pays he le_rfl (by price only)
  intro n j w
  have ho : (FitTape.ball m.s 0 roughCap).On (K.ball _) 0 (- -runBudget)
      (fun x => m.out f x n j w) := by
    constructor
    · intro x hx
      exact (hm.hw.bounds high_rough (full_rough hf) (FitTape.bd_zero.mp hx)).2.pays n j w
    · intro v hv
      apply Plot.ball
      exact (hm.hw.plots (k := .arc) (fun _ _ => hf) (lfConst hf)
        (fun t ht => FitTape.bd_zero.mp (hv.bd t ht)) (FitTape.plots hv.plot)).2 n j w
  rw [show -(a - 1 - runBudget) = - -runBudget + (-(a - 1) - 0) by ring]
  exact ho.lip (FitTape.bd_zero.mpr hx) (FitTape.bd_zero.mpr hy) hxy.bd

theorem Live.out_similar (hm : Live q r m) (hf : FGood f)
    (hx : FUnit m.s x) (hy : FUnit m.s y) (he : K.TSimilar x y) :
    K.TSimilar (m.out f x) (m.out f y) :=
  .of_pays fun c => (hm.out_lip hf hx hy (he.pays (c + 1 + runBudget))).mono (by price only)

/-- Low LF: actual output matches signed superposition to required accuracy.
The choir solves pared feedback, so by full/pared comparison it almost solves
actual feedback. Apply stability, pass to output, and compare once more to
pared output on choir. -/
theorem Stage.readback (h : Stage q r m p) (hv : Low v) (hf : FullLF v f) :
    K.TPays (100 * Ep.s) (m.out f (m.feedback p q f) -
      asTape (fun n => p.response q m f n (n % Ep.B))) := by
  have hg := hf.good hv.test
  have hs := hf.sharp hv
  have hl := h.coarse hg
  let y : ℋ Tape := asTape (m.choir p q f)
  have hy := (h.choir_close hs).mono_shift high_rough.1 le_rfl (δ' := 0) (by price only)
  obtain ⟨hr, ho⟩ := h.live.hw.compare hv hf (fun n => (h.choir hs n).1)
  have hfix : K.TSimilar (asTape (m.paredRet 0 f (m.choir p q f))) y :=
    fun n => (h.choir_ret hs n).fundamental
  have herr : K.TPays (200 * Ep.s) (y - m.ret f y) := by
    have hb := hr.of_similar (TSimilar.refl.sub hfix)
    simpa only [neg_sub] using hb.neg
  have hcmp : K.TPays (200 * Ep.s - 3) (y - m.feedback p q f) :=
    fun n => hl.stable n hy (fun i _ => herr i) n (Ev.all le_rfl)
  have hout := h.live.out_lip hg (hl.of_close hy) hl.fit hcmp
  have hsim : K.TSimilar (asTape (m.paredOut f (m.choir p q f)))
      (asTape (fun n => p.response q m f n (n % Ep.B))) :=
    fun n => (h.choir_out hs n).fundamental
  have hbound := ho.of_similar (TSimilar.refl.sub hsim)
  simpa only [sub_sub_sub_cancel_left] using
    (hbound.mono (d := 100 * Ep.s) (by price only)).sub (hout.mono (by price only))

end

/-!
## Oscillator certificate

Combine bank provision and DAC feedback. Given near provision, hardware model
applies at the intake by returning to the pilot neighborhood. This yields

* return closure and output identification in plugged runs;
* prefix stability by the feedback stability estimate.

Thus we get the oscillator certificate; the other execution claims (caps,
low LF matching) follow from output identification.
-/

structure Ports (m : ℋ Machine) : Prop where
  installed : Installed m.layout
  cut : CutOf .dac m.layout m.s
  only_cut {s : ℋ Socket} : CutOf .dac m.layout s → Ev (s = m.s)
  dst : Fifth.Live m.dst

/-- Prescribe bank cuts and DAC cut. -/
def Machine.provision [Cur] (m : Machine) (p : Pattern) (q : ℝ) : Witness :=
  fun f s => if s.zone = .bank then m.bank f s else m.feedback p q f

variable {u : ℋ Run}

private theorem supplies : StoresFor .bank (m.provision p q) m.layout m.bank := by
  unfold StoresFor
  evt []
  intro f s _ _ hz
  rw [Machine.provision, ite_eq_left (hz.elim id id)]

theorem prePlug_bank (hu : PrePlug .dac m.layout (m.provision p q) u) :
    PrePlug .dac m.layout m.bank u :=
  ⟨hu.exec, hu.good, fun he => (hu.lower he).subFor (Ev.all le_rfl) supplies⟩

theorem provided {s : ℋ Socket} (hs : CutOf .dac m.layout s) (f : ℋ LF) :
    Ev (m.feedback p q f = m.provision p q f s) := by
  evt [hs]
  simp [Machine.provision, hs.2.2]

namespace Stage
variable [Ep.SplitGood] [Ladder] (h : Stage q r m p) (hm : Ports m)
include h hm

/-- Near our provision, the actual intake is in the pilot neighborhood
and the open hardware model applies. -/
theorem model (hu : PrePlug .dac m.layout (m.provision p q) u)
    (he : K.TPays Ep.b (u.take m.s - m.provision p q u.lf m.s)) :
    FitTape m.s 0 roughCap q (u.take m.s - (m.rig p).pilot) ∧
    K.TSimilar (u.give m.s) (m.ret u.lf (u.take m.s)) ∧
    K.TSimilar (u.give m.dst) (m.out u.lf (u.take m.s)) := by
  have ht := hu.exec.take (hm.cut.openSocket hm.installed).1
  have hl := h.coarse hu.good
  have hc := hl.close_of_safe (fun i => ⟨(ht i).safe, (ht i).real⟩)
    ((he.mono (by price only [h.live.small])).congr
      ((provided hm.cut u.lf).mono (fun e => by rw [e])))
  exact ⟨hc, h.live.hw.execute (prePlug_bank hu) (hl.of_close hc)⟩

/-- In plugged runs we have return closure and agreement on output. -/
theorem realizes (hu : HasSupply m.layout (m.provision p q) u) :
    K.TSimilar (u.take m.s) (u.give m.s) ∧
    K.TSimilar (u.give m.dst) (m.out u.lf (m.feedback p q u.lf)) := by
  have hp := hu.plugged _ hm.cut
  obtain ⟨ht, hc, ho⟩ := h.model hm hu.toPrePlug (hp.pays _)
  have he := hp.trans (TSimilar.of_eq (provided hm.cut _)).symm
  have hl := h.coarse hu.good
  have ht := hl.of_close ht
  have hr : K.TSimilar (m.ret u.lf (u.take m.s)) (m.ret u.lf (m.feedback p q u.lf)) :=
    fun i => hl.through i ht hl.fit (he.through i) i (Ev.all le_rfl)
  exact ⟨he.trans (hl.residual.trans (hc.trans hr).symm),
    ho.trans (h.live.out_similar hu.good ht hl.fit he)⟩

theorem cert : Cert m.layout (m.provision p q) where
  bank := h.live.hw.bank.replace supplies
  dac.ok {d f} hd hf s hs := by
    have hf' : FullLF (d - Ep.a) f := by simpa only [FullLF, sub_add_cancel] using hf
    have ht := (h.loop (high_zone hd) hf').fit
    have hok : TapeOK d (0 - 1) (m.feedback p q f) := fun i => ⟨(ht i).safe, (ht i).real⟩
    exact (hok.congr (provided hs f)).mono le_rfl (by norm_num)
  dac.plots hg hp _ hs :=
    (h.feedback_plots hg hp).congr (fun _ _ => provided hs _)
  dac.sync hf hg t ht he _ hs :=
    (h.feedback_sync hf hg t (ht rfl) he).congr (provided hs _) (provided hs _)
  dac.closes hu _ hs := by
    have he := hm.only_cut hs
    apply (h.realizes hm hu).1.congr <;> evt [he] <;> rw [he]
  dac.stable {u} hu near n d _ miss s hs := by
    have hl := h.coarse hu.good
    obtain ⟨ht, hc, -⟩ := h.model hm hu (near _ hm.cut)
    have err : K.TPaysThrough n d (u.take m.s - m.ret u.lf (u.take m.s)) :=
      fun i hi => (miss _ hm.cut i hi).of_similar (TrSimilar.refl.sub (hc i))
    intro i hi
    refine ((hl.stable n ht err i hi).mono (by price only)).congr ?_
    evt [provided (p := p) (q := q) hs u.lf, hm.only_cut hs] with he hs
    rw [← he, hs]

theorem caps (hu : HasSupply m.layout (m.provision p q) u)
    (hd : High d) (hf : FullLF d u.lf) :
    TapeOK (d + Ep.a) (-runBudget) (u.give m.dst) :=
  (h.live.hw.bounds hd hf (h.loop hd hf).fit).2.of_similar (hu.exec.give hm.dst)
    (h.realizes hm hu).2.symm

end Stage

/-- Program cuts with signs chosen to match token readout. -/
def Machine.imprint [Cur] (m : Machine) (code : Coder) (q r : ℝ) : Program :=
  fun F => m.provision (encoded code r F) q

theorem Live.works [Ep.SplitGood] [Ladder] (hl : Live q r m) (hm : Ports m)
    {code : ℋ Coder} (h : Oracle code)
    (F : ℋ (ℤ → Scalar)) (hF : ∀ n : ℋ ℤ, Payload (F n)) :
    Works m.layout m.dst (m.readout q r) F (m.imprint code q r F) := by
  have hs : Stage q r m (encoded code r F) :=
    ⟨hl, encoded_good h hl.cal.radius⟩
  refine ⟨hs.cert hm, fun hd hu hf => hs.caps hm hu hd hf, ?_⟩
  intro v u hv hu hf n
  have hsim := (hs.realizes hm hu).2 n
  have hmatch := encoded_matches hl h (hf.sharp hv) n (n % Ep.B) (hF _)
  exact (hs.readback hv hf n).of_similar (hsim.symm.sub hmatch.fundamental)

/-!
## Solution family for installed machines

Choose common parameters for all machines. In particular calibration
works on a common positive radius by underspill over installed addresses.
-/

omit [Epoch] in
private theorem common_radius (P : ℋ (X 3 → Prop))
    (h : ∀ x : ℋ (X 3), Cv x 0 → Ev (P x)) :
    ∃ r : ℝ, 0 < r ∧ Ev (∀ x, ‖x‖ ≤ 3 * r → P x) := by
  obtain ⟨s, hs, he⟩ := Spillover.uniform P h
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨r / 3, by positivity, ?_⟩
  evt [he]
  intro x hx
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at hx
  exact he x (hsub (by rwa [Metric.mem_closedBall, dist_zero_right]))

/-- Given DAC hardware and layout facts, we obtain DAC solutions. -/
theorem solutions [Ep.SplitGood] [Ladder] (hw : HasHardware)
    (hb : ∀ a id : ℋ Addr, Build .dac a 0 {output id} depth (make a id))
    (hc : ∀ a id : ℋ Addr, Ev (
      cut a ∈ (make a id).gives ∧
      ∀ s ∈ (make a id).gives, s.cut → s.zone ≠ .bank → s = cut a)) :
    ∃ tp : ℋ (Addr → Addr → Token × Program), Solutions tp := by
  obtain ⟨code, ho⟩ := exists_oracle
  obtain ⟨Q, hQ, g, hg⟩ := hw
  let mach : ℋ (Addr → Addr → Machine) := fun a id =>
    ⟨g a id, cut a, output id, make a id⟩
  let q := min (Q / 2) (Ep.ε / 4)
  let P : ℋ (X 3 → Prop) := fun x =>
    ∀ a id, make a id ≤ Ep.layout → (g a id).central.Check x
  have hh (x : ℋ (X 3)) (hx : Cv x 0) : Ev (P x) := by
    simp only [P, Ev.forall_iff, Ev.imp_iff]
    intro a id hi
    exact (hg a id hi).central.check hx
  obtain ⟨r, hr, hcheck⟩ := common_radius P hh
  refine ⟨fun a id => ((mach a id).readout q r, (mach a id).imprint code q r), ?_⟩
  intro a id hi
  have hl : Live q r (mach a id) := by
    have hw := hg a id hi
    have hq : 0 < q := by unfold q; price only [hQ]
    refine ⟨hw.mono (by unfold q; price only), ⟨hw.central, hr, ?_⟩, hq, min_le_right ..⟩
    unfold Central.Tested
    evt [hi, hcheck]
    exact fun x hx => hcheck x hx a id hi
  have hm : Ports (mach a id) := by
    have cut_info := hc a id
    refine ⟨hi, ?_, ?_, ?_⟩
    · exact cut_info.mono fun h => ⟨h.1, rfl, rfl⟩
    · intro s hs
      evt [cut_info, hs]
      exact cut_info.2 s hs.1 hs.2.1 (by rw [hs.2.2]; decide)
    · exact hi.gives ((hb a id).wiring.mono fun hw => hw.output (Multiset.mem_singleton_self _))
  exact ⟨hl.goodToken, hl.works hm ho⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
