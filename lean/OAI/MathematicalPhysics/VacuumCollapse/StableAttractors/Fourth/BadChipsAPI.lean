module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Partitions into balls

The partition tools target localized reductions such as EBad, EXBand and EPath.
The construction is deterministic so it can be applied internally to families.

`Chips.make` smooths a net at ball scale. Difference the fog cutoffs
for successive prefixes: telescoping partition; support controlled by
locality; no overlap count needed for derivative estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

noncomputable section

open scoped ContDiff

variable {d : ℕ}

@[expose] public section

/-- Data of a finite partition indexed by natural numbers. -/
structure Chips (d : ℕ) where
  keys : Finset ℕ
  ctr : ℕ → X d
  cut : ℕ → X d → ℝ
deriving Inhabited

/-- Validity at radius `r`. The deterministic construction also has uniform
derivative bounds and at most order `(1 + L/r)^d` summands for sets of
diameter ≤ `L`. -/
structure Chips.Valid (c : Chips d) (s : Set (X d)) (r : ℝ) : Prop where
  mem : ∀ i ∈ c.keys, c.ctr i ∈ s
  smooth : ∀ i ∈ c.keys, ContDiff ℝ ∞ (c.cut i)
  supp : ∀ i ∈ c.keys, tsupport (c.cut i) ⊆ Metric.closedBall (c.ctr i) r
  sum : ∀ x ∈ s, ∑ i ∈ c.keys, c.cut i x = 1

end

namespace Chips

open Finset

-- begin internal

/-- A small net with centers in the set, via a Cartesian grid. -/
structure Net (d : ℕ) where
  n : ℕ
  ctr : ℕ → X d
deriving Inhabited

def Net.Good (b : Net d) (s : Set (X d)) (r L : ℝ) : Prop :=
  (b.n : ℝ) ≤ (100 * (1 + L / r)) ^ d ∧
  (∀ i < b.n, b.ctr i ∈ s) ∧
  (∀ x ∈ s, ∃ i < b.n, dist x (b.ctr i) ≤ r / 8)

lemma net_exists {s : Set (X d)} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ L) : ∃ b : Net d, b.Good s r L := by
  rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · subst s
    have : 0 ≤ (100 * (1 + L / r)) ^ d := by positivity
    exact ⟨⟨0, 0⟩, by simpa [Net.Good]⟩
  let : Nonempty s := ⟨⟨a, ha⟩⟩
  let ρ := r / 8
  have hp : 0 < ρ := by unfold ρ; positivity
  -- Put the whole set in a cube of side 2L; index by cells of width ρ.
  let v (x : s) (i : Fin d) := (x.val i - a i + L) / ρ
  have hv (x : s) (i : Fin d) : 0 ≤ v x i ∧ v x i ≤ 2 * L / ρ := by
    have h := (dist_le_pi_dist x.val a i).trans (hs _ x.property _ ha)
    rw [Real.dist_eq, abs_le] at h
    exact ⟨div_nonneg (neg_le_iff_add_nonneg.mp h.1) hp.le,
      div_le_div_of_nonneg_right (by linarith only [h.2]) hp.le⟩
  let m := ⌊2 * L / ρ⌋₊ + 1
  let idx (x : s) (i : Fin d) : Fin m :=
    ⟨⌊v x i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hv x i).2)⟩
  have cell (x y : s) (h : idx x = idx y) (i : Fin d) :
      x.val i - y.val i ≤ ρ := by
    have e : ⌊v x i⌋₊ = ⌊v y i⌋₊ := congrArg Fin.val (congrFun h i)
    have he : (x.val i - y.val i) / ρ = v x i - v y i := by
      unfold v
      rw [← sub_div, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
    rw [← div_le_one hp, he, sub_le_iff_le_add']
    apply (Nat.lt_floor_add_one _).le.trans
    rw [e]
    exact add_le_add_left (Nat.floor_le (hv y i).1) _

  -- Use one center for each grid index (unused indices harmless).
  let n := Fintype.card (Fin d → Fin m)
  let en : (Fin d → Fin m) ≃ Fin n := Fintype.equivFin _
  let f (x : s) : ℕ := (en (idx x)).val
  refine ⟨⟨n, fun i => (Function.invFun f i).val⟩, ?_, fun i _ => Subtype.property _, ?_⟩
  · change (n : ℝ) ≤ _
    simp only [n, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    simp only [m, Nat.cast_add, Nat.cast_one]
    apply (add_le_add_left (Nat.floor_le (show 0 ≤ 2 * L / ρ by positivity)) _).trans
    rw [show 2 * L / ρ = 16 * (L / r) by unfold ρ; rw [div_div_eq_mul_div]; ring]
    linarith only [div_nonneg hL hr.le]
  · intro p h
    let x : s := ⟨p, h⟩
    let y := Function.invFun f (f x)
    have e : idx x = idx y := en.injective <| Fin.ext <|
      (Function.invFun_eq (f := f) ⟨x, rfl⟩).symm
    refine ⟨f x, (en _).isLt, (dist_pi_le_iff hp.le).mpr fun i => ?_⟩
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨cell _ _ e _, cell _ _ e.symm _⟩

/-- Telescoping the cutoffs for successive prefixes of a net avoids overlap bounds. -/
def Net.before (b : Net d) (i : ℕ) : Set (X d) :=
  {x | ∃ j < i, x = b.ctr j}

def Net.chips (b : Net d) (r : ℝ) : Chips d where
  keys := range b.n
  ctr := b.ctr
  cut i := fog (b.before (i + 1)) (r / 8) - fog (b.before i) (r / 8)

lemma valid {s : Set (X d)} {r L : ℝ} (hr : 0 < r) {b : Net d} (hb : b.Good s r L) :
    (b.chips r).Valid s r where
  mem i hi := hb.2.1 i (mem_range.mp hi)
  smooth i _ := (fog_contDiff (by positivity) _).sub (fog_contDiff (by positivity) _)
  supp i _ := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall]
    by_contra h
    apply hx
    change fog _ _ x - fog _ _ x = 0
    refine sub_eq_zero.mpr (fog_shift_eq (by positivity) (fun z hz => ?_))
    constructor
    · rintro ⟨j, hj, e⟩
      rcases (Nat.le_of_lt_succ hj).lt_or_eq with hji | rfl
      · exact ⟨j, hji, e⟩
      · exfalso; apply h
        change dist x (b.ctr j) ≤ r
        rw [← e, dist_self_add_right]
        linarith only [hr, hz]
    · rintro ⟨j, hj, e⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, e⟩
  sum x hx := by
    let f i := fog (b.before i) (r / 8) x
    obtain ⟨i, hi, hi'⟩ := hb.2.2 x hx
    have e : f b.n = 1 :=
      fog_eq_one (by positivity) ⟨i, hi, rfl⟩ hi'
    have e0 : f 0 = 0 :=
      fog_eq_zero (by positivity) (by rintro y ⟨j, hj, _⟩; exact ((Nat.not_lt_zero _) hj).elim)
    change ∑ i ∈ range b.n, (f (i + 1) - f i) = 1
    rw [sum_range_sub, e, e0, sub_zero]

def getNet (s : Set (X d)) (r L : ℝ) : Net d :=
  Classical.epsilon (fun b => b.Good s r L)

-- end internal

/-- Partition `s` at radius `r`. Requires `r > 0`, `L ≥ 0` and
`dist x y ≤ L` for members of `s`. -/
public def make (s : Set (X d)) (r L : ℝ) : Chips d := /-impl-/
  (getNet s r L).chips r

public theorem make_spec {s : Set (X d)} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ L) :
    (make s r L).Valid s r ∧ ((make s r L).keys.card : ℝ) ≤ (100 * (1 + L / r)) ^ d := /-impl-/ by
  have hb : (getNet s r L).Good s r L :=
    Classical.epsilon_spec (net_exists hr hL hs)
  refine ⟨valid hr hb, ?_⟩
  simp only [make, Net.chips, card_range]
  exact hb.1

public theorem make_sym (s : ℋ (Set (X d))) {r : ℋ ℝ} (L : ℋ ℝ)
    (hr : Ev (0 < r)) (i : ℋ ℕ) (x : ℋ (X d)) :
    ordinary.Sym ⊤ ((make s r L).cut i) x (fun _ => r⁻¹) 1 := /-impl-/ by
  let b : ℋ (Net d) := getNet s r L
  have h : Ev (0 < r / 8) := hr.mp (Ev.all (fun h => div_pos h (by norm_num)))
  refine ((fog_sym ordinary h (b.before (i + 1)) x).sub
    (fog_sym ordinary h (b.before i) x)).cost ?_
  refine fun _ => ⟨8, Ev.all ?_⟩
  intro
  change ‖(r / 8)⁻¹‖ ≤ 8 * |r⁻¹|
  rw [Real.norm_eq_abs, inv_div, div_eq_mul_inv, abs_mul,
    abs_of_pos (show (0 : ℝ) < 8 by norm_num)]

end Chips

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
