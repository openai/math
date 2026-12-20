module

public import OAI.NumberTheory.BSD.C02.Tent.Plane
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits Momentum MeasureTheory Set Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C02
open Plane

/-- A single triangular peak with slope `B`, center `c`, height `h`. -/
def tentPeak (B c h r : ℝ) : ℝ := max 0 (h - B * |r-c|)

/-- Finite max of triangles strictly supported in `r>0`. -/
inductive IsTent (B : ℝ) : (ℝ → ℝ) → Prop
  | zero : IsTent B (fun _ => 0)
  | one {c h : ℝ} (hb : 0 < B) (hh : 0 < h) (hc : h < B*c) : IsTent B (tentPeak B c h)
  | join {f g} : IsTent B f → IsTent B g → IsTent B (fun r => max (f r) (g r))

variable {B a b c h d r : ℝ} {f g : ℝ → ℝ}

@[fun_prop] theorem continuous_tentPeak : Continuous (tentPeak B c h) := by unfold tentPeak; fun_prop

namespace IsTent

theorem continuous (hf : IsTent B f) : Continuous f := by
  induction hf with
  | zero => exact continuous_const
  | one => exact continuous_tentPeak
  | join _ _ i j => exact i.max j

theorem nonneg (hf : IsTent B f) (r) : 0 ≤ f r := by
  induction hf <;> simp_all [tentPeak]

theorem bounded (hf : IsTent B f) : ∃ H : ℝ, ∀ r, f r ≤ H := by
  induction hf with
  | zero => exact ⟨0, fun _ => le_rfl⟩
  | @one c h hb hh hc => exact ⟨h, fun _ => by unfold tentPeak; cash⟩
  | join _ _ i j =>
    obtain ⟨h, hh⟩ := i
    obtain ⟨k, hk⟩ := j
    exact ⟨max h k, fun r => max_le_max (hh r) (hk r)⟩

theorem mul (hf : IsTent B f) (hd : 0 ≤ d) : IsTent (d*B) (fun r => d*f r) := by
  obtain rfl|hd := hd.eq_or_lt
  · simp only [zero_mul]; exact .zero
  induction hf with
  | zero => simp only [mul_zero]; exact .zero
  | @one c h hb hh hc =>
    simp only [tentPeak, mul_max_of_nonneg _ _ hd.le, mul_zero, mul_sub, ← mul_assoc]
    exact one (mul_pos hd hb) (mul_pos hd hh) (by cash)
  | join _ _ i j =>
    simp only [mul_max_of_nonneg _ _ hd.le]
    exact .join i j

theorem comp_div (hf : IsTent B f) (hd : 0 < d) : IsTent (B/d) (fun r => f (r/d)) := by
  induction hf with
  | zero => exact .zero
  | @one c h hb hh hc =>
    convert one (B := B/d) (c := d*c) (by cash) hh (by cash) using 1
    ext r
    rw [tentPeak, tentPeak, show r/d - c = (r-d*c)/d by cash, abs_div, abs_of_pos hd]
    cash
  | join _ _ i j => exact .join i j

theorem integrable (hf : IsTent B f) : Integrable f rayLaw := by
  induction hf with
  | zero => exact integrable_zero _ _ _
  | @one c h hb hh hc =>
    have hs : Function.support (tentPeak B c h) ⊆ Ioi (c - h/B) := by
      intro r (hr : tentPeak B c h r ≠ 0)
      change c - h/B < r
      unfold tentPeak at hr
      cash
    rw [← integrableOn_iff_integrable_of_support_subset hs]
    apply IntegrableOn.of_bound (rayLaw_Ioi_lt_top (by cash))
      continuous_tentPeak.aestronglyMeasurable h
    exact Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; unfold tentPeak; cash
  | join _ _ i j => exact i.sup j

theorem integrable_fst (hf : IsTent B f) : Integrable (fun q => f q.fst) (Λ Plane) := by
  have i := hf.integrable
  rw [← lambda_map_fst] at i
  exact i.comp_measurable (by fun_prop)

/-- A nonnegative B-Lipschitz target supported on a compact band away
from 0 can be approximated uniformly from below. -/
theorem exists_approx (hb : 0 < B) (ha : 0 < a)
    (hf : ∀ r, 0 ≤ f r) (hs : ∀ r, 0 < f r → r ∈ Ioo a b)
    (hl : ∀ x y, f x - f y ≤ B * |x-y|) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, IsTent B g ∧ g ≤ f ∧ ∀ r, f r ≤ g r + ε := by
  have cont : Continuous f := by
    apply LipschitzWith.continuous (K := ⟨B, hb.le⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    change _ ≤ B * _
    cash only [hl x y, hl y x]
  have touch (x : ℝ) : ∃ g, IsTent B g ∧ g ≤ f ∧ g x = f x := by
    obtain h|h := (hf x).eq_or_lt
    · exact ⟨_, .zero, hf, h⟩
    · have hx := (hs x h).1
      have ha0 : ¬ 0 < f a := fun ha' => lt_irrefl _ (hs a ha').1
      refine ⟨_, one (c := x) hb h (by cash [hl x a]), ?_, ?_⟩
      · intro y
        apply max_le (hf y)
        rw [abs_sub_comm]
        cash only [hl x y]
      · simp [tentPeak, h.le]
  let P (s : Set ℝ) := ∃ g, IsTent B g ∧ g ≤ f ∧ ∀ r ∈ s, f r ≤ g r + ε
  suffices w : P (Icc a b) by
    obtain ⟨g, hg, le, app⟩ := w
    refine ⟨g, hg, le, fun r => ?_⟩
    rcases (hf r).eq_or_lt with h|h
    · cash only [h, hg.nonneg r, hε]
    · exact app r (Ioo_subset_Icc_self (hs r h))
  refine isCompact_Icc.induction_on (p := P) ⟨_, .zero, hf, by simp⟩ ?_ ?_ ?_
  · rintro s t st ⟨g, hg, h, app⟩
    exact ⟨g, hg, h, fun _ hr => app _ (st hr)⟩
  · rintro s t ⟨g, hg, hg', ga⟩ ⟨h, hh, hh', ha⟩
    refine ⟨_, hg.join hh, fun r => max_le (hg' r) (hh' r), ?_⟩
    rintro r (hr|hr)
    · exact (ga _ hr).trans (by cash)
    · exact (ha _ hr).trans (by cash)
  · intro x _
    obtain ⟨g, hg, h, hx⟩ := touch x
    refine ⟨{r | f r < g r + ε}, mem_nhdsWithin_of_mem_nhds ?_, g, hg, h,
      fun _ hr => le_of_lt hr⟩
    exact (isOpen_lt cont (hg.continuous.add continuous_const)).mem_nhds
      (show f x < g x + ε by cash)

end IsTent

theorem IsTent.ramp (hb : 0 < B) (ha : 0 < a)
    (hl : ∀ x y, f x - f y ≤ B * |x-y|) {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    ∃ g, IsTent B g ∧
      (∀ r, 0 < g r → r ∈ Ioo a b ∧ g r ≤ f r) ∧
      (∀ r, f r ≤ B*(r-a) → f r ≤ B*(b-r) → f r ≤ g r + ε) := by
  let r (x : ℝ) := max 0 (min (B*(x-a)) (min (B*(b-x)) (f x)))
  have rs x (h : 0 < r x) : x ∈ Ioo a b := by
    unfold r at h
    exact ⟨by cash, by cash⟩
  have rl x y : r x - r y ≤ B * |x-y| := by
    unfold r
    cash only [hb, hl x y]
  obtain ⟨g, hg, le, app⟩ := exists_approx hb ha (fun _ => le_max_left _ _) rs rl hε
  refine ⟨g, hg, fun x hx => ⟨rs x (hx.trans_le (le x)), ?_⟩, fun x l h => ?_⟩
  · have := le x; cash
  · apply le_trans _ (app x)
    cash

theorem exists_flare (a b : ℝ) (n : ℕ+) :
    ∃ g, IsTent (n : ℝ) g ∧
      (∀ r, 0 < g r → r ∈ Ioo a b ∧ g r ≤ r) ∧
      (0 < a → ∀ r, r ≤ n*(r-a) → r ≤ n*(b-r) → r ≤ g r + 1/n) := by
  by_cases ha : 0 < a
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast n.property
    obtain ⟨g,h,s,l⟩ := IsTent.ramp (B := n) (f := fun r => r)
      (ε := 1/n) (by cash) ha (fun x y => by cash) (by cash) b
    exact ⟨g,h,s,fun _ => l⟩
  · exact ⟨_, .zero, fun _ h => (lt_irrefl _ h).elim, fun h => (ha h).elim⟩

def flare (a b : ℝ) (n : ℕ+) : ℝ → ℝ := (exists_flare a b n).choose

theorem flare_isTent (a b : ℝ) (n : ℕ+) : IsTent n (flare a b n) :=
  (exists_flare a b n).choose_spec.1

variable {n : ℕ+}

@[fun_prop] theorem continuous_flare : Continuous (flare a b n) :=
  (flare_isTent ..).continuous

theorem flare_nonneg (a b : ℝ) (n : ℕ+) (r : ℝ) : 0 ≤ flare a b n r :=
  (flare_isTent ..).nonneg r

theorem flare_pos_mem (hr : 0 < flare a b n r) : r ∈ Ioo a b :=
  ((exists_flare a b n).choose_spec.2.1 r hr).1

theorem flare_eq_zero (hr : r ∉ Ioo a b) : flare a b n r = 0 :=
  le_antisymm (le_of_not_gt (hr <| flare_pos_mem ·)) (flare_nonneg ..)

theorem flare_le (hr : 0 ≤ r) : flare a b n r ≤ r := by
  rcases (flare_nonneg a b n r).eq_or_lt with e|p
  · exact e ▸ hr
  · exact ((exists_flare a b n).choose_spec.2.1 r p).2

theorem le_flare_add (ha : 0 < a) (l : r ≤ n*(r-a)) (h : r ≤ n*(b-r)) :
    r ≤ flare a b n r + 1/n :=
  (exists_flare a b n).choose_spec.2.2 ha r l h

theorem tendsto_flare (ha : 0 < a) (hr : r ∈ Ioo a b) :
    Tendsto (fun n => flare a b n r) atTop (𝓝 r) := by
  obtain ⟨l,h⟩ := hr
  have t : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (f := fun n : ℕ+ => (n : ℕ))
      (tendsto_atTop.mpr fun m => ?_)
    filter_upwards [eventually_ge_atTop (⟨m+1, by omega⟩ : ℕ+)] with n hn
    exact (Nat.le_succ m).trans hn
  rw [tendsto_order]
  constructor
  · intro x hx
    filter_upwards [t.eventually (eventually_ge_atTop (r/(r-a))),
      t.eventually (eventually_ge_atTop (r/(b-r))),
      t.eventually (eventually_gt_atTop (1/(r-x)))] with n na nb ne
    cash [le_flare_add (n := n) (b := b) (r := r) ha (by cash) (by cash)]
  · exact fun _ hx => Eventually.of_forall fun _ => (flare_le (show 0 ≤ r by cash)).trans_lt hx

theorem tendsto_flare_gap (ha : 0 < a) (b : ℝ) :
    Tendsto (fun n => ∫ r in Ioo a b, (r - flare a b n r) ∂rayLaw) atTop (𝓝 0) := by
  have : IsFiniteMeasure (rayLaw.restrict (Ioo a b)) := by
    constructor
    simpa using (rayLaw_Ioo_lt_top (b := b) ha)
  rw [← show (∫ _ in Ioo a b, (0:ℝ) ∂rayLaw) = 0 by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => b)
  · exact Eventually.of_forall fun _ => by fun_prop
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    obtain ⟨l,h⟩ := hr
    rw [Real.norm_eq_abs]
    cash [flare_nonneg a b n r, flare_le (a:=a) (b:=b) (n:=n) (show 0 ≤ r by cash)]
  · exact integrable_const b
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simpa using (tendsto_const_nhds (x := r)).sub (tendsto_flare ha hr)

end OAI.NumberTheory.BSD.C02
