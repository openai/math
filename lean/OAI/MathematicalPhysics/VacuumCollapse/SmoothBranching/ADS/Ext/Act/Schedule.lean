module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Verdict
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Schedule for activation

We traverse current-year ranks in descending order (pass by pass).
Inside a pass, we track one or more next-year prices to reach
(where the prices in effect depend on position). There is a
progression of correction steps. Alongside, we have to keep previous
(current-year and next-year) prices wherever already paid.

As in ADS breact, trims can occur both between passes and between steps.
For each trim we have to manage the opportunity for *leakage* from
the just-worked-on footprint. Enough real estate is needed to
anticipate all the expensive-future-price requests, not just the
leakage in carrying one step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith
open Year Rates

/-! ## Geography of trims -/

/-- Increasing passage of time. -/
abbrev Trim : Type := Set.Icc (0 : ℝ) 32

namespace Trim
open scoped Ultra.Auction

variable (t : Trim)

/-- Scan/cone index. Increasing, hence zones shrinking. -/
def θ : ℝ := (4 + t.val) / 100

/-- Main footprint height. Decreasing: want off a growing footprint. -/
def h : ℝ := (90 - t.val) / 100

/-- Ahead analogue. -/
def w : ℝ := (9890 - t.val) / 10000

/-- Higher than `h`. Shrinking the footprint in which the work
takes place. -/
def plume : ℝ := t.h + 1 / 800

theorem θ_bounds : 0.03 < t.θ ∧ t.θ < 0.95 := by
  unfold θ
  exact ⟨by aprice [t.prop.1], by aprice [t.prop.2]⟩

theorem w_bounds : 0.983 < t.w ∧ t.w < 0.99 := by
  unfold w
  exact ⟨by aprice [t.prop.2], by aprice [t.prop.1]⟩

theorem h_lower : 0.5 < t.h := by
  unfold h
  aprice [t.prop.2]

theorem h_plume : t.h < t.plume := by
  unfold plume
  rarith

theorem plume_upper : t.plume < 0.95 := by
  unfold plume h
  aprice [t.prop.1]

theorem h_upper : t.h < 0.95 := t.h_plume.trans t.plume_upper

theorem h_mem : t.h ∈ stations :=
  ⟨(by norm_num : (0.06:ℝ) < 0.5).trans t.h_lower, t.h_upper⟩

theorem plume_mem : t.plume ∈ stations :=
  ⟨t.h_mem.1.trans t.h_plume, t.plume_upper⟩

theorem θ_strict : StrictMono θ := by
  intro s t e
  change s.val < t.val at e
  unfold θ
  rarith [e]

theorem h_strict : StrictAnti h := by
  intro s t e
  change s.val < t.val at e
  unfold h
  rarith [e]

theorem w_strict : StrictAnti w := by
  intro s t e
  change s.val < t.val at e
  unfold w
  rarith [e]

theorem plume_strict : StrictAnti plume := by
  intro s t e
  unfold plume
  rarith [h_strict e]

end Trim

/-! ## Price across passes -/

/-- Cut between passes: its value is the number of ranks left. -/
abbrev Cut := Fin 33

def edge (m : Cut) : Trim :=
  ⟨32 - m.val, sub_nonneg.mpr (by exact_mod_cast (m.is_le : m.val ≤ 32)),
    sub_le_self _ (Nat.cast_nonneg _)⟩

theorem edge_step (j : Rank) :
    (edge j.castSucc).val = (edge j.succ).val + 1 := by
  simp only [edge, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rarith

variable [Request] [Design] [Forecast] (z : Year)

/-- Unit for pass tolls. Ahead cheap zero gives ample room. -/
def toll : ℝ := z.cheap 0 / 10^8

theorem toll_eq : z.cheap 0 = 10^8 * toll z := by
  unfold toll
  rarith

theorem toll_pos : 0 < toll z := by
  rarith [toll_eq z, cheap_pos z 0]

theorem toll_gap (k : Rank) : 10^8 * toll z < z.p k :=
  calc
    _ = z.cheap 0 := (toll_eq z).symm
    _ ≤ z.cheap k := cheap_min z k
    _ < _ := (cheap_P z k).1

/-- Price at each cut/dependent ahead rank. -/
def bank (m : Cut) (k : Rank) : ℝ := z.stop k - (edge m).val * (64 * toll z)

theorem bank_le (m : Cut) (k : Rank) : bank z m k ≤ z.stop k :=
  sub_le_self _ (mul_nonneg (edge m).prop.1 (by rarith [toll_pos z]))

theorem bank_gap (m : Cut) (k : Rank) :
    z.stop k ≤ bank z m k + 2048 * toll z := by
  unfold bank
  rarith [(edge m).prop.2 * toll_pos z]

theorem output_le_bank (m : Cut) (k : Rank) :
    z.output k ≤ bank z m k := by
  rarith [bank_gap z m k, gain z k, toll_gap z k, toll_pos z]

theorem bank_step (j k : Rank) :
    bank z j.succ k = bank z j.castSucc k + 64 * toll z := by
  unfold bank
  rw [edge_step]
  rarith

/-! ## Schedule within a pass -/

structure Schedule where
  y : Year
  z : Year
  j : Rank
  pair : Pair y z

namespace Schedule
variable (s : Schedule)

abbrev lo := edge s.j.succ
abbrev hi := edge s.j.castSucc

theorem hi_val : s.hi.val = s.lo.val + 1 := edge_step s.j

theorem gap : 10^30 * s.y.p s.j < toll s.z := by
  rarith [leap s.pair, (cheap_P s.y s.j).2, P_max s.y s.j, toll_eq s.z, toll_pos s.z]

theorem x_toll : 10 * s.y.x < toll s.z := by
  rarith [x_gap s.y, cheap_min s.y s.j, (cheap_P s.y s.j).1, s.gap, toll_pos s.z]

/-- Starting price for correction steps. -/
def base : ℝ := 52 * s.y.p s.j

theorem base_pos : 0 < s.base := by
  unfold base
  rarith [p_pos s.y s.j]

theorem base_toll : s.base < toll s.z := by
  unfold base
  rarith [s.gap, toll_pos s.z]

/-- Where to stop pursuing this ahead rank. -/
def target (k : Rank) : ℝ := bank s.z s.j.succ k - 32 * toll s.z

theorem target_enter (k : Rank) :
    s.target k + 32 * toll s.z = bank s.z s.j.succ k := sub_add_cancel _ _

theorem target_exit (k : Rank) :
    s.target k - 32 * toll s.z = bank s.z s.j.castSucc k := by
  rarith [s.target_enter k, bank_step s.z s.j k]

theorem target_lower (k : Rank) : 10^8 * toll s.z < s.target k := by
  rarith [s.target_enter k, bank_gap s.z s.j.succ k, stop_lower s.z k,
    toll_gap s.z k, toll_pos s.z]

theorem target_upper (k : Rank) : s.target k + 32 * toll s.z ≤ s.z.stop k := by
  rw [s.target_enter k]
  exact bank_le ..

theorem base_lt (k : Rank) : s.base < s.target k := by
  rarith [s.base_toll, s.target_lower k, toll_pos s.z]

/-- Schedule the trim that corresponds to current price `d`, and
lets us look ahead to predict the trim at later prices. -/
def date (d : ℝ) : ℝ :=
  s.lo.val + 1 / 2 + d * (1000 * berth / toll s.z)

theorem date_strict : StrictMono s.date := by
  intro a b h
  have : 0 < 1000 * berth / toll s.z := by
    have : 0 < berth := by unfold berth; positivity
    exact div_pos (by rarith [this]) (toll_pos s.z)
  exact add_lt_add_right (mul_lt_mul_of_pos_right h this) _

/-- Plenty of room to give the price-separated turns their own
berth-sized separation.
-/
theorem date_limit : s.date (12 * s.z.P 31) < s.lo.val + 51 / 100 := by
  suffices 12 * s.z.P 31 * (1000 * berth / toll s.z) < 1 / 100 by
    unfold date
    rarith [this]
  rw [← mul_div_assoc, div_lt_iff₀ (toll_pos s.z)]
  rw [berth, ← mul_assoc _ 1000, mul_inv_lt_iff₀ (by positivity)]
  have hP : s.z.p 31 = s.z.p 0 * (10^32)^31 := by rw [p_zero]; rfl
  rw [toll, cheap_eq, P_eq, hP]
  rw [show 4080 = 68 * 60 from rfl, pow_mul]
  rarith [p_pos s.z 0]

theorem separation {d d' : ℝ} {t u : Trim}
    (ht : t.val ≤ s.date (d + s.y.x)) (hu : s.date d' ≤ u.val)
    (h : d + toll s.z < d') :
    u.plume ≤ t.plume - berth := by
  have hpos : 0 < berth := by unfold berth; positivity
  have hd : d + s.y.x + toll s.z / 2 < d' := by
    rarith [s.x_toll, h, toll_pos s.z]
  have v : s.date (d + s.y.x + toll s.z / 2) < s.date d' := s.date_strict hd
  have hr : toll s.z * (1000 * berth / toll s.z) = 1000 * berth :=
    mul_div_cancel₀ _ (toll_pos s.z).ne'
  unfold date at v hu ht
  unfold Trim.plume Trim.h
  rarith [v, hu, ht, hr, hpos]

/-- Trims used during correction steps are all in this window. -/
def window : Set Trim :=
  {t | s.lo.val + 1 / 2 ≤ t.val ∧ t.val < s.lo.val + 51 / 100}

theorem window_lower {t : Trim} (ht : t ∈ s.window) : s.lo < t := by
  change s.lo.val < t.val
  rarith [ht.1]

theorem window_upper {t : Trim} (ht : t ∈ s.window) : t < s.hi := by
  change t.val < s.hi.val
  rarith [ht.2, s.hi_val]

theorem window_mid {t u v : Trim} (ht : t ∈ s.window) (hu : u ∈ s.window)
    (h : t ≤ v) (g : v ≤ u) : v ∈ s.window :=
  ⟨ht.1.trans h, lt_of_le_of_lt g hu.2⟩

theorem plume_initial {t : Trim} (ht : t ∈ s.window) : t.plume < s.lo.h := by
  unfold Trim.plume Trim.h
  rarith [ht.1]

theorem plume_cross {t u : Trim} (ht : t ∈ s.window) (hu : u ∈ s.window) :
    t.h < u.plume := by
  unfold Trim.plume Trim.h
  rarith [ht.1, hu.2]

theorem exists_trim {d : ℝ} (hd : s.base ≤ d) (hd' : d ≤ 12 * s.z.P 31) :
    ∃ t ∈ s.window, t.val = s.date d := by
  have hlo : s.lo.val + 1 / 2 ≤ s.date d :=
    calc
      _ = s.date 0 := by rw [date, zero_mul, add_zero]
      _ ≤ s.date d := s.date_strict.monotone (s.base_pos.le.trans hd)
  have hhi : s.date d < s.lo.val + 51 / 100 :=
    lt_of_le_of_lt (s.date_strict.monotone hd') s.date_limit
  have h : 0 ≤ s.date d := by rarith [hlo, s.lo.prop.1]
  have h' : s.date d ≤ 32 := by rarith [hhi, s.hi_val, s.hi.prop.2]
  exact ⟨⟨_, h, h'⟩, ⟨hlo, hhi⟩, rfl⟩

/-! ## Schedule induction -/

/-- The trim range for a correction. -/
structure Advance (d : ℝ) (t u : Trim) : Prop where
  lt : t < u
  before : t ∈ s.window
  after : u ∈ s.window
  early : s.date d ≤ t.val
  late : u.val ≤ s.date (d + s.y.x)

theorem Advance.divide {s : Schedule} {d : ℝ} {t u : Trim} (h : s.Advance d t u) :
    ∃ v, s.Advance d t v ∧ s.Advance d v u := by
  obtain ⟨v, h₁, h₂⟩ := exists_between h.lt
  have hv := s.window_mid h.before h.after h₁.le h₂.le
  exact ⟨v, ⟨h₁, h.before, hv, h.early, le_trans h₂.le h.late⟩,
    ⟨h₂, hv, h.after, h.early.trans h₁.le, h.late⟩⟩

/-- Ahead rank to focus on. -/
structure Focus (d : ℝ) (k : Rank) : Prop where
  start : s.base ≤ d
  active : d < s.target k
  first {l} : d < s.target l → k ≤ l

private theorem focus_or_done {d : ℝ} (hd : s.base ≤ d) :
    (∃ k, s.Focus d k) ∨ ∀ k, s.target k ≤ d := by
  by_cases h : ∀ k, s.target k ≤ d
  · exact .inr h
  · push Not at h
    have : ({k | d < s.target k} : Set Rank).Nonempty := h
    exact .inl ⟨_, hd, wellFounded_lt.min_mem _ this,
      fun hl => WellFoundedLT.min_le (s := {k | d < s.target k}) hl⟩

private theorem target_budget (k : Rank) :
    s.target k + s.y.x ≤ 12 * s.z.P 31 := by
  rarith [s.target_upper k, stop_le s.z k, P_max s.z k, s.x_toll,
    toll_pos s.z, P_pos s.z 31]

theorem iterate (P : ℕ → ℝ → Trim → Prop)
    (init : ∀ t ∈ s.window, P 0 s.base t)
    (step : ∀ (i : Fin s.y.steps) {d k t u}, s.Focus d k → s.Advance d t u →
      P i d t → P (i.val + 1) (d + s.y.x) u) :
    ∃ i d, ∃ t ∈ s.window, P i d t ∧ ∀ k, s.target k ≤ d := by
  by_contra none
  have cont (i : ℕ) (hi : i ≤ s.y.steps) :
      ∃ d, ∃ t ∈ s.window, P i d t ∧ d = s.base + s.y.x * i ∧
        s.base ≤ d ∧ d ≤ 12 * s.z.P 31 ∧ t.val = s.date d := by
    induction i with
    | zero =>
      have hb : s.base ≤ 12 * s.z.P 31 := by
        rarith [s.base_lt 0, s.target_budget 0, s.y.pos]
      obtain ⟨t, ht, he⟩ := s.exists_trim le_rfl hb
      exact ⟨s.base, t, ht, init t ht, by rw [Nat.cast_zero, mul_zero, add_zero],
        le_rfl, hb, he⟩
    | succ i ih =>
      obtain ⟨d, t, ht, hp, hd, hb, _, he⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨k, hf⟩ := (s.focus_or_done hb).resolve_right (fun g => none ⟨i, d, t, ht, hp, g⟩)
      have hp' : d < d + s.y.x := by rarith [s.y.pos]
      have hb' := hb.trans hp'.le
      have hv : d + s.y.x ≤ 12 * s.z.P 31 := by rarith [hf.active, s.target_budget k]
      obtain ⟨u, hu, he'⟩ := s.exists_trim hb' hv
      have htu : t.val < u.val := by rw [he, he']; exact s.date_strict hp'
      exact ⟨_, u, hu, step ⟨i, hi⟩ hf ⟨htu, ht, hu, he.ge, he'.le⟩ hp,
        by rw [hd, Nat.cast_succ]; rarith, hb', hv, he'⟩
  obtain ⟨d, _, _, _, hd, _, hv, _⟩ := cont _ le_rfl
  rarith [hd, hv, cap_gap s.z, cap_steps s.pair, s.base_pos, P_pos s.z 31]

/-! ## Tickets

Inside a pass we maintain claims indexed by ahead rank. Upon reaching
its target the rank "freezes". As well as paying fields at the current
step price (or a final price for a frozen rank), we

* hold the drive-forcing records (archive), paid through a price which
  can downgrade when freezing, and
* hold expense claims off specified plumes (expiry), in preparation
  for future steps.
-/

/-- Final field price for frozen rank. -/
def frozen (k : Rank) : ℝ := s.target k - 16 * toll s.z

theorem frozen_eq (k : Rank) : s.frozen k = s.target k - 16 * toll s.z := rfl

/-- Prices for the drive archive at step price `d`. -/
structure Ticket (d : ℝ) (k : Rank) (q : ℝ) : Prop where
  main : q ≤ s.target k + toll s.z
  frozen : s.target k ≤ d → q ≤ s.target k - 4 * toll s.z

theorem Ticket.weaken {s : Schedule} {d q : ℝ} {k : Rank} {d' : ℝ}
    (h : s.Ticket d k q) (hle : d' ≤ d) :
    s.Ticket d' k q :=
  ⟨h.main, fun e => h.frozen (e.trans hle)⟩

theorem Ticket.budget {s : Schedule} {d q : ℝ} {k : Rank} (h : s.Ticket d k q) :
    q ≤ s.z.stop k := by
  rarith [h.main, s.target_upper k, toll_pos s.z]

/-- Expiry claim: after trim `t`, must pay `q` off footprint at height
`v.plume`. -/
structure Expiry (t : Trim) (k : Rank) (v : Trim) (q : ℝ) : Prop where
  trim : t ≤ v
  window : v ∈ s.window
  price : q ≤ s.target k + 4 * toll s.z
  date : s.date (q - 4 * toll s.z) ≤ v.val

variable {s : Schedule} {d q : ℝ} {k : Rank} {t u v : Trim}

theorem Expiry.weaken (h : s.Expiry u k v q) (hle : t ≤ u) : s.Expiry t k v q :=
  ⟨hle.trans h.trim, h.window, h.price, h.date⟩

theorem Expiry.budget (h : s.Expiry t k v q) : q ≤ bank s.z s.j.succ k := by
  rarith [h.price, s.target_enter k, toll_pos s.z]

theorem expiry_now (hf : s.Focus d k) (ha : s.Advance d t u) :
    s.Expiry t k t (d + 4 * toll s.z) :=
  ⟨le_rfl, ha.before, add_le_add_left hf.active.le _, by rw [add_sub_cancel_right]; exact ha.early⟩

/-- Crucial separation: either ordinary leakage control suffices
or we are spaced from the plume by a berth. -/
theorem Expiry.split (h : s.Expiry u k v q) (ha : s.Advance d t u) :
    q ≤ d + s.z.cheap 0 / 2 ∨ v.plume ≤ u.plume - berth :=
  or_iff_not_imp_left.mpr fun g => s.separation ha.late h.date
    (by rarith [g, toll_eq s.z, toll_pos s.z])

end Schedule

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act
