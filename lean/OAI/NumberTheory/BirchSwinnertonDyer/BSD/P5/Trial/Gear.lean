module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Route

/-!
# Two-stage schedule

For simple sparse control of shifts, first use halvings, then one
(much bigger) fixed ratio. Take enough halvings that one big-ratio
cost coefficient is outweighed by cutoff decrease so far.

`Gear`: counts and ratio index.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

open Finset

structure Gear where
  wait : ℕ
  jump : ℕ
  steps : ℕ

namespace Gear

variable (g : Gear)

def length := g.wait + g.steps

def k (i : ℕ) := if i < g.wait then 0 else g.jump

theorem either (i : ℕ) : g.k i = 0 ∨ g.k i = g.jump := by
  unfold k
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Total drops through `i` steps, in units of halvings. -/
def drop (i : ℕ) := i + g.jump * (i - g.wait)

def factor (i : ℕ) : ℝ := 2 ^ g.drop i

theorem drop_total : g.drop g.length = g.wait + (g.jump + 1) * g.steps := by
  rw [drop, length, Nat.add_sub_cancel_left]
  ring

theorem factor_pos (i : ℕ) : 0 < g.factor i := by unfold factor; positivity

theorem factor_total :
    g.factor g.length = 2 ^ g.wait * ratio g.jump ^ g.steps := by
  rw [factor, drop_total, pow_add, pow_mul]
  rfl

theorem drop_succ (i : ℕ) : g.drop (i + 1) = g.drop i + (g.k i + 1) := by
  unfold drop k
  split
  · rw [show i+1-g.wait=0 by omega, show i-g.wait=0 by omega]; simp
  · rw [show i+1-g.wait=i-g.wait+1 by omega]; ring

theorem factor_succ (i : ℕ) :
    g.factor (i + 1) = g.factor i * ratio (g.k i) := by
  rw [factor, drop_succ, pow_add]; rfl

variable {a : ℝ}

def route (ha : 0 < a) : Route where
  step i := ⟨a / g.factor i, g.k i⟩
  pos i := div_pos ha (g.factor_pos i)
  link i := by
    change a / g.factor i / ratio (g.k i) = a / g.factor (i+1)
    rw [factor_succ, div_div]

variable (ha : 0 < a)

theorem start : (g.route ha).a 0 = a := by
  change a / g.factor 0 = a
  simp [factor, drop]

theorem via : (g.route ha).a g.wait = a / 2 ^ g.wait := by
  change a / g.factor _ = _
  simp [factor,drop]

theorem cutoff (i) : (g.route ha).a i = a / g.factor i := rfl

end Gear

namespace Gear
variable (g : Gear) {a : ℝ} (ha : 0 < a) (c : ℕ → ℝ)

/-- Generic step cost given coefficient `c`. -/
def cost (i : ℕ) := c (g.k i) * (g.route ha).a i

private theorem sum_geometric (f : ℕ → ℝ) (s : Finset ℕ)
    (drop : ∀ i ∈ s, ∀ j ∈ s, i < j → 2 * f j ≤ f i)
    (nonneg : ∀ i ∈ s, 0 ≤ f i)
    {B : ℝ} (hB : 0 ≤ B) (hle : ∀ i ∈ s, f i ≤ B) :
    ∑ i ∈ s, f i ≤ 2 * B := by
  induction s using Finset.induction_on_min generalizing B with
  | empty => rw [sum_empty]; positivity
  | insert i s lt ih =>
    have m := mem_insert_self i s
    have hi := nonneg _ m
    have h : ∑ j ∈ s, f j ≤ 2 * (f i / 2) :=
      ih (fun _ hx _ hy => drop _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy))
        (fun _ hx => nonneg _ (mem_insert_of_mem hx))
        (by positivity)
        (fun j hj => by
          linarith only [drop i m j (mem_insert_of_mem hj) (lt _ hj)])
    rw [sum_insert (fun hh => lt_irrefl _ (lt _ hh))]
    linarith only [h, hle i m]

variable {c}

theorem cost_nonneg (hc : ∀ k, 0 ≤ c k) (i) : 0 ≤ g.cost ha c i :=
  mul_nonneg (hc _) ((g.route ha).apos _).le

/-- Every sum costs ≤ 4 times its largest term. -/
theorem sum_le_four (hc : ∀ k, 0 ≤ c k) (s : Finset ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hle : ∀ i ∈ s, g.cost ha c i ≤ B) :
    ∑ i ∈ s, g.cost ha c i ≤ 4 * B := by
  have half (t : Finset ℕ) (ht : t ⊆ s) (b) (hk : ∀ i ∈ t, g.k i = b) :
      ∑ i ∈ t, g.cost ha c i ≤ 2 * B := by
    refine sum_geometric _ _ ?_ (fun _ _ => cost_nonneg _ _ hc _) hB
      (fun _ h => hle _ (ht h))
    intro i hi j hj hij
    have tw : 2 * (g.route ha).a j ≤ (g.route ha).a i :=
      (mul_le_mul_of_nonneg_left ((g.route ha).anti hij) (by norm_num : (0:ℝ) ≤ 2)).trans
        ((g.route ha).twice i)
    rw [cost, cost, hk i hi, hk j hj, mul_left_comm]
    exact mul_le_mul_of_nonneg_left tw (hc _)
  rw [← sum_filter_add_sum_filter_not _ (fun i => i < g.wait)]
  conv_rhs => rw [show 4*B = 2*B + 2*B by ring]
  exact add_le_add
    (half _ (filter_subset _ _) 0 (fun _ hi => _root_.ite_eq_left (mem_filter.mp hi).2))
    (half _ (filter_subset _ _) g.jump (fun _ hi => _root_.ite_eq_right (mem_filter.mp hi).2))

theorem sparse (hc : ∀ k, 0 ≤ c k) (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ i ∈ s, ∑ j ∈ s, g.cost ha c j ≤ 4 * g.cost ha c i := by
  obtain ⟨i,hi,h⟩ := s.exists_max_image (g.cost ha c) hs
  exact ⟨i,hi,g.sum_le_four ha hc s (g.cost_nonneg ha hc i) h⟩

theorem total (hc : ∀ k, 0 ≤ c k) (hw : c g.jump ≤ c 0 * 2 ^ g.wait) :
    ∑ i ∈ range g.length, g.cost ha c i ≤ 4 * c 0 * a := by
  rw [mul_assoc]
  refine g.sum_le_four ha hc _ (mul_nonneg (hc _) ha.le) ?_
  intro i hi
  unfold cost k
  split
  · exact mul_le_mul_of_nonneg_left (((g.route ha).le_start i).trans_eq (g.start ha)) (hc _)
  next h =>
    calc
      _ ≤ (c 0 * 2 ^ g.wait) * (g.route ha).a g.wait :=
        mul_le_mul hw ((g.route ha).anti (not_lt.mp h))
          ((g.route ha).apos i).le ((hc _).trans hw)
      _ = _ := by
        rw [g.via ha, mul_assoc, mul_div_cancel₀]
        positivity

end Gear

namespace Gear

open Filter

/-- Gear aimed at a target factor. Can do just halvings if small total drop;
otherwise waits to cover even large jump cost coefficients. -/
structure Aims (g : Gear) (k : ℕ) (C L target : ℝ) : Prop where
  ready : g.jump = 0 ∨ g.jump = k ∧ C ≤ 2 ^ g.wait
  quota : g.length + 1 ≤ L
  lo : target ≤ g.factor g.length
  hi : g.factor g.length ≤ 2 * target

variable {g : Gear} {k : ℕ} {C L target : ℝ}

theorem Aims.either (h : g.Aims k C L target) (i) :
    g.k i = 0 ∨ g.k i = k := by
  rcases g.either i with r|r
  · exact .inl r
  · rw [r]; exact h.ready.imp_right And.left

theorem Aims.covers (h : g.Aims k C L target)
    (c : ℕ → ℝ) (h₀ : 0 ≤ c 0) (hk : c k ≤ c 0 * C) :
    c g.jump ≤ c 0 * 2 ^ g.wait := by
  rcases h.ready with r|⟨r,hC⟩
  · rw [r]; exact le_mul_of_one_le_right h₀ (one_le_pow₀ (by norm_num))
  · rw [r]; exact hk.trans (mul_le_mul_of_nonneg_left hC h₀)

private theorem exact_drop (k w n : ℕ) :
    ∃ g : Gear, (g.jump = 0 ∨ g.jump = k ∧ w ≤ g.wait) ∧
      g.wait ≤ w + k ∧ (k + 1) * g.steps ≤ n ∧ g.drop g.length = n := by
  by_cases h : n ≤ w
  · exact ⟨⟨n,0,0⟩, .inl rfl, Nat.le_add_right_of_le h,
      by simp, by simp [drop_total]⟩
  · let r := (n - w) % (k + 1)
    let d := (n - w) / (k + 1)
    have hr : r < k + 1 := Nat.mod_lt _ (by omega)
    have he : r + (k + 1) * d = n - w := Nat.mod_add_div _ _
    refine ⟨⟨w+r,k,d⟩, .inr ⟨rfl,Nat.le_add_right ..⟩, ?_, ?_, ?_⟩
    · change w+r ≤ _; omega
    · change (k + 1) * d ≤ n; omega
    · rw [drop_total]
      change w+r + (k+1) * d = n
      omega

def κ : ℝ := 128 / log 2 + 2

theorem κ_pos : 0 < κ := by
  have : 0 < log 2 := log_pos (by norm_num)
  unfold κ
  positivity

/-- Jump index k allows schedule length ≤ κ·u/(k+1),
uniformly in total drop up through factor exp(128·u). -/
theorem gears (hC : 0 ≤ C) {u : ℝ} (u1 : 1 ≤ u)
    (hw : (C + k + 2) * (k + 1) ≤ u)
    {T : ℝ} (lo : 1 ≤ T) (hi : T ≤ exp (128 * u)) :
    ∃ g : Gear, g.Aims k C (κ * u / (k + 1)) T := by
  let b : ℝ := 128 / log 2
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let w := ⌈C⌉₊
  have cw : C ≤ 2 ^ w := (Nat.le_ceil C).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near lo (by norm_num : (1:ℝ) < 2)
  obtain ⟨g,hg,ww,ee,dd⟩ := exact_drop k w (n+1)
  have req : g.jump = 0 ∨ g.jump = k ∧ C ≤ 2 ^ g.wait :=
    hg.imp_right fun ⟨eq,hle⟩ => ⟨eq, cw.trans (pow_le_pow_right₀ (by norm_num) hle)⟩
  have factor_eq : g.factor g.length = 2 ^ (n + 1) := by rw [factor, dd]
  refine ⟨g, req, ?_, by rw [factor_eq]; exact h₂.le,
    by rw [factor_eq, pow_succ']; gcongr⟩
  have hn : n ≤ b * u := by
    rw [show b*u = 128 * u / log 2 by dsimp [b]; ring]
    apply (le_div_iff₀ hlog).mpr
    have h := log_le_log (by positivity) (h₁.trans hi)
    rwa [log_pow, log_exp] at h
  have ee' : ((k:ℝ) + 1) * g.steps ≤ (n:ℝ) + 1 := by exact_mod_cast ee
  have ws : (g.wait:ℝ) ≤ w + k := by exact_mod_cast ww
  have hw' : ((g.wait:ℝ) + 1) * (k + 1) ≤ u := by
    refine le_trans ?_ hw
    gcongr ?_ * _
    linarith only [ws, (show (w:ℝ) < C + 1 from Nat.ceil_lt_add_one hC)]
  rw [length, Nat.cast_add, le_div_iff₀ (by positivity)]
  change _ ≤ (b + 2) * u
  linarith only [hw',ee',hn,u1]

end Gear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
