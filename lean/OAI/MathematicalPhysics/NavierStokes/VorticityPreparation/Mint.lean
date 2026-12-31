module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Counting.Blend
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.AsymptoticField OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify.Counting

open VortexLayer.Spec
open scoped FastVector

variable {p : TierBudgets}

/-! ## Tickets from fair fees -/

section

open scoped Classical

variable {w u : Weight} {f : R2 → ℝ} {c : ℝ}

abbrev topFee (p : TierBudgets) := p.tierBudget 155000

/-- Raw fee: cheap in the core, dear far out. -/
structure Fair (p : TierBudgets) (f : R2 → ℝ) : Prop extends Tariff f where
  core (k) : ‖k‖ ≤ p.κ ^ (0.981 : ℝ) → f k ≤ 1
  focus (k) : f k ≤ topFee p → ‖k‖ ≤ p.tierBudget 227000

/-- Clipped lattice fee (full cap off lattice). -/
structure Valid (p : TierBudgets) (w : Weight) (f : R2 → ℝ) (c : ℝ) :
    Prop extends LeanFee p w where
  ceiling : w.cap = c
  charge (k) (hk : OnGrid k) : w.cost k = min c (f k)

/-- The weight we'll use; defaults when lacking certification. -/
def ticket (p : TierBudgets) (f : R2 → ℝ) (c : ℝ) :=
  if h : ∃ w, Valid p w f c then h.choose else Weight.trivial

abbrev Pass (p : TierBudgets) (f : R2 → ℝ) (c : ℝ) :=
  Valid p (ticket p f c) f c

theorem Fair.pass (hf : Fair p f) (lo : 0 ≤ c) (hi : c ≤ topFee p) :
    Pass p f c := by
  suffices h : ∃ w, Valid p w f c by
    unfold Pass ticket; rw [dite_eq_left h]; exact h.choose_spec
  obtain ⟨w, cap, he, grid, card⟩ := hf.toTariff.weight lo (p.pos _).le
    (fun _ hk => hf.focus _ (hk.le.trans hi))
  refine ⟨w, ⟨⟨⟨cap.trans_le hi, fun _ h => ?_, fun hk => grid _ hk⟩, ?_⟩, cap, he⟩⟩
  · rw [he _ ⟨_, rfl⟩]
    exact min_le_of_right_le (hf.core _ h)
  · exact card.trans (by payfund [])

theorem Fair.full (hf : Fair p f) : Pass p f (topFee p) := hf.pass (p.pos _).le le_rfl

namespace Valid

theorem upper (h : Valid p w f c) {k} (hk : OnGrid k) : w.cost k ≤ f k := by
  rw [h.charge k hk]; exact min_le_right ..

theorem bound (h : Valid p w f c) (k) : w.cost k ≤ c :=
  (w.cost_le k).trans_eq h.ceiling

theorem cheap (h : Valid p w f c) {k} (hk : k ∈ w.low) :
    OnGrid k ∧ w.cost k = f k ∧ f k < c :=
  ⟨h.lattice hk, w.paid hk h.ceiling (h.charge k (h.lattice hk))⟩

theorem width (h : Valid p w f c) {r} (h1 : ∀ k, ‖k‖ ≤ r → f k ≤ 1) :
    Allows w r := fun _ hk => (h.upper ⟨_, rfl⟩).trans (h1 _ hk)

theorem tweak {g c' d} (hw : Valid p w f c) (hu : Valid p u g c')
    (L : R2 → R2) (hL : ∀ k, OnGrid k → OnGrid (L k)) (hc : c' ≤ c + d)
    (h : ∀ k, f k ≤ c → g (L k) ≤ f k + d) :
    Tweak u w L d where
  cap := by rwa [hw.ceiling, hu.ceiling]
  cost k hk := by
    obtain ⟨hg, he, hlo⟩ := hw.cheap hk
    rw [he]
    exact (hu.upper (hL k hg)).trans (h k hlo.le)

theorem saves {g c'} (hw : Valid p w f c) (hu : Valid p u g c')
    (hc : c' ≤ c) (h : ∀ k, g k ≤ f k) :
    Cheaper u w 1 :=
  ⟨0, hw.tweak hu id (fun _ => id) (by rwa [add_zero]) (fun k _ => by simpa using h k),
    by simp⟩

/-- Turn a raw fee constraint into a spectral restriction with error. -/
theorem sieve {X : R3} {f : R3 → R3} {A : ℝ} {m : Mark}
    {g} (hg : Valid p w g c) (hf : Bound w m X f A)
    {keep : R2 → Prop} {t err}
    (ht : t ≤ c) (h : ∀ k, g k < t → keep k)
    (ha : A ≤ p.E ^ 50) (he : 2 * A ≤ err * Real.exp t) :
    Sieve p m X f keep err :=
  Counting.sieve hf hg.toNice ha (ht.trans_eq hg.ceiling.symm)
    (fun k hk lo => h k ((hg.cheap hk).2.1.symm.trans_lt lo)) he

end Valid

/-! ## One-component fees -/

open scoped Real
abbrev step : ℝ := 2 * π / 16

/-- On the one-dimensional period grid. -/
def Node (x : ℝ) := ∃ k : ℤ, x = step * k

theorem Node.zero : Node 0 := ⟨0, by simp⟩

theorem Node.neg {x} (h : Node x) : Node (-x) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by simp⟩

theorem Node.add {x y} (hx : Node x) (hy : Node y) : Node (x + y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i + j, by simp [mul_add]⟩

theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.OnGrid.node
    {k} (h : OnGrid k) (i) : Node (k i) := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨j i, rfl⟩

theorem grid {k : R2} (h : Node (k 0)) (g : Node (k 1)) : OnGrid k := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  refine ⟨![i, j], ?_⟩
  ext l; fin_cases l
  · exact hi
  · exact hj

theorem grid_x {x} (hx : Node x) : OnGrid (x • unitVec 0) := by
  apply grid
  · simpa
  · simpa using Node.zero

theorem grid_ray {k} (h : OnGrid k) (m) : OnGrid (ray m k) := by
  cases m
  · exact grid (h.node 0) Node.zero
  · exact grid Node.zero (h.node 1)
  · exact h

def duo (X Y : ℝ → ℝ) (k : R2) := max (X (k 0)) (Y (k 1))

/-- Copy a one-component fee to both components, so cheap modes stay in a box. -/
abbrev twin (X : ℝ → ℝ) := duo X X

structure Solo (p : TierBudgets) (X : ℝ → ℝ) : Prop extends Tariff X where
  core (x) : |x| ≤ p.κ ^ (0.9811 : ℝ) → X x ≤ 1
  focus (x) : X x ≤ topFee p → |x| ≤ p.tierBudget 226000

variable {X Y : ℝ → ℝ}

theorem norm_box {k : R2} {r : ℝ} (hx : |k 0| ≤ r) (hy : |k 1| ≤ r) : ‖k‖ ≤ 2 * r := by
  refine (norm_le_sum_coord _).trans ?_
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add hx hy

theorem focus_box {k : R2} (hx : |k 0| ≤ p.tierBudget 226100) (hy : |k 1| ≤ p.tierBudget 226100) :
    ‖k‖ ≤ p.tierBudget 227000 := (norm_box hx hy).trans (by payfund [])

theorem coord (k : R2) (i) : |k i| ≤ ‖k‖ := PiLp.norm_apply_le k i

theorem duo_tariff (hx : Tariff X) (hy : Tariff Y) : Tariff (duo X Y) :=
  (hx.comp _ (fun _ _ => rfl)).join (hy.comp _ (fun _ _ => rfl))

theorem Solo.pair (hx : Solo p X) (hy : Solo p Y) : Fair p (duo X Y) where
  toTariff := duo_tariff hx.toTariff hy.toTariff
  core k hk := by
    have h : ‖k‖ ≤ p.κ ^ (0.9811 : ℝ) := hk.trans (by payfund [])
    exact max_le (hx.core _ ((coord _ _).trans h)) (hy.core _ ((coord _ _).trans h))
  focus k hk :=
    (norm_box (hx.focus _ (max_le_iff.mp hk).1) (hy.focus _ (max_le_iff.mp hk).2)).trans
      (by payfund [])

theorem Solo.both (hx : Solo p X) : Fair p (twin X) := hx.pair hx

theorem twin_x (hx : Tariff X) (k) : twin X (ray .x k) = X (k 0) := by
  simp [duo, ray, hx.zero, hx.nonneg]

theorem twin_y (hx : Tariff X) (k) : twin X (ray .y k) = X (k 1) := by
  simp [duo, ray, hx.zero, hx.nonneg]

theorem Valid.lamp (h : Valid p w (twin X) c) (hx : Solo p X) (m) : Lamp p m w := by
  refine ⟨h.toLeanFee, h.tweak h _ (fun _ hk => grid_ray hk _) (by simp) (fun k _ => ?_)⟩
  rw [add_zero]
  cases m
  · rw [twin_x hx.toTariff]; exact le_max_left ..
  · rw [twin_y hx.toTariff]; exact le_max_right ..
  · exact le_rfl

theorem Valid.twin_width (h : Valid p w (twin X) c) {r} (h1 : ∀ x, |x| ≤ r → X x ≤ 1) :
    Allows w r := h.width (fun _ hk =>
      max_le (h1 _ ((coord _ _).trans hk)) (h1 _ ((coord _ _).trans hk)))

theorem Valid.drop {f g c' d t} (hw : Valid p w (twin f) c) (hu : Valid p u (twin g) c')
    (hg : Tariff g) (hc : c' ≤ c - d) (h : ∀ x, g x ≤ f x - d ∨ g x ≤ t) :
    Drop u w .x d t where
  cap := by rwa [hw.ceiling, hu.ceiling]
  cost k hk := by
    obtain ⟨hgrid, he, _⟩ := hw.cheap hk
    have hb := hu.upper (grid_ray hgrid .x)
    rw [twin_x hg] at hb
    rw [he]
    rcases h (k 0) with lo | hi
    · exact .inl ((hb.trans lo).trans (sub_le_sub_right (le_max_left ..) _))
    · exact .inr (hb.trans hi)

end

/-! ## The Mint -/

open Real (exp log)

/-- All parameters for fee setting; the Mint can operate even on
the singleton (silence) list. -/
structure Mint (p : TierBudgets) where
  s : Setting p
  path : LegalPath s
  Λ : Finset ℝ
  list : ListOK p Λ

def β (p : TierBudgets) := -log p.b
def Mint.N (m : Mint p) := -log m.s.μ

theorem exp_β (p : TierBudgets) : exp (β p) = p.b⁻¹ := by
  rw [β, Real.exp_neg, Real.exp_log (by payfund [])]

theorem exp_β_scale (p : TierBudgets) (x : ℝ) :
    exp (x * β p) = p.b ^ (-x) := by
  rw [Real.rpow_def_of_pos (by payfund []), β]
  congr 1
  ring

attribute [trop_rule] exp_β exp_β_scale

theorem β_lo (p : TierBudgets) : 1e6 ≤ β p := by
  rw [← Real.exp_le_exp]
  have he : exp 1e6 = exp 1 ^ (1e6 : ℝ) := by rw [← Real.exp_mul, one_mul]
  payfund [he, Real.exp_one_lt_three]

@[trop_rule] theorem β_size (p : TierBudgets) :
    Tropical.Trop.Trigger (β p) (1e6 ≤ β p ∧ β p ≤ p.tierBudget 0) :=
  ⟨β_lo _, Real.exp_le_exp.mp (by payfund [p.bond_eq 0])⟩

namespace Mint
variable (m : Mint p)

/-- Bounds capturing even the b² factor of the signal. -/
@[trop_rule] theorem μ_size : Tropical.Trop.Trigger m.s.μ
    (p.E ^ (-27 : ℝ) * p.b ^ (2.01 : ℝ) ≤ m.s.μ ∧ m.s.μ ≤ p.E ^ (-27 : ℝ) * p.b ^ (1.99 : ℝ)) := by
  constructor
  · payfund [m.path.μmin, m.path.hmin]
  · payfund [m.path.μmax, m.path.hmin, m.path.hmax]

@[trop_rule] theorem exp_N : exp m.N = m.s.μ⁻¹ := by
  rw [N, Real.exp_neg, Real.exp_log (by payfund [])]

theorem N_lo : 1e16 * β p ≤ m.N := Real.exp_le_exp.mp (by payfund [])
theorem N_hi : m.N ≤ 3e16 * β p := Real.exp_le_exp.mp (by payfund [])

@[trop_rule] theorem N_size : Tropical.Trop.Trigger m.N
    (1e16 * β p ≤ m.N ∧ m.N ≤ 3e16 * β p) := ⟨m.N_lo, m.N_hi⟩

@[trop_rule] theorem A_size : Tropical.Trop.Trigger m.s.A
    (p.κ ^ (0.1 : ℝ) ≤ m.s.A ∧ m.s.A ≤ p.κ ^ (0.2 : ℝ)) :=
  Tuned.gain m.path

end Mint

/-! ## Estimating order -/

/-- Order plateau in round j. -/
def plateau (j : ℕ) := 2 * (1.1 : ℝ) ^ j
/-- Bandwidth in round j. -/
def band (p : TierBudgets) (j : ℕ) := 1000 ^ j * p.κ ^ (0.983 : ℝ)

theorem plateau_lo (j) : 2 ≤ plateau j :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

@[trop_rule] theorem band_lo (p : TierBudgets) (j) : Tropical.Trop.Trigger (band p j)
    (p.κ ^ (0.983 : ℝ) ≤ band p j) :=
  le_mul_of_one_le_left (by payfund []) (one_le_pow₀ (by norm_num))

theorem band_pos (p : TierBudgets) (j) : 0 < band p j := by payfund []

theorem plateau_step (j) : plateau (j + 1) = 1.1 * plateau j := by
  rw [plateau, pow_succ', plateau, mul_left_comm]

theorem band_step (p : TierBudgets) (j) : band p (j + 1) = 1000 * band p j := by
  rw [band, pow_succ', band, mul_assoc]

theorem plateau_hi {j} (h : j ≤ p.rounds) : plateau j ≤ p.tierBudget 150002 := by
  have h1 : (1.1 : ℝ) ^ j ≤ 2 ^ p.rounds :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
      (pow_le_pow_right₀ (by norm_num) h)
  unfold plateau
  payfund [h1, Tuned.rounds_cap (p := p)]

theorem band_hi {j} (h : j ≤ p.rounds) :
    band p j ≤ p.κ ^ (0.9831 : ℝ) := by
  have h1 : (1000 : ℝ) ^ j ≤ (2 ^ p.rounds) ^ 10 := by
    rw [pow_right_comm]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
      (pow_le_pow_right₀ (by norm_num) h)
  unfold band
  payfund [h1, show 0 ≤ (2 : ℝ) ^ p.rounds by positivity, Tuned.rounds_cap (p := p)]

namespace Mint
variable (m : Mint p)
abbrev Word := List (↥m.Λ)

def center (j : ℕ) (l : m.Word) := (l.map (fun k : ↥m.Λ => carrier p j k)).sum

/-- Cost in letters (carriers) plus error in bandwidth units. -/
def base (j : ℕ) :=
  wordCost (fun x => (band p j)⁻¹ * |x|) (fun k : ↥m.Λ => carrier p j k)

/-- Order with plateau. -/
def order (j : ℕ) (x) := min (plateau j) (m.base j x)

theorem center_step (j l) : m.center (j + 1) l = 2 * m.center j l := by
  simp only [center, carrier_step, List.sum_map_mul_left]

private theorem base_tariff (p : TierBudgets) (j) : Tariff (fun x => (band p j)⁻¹ * |x|) :=
  Tariff.absVal.scale (inv_nonneg.mpr (band_pos _ _).le)

theorem base_word (j x l) : m.base j x ≤ l.length + (band p j)⁻¹ * |x - m.center j l| :=
  (base_tariff p j).word_le (fun k : ↥m.Λ => carrier p j k) x l

theorem base_ok (j) : Tariff (m.base j) :=
  (base_tariff p j).words (fun k : ↥m.Λ => carrier p j k)
    (fun k => ⟨-k.val, m.list.neg k.property⟩) (by simp)

theorem order_ok (j) : Tariff (m.order j) :=
  (m.base_ok j).clip ((by norm_num : (0 : ℝ) ≤ 2).trans (plateau_lo j))

theorem order_cap (j x) : m.order j x ≤ plateau j := min_le_left ..

theorem order_word (j x l) : m.order j x ≤ l.length + (band p j)⁻¹ * |x - m.center j l| :=
  (min_le_right ..).trans (m.base_word ..)

theorem order_abs (j x) : m.order j x ≤ (band p j)⁻¹ * |x| := by
  simpa [center] using m.order_word j x []

variable {m} {x a : ℝ} {j : ℕ}

theorem find_word (h : m.order j x < a) (ha : a ≤ plateau j) :
    ∃ l, (l.length : ℝ) < a ∧ |x - m.center j l| < a * band p j := by
  have hh := (min_lt_iff.mp h).resolve_left ha.not_gt
  obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt hh
  have hb := band_pos p j
  refine ⟨l, (le_add_of_nonneg_right ?_).trans_lt hl, ?_⟩
  · positivity
  rw [← div_lt_iff₀ hb, div_eq_inv_mul]
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans_lt hl

theorem low_order (h : m.order j x < 1) : |x| ≤ band p j := by
  obtain ⟨l, hl, hd⟩ := find_word h (one_le_two.trans (plateau_lo j))
  have hn : l.length < 1 := by exact_mod_cast hl
  rw [Nat.lt_one_iff, List.length_eq_zero_iff] at hn
  simpa [hn, center] using hd.le

theorem small_order (h : m.order j x < 2) :
    ∃ k ∈ m.Λ, |x - carrier p j k| ≤ 2 * band p j := by
  obtain ⟨l, hl, hd⟩ := find_word h (plateau_lo j)
  have hn : l.length < 2 := by exact_mod_cast hl
  match l with
  | [] => exact ⟨0, m.list.zero, by simpa [center] using hd.le⟩
  | [k] => exact ⟨k, k.property, by simpa [center] using hd.le⟩
  | _ :: _ :: _ => simp at hn

theorem error_double (x y : ℝ) : |x - 2 * y| = 2 * |x / 2 - y| := by
  rw [show x - 2 * y = 2 * (x / 2 - y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

variable (m)

theorem base_next (j x) : m.base (j + 1) x ≤ m.base j (x / 2) := by
  refine le_ciInf fun l => (m.base_word _ _ l).trans ?_
  apply add_le_add_right
  change _ ≤ (band p j)⁻¹ * |x / 2 - m.center j l|
  rw [band_step, center_step, error_double]
  payfund []

theorem order_next (j x) : m.order (j + 1) x ≤ 1.1 * m.order j (x / 2) := by
  rw [order, order, plateau_step]
  rcases min_choice (plateau j) (m.base j (x / 2)) with h | h
  · rw [h]; exact min_le_left ..
  · rw [h]
    exact min_le_of_right_le ((m.base_next ..).trans
      (le_mul_of_one_le_left ((m.base_ok _).nonneg _) (by norm_num)))

end Mint

/-! ## The order fee -/

/-- Small pedestal to keep the whole fee's low modes in a finite set;
order alone flattens out. -/
def foot (p : TierBudgets) (x : ℝ) := (p.tierBudget 225000)⁻¹ * |x|

attribute [trop_rule] foot.eq_1

theorem foot_half (p : TierBudgets) (x) : 2 * foot p (x / 2) = foot p x := by
  rw [foot, foot, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Pre-round invariant cap. -/
def limit (p : TierBudgets) (j : ℕ) := 100 * β p * plateau j

namespace Mint

variable (m : Mint p) (j : ℕ)

/-- Main order fee. -/
def orderFee (x) := 100 * β p * m.order j x + foot p x

theorem orderFee_ok : Tariff (m.orderFee j) :=
  ((m.order_ok j).scale (by payfund [])).plus (Tariff.absVal.scale (by payfund []))

theorem of_order (x) : 100 * β p * m.order j x ≤ m.orderFee j x :=
  le_add_of_nonneg_right (by payfund [])

theorem of_foot (x) : foot p x ≤ m.orderFee j x :=
  le_add_of_nonneg_left (mul_nonneg (by payfund []) ((m.order_ok _).nonneg _))

theorem tiny_orderFee {x} (hx : |x| ≤ p.κ ^ (0.9827 : ℝ)) :
    m.orderFee j x ≤ 0.01 := by
  unfold orderFee
  payfund [hx, m.order_abs j x]

theorem focus_orderFee {x} (h : m.orderFee j x ≤ 100 * topFee p) :
    |x| ≤ p.tierBudget 225100 := by
  payfund [h, m.of_foot j x]

theorem orderSolo : Solo p (m.orderFee j) :=
  ⟨m.orderFee_ok j,
    fun _ h => (m.tiny_orderFee j (by payfund [h])).trans (by norm_num),
    fun _ h => (m.focus_orderFee j (by payfund [h])).trans (by payfund [])⟩

theorem order_bound {x} (hx : |x| ≤ p.tierBudget 191000) :
    m.orderFee j x ≤ limit p j + 1 :=
  add_le_add (mul_le_mul_of_nonneg_left (m.order_cap ..) (by payfund [])) (by payfund [hx])

variable {m j}

theorem near_fee (hj : j ≤ p.rounds) {k x d} (hk : k ∈ m.Λ)
    (hd : d ≤ 1) (h : |x - carrier p j k| ≤ band p j * d) :
    m.orderFee j x ≤ (100.1 + 100 * d) * β p := by
  have ho : m.order j x ≤ 1 + d := by
    refine (m.order_word j x [⟨k, hk⟩]).trans ?_
    simpa [center] using add_le_add_right ((inv_mul_le_iff₀ (band_pos _ _)).mpr h) (1 : ℝ)
  have hf : foot p x ≤ 0.1 * β p := by
    have he := abs_sub_le x (carrier p j k) 0
    simp only [sub_zero] at he
    payfund [he, h.trans (mul_le_of_le_one_right (band_pos _ _).le hd),
      Tuned.size m.list hj hk, band_hi hj]
  exact (add_le_add (mul_le_mul_of_nonneg_left ho (by payfund [])) hf).trans_eq (by ring)

theorem carrier_fee (hj : j ≤ p.rounds) {k} (hk : k ∈ m.Λ) :
    m.orderFee j (carrier p j k) ≤ 100.1 * β p := by
  simpa using near_fee (x := carrier p j k) hj hk zero_le_one (by simp)

/-- For old order ≥2 we can afford both the new plateau growth
and a large fee drop out of the doubled fee. Otherwise we're near one
carrier, so at new bandwidth the new fee is low. -/
theorem reset (m : Mint p) (hj : j < p.rounds) (x) :
    m.orderFee (j + 1) x ≤ 2 * m.orderFee j (x / 2) - 180 * β p ∨
    m.orderFee (j + 1) x ≤ 100.5 * β p := by
  have hp : 0 ≤ 100 * β p := by payfund []
  by_cases h : m.order j (x / 2) < 2
  · right
    obtain ⟨k, hk, hd⟩ := small_order h
    refine (near_fee hj hk (d := 0.004) (by norm_num) ?_).trans_eq (by ring)
    rw [carrier_step, band_step, error_double]
    linarith only [hd]
  left
  unfold orderFee
  rw [mul_add, foot_half]
  linarith only [mul_le_mul_of_nonneg_left (m.order_next j x) hp,
    mul_le_mul_of_nonneg_left (not_lt.mp h) hp]

end Mint

theorem limit_lo (p : TierBudgets) (j) : 200 * β p ≤ limit p j :=
  (show _ = 100 * β p * 2 by ring).trans_le
    (mul_le_mul_of_nonneg_left (plateau_lo j) (by payfund []))

theorem limit_hi {j} (hj : j ≤ p.rounds) :
    limit p j ≤ p.tierBudget 150100 := by
  unfold limit
  payfund [plateau_hi hj, plateau_lo j]

theorem limit_final : p.tierBudget 150000 ≤ limit p p.rounds := by
  unfold limit plateau
  payfund [Tuned.rounds_base (p := p)]

end VorticityPreparation.LayerGeneration.Purify.Counting

end

end OAI.MathematicalPhysics.NavierStokes
