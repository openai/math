module

public import OAI.Geometry.Langlands.EF.Currency.Fee
public import OAI.Geometry.Langlands.EF.Currency.Pattern

/-!
# Currency patterns

Columns arranged in a chain, each arc bearing the payload wire
and catalyst wires. First replacement per arc, using some
currency (aiming at an axis point across the arc) and filler.
Second replacement along whole chain, returning currency to filler.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

variable {k Z h : ℕ}

abbrev Arc (k : ℕ) := Columns k Bool
abbrev Chain (k h : ℕ) := Columns k (Fin (h+1))
abbrev PortEdge (k : ℕ) := Option (Bool × Fin k)

def port : PortEdge k → Bool → Arc k
  | none, b => (b, none)
  | some (s,i), b => (s, some (i,b))

def coin (a : Axis k) : Bool → Arc k
  | false => (false, none)
  | true => (true, some a)

def column (i : Fin h) : Bool → Fin (h+1)
  | false => i.castSucc
  | true => i.succ

def place (i : Fin h) (x : Arc k) : Chain k h := (column i x.1, x.2)

structure Plan (k Z : ℕ) where
  A : ℕ
  H : ℕ
  /-- A unit of scale in amplified patterns supports
  about (D+1) times nominal widths. -/
  D : ℕ
  cash : ℕ
  budget : ℝ
  A_pos : 0 < A
  H_gt : 1 < H
  D_pos : 0 < D
  nonneg : 0 ≤ budget

namespace Plan

variable (p : Plan k Z)

/-- Radius equals long chain length. -/
def R : ℝ := p.H

theorem one_le_R : 1 ≤ p.R := by unfold R; exact_mod_cast p.H_gt.le

theorem R_pos : 0 < p.R := zero_lt_one.trans_le p.one_le_R

/-- Port widths for payload factor v. -/
def size (v : ℕ) : PortEdge k → ℕ
  | none => Z*v
  | some _ => p.A*v

def first : Pattern (Arc k) (PortEdge k) (Axis k) where
  demand := port
  want := p.size (p.D+1)
  coin := coin
  fee i := fee p.R i.1 i.2
  cash := p.cash
  budget := p.budget
  pos _ := zero_lt_one.trans_le (le_max_left ..)
  nonneg := p.nonneg

def allowance (h : ℕ) : ℝ := p.first.cap * (h * p.R + 2)

/-- Pattern for redeeming a particular denomination across the chain. -/
def second (h : ℕ) (y : Axis k → ℕ) :
    Pattern (Chain k h) (Fin h × Axis k) Empty where
  demand i b := place i.1 (coin i.2 b)
  want i := y i.2
  coin := Empty.elim
  fee i := fee p.R i.1 i.2
  cash := 0
  budget := p.allowance h
  pos _ := zero_lt_one.trans_le (le_max_left ..)
  nonneg := by unfold allowance R; positivity

/-- Combined bill available for filler fees. -/
def bill (h : ℕ) : ℝ :=
  h * p.first.fund + (p.second h 0).fund

/-- Catalyst frontend paid per unit nominal scale v (per arc). -/
def allowanceBase : ℝ := 4 * k * p.A * p.R

/-- Target for long-chain bill. -/
def Target : Prop :=
  p.bill p.H ≤ (p.D : ℝ) * p.H * (p.allowanceBase + 1/2)

open Template

theorem second_test (W : World) (hh : h ≤ p.H)
    (y : Axis k → ℕ) (hy : ∑ᶠ j, y j ≤ p.first.cap) :
    (p.second h y).Test W.Has := by
  intro d hd hf
  refine ⟨none, ?_⟩
  rw [Pattern.tip, add_zero]
  let len (i : Fin h) j := d (i.castSucc, none) (i.succ, some j)
  have av j : ∑ i, len i j ≤ h * p.R + 2 := by
    have g : Within W p.R d := ⟨hd, hf, p.one_le_R⟩
    refine (g.chain j).trans ?_
    rw [mul_add, mul_one_div, add_assoc]
    gcongr
    have : (h:ℝ) / p.R ≤ 1 := (div_le_one p.R_pos).mpr (Nat.cast_le.mpr hh)
    linarith only [this]
  rw [length, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ j, (y j : ℝ) * ∑ i, len i j := by simp_rw [Finset.mul_sum]; rfl
    _ ≤ ∑ j, (y j : ℝ) * (h * p.R + 2) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (av j) (Nat.cast_nonneg _)
    _ ≤ _ := by
      change _ ≤ p.allowance h
      rw [allowance, ← Finset.sum_mul, ← Nat.cast_sum]
      have := p.R_pos
      rw [finsum_eq_sum_of_fintype] at hy
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) (by positivity)

private lemma first_length (d) :
    length p.first.demand p.first.want d =
      (p.D+1 : ℝ) * (Z * d (false, none) (true, none) + p.A * antipodes d) := by
  rw [length, finsum_eq_sum_of_fintype, Fintype.sum_option]
  simp only [first, size, port, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [← Finset.mul_sum, antipodes]
  ring

private lemma pick (H G κ f g a : ℝ) (h : H = 4*κ + 2) :
    ∃ D : ℕ, 0 < D ∧
      H * (((D:ℝ)+1)*(G - κ*H) + f) + (((D+1)*κ + a)*(H*H + 2) + g) ≤
        D * H * (G + 1/2) := by
  obtain ⟨D, hd⟩ := exists_nat_gt (max 0 (H*G + 2*κ + H*f + a*(H*H+2) + g))
  rw [max_lt_iff] at hd
  refine ⟨D, by exact_mod_cast hd.1, ?_⟩
  linear_combination hd.2.le - (D:ℝ)/2 * h

/-- Plan within target, with first test by anchoring. Choose κ from
discount, H large enough to absorb the endpoint and curvature
effects, then D large enough to absorb all amplification overhead
and a little additional cost (as we use chains sized for scale up to
`D+1` but actual guaranteed scale is `D`). -/
theorem choose_plan (Z : ℕ) (W : World) (hr : W.RankLE k) (hk : 0 < k) :
    ∃ p : Plan k Z, p.Target ∧ p.first.Test W.Has := by
  obtain ⟨κ, hκ, disc⟩ := discount hr hk (Z : ℝ)
  let A := 2 * κ
  let H := 4 * κ + 2
  let G : ℝ := 4 * k * A * H
  have budget : 0 ≤ G - κ * (H:ℝ) := by
    rw [sub_nonneg]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg H)
    exact_mod_cast (show κ ≤ A by unfold A; omega).trans
      (Nat.le_mul_of_pos_left A (show 0 < 4*k by omega))
  let o (C : Type) := 4 * ∑ᶠ i : Columns k C × Columns k C, fee H i.1 i.2
  obtain ⟨D, hD, big⟩ := pick H G κ (o Bool) (o (Fin (H+1)))
    (2 * Nat.card (Axis k)) (by unfold H; push_cast; rfl)
  let p : Plan k Z := {
    A, H, D
    cash := (D+1)*κ
    budget := (D+1)*(G - κ * (H:ℝ))
    A_pos := by unfold A; omega
    H_gt := by unfold H; omega
    D_pos := hD
    nonneg := mul_nonneg (by positivity) budget
  }
  refine ⟨p, ?_, ?_⟩
  · unfold Target bill
    simp only [Pattern.fund, second, allowance, Pattern.cap, first, p]
    push_cast
    exact big
  · intro d hd hf
    obtain ⟨a, ha⟩ := disc (R := H) (d := d) ⟨hd, hf, p.one_le_R⟩
    refine ⟨some a, ?_⟩
    rw [first_length]
    simp only [p, first, Pattern.tip, coin, G, A]
    push_cast
    linear_combination ((D:ℝ)+1) * ha

end Plan

end OAI.Geometry.Langlands.EF.Currency
