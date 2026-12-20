module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tile
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Technique
public import OAI.NumberTheory.HeckeWeil.Flats.StampSpec
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Group

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {g : Shape} {k : ℕ} {D J : Type}

/-- Market for use with stamps. -/
abbrev Market.listing (m : Market) : Stamp.Market where
  S := m.S
  A := m.A
  edge := m.endpt
  cost := m.cost
  nn a := (m.pos a).le
  size := m.size
  connected P h x y hx := m.connected x P hx (fun a => (h a (m.pos a)).mp) y
  ε := m.ε
  pos := m.εpos

/-- Demand wire index (old pin). -/
@[oom_inline] abbrev Demand (k : ℕ) (D : Type) := Vec k × Port D

/-- Stamp ticket indices (as opposed to job keys). -/
@[oom_inline] abbrev Key (g : Shape) (cap : ℕ) := Stamp.Key g.A cap cap

/-- Ticket fee data used in geometry. -/
def fee {cap : ℕ} (x : Key g cap) : Fee g :=
  ⟨fun a => (x.width a).val, x.lo.val + x.hi.val⟩

namespace Tile

variable (t : Tile g k D J)

/-- Stamp request (no marks). -/
def order : Stamp.Request g.S (Demand k D) where
  edge p b := if b then t.layout.exit p.1 p.2 else t.layout.body p.1
  width p := t.req p.1 p.2
  mark := 0

/-- Copies at body sites of old cable data; we'll enforce equality via demand wires. -/
abbrev Alpha := ∀ p, Bits (t.order.width p)

/-- Set copies to zero. -/
def nil : t.Alpha := fun _ _ => false

/-- Encode cable data on demands. -/
def words (x : Request k D) : t.Alpha := fun p => bits _ (x p.1 p.2)

/-- Read back demand data as old pins. -/
def digits (a : t.Alpha) : Request k D := fun i d => ofBits (a (i, d))

/-- Demand pins: `α` at bodies, cable data at exits. -/
def pins (x : Request k D) (a : t.Alpha) : Stamp.Pins t.order.width :=
  fun p b => if b then t.words x p else a p

/-- Body site of demand. -/
def station (p : Demand k D) := t.layout.body p.1

/-- Product of old gates placed at site `s`. -/
def factor (s : g.S) (e : PackExt k J) (a : t.Alpha) : ℤ :=
  ∏ i, if t.layout.body i = s then t.slotSign e (t.digits a) i else 1

lemma slot_small (h : t.Small) (e x i) : |t.slotSign e x i| ≤ 1 := by
  unfold slotSign; split
  · exact h _ _ _
  · simp

lemma eval_small (h : t.Small) (e x) : |t.eval e x| ≤ 1 := by
  rw [eval, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => t.slot_small h ..

lemma factor_small (h : t.Small) (s e a) : |t.factor s e a| ≤ 1 := by
  rw [factor, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => ?_
  split
  · exact t.slot_small h ..
  · simp

lemma prod_factor (e a) : ∏ s, t.factor s e a = t.eval e (t.digits a) := by
  unfold factor
  rw [prod_comm]
  simp [eval]

lemma factor_congr (s) {e e' : PackExt k J} {a a' : t.Alpha}
    (he : ∀ i, t.layout.active i → t.layout.body i = s → e i = e' i)
    (ha : ∀ p, t.station p = s → a p = a' p) :
    t.factor s e a = t.factor s e' a' := by
  refine prod_congr rfl fun i _ => ?_
  unfold slotSign
  split <;> [rename_i h; rfl]
  split <;> [rename_i v; rfl]
  rw [he i v h]
  have eq : t.digits a i = t.digits a' i := by
    funext d; unfold digits; rw [ha (i, d) h]
  rw [eq]

lemma pins_congr (s) {x x' : Request k D} {a a' : t.Alpha}
    (hx : ∀ i d, t.layout.active i → t.layout.exit i d = s → x i d = x' i d)
    (ha : ∀ p, t.station p = s → a p = a' p) (p b) (hp : t.order.edge p b = s) :
    t.pins x a p b = t.pins x' a' p b := by
  cases b
  · exact ha p hp
  · by_cases h : t.layout.active p.1
    · simp [pins, words, hx p.1 p.2 h hp]
    · funext i
      have : t.order.width p = 0 := by simp [order, req, h]
      have := i.isLt
      omega

lemma ask (x a) :
    Stamp.ask (t.pins x a) = if a = t.words x then 1 else 0 := by
  simp [Stamp.ask, pins, funext_iff]

/-- Data fit demand widths at active positions. -/
def Fits (x : Request k D) : Prop :=
  ∀ i d, t.layout.active i → x i d < 2 ^ t.req i d

lemma recovery {x} (hx : t.Fits x) (e) :
    t.eval e (t.digits (t.words x)) = t.eval e x := by
  refine prod_congr rfl fun i _ => ?_
  unfold slotSign
  split <;> [rename_i v; rfl]
  rw [show t.digits (t.words x) i = x i from
    funext fun d => ofBits_bits _ (hx i d v)]

variable [Fintype D]

lemma mass_order : t.order.mass = mass t.req := by
  rw [Stamp.Request.mass, Fintype.sum_prod_type]
  exact add_zero _

lemma card_alpha : #(univ : Finset t.Alpha) = 2 ^ mass t.req := by
  rw [← mass_order, Stamp.Request.mass, show t.order.mark = 0 from rfl, add_zero,
    card_univ, ← Nat.card_eq_fintype_card]
  exact card_words _

lemma quote {z} (h : Quote t.layout t.req z) : Stamp.Quote g.market.listing t.order z := by
  refine ⟨h.1, fun p y _ ok _ => ?_⟩
  rw [Fintype.sum_prod_type, show t.order.mark = 0 from rfl, Nat.cast_zero, zero_mul, add_zero]
  exact h.2 p (fun a => ok a (g.market.pos a))

end Tile

/-- Ticket validity and node tables, giving one sheet per ticket. -/
structure Panel (g : Shape) (k : ℕ) (D J : Type) (cap : ℕ) where
  valid : Key g cap → Prop
  node : Key g cap → g.S → PackExt k J → Request k D → (Port g.A → ℕ) → ℤ

namespace Panel

variable {cap : ℕ} (p : Panel g k D J cap)

/-- Transaction outcome for ticket. -/
def sheet (a : Key g cap) : Sheet g k D J := ⟨fee a, p.node a⟩

/-- Ticket contribution. -/
def cash (e : PackExt k J) (x : Request k D) (a : Key g cap) : ℚ :=
  if p.valid a then 2 ^ a.exponent.val * (p.sheet a).eval e x else 0

/-- Valid tickets produce well-behaved sheets; summing contributions recovers the tile on
fitting inputs; balance certificate supports later cutting. -/
structure Good [Fintype D] (N L H B : ℕ) (t : Tile g k D J) : Prop where
  fair a : p.valid a → Fair N B t.layout t.req (fee a)
  ok a : p.valid a → Sheet.OK t (p.sheet a)
  total (e x) : t.Fits x → ∑ a, p.cash e x a = (t.eval e x : ℚ)
  balance (e x) : Balance L H ((N + 1) * mass t.req) (fun a => a.lo.val)
    (fun a => a.hi.val) (p.cash e x)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Panel
