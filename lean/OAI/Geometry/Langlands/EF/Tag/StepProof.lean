module

public import OAI.Geometry.Langlands.EF.Tag.StepAPI
import Mathlib.Data.Fin.Tuple.Sort
import OAI.Geometry.Langlands.EF.Splice.SpliceCost
import OAI.Geometry.Langlands.EF.CheapRules
import OAI.Geometry.Langlands.EF.Obar.ObarTrim
import OAI.Geometry.Langlands.EF.Obar.ObarRules
import OAI.Geometry.Langlands.EF.PrecisionLemmas
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.Tag.Stock.StockOps
import OAI.Geometry.Langlands.EF.Rewire.Repack
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.BatchVolume
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas

/-!
# Tag removal: one step

Part of the pure
tensor-geometry proof. Here we pass from a single-cell expansion
to a new globally pooled plan (one stage of expanding the worker-product
tensor). After some notation we do this in three parts: error analysis,
pooling, and descriptor cost.

## Context and notation
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tag.Step

/-- Radius of the splice grid. With this choice `k^2 * ρ^2 = η`. -/
def ρ (k : ℕ) (d : ℝ) : ℝ := d / (k : ℝ)^2

def gap (k : ℕ) (d : ℝ) : ℝ := ρ k d * d

/-- Bounds on the overall parameters needed throughout the step. -/
structure Room (s : Scale) (k f H : ℕ) (d : ℝ) (q : ℕ) : Prop where
  t : k ≤ s.t
  qpos : 1 ≤ q
  qT : q ≤ s.T
  digit : 40 * s.h ≤ s.T
  sq : s.h ^ 2 ≤ s.T
  addr : s.n ^ 10 ≤ s.T
  -- Cost words accommodate all shifts and scores.
  hpos : 0 < s.h ^ 2
  wide : s.T * 2 ^ (8 * s.h) < 2 ^ (s.h ^ 2)
  target : (128 * H + f) * (q * s.e) < 2 ^ (s.h ^ 2 - 1)
  tame : 92 * (H * (q * s.e)) + 2 * (q * s.T ^ 2) ≤ s.e * s.t ^ 9
  noise : s.e * s.t + q * s.T ^ 2 ≤ 4 * (H * (q * s.e))
  overhead : 2 * (k : ℝ) * ((2 * (q * s.T ^ 2) : ℕ) : ℝ) ≤ gap k d * s.e

/-- Context for one step, including hypotheses and the old plan. -/
structure C where
  s : Scale
  k : ℕ
  f : ℕ
  H : ℕ
  d : ℝ
  q : ℕ
  m : ℕ
  b : ℕ
  m' : ℕ
  b' : ℕ
  kpos : 1 ≤ k
  kH : k ≤ H
  dpos : 0 < d
  room : Room s k f H d q
  workers : m * b = s.T
  m_eq : m = m' * (f * q ^ k)
  b'_eq : b' = f * q ^ k * b
  β : Type
  [bits : Bits β]
  p : Plan s k β m b
  stock : Stock
  good : p.Good q H
  expand : Expands s k q b f H d p.cell stock

attribute [instance] C.bits

namespace C

variable (c : C)

/-! ### Indexing old cells, workers and pools -/

/-- Number of splice groups. Each consists of `q^k` old cells.
New cells will consist of `f` such groups. -/
def g := c.f * c.m'

abbrev Group := Fin c.g

abbrev Site := Splice.Site c.k c.q

theorem count : c.g * c.q ^ c.k = c.m := by
  calc
    _ = c.m' * (c.f * c.q ^ c.k) := by unfold g; ac_rfl
    _ = _ := c.m_eq.symm

theorem sites : Fintype.card c.Site = c.q ^ c.k := by simp [Site, Splice.Site]

/-- Old cell slots within one pool (one new cell). -/
abbrev Slot := Fin c.f × c.Site

theorem slots : Fintype.card c.Slot = c.f * c.q ^ c.k := by
  rw [Fintype.card_prod, Fintype.card_fin, c.sites]

/-- Index of old cell. -/
def index : (c.Group × c.Site) ≃ Fin c.m :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, c.sites, c.count])

/-- Index of worker within new cell. -/
def worker : (c.Slot × Fin c.b) ≃ Fin c.b' :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, c.slots, ← c.b'_eq])

theorem Hpos : 1 ≤ c.H := c.kpos.trans c.kH
theorem Tpos : 1 ≤ c.s.T := by rw [Scale.T_eq]; exact Nat.one_le_pow _ _ (by decide)

theorem mpos : 0 < c.m := Nat.pos_of_mul_pos_right (c.Tpos.trans c.workers.ge)
theorem bpos : 0 < c.b := Nat.pos_of_mul_pos_left (c.Tpos.trans c.workers.ge)
theorem gpos : 0 < c.g := Nat.pos_of_mul_pos_right (c.mpos.trans_le c.count.ge)
theorem mT : c.m ≤ c.s.T := c.workers ▸ Nat.le_mul_of_pos_right _ c.bpos
theorem bT : c.b ≤ c.s.T := c.workers ▸ Nat.le_mul_of_pos_left _ c.mpos
theorem gT : c.g ≤ c.s.T :=
  (Nat.le_mul_of_pos_right _ (pow_pos c.room.qpos _)).trans (c.count.le.trans c.mT)
theorem sitesT : c.q ^ c.k ≤ c.s.T :=
  (Nat.le_mul_of_pos_left _ c.gpos).trans (c.count.le.trans c.mT)

/-- Gauges per old cell and globally. -/
def y := vol c.s c.q c.b
def Y := c.q * c.s.e

theorem m_mul_y : c.m * c.y = c.Y := by
  rw [y, vol, Y, Scale.e_eq, ← c.workers]
  ac_rfl

/-! ### Splice inputs and catalyst borrowing -/

abbrev Cell := c.p.D × (Fin c.b → Pin c.s c.k c.β)
abbrev Pins := c.Site → c.Cell
abbrev WorldPins := Addr c.s → Pin c.s c.k c.β

/-- Alphabet of one cell's exterior rails, per axis. -/
abbrev Bundle := Fin c.b → BitVec c.s.r

/-- Hidden indices in one splice group. -/
abbrev Hidden := Splice.Hidden c.k c.q → c.Bundle

/-- Catalysts of one cell, per axis. -/
abbrev Cat := Fin (c.q-1) → c.Bundle
abbrev Ax := Axis c.k

def rail (x : c.Pins) (a : c.Ax) (s : c.Site) : c.Bundle :=
  fun j => ((x s).2 j).1 a

def setRail (x : c.Cell) (r : c.Ax → c.Bundle) : c.Cell :=
  (x.1, fun j => (fun a => r a j, (x.2 j).2))

def splice (x : c.Pins) (z : c.Hidden) (s : c.Site) : (c.Ax → c.Cat) × c.Cell :=
  (Splice.catalyst (c.rail x) z s, c.setRail (x s) (Splice.old (c.rail x) z s))

theorem width_cat : width c.Cat = cap c.s c.q c.b := by
  simp [Cat, Bundle, cap]

theorem width_hidden : width c.Hidden ≤ c.q ^ c.k * (c.k * c.y) := by
  simp only [Hidden, Bundle, Splice.Hidden, width_fun, width_bitVec, Nat.card_prod, Nat.card_fin]
  rw [Nat.card_eq_fintype_card, c.sites]
  calc
    _ ≤ (c.k * (c.q ^ c.k * c.q)) * (c.b * c.s.r) := by
      gcongr
      exact Nat.sub_le _ _
    _ = _ := by unfold y vol; ac_rfl

def leaf : Mark c.s → (c.Ax → c.Cat) → c.Cell → ℤ :=
  (c.expand _ c.width_cat).choose

theorem expansion : Expansion c.s c.k c.q c.b c.f c.H c.d c.p.cell c.stock c.leaf :=
  (c.expand _ c.width_cat).choose_spec

/-! ### Group tensors before and after expansion -/

abbrev Row := c.Site → Mark c.s
abbrev Marks := c.Group → c.Row
abbrev Seed := c.p.S × c.Marks

theorem widthMark : width (Mark c.s) ≤ c.s.T := by
  refine le_trans ?_ c.room.digit
  simp only [Mark, Digit, width_prod, width_bitVec]
  omega

theorem widthSeed : width c.Seed ≤ 2 * (c.q * c.s.T ^ 2) := by
  rw [width_prod, two_mul]
  refine Nat.add_le_add c.good.widthS ?_
  rw [width_fun, width_fun, Nat.card_fin,
    Nat.card_eq_fintype_card, c.sites, ← mul_assoc, c.count]
  calc
    _ ≤ c.s.T ^ 2 := by rw [sq]; exact Nat.mul_le_mul c.mT c.widthMark
    _ ≤ _ := Nat.le_mul_of_pos_left _ c.room.qpos

def before (x : c.Pins) : ℤ := ∏ᶠ s, c.p.cell (x s)

/-- Leaf in the expansion after splicing the whole group. -/
def after (a : c.Row) (x : c.Pins) : ℤ :=
  ∑ᶠ z, ∏ᶠ s, c.leaf (a s) (c.splice x z s).1 (c.splice x z s).2

/-- Old assignment at a cell of a group. -/
def assign (w : c.p.S) (i : c.Group) (s : c.Site) :=
  (c.p.desc w).2.2 (c.index (i,s))

def pins (w : c.p.S) (x : c.WorldPins) (i : c.Group) : c.Pins :=
  fun s => ((c.assign w i s).1, fun j => x ((c.assign w i s).2 j))

def valid (w : c.p.S) : Bool := (c.p.desc w).1
def cost (w : c.p.S) : c.s.Cost := (c.p.desc w).2.1
def exp (w : c.p.S) := c.s.exp (c.cost w)

def old (w : c.p.S) (x : c.WorldPins) : ℤ :=
  ∏ᶠ i, c.before (c.pins w x i)

def new (s : c.Seed) (x : c.WorldPins) : ℤ :=
  ∏ᶠ i, c.after (s.2 i) (c.pins s.1 x i)

def rowWt (a : c.Row) : Obar.Weight := ∑ᶠ i, wt c.s (a i)
def weight (a : c.Marks) : Obar.Weight := ∑ᶠ i, c.rowWt (a i)

def load := score c.s (c.f * c.y)
def rowLoad (a : c.Row) := ∑ᶠ i, c.load (a i)
def total (a : c.Marks) := ∑ᶠ i, c.rowLoad (a i)

/-! ### Trimming and acceptable survivors -/

/-- Overall height unit for four-bar estimates. -/
def B := c.H * c.Y

def exponent (s : c.Seed) := c.exp s.1 + Obar.shift (c.weight s.2)

abbrev Keep (s : c.Seed) : Prop :=
  c.valid s.1 = true ∧ Obar.Keep (8 * c.B) (c.weight s.2)

abbrev Low (a : c.Marks) : Prop := c.total a ≤ 16 * c.Y

def original (w : c.p.S) (x : c.WorldPins) : ℚ :=
  if c.valid w then 2 ^ c.exp w * c.old w x else 0

def take (s : c.Seed) (x : c.WorldPins) : ℚ :=
  if c.Keep s ∧ c.Low s.2 then 2 ^ c.exponent s * c.new s x else 0

def discard (s : c.Seed) (x : c.WorldPins) : ℚ :=
  if c.Keep s ∧ ¬c.Low s.2 then 2 ^ c.exponent s * c.new s x else 0

/-- Desired tensor for the next plan. -/
def target (x : c.WorldPins) := ∑ᶠ s, c.take s x

theorem exp_le {w : c.p.S} (hw : c.valid w = true) : (c.exp w).natAbs ≤ c.B :=
  c.good.range _ hw

theorem mass_le {s : c.Seed} (hs : c.Keep s) : Obar.mass (c.weight s.2) ≤ 88 * c.B :=
  hs.2.mass_le.trans (by omega)

theorem exponent_le {s : c.Seed} (hs : c.Keep s) :
    (c.exponent s).natAbs ≤ 89 * c.B := by
  unfold exponent
  have := c.mass_le hs
  have := c.exp_le hs.1
  have := abs_le.mp (Obar.abs_shift_le_mass (c.weight s.2))
  omega

theorem full : 128 * c.B + c.f * c.Y < 2 ^ (c.s.h ^ 2 - 1) := by
  rw [B, ← mul_assoc, ← add_mul]
  exact c.room.target

end C
end OAI.Geometry.Langlands.EF.Tag.Step

/-!
## Splicing and trimming

We use both halves of the splice result:

* the identity for pure identity catalysts, to expand the old plan;
* the price bound for spliced leaves, to justify discarding.
-/

namespace OAI.Geometry.Langlands.EF.Tag.Step.C

variable (c : C)

/-! ### The global four-bar expansion -/

theorem before_eq (x : c.Pins) :
    c.before x = ∑ᶠ z, ∏ᶠ s, c.p.cell (c.splice x z s).2 * catalyst (c.splice x z s).1 := by
  classical
  have h := Splice.join_id (fun s a => c.p.cell (c.setRail (x s) a)) (c.rail x)
  unfold before
  simp only [finprod_eq_prod_of_fintype]
  refine h.symm.trans (finsum_congr fun z => Finset.prod_congr rfl fun s _ => ?_)
  dsimp only [splice]
  rw [catalyst]
  let a := Splice.catalyst (c.rail x) z s
  have iff : (∀ i, a (i, false) = a (i, true)) ↔ ∀ i, a (i, true) = a (i, false) :=
    forall_congr' fun i => eq_comm
  rw [iff]
  dsimp only [a]
  split <;> rename_i hz <;> simp [hz]

theorem four_group (x : c.Pins) :
    Obar.Four (c.q ^ c.k * (3 * c.H * c.y)) c.rowWt (c.before x)
      (fun a => c.after a x) := by
  rw [before_eq]
  have h (z : c.Hidden) := Obar.Four.prod
    (fun s => c.expansion.four (c.splice x z s).1 (c.splice x z s).2)
  refine (Obar.Four.sum (Bits.card _).le h).mono ?_
  rw [FS.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, c.sites]
  refine (Nat.add_le_add_right c.width_hidden _).trans ?_
  rw [← mul_add, y, ← add_mul]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul_right _ (by have := c.kH; omega)

theorem four (w : c.p.S) (x : c.WorldPins) :
    Obar.Four (3 * c.B) c.weight (c.old w x)
      (fun a => c.new (w,a) x) := by
  refine (Obar.Four.prod fun i => c.four_group (c.pins w x i)).mono (le_of_eq ?_)
  rw [FS.sum_const, smul_eq_mul, Nat.card_fin, ← mul_assoc, c.count, B, ← c.m_mul_y]
  ac_rfl

theorem old_eval (x : c.WorldPins) :
    c.p.eval x = ∑ᶠ w, c.original w x := by
  refine finsum_congr fun w => ?_
  simp only [original, valid, exp, cost, old, before, FS.intCast_prod]
  rw [← finprod_comp_equiv c.index, FS.prod_prod_type]
  rfl

theorem trim (x : c.WorldPins) (w : c.p.S) :
    Noise (4 * (c.B : ℤ))
      (c.original w x - ∑ᶠ a, (c.take (w,a) x + c.discard (w,a) x)) := by
  by_cases hv : c.valid w = true
  · have pow : Tame (c.B : ℤ) ((2:ℚ) ^ c.exp w) :=
      Tame.pow_two (by rw [← Int.natCast_natAbs]; exact_mod_cast c.exp_le hv)
    have h := ((c.four w x).trim (8 * c.B)).mul pow
    rw [mul_comm _ ((2:ℚ) ^ c.exp w), mul_sub, FS.mul_sum] at h
    rw [original, ite_eq_left hv]
    have cost : 4 * (c.B : ℤ) ≤ ↑(8 * c.B : ℕ) - (↑(3 * c.B : ℕ) : ℤ) - c.B := by omega
    convert h.mono cost using 2
    refine finsum_congr fun a => ?_
    by_cases low : c.Low a <;>
      simp [take, discard, Keep, hv, low, exponent, zpow_add₀ (by decide : (2:ℚ) ≠ 0), mul_assoc,
        mul_ite]
  · simpa [original, take, discard, Keep, hv] using Noise.zero (4 * (c.B : ℤ))

def discards (x : c.WorldPins) : ℚ := ∑ᶠ s, c.discard s x

theorem noise (x : c.WorldPins) :
    Noise ((c.s.e : ℤ) * c.s.t) (c.p.eval x - c.target x - c.discards x) := by
  rw [old_eval, target, discards, sub_sub, ← FS.sum_add, FS.sum_prod_type, ← FS.sum_sub]
  refine (Noise.finsum (c.trim x) _ (Bits.card _).le).mono ?_
  rw [le_sub_iff_add_le]
  exact_mod_cast (Nat.add_le_add_left c.good.widthS _).trans c.room.noise

theorem tame (x : c.WorldPins) :
    Tame ((c.s.e : ℤ) * (c.s.t : ℤ)^9) (c.discards x) := by
  have h (s : c.Seed) : Tame (92 * (c.B : ℤ)) (c.discard s x) := by
    unfold discard
    split
    · rename_i hs
      have h : Tame (↑(3 * c.B : ℕ) : ℤ) ((c.new s x : ℤ) : ℚ) :=
        Tame.intCast (by omega) (by rw [zpow_natCast]; exact (c.four s.1 x).bound s.2)
      have j : |c.exponent s| ≤ 89 * (c.B : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast c.exponent_le hs.1
      exact ((Tame.pow_two j).mul h).mono (by omega)
    · exact Tame.zero _
  refine (Tame.finsum h _ (Bits.card _).le).mono ?_
  exact_mod_cast (Nat.add_le_add_left c.widthSeed _).trans c.room.tame

/-! ### Price of discarded terms -/

/-- Half-spacing for the splice price argument. -/
def θ := ρ c.k c.d / c.q

private theorem qpos : 0 < (c.q : ℝ) := by exact_mod_cast c.room.qpos
private theorem k_pos : 0 < (c.k : ℝ) := by exact_mod_cast c.kpos

theorem θpos : 0 < c.θ := div_pos (div_pos c.dpos (sq_pos_of_pos c.k_pos)) c.qpos

def u := c.b * c.s.r

/-- Price budget for any collection of sites. -/
def price (u l : ℕ) (w : Obar.Weight) : ℝ :=
  2 * c.k * u * (1 + (c.k : ℝ) * (c.q * c.θ)^2) +
  c.θ * (c.d * (8 * ((c.q : ℝ) * u) - l + Obar.mass w / (128 * (c.H : ℝ))))

theorem sum_price {ι : Type} [Fintype ι] (u : ι → ℕ) (l : ι → ℕ) (w : ι → Obar.Weight) :
    (∑ i, c.price (u i) (l i) (w i)) = c.price (∑ i, u i) (∑ᶠ i, l i) (∑ᶠ i, w i) := by
  unfold price
  rw [Obar.mass_finsum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_div, Nat.cast_sum]

abbrev Aux := Addr c.s → c.β
abbrev Rail := Addr c.s → BitVec c.s.r

def fill (b : c.Aux) (r : Axis c.k → c.Rail) : c.WorldPins :=
  fun i => (fun a => r a i, b i)

theorem group_price (b : c.Aux) (w : c.p.S) (i : c.Group) (a : c.Row) :
    Cheap (c.price (c.q ^ c.k * c.u) (c.rowLoad a) (c.rowWt a))
      (fun r => (c.after a (c.pins w (c.fill b r) i) : ℚ)) := by
  let inp (s : c.Site) (x : c.Ax → c.Bundle) : c.Cell :=
    ((c.assign w i s).1, fun j => (fun a => x a j, b ((c.assign w i s).2 j)))
  let T (s : c.Site) (cat : c.Ax → c.Cat) (x : c.Ax → c.Bundle) :=
    (c.leaf (a s) cat (inp s x) : ℚ)
  let edge (r : c.Rail) (s : c.Site) : c.Bundle :=
    fun j => r ((c.assign w i s).2 j)
  let budget (z : Mark c.s) : ℝ :=
    2 * (c.k : ℝ) * cap c.s c.q c.b + c.d * (8 * (c.y : ℝ) - c.load z +
      Obar.mass (wt c.s z) / (128 * (c.H : ℝ)))
  have ht (s) : CheapCtx (budget (a s)) (T s) :=
    (c.expansion.cheap (a s)).pull (fun _ => id) (inp s)
  have hu : Nat.card c.Bundle = 2 ^ c.u := by
    rw [Bits.card, width_fun, Nat.card_fin, width_bitVec, u]
  have h := (Splice.cheap_join hu ht c.θpos.le).pull (fun _ => edge)
  have eq (r) : (c.after a (c.pins w (c.fill b r) i) : ℚ) =
      Splice.join T (fun v => edge (r v)) := by
    simp only [after, FS.intCast_sum, Int.cast_prod, finprod_eq_prod_of_fintype]
    rfl
  simp_rw [eq]
  refine h.mono (le_of_eq ?_)
  have s : c.q ^ c.k * c.u = ∑ _ : c.Site, c.u := by simp [c.sites]
  rw [s, rowLoad, rowWt, ← c.sum_price]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ((cap c.s c.q c.b : ℕ) : ℝ) = ((c.q : ℝ)-1) * (c.u : ℝ) := by
    rw [cap, Nat.cast_mul, Nat.cast_sub c.room.qpos, Nat.cast_one, u]
  have v : (c.y : ℝ) = (c.q : ℝ) * (c.u : ℝ) := Nat.cast_mul _ _
  dsimp only [price, budget]
  rw [e, v, ← mul_assoc (2 * (c.k : ℝ)) ((c.q : ℝ) - 1), add_sub_cancel_left]

theorem new_price (b : c.Aux) (s : c.Seed) :
    Cheap (c.price c.s.e (c.total s.2) (c.weight s.2))
      (fun r => (c.new s (c.fill b r) : ℚ)) := by
  have h := Cheap.prod (fun i => c.group_price b s.1 i (s.2 i))
  have u : (∑ _ : c.Group, c.q ^ c.k * c.u) = c.s.e := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← mul_assoc, c.count, Scale.e_eq, u, ← mul_assoc, c.workers, mul_comm]
  rw [c.sum_price, u] at h
  simp only [new, Int.cast_prod, finprod_eq_prod_of_fintype]
  exact h.pull (fun _ x _ => x)

theorem discount (s : c.Seed) (hk : c.Keep s) (high : ¬ c.Low s.2) :
    c.price c.s.e (c.total s.2) (c.weight s.2) ≤
      (2 * (c.k : ℝ) - 5 * gap c.k c.d) * c.s.e := by
  -- A surviving term with high load has total price deficit
  -- at least 7 d Y vs the catalysts (before scaling).
  have over : Obar.mass (c.weight s.2) / (128 * (c.H : ℝ)) ≤ (c.Y : ℝ) := by
    have hp : 0 < (c.H : ℝ) := by exact_mod_cast c.Hpos
    rw [div_le_iff₀ (by positivity), mul_comm, mul_assoc]
    exact_mod_cast (c.mass_le hk).trans (Nat.mul_le_mul_right _ (by decide : 88 ≤ 128))
  have hn : 16 * (c.Y : ℝ) ≤ c.total s.2 := by
    exact_mod_cast (Nat.lt_of_not_ge high).le
  rw [price, ← show (c.Y : ℝ) = c.q * (c.s.e : ℝ) from Nat.cast_mul _ _]
  refine le_trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub le_rfl hn) over) c.dpos.le)
      c.θpos.le)) ?_
  -- The grid overhead costs exactly 2 gap*e.
  apply le_of_eq
  have hq : (c.q : ℝ) * c.θ = ρ c.k c.d := mul_div_cancel₀ _ c.qpos.ne'
  have hk : (c.k : ℝ)^2 * ρ c.k c.d = c.d :=
    mul_div_cancel₀ _ (sq_pos_of_pos c.k_pos).ne'
  rw [hq, Y, Nat.cast_mul, gap]
  linear_combination
    -7 * c.d * (c.s.e : ℝ) * hq + 2 * (c.s.e : ℝ) * ρ c.k c.d * hk

theorem discard_price (b : c.Aux) (s : c.Seed) :
    Cheap ((2 * (c.k : ℝ) - 5 * gap c.k c.d) * c.s.e)
      (fun r => c.discard s (c.fill b r)) := by
  unfold discard
  by_cases h : c.Keep s ∧ ¬ c.Low s.2
  · simp only [ite_eq_left h]
    exact ((c.new_price b s).smul _).mono (c.discount s h.1 h.2)
  · simp only [ite_eq_right h]
    exact Cheap.zero

/-- Error incurred by this step, assuming we represent the target exactly. -/
theorem err :
    Err c.s c.k ((2 * (c.k : ℝ) - 2 * gap c.k c.d) * c.s.e)
      ((c.s.e : ℤ) * c.s.t ^ 9) ((c.s.e : ℤ) * c.s.t)
      (fun x => c.p.eval x - c.target x) := by
  intro b
  refine ⟨fun r => c.discards (c.fill b r), ?_, fun _ => c.tame _, fun _ => c.noise _⟩
  let := Fintype.ofFinite c.Seed
  have hc : Fintype.card c.Seed ≤ 2 ^ (2 * (c.q * c.s.T ^ 2)) := by
    rw [← Nat.card_eq_fintype_card, Bits.card]
    exact Nat.pow_le_pow_right (by decide) c.widthSeed
  simp only [discards, finsum_eq_sum_of_fintype]
  refine (Cheap.sum (c.discard_price b) hc).mono ?_
  refine (add_le_add le_rfl c.room.overhead).trans ?_
  have hg : 0 ≤ gap c.k c.d := mul_nonneg
    (div_nonneg c.dpos.le (sq_nonneg _)) c.dpos.le
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hg]) (by positivity)

end OAI.Geometry.Langlands.EF.Tag.Step.C

/-!
## Pooling the splice groups

By sorting and dealing the groups, we pack all surviving leaf tensors into
new cells. We also define the new plan. Correctness is purely algebraic;
the separate descriptor-cost argument will use what a simple rule this is.
-/

namespace OAI.Geometry.Langlands.EF.Tag.Step.C

-- Large Bits instances in the pooling argument
set_option synthInstance.maxSize 512

/-- Deal round-robin: each pool's total load is at most the average plus the
maximum load of a single group. -/
private theorem deal {f n : ℕ} (L : Fin (f*n) → ℕ) (h : Monotone L)
    (max avg : ℕ) (bound : ∀ i, L i ≤ max)
    (total : (∑ i, L i) ≤ n * avg) (pool : Fin n) :
    (∑ j : Fin f, L (finProdFinEquiv (j, pool))) ≤ avg + max := by
  cases f with
  | zero => simp
  | succ f =>
    let load (i : Fin n) := ∑ j : Fin (f+1), L (finProdFinEquiv (j, i))
    have pair (i) : load pool ≤ load i + max := by
      unfold load
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      refine Nat.add_le_add (le_trans ?_ (Nat.le_add_left _ _)) (bound _)
      refine Finset.sum_le_sum fun j _ => h ?_
      simp only [Fin.le_def, finProdFinEquiv_apply_val, Fin.val_succ,
        Fin.val_castSucc, Nat.mul_add, mul_one]
      omega
    have all : (∑ i, load i) = ∑ i, L i := by
      unfold load
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', Equiv.sum_comp]
    apply Nat.le_of_mul_le_mul_left _ (Nat.zero_le _ |>.trans_lt pool.isLt)
    calc
      n * load pool = ∑ _ : Fin n, load pool := by simp
      _ ≤ ∑ i, (load i + max) := Finset.sum_le_sum fun i _ => pair i
      _ ≤ n * (avg + max) := by
        rw [Finset.sum_add_distrib, all, Nat.mul_add]
        exact Nat.add_le_add total (by simp)

variable (c : C)

/-- Rank order by load (ties broken by index). -/
def order (a : c.Marks) : c.Group ≃ c.Group :=
  Tuple.sort (fun i => c.rowLoad (a i))

def shuffle (a : c.Marks) : (Fin c.m' × Fin c.f) ≃ c.Group :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (c.order a)

theorem packed (a : c.Marks) (ha : c.Low a) (i : Fin c.m') :
    (∑ᶠ k : c.Slot, c.load (a (c.shuffle a (i,k.1)) k.2)) ≤
      Nat.card c.Slot * (64 * c.y) := by
  let L (j : c.Group) := c.rowLoad (a (c.order a j))
  let base := c.q ^ c.k * (c.f * c.y)
  have hm : Monotone L := Tuple.monotone_sort (fun i => c.rowLoad (a i))
  have bound j : L j ≤ base := by
    unfold L rowLoad
    rw [finsum_eq_sum_of_fintype]
    calc
      _ ≤ ∑ _ : c.Site, c.f * c.y := Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = base := by simp [base, c.sites]
  have ht : (∑ j, L j) ≤ c.m' * (16 * base) := calc
    _ = c.total a := by
      rw [total, finsum_eq_sum_of_fintype]
      exact Equiv.sum_comp (c.order a) (fun i => c.rowLoad (a i))
    _ ≤ 16 * c.Y := ha
    _ = _ := by
      rw [← c.m_mul_y, c.m_eq]
      unfold base
      ac_rfl
  calc
    _ = ∑ j, L (finProdFinEquiv (j,i)) := by
      simp only [finsum_eq_sum_of_fintype, L, rowLoad]
      exact Fintype.sum_prod_type _
    _ ≤ 16 * base + base := deal L hm _ _ bound ht i
    _ ≤ 64 * base := by omega
    _ = _ := by
      rw [Nat.card_eq_fintype_card, c.slots]
      unfold base
      ac_rfl

/-! ### Cell tensor for one pool -/

abbrev PoolPort := c.Slot → Mark c.s × (c.Ax → c.Cat) × c.Cell

theorem pool_exists : ∃ P : c.PoolPort → ℤ,
    c.stock.Makes (Nat.card c.Slot * (2 * c.s.t * c.y))
      (Nat.card c.Slot * (2 * c.H * c.y)) P ∧
    ∀ x, (∑ᶠ k, c.load (x k).1) ≤ Nat.card c.Slot * (64 * c.y) →
      P x = ∏ᶠ k, c.leaf (x k).1 (x k).2.1 (x k).2.2 :=
  c.expansion.pool c.Slot (by rw [Nat.card_eq_fintype_card, c.slots])

def pool : c.PoolPort → ℤ := c.pool_exists.choose

abbrev D := c.Slot → Mark c.s × c.p.D
abbrev Cell' := c.D × (Fin c.b' → Pin c.s c.k c.β)
abbrev PoolHidden := Fin c.f → c.Hidden

def poolPins (x : c.Cell') (j : Fin c.f) : c.Pins :=
  fun s => ((x.1 (j,s)).2, fun l => x.2 (c.worker ((j,s), l)))

def plug (u : c.Cell' × c.PoolHidden) : c.PoolPort :=
  fun k => ((u.1.1 k).1, c.splice (c.poolPins u.1 k.1) (u.2 k.1) k.2)

def cell (x : c.Cell') := ∑ᶠ z, c.pool (c.plug (x,z))

private theorem tc_signal (i : Fin c.k) (s : c.Site) (d : ℕ) :
    TC 0 (fun x : (c.Ax → c.Site → c.Bundle) × c.Hidden =>
      Splice.signal x.1 x.2 i s d) := by
  unfold Splice.signal
  split_ifs <;> tvolume <;> simp

private theorem tc_splice (s : c.Site) :
    TC 0 (fun x : c.Pins × c.Hidden => c.splice x.1 x.2 s) := by
  unfold splice Splice.catalyst Splice.old rail setRail
  tvolume [c.tc_signal]
  simp

theorem rewire_plug : Rewire c.plug := by
  apply Rewire.of_zero
  unfold plug poolPins
  tvolume [c.tc_splice]
  simp

private theorem ready_bound {t : ℕ} (ht : c.k ≤ t) :
    Nat.card c.Slot * (2 * t * c.y) + width c.PoolHidden ≤
      t * vol c.s (ratio * c.q) c.b' := by
  have h : width c.PoolHidden ≤ Nat.card c.Slot * (t * c.y) := by
    rw [width_fun, Nat.card_fin, Nat.card_eq_fintype_card, c.slots, mul_assoc]
    exact Nat.mul_le_mul_left _ (c.width_hidden.trans (by gcongr))
  calc
    _ ≤ Nat.card c.Slot * (2 * t * c.y) + Nat.card c.Slot * (t * c.y) :=
      Nat.add_le_add_left h _
    _ = Nat.card c.Slot * ((2+1) * (t * c.y)) := by
      rw [← mul_add, add_mul, one_mul, mul_assoc 2 t]
    _ ≤ Nat.card c.Slot * (ratio * (t * c.y)) := by gcongr; decide
    _ = _ := by
      rw [Nat.card_eq_fintype_card, c.slots, y, vol, vol, c.b'_eq]
      ac_rfl

theorem ready : Ready c.s (ratio * c.q) c.b' c.H c.stock c.cell :=
  ((c.pool_exists.choose_spec.1.rewire c.rewire_plug).trace).mono
    (c.ready_bound c.room.t) (c.ready_bound c.kH)

theorem cell_eq (x : c.Cell')
    (hx : (∑ᶠ k, c.load (x.1 k).1) ≤ Nat.card c.Slot * (64 * c.y)) :
    c.cell x = ∏ᶠ j, c.after (fun s => (x.1 (j,s)).1) (c.poolPins x j) := by
  unfold cell after
  rw [FS.prod_sum]
  refine finsum_congr fun z => ?_
  exact (c.pool_exists.choose_spec.2 (c.plug (x,z)) hx).trans (FS.prod_prod_type _)

/-! ### The new plan -/

/-- Payload of one group for sorting. -/
abbrev Payload := c.Site → Mark c.s × c.p.D × (Fin c.b → Addr c.s)

def payload (s : c.Seed) (i : c.Group) : c.Payload :=
  fun t => (s.2 i t, c.assign s.1 i t)

/-- Repackage the groups landing in one pool. -/
def repack (x : Fin c.f → c.Payload) : c.D × (Fin c.b' → Addr c.s) :=
  (fun k => ((x k.1 k.2).1, (x k.1 k.2).2.1),
   fun l => (x (c.worker.symm l).1.1 (c.worker.symm l).1.2).2.2 (c.worker.symm l).2)

def assignment (s : c.Seed) (i : Fin c.m') :=
  c.repack (fun j => c.payload s (c.shuffle s.2 (i,j)))

def cost' (s : c.Seed) : c.s.Cost :=
  BitVec.ofInt _ ((c.cost s.1).toNat + Obar.shift (c.weight s.2))

def desc (s : c.Seed) :=
  (decide (c.Keep s ∧ c.Low s.2), c.cost' s, c.assignment s)

def plan : Plan c.s c.k c.β c.m' c.b' where
  D := c.D
  S := c.Seed
  cell := c.cell
  desc := c.desc

private theorem decode (s : c.Seed) (hs : c.Keep s) :
    c.s.exp (c.cost' s) = c.exponent s := by
  have eq : ((c.cost s.1).toNat : ℤ) + Obar.shift (c.weight s.2) =
      c.exponent s + 2 ^ (c.s.h ^ 2 - 1) := by
    unfold exponent exp Scale.exp
    omega
  rw [Scale.exp, cost', BitVec.toNat_ofInt, eq]
  have bd : (c.exponent s).natAbs < 2 ^ (c.s.h ^ 2 - 1) := by
    have := c.full
    have := c.exponent_le hs
    omega
  push_cast
  have z : ((c.exponent s).natAbs : ℤ) < 2 ^ (c.s.h ^ 2 - 1) := by exact_mod_cast bd
  have e : (2 : ℤ) ^ (c.s.h ^ 2 - 1) * 2 = 2 ^ (c.s.h ^ 2) := by
    rw [← pow_succ, Nat.sub_add_cancel c.room.hpos]
  rw [Int.emod_eq_of_lt] <;> omega

def input (s : c.Seed) (x : c.WorldPins) (i : Fin c.m') : c.Cell' :=
  ((c.assignment s i).1, fun j => x ((c.assignment s i).2 j))

theorem pins_eq (s : c.Seed) (x : c.WorldPins) (i : Fin c.m') (j : Fin c.f) :
    c.poolPins (c.input s x i) j =
      c.pins s.1 x (c.shuffle s.2 (i,j)) := by
  funext k
  simp only [poolPins, input, assignment, repack, Equiv.symm_apply_apply]
  rfl

theorem pooled (s : c.Seed) (x : c.WorldPins) (hs : c.Low s.2) :
    (∏ᶠ i, c.cell (c.input s x i)) = c.new s x := by
  rw [new, ← finprod_comp_equiv (c.shuffle s.2), FS.prod_prod_type]
  refine finprod_congr fun i => ?_
  rw [c.cell_eq _ (c.packed _ hs i)]
  refine finprod_congr fun j => ?_
  rw [c.pins_eq]
  rfl

theorem eval_plan (x : c.WorldPins) : c.plan.eval x = c.target x := by
  change (∑ᶠ s, if decide (c.Keep s ∧ c.Low s.2) then
    2 ^ (c.s.exp (c.cost' s)) * ∏ᶠ i, (c.cell (c.input s x i) : ℚ) else 0)
    = ∑ᶠ s, c.take s x
  refine finsum_congr fun s => ?_
  simp only [decide_eq_true_eq, take, ← FS.intCast_prod]
  split_ifs with hs
  · rw [c.decode s hs.1, c.pooled s x hs.2]
  · rfl

theorem plan_good (ht : TC (ratio * c.q * c.s.T ^ 10) c.desc) :
    c.plan.Good (ratio * c.q) c.H where
  widthD := by
    change width c.D ≤ _
    rw [width_fun, width_prod, Nat.card_eq_fintype_card, c.slots]
    have h : c.s.T ≤ c.b * c.q * c.s.T :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos c.bpos c.room.qpos)
    calc
      _ ≤ c.f * c.q ^ c.k * (2 * (c.b * c.q * c.s.T)) :=
        Nat.mul_le_mul_left _ (by
          rw [two_mul]
          exact Nat.add_le_add (c.widthMark.trans h) c.good.widthD)
      _ = c.b' * (2 * c.q) * c.s.T := by rw [c.b'_eq]; ac_rfl
      _ ≤ _ := by gcongr; decide
  widthS := c.widthSeed.trans (by rw [← mul_assoc]; gcongr; decide)
  tc := ht
  range s h := by
    change decide (c.Keep s ∧ c.Low s.2) = true at h
    change (c.s.exp (c.cost' s)).natAbs ≤ _
    have hs := (of_decide_eq_true h).1
    rw [c.decode s hs]
    refine (c.exponent_le hs).trans ?_
    calc
      _ ≤ ratio * c.B := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by unfold B Y; ac_rfl

end OAI.Geometry.Langlands.EF.Tag.Step.C

/-!
## The new descriptors have a tiny trivalent realization

In addition to the old descriptor, the new one needs:

* summaries (shifts and loads) formed additively modulo a wide power of two;
* comparisons and output exponent update with these summaries;
* permutation of records (within each group the order is kept), ordering
  the groups by one key per group, its total load.

All of this is in the trivalent volume calculus. For very loose estimates
we use that `T` already bounds the word width as well as the number of records.
-/

namespace OAI.Geometry.Langlands.EF.Tag.Step.C

-- Large Bits instances
set_option synthInstance.maxSize 512

variable (c : C)

/-! ### Bounds needed for exact packet decoding -/

abbrev Value := Obar.Weight × ℕ

def diag (n : ℕ) : Value := (((n,n),(n,n)),n)

def digitBound := 2 ^ (8 * c.s.h)

def value (z : Mark c.s) : Value := (wt c.s z, c.load z)
def rowVal (a : c.Row) : Value := (c.rowWt a, c.rowLoad a)
def totals (a : c.Marks) : Value := (c.weight a, c.total a)

theorem rowVal_sum (a : c.Row) : c.rowVal a = ∑ᶠ i, c.value (a i) :=
  (FS.sum_pair _ _).symm

theorem totals_sum (a : c.Marks) : c.totals a = ∑ᶠ i, c.rowVal (a i) :=
  (FS.sum_pair _ _).symm

theorem sum_diag {ι : Type} [Fintype ι] {n : ℕ} (f : ι → Value)
    (h : ∀ i, f i ≤ diag n) :
    (∑ᶠ i, f i) ≤ diag (Fintype.card ι * n) := by
  have : AddLeftMono Value := by
    constructor
    intro a b c h
    exact ⟨⟨⟨Nat.add_le_add_left h.1.1.1 _, Nat.add_le_add_left h.1.1.2 _⟩,
      Nat.add_le_add_left h.1.2.1 _, Nat.add_le_add_left h.1.2.2 _⟩, Nat.add_le_add_left h.2 _⟩
  refine (FS.sum_le h).trans_eq ?_
  rw [FS.sum_const, Nat.card_eq_fintype_card]
  rfl

theorem rowVal_le (a : c.Row) : c.rowVal a ≤ diag (c.q ^ c.k * c.digitBound) := by
  rw [rowVal_sum, ← c.sites]
  apply sum_diag
  intro i
  exact ⟨⟨⟨(a i).1.1.1.isLt.le, (a i).1.1.2.isLt.le⟩, (a i).1.2.1.isLt.le, (a i).1.2.2.isLt.le⟩,
    (min_le_left _ _).trans (a i).2.isLt.le⟩

theorem totals_le (a : c.Marks) : c.totals a ≤ diag (c.m * c.digitBound) := by
  rw [totals_sum, ← c.count, mul_assoc, ← Fintype.card_fin c.g]
  exact sum_diag _ (fun i => c.rowVal_le (a i))

def box := 2 ^ (c.s.h ^ 2)

theorem rowLoad_lt (a : c.Row) : c.rowLoad a < c.box :=
  lt_of_le_of_lt (c.rowVal_le a).2
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ c.sitesT) c.room.wide)

theorem totals_bound : c.m * c.digitBound < c.box :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ c.mT) c.room.wide

theorem caps_bound : 128 * c.B + c.f * c.Y < c.box :=
  c.full.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

/-! ### Summary packets -/

abbrev Word := c.s.Cost
abbrev Packet := ((c.Word × c.Word) × (c.Word × c.Word)) × c.Word

def word (n : ℕ) : c.Word := BitVec.ofNat _ n

theorem exact_word {n : ℕ} (h : n < c.box) : (c.word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem ule_word {m n : ℕ} (hm : m < c.box) (hn : n < c.box) :
    (c.word m).ule (c.word n) = true ↔ m ≤ n := by
  rw [BitVec.ule_iff_le]
  change (c.word m).toNat ≤ (c.word n).toNat ↔ m ≤ n
  rw [c.exact_word hm, c.exact_word hn]

def pack (v : Value) : c.Packet :=
  (((c.word v.1.1.1, c.word v.1.1.2), (c.word v.1.2.1, c.word v.1.2.2)), c.word v.2)

def plus (x y : c.Packet) : c.Packet :=
  (((x.1.1.1 + y.1.1.1, x.1.1.2 + y.1.1.2),
    (x.1.2.1 + y.1.2.1, x.1.2.2 + y.1.2.2)),
    x.2 + y.2)

theorem pack_add (x y : Value) : c.pack (x + y) = c.plus (c.pack x) (c.pack y) := by
  simp only [pack, word, plus, Prod.fst_add, Prod.snd_add, BitVec.ofNat_add]

theorem tc_plus : TC (100*c.s.T) (fun x : c.Packet × c.Packet => c.plus x.1 x.2) := by
  unfold plus
  tvolume
  have := c.room.sq
  omega

/-- Aggregate in the packet encoding by trivalent sums in any order. -/
theorem aggregate {ι α : Type} [Fintype ι] [Bits α] (v : ι → α → Value)
    {n : ℕ} (h : ∀ i, TC n (fun x => c.pack (v i x))) :
    TC (Fintype.card ι * (n + 100*c.s.T)) (fun x => c.pack (∑ᶠ i, v i x)) := by
  classical
  simp only [finsum_eq_sum_of_fintype, ← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Finset.sum_empty, zero_mul]
    exact TC.rewire (.const _)
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, c.pack_add]
    exact (c.tc_plus.comp ((h i).pair ih)).mono (by rw [Nat.add_mul]; omega)

theorem tc_cap : TC (20*c.s.T)
    (fun x : Digit c.s => c.word (min x.toNat (c.f * c.y))) := by
  let n := c.f * c.y
  have hn : n < c.box := by
    refine lt_of_le_of_lt ?_ c.caps_bound
    have hy : c.y ≤ c.Y := by rw [← c.m_mul_y]; exact Nat.le_mul_of_pos_left _ c.mpos
    exact (Nat.mul_le_mul_left c.f hy).trans (Nat.le_add_left _ _)
  have h : TC (20*c.s.T) (fun x : Digit c.s =>
      let a : c.Word := x.setWidth (c.s.h ^ 2)
      bif a.ule (c.word n) then a else c.word n) := by
    tvolume
    rw [width_bitVec]
    have := c.room.sq
    omega
  refine h.congr fun x => ?_
  have hx : x.toNat < c.box :=
    x.isLt.trans (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ c.Tpos) c.room.wide)
  have e : x.setWidth (c.s.h ^ 2) = c.word x.toNat := (BitVec.ofNat_toNat _ _).symm
  dsimp only
  simp only [e, Bool.cond_eq_ite, c.ule_word hx hn]
  split
  · rw [min_eq_left (by assumption)]
  · rw [min_eq_right (by omega)]

theorem tc_value :
    TC (20*c.s.T) (fun z => c.pack (c.value z)) := by
  simp only [pack, value, wt, load, score, word, BitVec.ofNat_toNat]
  have h := c.tc_cap
  unfold word at h
  tvolume [h]
  omega

theorem tc_rowVal :
    TC (120*c.s.T^2) (fun a => c.pack (c.rowVal a)) := by
  simp only [c.rowVal_sum]
  refine (c.aggregate _ (fun i => c.tc_value.comp (.rewire (.eval i)))).mono ?_
  rw [c.sites]
  calc
    _ ≤ c.s.T * (120*c.s.T) :=
      Nat.mul_le_mul c.sitesT (by omega)
    _ = _ := by rw [sq]; ac_rfl

theorem tc_totals :
    TC (220*c.s.T^3) (fun a => c.pack (c.totals a)) := by
  simp only [c.totals_sum]
  refine (c.aggregate _ (fun i => c.tc_rowVal.comp (.rewire (.eval i)))).mono ?_
  rw [Fintype.card_fin]
  have : c.s.T ≤ c.s.T^2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ c.s.T * (220*c.s.T^2) := Nat.mul_le_mul c.gT (by omega)
    _ = _ := by rw [pow_succ _ 2]; ac_rfl

/-! ### Update validity and exponent -/

def update (a : Bool × c.Word) (b : c.Packet) : Bool × c.Word :=
  (a.1 &&
    (b.1.1.1.ule (c.word (8*c.B)) &&
    (b.1.1.2.ule (c.word (2*(8*c.B))) &&
    (b.1.2.1.ule (c.word (3*(8*c.B))) &&
     b.1.2.2.ule (c.word (5*(8*c.B)))))) &&
    b.2.ule (c.word (16*c.Y)),
   a.2 + ((b.1.1.1 - b.1.1.2) + (b.1.2.1 - b.1.2.2)))

theorem tc_update :
    TC (200*c.s.T) (fun x : (Bool × c.Word) × c.Packet => c.update x.1 x.2) := by
  unfold update
  tvolume
  have := c.room.sq
  have := c.Tpos
  omega

theorem update_spec (s : c.Seed) :
    c.update (c.valid s.1, c.cost s.1) (c.pack (c.totals s.2)) =
      (decide (c.Keep s ∧ c.Low s.2), c.cost' s) := by
  rcases c.totals_le s.2 with ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩
  have bd := c.caps_bound
  have y : c.Y ≤ c.B := Nat.le_mul_of_pos_left _ c.Hpos
  apply Prod.ext
  · simp only [update, pack]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [Bool.and_eq_true]
    rw [c.ule_word (ha.trans_lt c.totals_bound), c.ule_word (hb.trans_lt c.totals_bound),
      c.ule_word (hc.trans_lt c.totals_bound), c.ule_word (hd.trans_lt c.totals_bound),
      c.ule_word (he.trans_lt c.totals_bound)]
    · rfl
    all_goals omega
  · simp only [update, pack, totals, cost', Obar.shift, Obar.signed, Int.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, word]

/-! ### Permute the groups -/

theorem payload_width : width c.Payload ≤ 3*c.s.T^4 := by
  have hd : width c.p.D ≤ c.s.T ^ 3 :=
    c.good.widthD.trans (by
      rw [pow_succ _ 2, sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul c.bT c.room.qT))
  have hm : width (Mark c.s) ≤ c.s.T ^ 3 :=
    c.widthMark.trans (Nat.le_self_pow (by decide) _)
  have hb : c.b * c.s.n ^ 10 ≤ c.s.T ^ 3 :=
    (Nat.mul_le_mul c.bT c.room.addr).trans (by
      rw [← sq]; exact Nat.pow_le_pow_right c.Tpos (by decide))
  rw [width_fun, width_prod, width_prod (α := c.p.D), width_fun,
    width_bitVec, Nat.card_fin, Nat.card_eq_fintype_card, c.sites]
  calc
    _ ≤ c.s.T * (3*c.s.T^3) := Nat.mul_le_mul c.sitesT (by omega)
    _ = _ := by rw [pow_succ _ 3]; ac_rfl

def sort (keys : c.Group → c.Word) (xs : c.Group → c.Payload) :=
  reorder keys xs

theorem tc_sort :
    TC (864*c.s.T^7)
      (fun x : (c.Group → c.Word) × (c.Group → c.Payload) => c.sort x.1 x.2) := by
  unfold sort
  tvolume
  simp only [add_zero]
  have log : Nat.clog 2 c.g ≤ c.s.T := Nat.clog_le_of_le_pow (c.gT.trans (Nat.lt_two_pow_self.le))
  have h1 : 1 ≤ c.s.T := c.Tpos
  have h4 : c.s.T ≤ c.s.T^4 := Nat.le_self_pow (by decide) _
  have hwidth := c.payload_width
  have hw := c.room.sq
  calc
    _ ≤ 36*c.s.T * (6*c.s.T^4) * (2*c.s.T)^2 :=
      Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ c.gT) (by omega))
        (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

def rowKey (a : c.Row) : c.Word := (c.pack (c.rowVal a)).2

theorem key_eq (a : c.Row) : (c.rowKey a).toNat = c.rowLoad a :=
  c.exact_word (c.rowLoad_lt a)

theorem sort_eq (s : c.Seed) (i : Fin c.m') :
    let ys := c.sort (fun j => c.rowKey (s.2 j)) (c.payload s)
    c.repack (fun j => ys (finProdFinEquiv (j,i))) = c.assignment s i := by
  have e : BitVec.toNat ∘ (fun j => c.rowKey (s.2 j)) =
      fun j => c.rowLoad (s.2 j) := funext fun j => c.key_eq _
  dsimp only [sort, reorder]
  rw [e]
  rfl

/-! ### Compose the metadata -/

def packedTotals (a : c.Marks) := c.pack (c.totals a)

def metaDesc (s : c.Seed) :=
  let d := c.p.desc s.1
  let label := c.update (d.1, d.2.1) (c.packedTotals s.2)
  let sorted := c.sort (fun i => c.rowKey (s.2 i))
    (fun i t => (s.2 i t, d.2.2 (c.index (i,t))))
  (label.1, label.2, fun i => c.repack (fun j => sorted (finProdFinEquiv (j,i))))

theorem metaDesc_eq : c.metaDesc = c.desc := by
  funext s
  let ys := c.sort (fun i => c.rowKey (s.2 i)) (c.payload s)
  let label := c.update (c.valid s.1, c.cost s.1) (c.pack (c.totals s.2))
  have key := funext (c.sort_eq s)
  change (fun i => c.repack (fun j => ys (finProdFinEquiv (j,i)))) = c.assignment s at key
  change (label.1, label.2, fun i => c.repack (fun j => ys (finProdFinEquiv (j,i)))) = _
  rw [key]
  unfold label
  rw [c.update_spec s]
  rfl

theorem tc_desc : TC (ratio * c.q * c.s.T ^ 10) c.desc := by
  have tc_key : TC (120*c.s.T^2) c.rowKey := by
    unfold rowKey
    tvolume [c.tc_rowVal]
    omega
  have tc_tot : TC (220*c.s.T^3) c.packedTotals := c.tc_totals
  have tc_repack : TC 0 c.repack := by
    unfold repack
    tvolume
    simp
  rw [← c.metaDesc_eq]
  unfold metaDesc
  tvolume [c.good.tc, tc_key, tc_tot, tc_repack, c.tc_sort, c.tc_update]
  simp [FS.sum_const]
  have ht := c.Tpos
  have h1 : c.s.T ≤ c.s.T^3 := Nat.le_self_pow (by decide) _
  have h2 : c.s.T^3 ≤ c.s.T^7 := Nat.pow_le_pow_right ht (by decide)
  have h3 : c.s.T^7 ≤ c.s.T^10 := Nat.pow_le_pow_right ht (by decide)
  have h4 : c.s.T^10 ≤ c.q * c.s.T^10 := Nat.le_mul_of_pos_left _ c.room.qpos
  have h5 : c.g * (120*c.s.T^2) ≤ 120*c.s.T^3 := by
    rw [pow_succ _ 2, ← mul_assoc 120, mul_comm _ c.s.T]
    exact Nat.mul_le_mul_right _ c.gT
  rw [mul_assoc ratio, show ratio = 8388608 from rfl]
  omega

end OAI.Geometry.Langlands.EF.Tag.Step.C

/-!
## One-step theorem: conclusion

All numerical budgets in `Room` are eventual. This finishes the step
from single-cell expansions to pool plans.
-/

namespace OAI.Geometry.Langlands.EF.Tag

open Filter Step

private theorem eventually_room {L k f H : ℕ} {d : ℝ}
    (hL : 100 ≤ L) (hH : 1 ≤ H) (hd : 0 < gap k d) :
    ∀ᶠ n in atTop, let s : Scale := ⟨L,n⟩
      ∀ q, s.t ^ 4 ≤ q → q ≤ s.t ^ 7 → Room s k f H d q := by
  obtain ⟨M, hm⟩ := exists_nat_gt (2 * k / gap k d)
  evas n =>
    intro s q lo hi
    have overhead : M * (2 * (q * s.T ^ 2)) ≤ s.e := by
      revert q
      evprove => grows [hL]
    constructor
    case overhead =>
      calc
        _ ≤ (M * gap k d) * _ :=
          mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hm).le (by positivity)
        _ ≤ _ := by
          rw [mul_comm _ (gap k d), mul_assoc]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast overhead) hd.le
    all_goals
      clear overhead
      revert q
      evprove => grows [hL, hH]

public theorem stepTheorem : StepTheorem := by
  intro L k f H hL hk hf hH d hd
  have hg : 0 < gap k d := by
    have : 0 < k := hk
    unfold gap ρ
    positivity
  refine ⟨_, hg, (eventually_room (f := f) hL (show 1 ≤ H by omega) hg).mono ?_⟩
  intro n hr q m b m' b' lo hi hp he hb β bits p stock good expand
  let c : C := {
    s := ⟨L,n⟩, k, f, H, d, q, m, b, m', b', β, p, stock
    good, expand
    kpos := hk, dpos := hd, kH := by omega
    room := hr q lo hi, workers := hp, m_eq := he, b'_eq := hb
  }
  refine ⟨c.plan, c.plan_good c.tc_desc, c.ready, ?_⟩
  rw [funext c.eval_plan]
  exact c.err

end OAI.Geometry.Langlands.EF.Tag
