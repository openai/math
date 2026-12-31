module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.ScriptPoles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Carpet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Box films

Wires on ordinary two-axis boxes: order, cost, cutting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

abbrev Place := Bool → ℝ
abbrev Box := Bool → ℝ × ℝ

def both (s : ℝ) : Place := fun _ => s

@[simp] lemma both_apply (s : ℝ) (i : Bool) : both s i = s := rfl

lemma both_nonneg {s : ℝ} (h : 0 ≤ s) : 0 ≤ both s := fun _ => h

/-- Box by lower corner and width. -/
def tile (t w : Place) : Box := fun i => (t i + w i, -t i)

@[simp] lemma tile_add (t w u v : Place) :
    tile t w + tile u v = tile (t+u) (w+v) := by
  ext i <;> simp [tile] <;> ring

lemma tile_le {t w u v : Place} :
    tile t w ≤ tile u v ↔ u ≤ t ∧ t+w ≤ u+v :=
  ⟨fun h => ⟨fun i => neg_le_neg_iff.mp (h i).2, fun i => (h i).1⟩,
  fun ⟨h, k⟩ i => ⟨k i, neg_le_neg (h i)⟩⟩

lemma tile_mono (t : Place) : Monotone (tile t) :=
  fun _ _ h => tile_le.mpr ⟨le_rfl, add_le_add le_rfl h⟩

@[simp] lemma width_tile (t w : Place) (i : Bool) :
    Poles.width (tile t w i) = w i := by
  rw [Poles.width_pair]; simp [tile]

lemma vol_tile (t : Place) {w : Place} (hw : 0 ≤ w) (i : Bool) :
    Poles.vol (tile t w) = w i * w (!i) := by
  simp_rw [Poles.vol_eq_prod, width_tile, fun i => max_eq_left (show (0 : ℝ) ≤ w i from hw i)]
  cases i <;> simp [mul_comm]

lemma vol_square (t : Place) {s : ℝ} (hs : 0 ≤ s) :
    Poles.vol (tile t (both s)) = s^2 := by
  rw [vol_tile _ (both_nonneg hs) false]; simp [sq]

variable {K X : Type} [CommRing K] [AddCommGroup X] [Module K X]

/-- Two-axis ordinary box wires. -/
structure Film (a : Carpet K X) (W : Box → AddSubgroup X) (f : ℝ) : Prop where
  nonneg : 0 ≤ f
  meet (p q) : W (p ⊓ q) = W p ⊓ W q
  nice (p) : a.Nice (W p)
  size (p) : a.size (W p) = Poles.vol p * f

namespace Film
variable {a : Carpet K X} {W : Box → AddSubgroup X} {f : ℝ} (h : Film a W f)
include h

lemma mono : Monotone W :=
  fun _ _ k => inf_eq_left.mp (by rw [← h.meet, inf_eq_left.mpr k])

lemma build {p q r} (hp : p ≤ r) (hq : q ≤ r)
    (hv : Poles.vol r + Poles.vol (p ⊓ q) = Poles.vol p + Poles.vol q) :
    W r = W p ⊔ W q := by
  symm
  apply ((h.nice p).sup (h.nice q)).eq (h.nice r)
    (sup_le (h.mono hp) (h.mono hq))
  have e := (h.nice p).modular (h.nice q)
  rw [← h.meet, h.size, h.size, h.size, ←add_mul, ←hv, add_mul] at e
  rw [h.size]
  linarith

end Film

def nudge (i : Bool) (r : ℝ) : Place := fun j => if j=i then r else 0

@[simp] lemma nudge_self (i : Bool) (r : ℝ) : nudge i r i = r := by simp [nudge]
@[simp] lemma nudge_other (i : Bool) (r : ℝ) : nudge i r (!i) = 0 := by simp [nudge]

lemma nudge_nonneg (i : Bool) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ nudge i r := by
  intro j; simp only [Pi.zero_apply, nudge]; split <;> simp [hr]

lemma tile_overlap (t w : Place) {r : Place} (hr : 0 ≤ r) :
    tile t w ⊓ tile (t+r) w = tile (t+r) (w-r) := by
  ext i
  · change min (t i + w i) (t i + r i + w i) = t i + r i + (w i - r i)
    rw [min_eq_left (add_le_add (le_add_of_nonneg_right (hr i)) le_rfl)]; ring
  · change min (-t i) (-(t i + r i)) = _
    exact min_eq_right (neg_le_neg (le_add_of_nonneg_right (hr i)))

lemma nudge_le {i : Bool} {w : Place} (hw : 0 ≤ w) {r : ℝ} (hr : r ≤ w i) :
    nudge i r ≤ w := by
  intro j
  rw [nudge]
  split
  · subst j; exact hr
  · exact hw j

lemma Film.bisect {a : Carpet K X} {W : Box → AddSubgroup X} {f : ℝ} (h : Film a W f)
    (t : Place) {w : Place} (hw : 0 ≤ w) (i : Bool) {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ w i) :
    W (tile t (w+nudge i r)) = W (tile t w) ⊔ W (tile (t+nudge i r) w) := by
  have hn := nudge_nonneg i hr
  apply h.build
  · exact tile_mono t (le_add_of_nonneg_right hn)
  · exact tile_le.mpr ⟨le_add_of_nonneg_right hn, by rw [add_assoc, add_comm (nudge _ _)]⟩
  rw [tile_overlap _ _ hn, vol_tile _ (add_nonneg hw hn) i,
    vol_tile _ (sub_nonneg.mpr (nudge_le hw hl)) i, vol_tile _ hw i, vol_tile _ hw i]
  simp; ring

def twice (w : Place) (i : Bool) : Place := w + nudge i (w i)

lemma twice_nonneg {w : Place} (hw : 0 ≤ w) (i : Bool) :
    0 ≤ twice w i := add_nonneg hw (nudge_nonneg _ (hw i))

lemma twice_pair (s : ℝ) :
    twice (twice (both s) false) true = both (s * 2) := by
  funext i
  cases i <;> simp [twice, nudge] <;> ring

lemma Film.subdivide {a : Carpet K X} {W : Box → AddSubgroup X} {f : ℝ} (h : Film a W f)
    (P : AddSubgroup X → ℝ → Prop)
    (join : ∀ {a b x y}, P a x → P b y → P (a ⊔ b) (x+y))
    (t : Place) {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    (part : ∀ u, tile u (both (s/2^n)) ≤ tile t (both s) →
      P (W (tile u (both (s/2^n)))) ((s/2^n)^2)) :
    P (W (tile t (both s))) (s^2) := by
  let Q (w : Place) (price : ℝ) :=
    ∀ u, tile u w ≤ tile t (both s) → P (W (tile u w)) price
  have step {w : Place} (hw : 0 ≤ w) (i : Bool) {z} (hq : Q w z) :
      Q (twice w i) (z+z) := by
    intro u hu
    have hn := nudge_nonneg i (hw i)
    rw [twice, h.bisect _ hw i (hw i) le_rfl]
    apply join
    · exact hq _ ((tile_mono _ (le_add_of_nonneg_right hn)).trans hu)
    · apply hq
      refine le_trans (tile_le.mpr ?_) hu
      exact ⟨le_add_of_nonneg_right hn, by rw [twice, add_assoc, add_comm (nudge _ _)]⟩
  induction n with
  | zero => exact (show Q (both s) (s^2) by simpa [Q] using part) _ le_rfl
  | succ n ih =>
    apply ih
    let x := s / 2^(n+1)
    have hx : 0 ≤ x := div_nonneg hs (pow_nonneg (by norm_num) _)
    have h0 := both_nonneg hx
    rw [show s / 2^n = x * 2 by dsimp [x]; rw [pow_succ]; ring]
    rw [← twice_pair, show (x*2)^2 = (x^2+x^2)+(x^2+x^2) by ring]
    exact step (twice_nonneg h0 _) _ (step h0 _ part)

/-- List of ordinary box wires permitted as noise. -/
abbrev Noise := List Box

namespace Noise

def cost : Noise → ℝ
  | [] => 0
  | p::L => Poles.vol p + cost L

def wire (W : Box → AddSubgroup X) : Noise → AddSubgroup X
  | [] => ⊥
  | p::L => W p ⊔ wire W L

def pad (L : Noise) (s : ℝ) : Noise := L.map (· + tile 0 (both s))

lemma cost_append (L M : Noise) : cost (L ++ M) = cost L + cost M := by
  induction L with
  | nil => simp [cost]
  | cons p L ih => simp [cost, ih, add_assoc]

omit [Module K X] in
lemma wire_append (W : Box → AddSubgroup X) (L M : Noise) :
    wire W (L ++ M) = wire W L ⊔ wire W M := by
  induction L with
  | nil => simp [wire]
  | cons p L ih => simp [wire, ih, sup_assoc]

lemma pad_zero (L : Noise) : pad L 0 = L := by
  have : tile 0 (both 0) = 0 := by ext <;> simp [tile]
  simp [pad, this]

lemma cost_nonneg (L : Noise) : 0 ≤ cost L := by
  induction L with
  | nil => exact le_rfl
  | cons p L ih => exact add_nonneg (Poles.vol_nonneg p) ih

end Noise

namespace Film
open Noise
variable {a : Carpet K X} {W : Box → AddSubgroup X} {f : ℝ} (h : Film a W f)
include h

lemma wire_nice (L : Noise) : a.Nice (wire W L) := by
  induction L with
  | nil => exact a.nice_bot
  | cons p L ih => exact (h.nice p).sup ih

lemma wire_size (L : Noise) : a.size (wire W L) ≤ L.cost * f := by
  induction L with
  | nil => simp [wire, cost]
  | cons p L ih =>
    rw [cost, add_mul, ←h.size]
    exact ((h.nice p).sup_le (h.wire_nice L)).trans (add_le_add le_rfl ih)

lemma wire_pad (L : Noise) {s : ℝ} (hs : 0 ≤ s) :
    wire W L ≤ wire W (L.pad s) := by
  have ht : 0 ≤ tile 0 (both s) := by
    intro i; exact ⟨by simpa [tile], by simp [tile]⟩
  induction L with
  | nil => exact bot_le
  | cons p L ih => exact sup_le_sup (h.mono (le_add_of_nonneg_right ht)) ih

end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
