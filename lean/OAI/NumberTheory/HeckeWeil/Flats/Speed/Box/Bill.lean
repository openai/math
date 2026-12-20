module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Quote

/-!
# Marks and summary fields

Each of our two phases has a vector of keys. Aggregate just
the data we need for coefficients, tails and transport room.
Price equation for movement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

variable {c : Scale}

@[scoped oom_hint] lemma s_lower (c : Scale) : c.s ≥ ⌜1000000000000000000⌝ * c.dT := by oom

@[oom_inline] abbrev Slot (f : Focus c) := Fin f.b
abbrev Perm (f : Focus c) := Equiv.Perm (Slot f)

@[oom_inline] abbrev Data.Book₁ (g : Data c) (f : Focus c) := Slot f → g.K₁ f
@[oom_inline] abbrev Data.Book₂ (g : Data c) (f : Focus c) := Slot f → g.K₂ f

variable {I A : Type} [Fintype I] {w b : ℕ}

@[wire_rule] def exponent (K : I → Key A w b) : ℤ := ∑ i, (K i).exponent.val

@[oom_hint] lemma exponent_le (K : I → Key A w b) :
    (exponent K).natAbs ≤ Nat.card I * b := by
  unfold exponent
  oom

namespace Data
variable (g : Data c) (f : Focus c) (K : g.Book₁ f) (H : g.Book₂ f)

/-- Traffic in one family (links or closures). -/
@[wire_rule, oom_hint] def flow (t : Bool) :=
  ∑ i, (g.traffic (K i) t + g.traffic (H i) t)

@[wire_rule, oom_hint] def transport := ∑ t, g.flow f K H t

/-- Combined exponent and counters; room from transport, roughly
link traffic as a number of recursive calls. -/
def score : BoxScore f where
  exp := ⟨exponent K + exponent H, by oom⟩
  room := ⟨32 + g.transport f K H / f.hop, by oom⟩
  log := fun i j => ⟨∑ s, g.meter f (K s) (H s) i j, by oom⟩

@[wire_rule] lemma score_gates :
    Gates (fun p : _ × _ => g.score f p.1 p.2)
      (f.hop * c.S ^ ⌜100000⌝) := by
  unfold score
  wire
  oom

lemma room_price :
    (g.score f K H).room.val * (f.hop : ℝ) ≤
      32 * f.hop + g.transport f K H := by
  norm_cast
  rw [score]
  dsimp
  rw [add_mul]
  gcongr
  exact Nat.div_mul_le_self ..

lemma score_ticks :
    ticks (g.score f K H).meter = ∑ i, ticks (g.meter f (K i) (H i)) := by
  simp [score, Score.meter, ticks, Finset.sum_add_distrib]

def Valid₁ := ∀ i, (g.stamp₁ f).valid (K i)
def Valid₂ := ∀ i, (g.stamp₂ f (g.color f (K i))).valid (H i)

def moves : ℝ := (∑ i, g.movement (K i)) + ∑ i, g.movement (H i)

lemma charges_sum :
    ∑ i, (charges g.market (K i) + charges g.market (H i)) =
      g.moves f K H + g.transport f K H := by
  rw [transport]
  unfold flow
  rw [Finset.sum_comm (γ := Bool)]
  simp only [g.split_charge, moves, Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib]
  ring

def purse (s : BoxScore f) :=
  (2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f + 39 * f.hop + toll c * (ticks s.meter : ℝ) -
      s.room.val * (f.hop : ℝ))

/-- Since charges include both movement and transport, we get
particularly low movement cost if there's a lot of room. -/
lemma moves_le (v₁ : g.Valid₁ f K) (v₂ : g.Valid₂ f K H) :
    g.moves f K H ≤ g.purse f (g.score f K H) := by
  have bill := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => g.charge_pair f (K i) (H i) (v₁ i) (v₂ i))
  rw [g.charges_sum] at bill
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum, ← g.score_ticks, mul_add,
    g.system_credit] at bill
  have h := g.room_price f K H
  unfold purse Focus.hop at *
  rw [Nat.cast_mul] at h ⊢
  linear_combination h + bill

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
