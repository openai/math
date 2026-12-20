module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Format

/-! Common low-level gates. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

/-- Short-input arbitrary bulk lookup. -/
def tabulate {A B I : Type} [Bus A] (c : Scale) (f : A → B) (x : I → A)
    (_small : 2 * width A ≤ c.h := by oom) : I → B := fun i => f (x i)

namespace Circuit

/-- Charge sort cost covering table plus requests, via `batch`. Table size bound `2^(h/2)`
fits easily (`E` incorporates `2^h`). -/
@[wire_rule] lemma tabulate_gates {A B I : Type}
    [Bus A] [Bus B] [Finite (Pin A)] [Finite (Pin B)] [Finite I]
    (c : Scale) (f : A → B) (small) :
    Gates (fun x : I → A => tabulate c f x small)
      (2 ^ ⌜1000⌝ * sortCost (2 ^ (c.h / 2) + Nat.card I) (c.h + width B)) := by
  let := Bus.finite A
  change Gates (fun x => batch f x) _
  have : width A ≤ c.h / 2 := by omega
  have ha : Nat.card A + Nat.card I ≤ 2 ^ (c.h / 2) + Nat.card I :=
    Nat.add_le_add_right ((Bus.card A).trans (Nat.pow_le_pow_right (by decide) this)) _
  have hb : width A ≤ c.h := by omega
  wire
  simp only [Nat.add_zero, Nat.zero_add]
  unfold sortCost
  gcongr ; oom

@[scoped wire_rule] lemma add_bit :
    Gates (fun p : ZMod 2 × ZMod 2 => p.1 + p.2) 4096 := by
  apply (Gates.truth _).le
  oom [show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]]

@[scoped wire_rule] lemma add_vec {n} :
    Gates (fun p : Vec n × Vec n => p.1 + p.2) (8192 * n) := by
  change Gates (fun p : Vec n × Vec n => fun i => p.1 i + p.2 i) _
  wire; oom

@[scoped wire_rule] lemma add_lane {n l} :
    Gates (fun p : Lane n l × Lane n l => p.1 + p.2) (65536 * (n + l)) := by
  change Gates (fun p : Lane n l × Lane n l => (p.1.1 + p.2.1, p.1.2 + p.2.2)) _
  wire; oom

@[scoped wire_rule] lemma add_full {n l k} :
    Gates (fun p : (Lane n l × Vec k) × (Lane n l × Vec k) => p.1 + p.2)
      (2 ^ 20 * (n + l + k)) := by
  change Gates (fun p : (Lane n l × Vec k) × (Lane n l × Vec k) =>
    (p.1.1 + p.2.1, p.1.2 + p.2.2)) _
  wire; oom

lemma option_map {A B : Type} (f : A → B) (x : Option A) :
    x.map f = if h : x.isSome then some (f (x.get h)) else none := by
  cases x <;> rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Circuit
