module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelay

/-!
# Working with relay layouts

Basic identities; `HopPass`, `LinePass` are the detailed static properties
verified, including `Build` for composition.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

theorem leg_ne (i : Bool) : leg i ≠ 0 := by cases i <;> decide

theorem leg_cases (j : Fin 3) : j = 0 ∨ ∃ i, j = leg i := by revert j; decide

theorem shape_ins :
    shape.ins = {leaf 0, leaf (leg false), leaf (leg true)} := by decide

theorem shape_outs : shape.outs = {row.out} := by decide

theorem bundle_zero {α : Type*} (x : α) (u : Bool → α) : bundle x u (leaf 0) = x :=
  rfl

theorem bundle_leg {α : Type*} (x : α) (u : Bool → α) (i : Bool) :
    bundle x u (leaf (leg i)) = u i := by cases i <;> rfl

theorem Config.label_leaf (c : Config) (j : Fin 3) :
    c.label (leaf j) = c.P.leaf j := by
  fin_cases j <;> rfl

theorem Config.label_out (c : Config) :
    c.label row.out = c.P.out := rfl

theorem Config.collision (c : Config) :
    shape.collision c.label [] = c.P :=
  Collision.ext (funext c.label_leaf) c.label_out

section
variable [Epoch] [Cur]

namespace Hop
variable (h : Hop)

theorem zone : h.gate.zone = h.output.zone := rfl
theorem detect : h.gate.detect = false := rfl
theorem ins : h.gate.ins = shape.ins := rfl
theorem outs : h.gate.outs = {row.out} := shape_outs
theorem recipe : h.gate.recipe = shape.recipe := rfl
theorem consumes : h.gate.consumes = bundle h.input h.pump := rfl
theorem consumes_zero : h.gate.consumes (leaf 0) = h.input := rfl
theorem consumes_leg (i : Bool) : h.gate.consumes (leaf (leg i)) = h.pump i := bundle_leg _ _ _
theorem tx (a : Addr) : h.gate.tx a = h.cfg.tx := rfl
theorem label : h.gate.label = h.cfg.label := rfl
theorem emits (a : Addr) : h.gate.emits a = .link h.output h.ticks := rfl
theorem sends (a : Addr) : h.gate.sends a = h.output := rfl
theorem shift (a : Addr) : h.gate.shift a = h.ticks := rfl

theorem collision : row.collision h.gate.label = h.cfg.P :=
  h.cfg.collision

theorem keys : h.gate.recipe.keys = {[]} := rfl
theorem row_eq : h.gate.recipe.row [] = row := rfl

theorem leaf_mem (j : Fin 3) : leaf j ∈ h.gate.ins := by
  change leaf j ∈ shape.ins
  revert j; decide

theorem mem_ins (a : Addr) :
    a ∈ h.gate.ins ↔ a = leaf 0 ∨ ∃ i, a = leaf (leg i) := by
  simp [ins, shape_ins]

theorem links : h.gate.links = {row.out} := by
  simp only [Gate.links, outs, emits, sends, shift, Finset.filter_true]

theorem out_mem : row.out ∈ h.gate.links := by rw [links]; exact Finset.mem_singleton_self _

theorem rowInputs : h.gate.rowInputs [] = h.input.price + h.price + h.price := by
  change (∑ j : Fin 3, (bundle h.input h.pump (leaf j)).price) = _
  rw [Fin.sum_univ_three]
  rfl

theorem gainExp : h.gate.gainExp [] = Ep.χ / 2 + h.extra := by
  simp only [Gate.gainExp, sends, shift, rowInputs, price]
  ring

theorem give : h.gate.give = {h.output} := by
  simp [Gate.give, links, sends]

theorem take :
    h.gate.take = {h.input} + ({h.pump false} + {h.pump true}) := by
  have a : leaf 0 ∉ ({leaf (leg false), leaf (leg true)} : Finset Addr) := by decide
  have b : leaf (leg false) ∉ ({leaf (leg true)} : Finset Addr) := by decide
  simp only [Gate.take, ins, shape_ins, Finset.insert_val_of_notMem a,
    Finset.insert_val_of_notMem b, Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton,
    consumes_zero, consumes_leg, Multiset.singleton_add]

theorem gate_mem : h.gate ∈ h.layout := by
  simp [layout]

theorem bank_le (i : Bool) : h.bank i ≤ h.layout := by
  apply le_trans _ le_self_add
  cases i
  · exact le_self_add
  · exact le_add_self

end Hop

namespace Line
variable (L : Line)

theorem station_zero : L.station 0 = L.input := rfl

theorem station_last (hc : 0 < L.count) : L.station L.count = L.output := by
  simp only [station, ite_eq_right hc.ne', ite_eq_left]

theorem station_ne_cut {n : ℕ} (hn : 0 < n) (hlt : n < L.count) :
    (L.station n).cut = false := by
  simp only [station, ite_eq_right hn.ne', ite_eq_right hlt.ne]

theorem station_zone {n : ℕ} (hn : 0 < n) :
    (L.station n).zone = L.output.zone := by
  simp only [station, ite_eq_right hn.ne']
  split <;> rfl

theorem elapsed_zero : L.elapsed 0 = 0 := by
  simp [elapsed]

theorem elapsed_last (hc : 0 < L.count) : L.elapsed L.count = L.ticks := by
  have h : (L.count : ℝ) ≠ 0 := (Nat.cast_pos.mpr hc).ne'
  simp only [elapsed, mul_div_cancel_right₀ _ h, Int.floor_intCast]

theorem hop_le {n : ℕ} (hn : n < L.count) : (L.hop n).layout ≤ L.layout :=
  Finset.single_le_sum (f := fun k => (L.hop k).layout)
    (fun _ _ => Multiset.zero_le _) (Finset.mem_range.mpr hn)

end Line
end

variable [Epoch]

theorem Ends.out_weak {i o : Socket} {r : ℝ} (h : Ends i o r) : o.strong = false := by
  cases ho : o.strong
  · rfl
  · cases h.zone (h.output.strong ho)

/-- Detailed static certificate for one relay. -/
structure HopPass (h : ℋ Hop) : Prop extends GoodHop h where
  build : Build h.output.zone h.region {h.input} {h.output} (Master.depth + 1) h.layout
  gate : GateValid h.gate
  bank (i : Bool) : Master.Valid (h.pump i) (h.cfg.target i)
  mismatch : Ev (∀ z, h.gate.mismatch [] z = Real.pi * Ep.K.val ^ Ep.χ * (h.cfg.τ ⬝ᵥ z)^2)
  nonBank : Ev (∀ g ∈ h.layout, g.zone ≠ .bank → g = h.gate)

/-- Detailed static certificate for a line. -/
structure LinePass (L : ℋ Line) : Prop extends Good L where
  build : Build L.output.zone L.region {L.input} {L.output} depth L.layout
  count : Ev (3 ≤ L.count ∧ L.count ≤ maxCount)
  hop (n : ℋ ℕ) (hn : Ev (n < L.count)) : HopPass (L.hop n)
  nonBank : Ev (∀ g ∈ L.layout, g.zone ≠ .bank → ∃ n < L.count, g = (L.hop n).gate)
  prices : Ev (∀ n ≤ L.count, (L.station n).price ∈ Set.uIcc L.input.price L.output.price)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
