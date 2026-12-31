module

public import OAI.Geometry.Langlands.EF.Shrink.Seed.Grid
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bundle and evaluate

Site label: a truth table on pin/outgoing/incoming bits, and a sublane
offset per used stub. Unused outgoing wires must be zero. The tensor
assigned to an active site is a product of graph tensors over low indices.
Expanded bit assignments and wire assignments (satisfying padding) are
equivalent.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Seed

open scoped Classical
open Page XGraph

abbrev Truth := (Bool × (Stub → Bool) × (Stub → Bool)) → Fin 3

def lift (n : Fin 3) : ℤ := n.val - 1

theorem abs_lift (n) : |lift n| ≤ 1 := by unfold lift; rw [abs_le]; omega

def pack3 (n : ℤ) (h : n.natAbs ≤ 1) : Fin 3 := ⟨(n+1).toNat, by omega⟩

theorem lift_pack3 (n h) : lift (pack3 n h) = n := by
  change ((n+1).toNat : ℤ) - 1 = n
  omega

abbrev Label {s : Scale} (C : Grid s) := Truth × (Stub → Low C)

namespace Setup

variable {s : Scale} {C : Grid s} {α : Type} [Bits α]
  {G : XGraph s.Lane (pos α)} {d u : ℕ} (S : Setup C G d u)

def label (v : G.V) : Label C :=
  (fun a => pack3 _ (G.small v a.1 a.2.1 a.2.2), S.offset4 v)

def Pad (o : Fin d → Wire) : Prop :=
  ∀ i, i ∉ Set.range S.slot → ∀ b, read C (o i) b = false

def table (x : Label C) (p : Unit → Wire) : Table d :=
  fun o i => if S.Pad o then
    ∏ b : Low C, lift (x.1 (read C (p ()) b,
      fun j => read C (o (S.slot j)) b,
      fun j => read C (i (S.slot j)) (b + x.2 j)))
  else 0

def schema : Schema s d u where
  fib := S.fib
  P := Unit
  X := Label C
  width _ _ := s.f
  table := S.table
  small _ _ _ _ := by
    unfold table
    split
    · rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_lift _)
    · simp

def state : Node s → Label C :=
  Function.extend S.node (fun a => S.label a.1) (fun _ => default)

theorem state_node a : S.state (S.node a) = S.label a.1 :=
  S.node.injective.extend_apply _ _ a

/-! The bundling injection and image criterion -/

variable (C G d) in
abbrev Bundle := Site C G × Fin d → Fin s.f → Bool

variable (G) in
abbrev BitsOut := s.Lane → G.V × Stub → Bool

def bundle (y : BitsOut G) : Bundle C G d :=
  fun a t => Function.extend S.slot
    (fun j => y (C.lane (a.1.1.2, a.1.2, C.bit.symm t)) (a.1.1.1, j))
    (fun _ => false) a.2

theorem bundle_slot y x j b :
    S.bundle y (x, S.slot j) (C.bit b) =
      y (C.lane (x.1.2, x.2, b)) (x.1.1, j) := by
  simp only [bundle, Equiv.symm_apply_apply, S.slot.injective.extend_apply]

theorem bundle_out y x {i} (hi : i ∉ Set.range S.slot) t :
    S.bundle y (x, i) t = false := by
  unfold bundle
  exact Function.extend_apply' _ _ _ hi

theorem bundle_inj : Function.Injective S.bundle := by
  intro y y' e
  funext l a
  obtain ⟨⟨h, r, b⟩, rfl⟩ := C.lane.surjective l
  rcases a with ⟨v, j⟩
  exact (S.bundle_slot y ((v, h), r) j b).symm.trans
    ((congrFun (congrFun e _) _).trans (S.bundle_slot _ _ _ _))

def line (w : Bundle C G d) (a : Site C G × Fin d) : Wire := ⟨_, w a⟩

theorem bundle_pad y x : S.Pad (fun i => line (S.bundle y) (x, i)) :=
  fun _ hi _ => (read_wire ..).trans (S.bundle_out _ _ hi _)

theorem bundle_image (w : Bundle C G d) (p : ∀ x, S.Pad (fun i => line w (x, i))) :
    w ∈ Set.range S.bundle := by
  refine ⟨fun l a =>
    let k := C.lane.symm l
    w (((a.1, k.1), k.2.1), S.slot a.2) (C.bit k.2.2), ?_⟩
  funext e t
  obtain ⟨x, i⟩ := e
  obtain ⟨b, rfl⟩ := C.bit.surjective t
  by_cases h : i ∈ Set.range S.slot
  · obtain ⟨j, rfl⟩ := h
    rw [S.bundle_slot, C.lane.symm_apply_apply]
  · rw [S.bundle_out _ _ h]
    exact (p x i h b).symm.trans (read_wire ..)

theorem from_wire y v h r j b :
    read C (line (S.bundle y) (S.route (((v, h), r), S.slot j))) (b + S.offset4 v j) =
      y (C.lane (h, r, b) + G.mask (v, j)) (G.perm (v, j)) := by
  have hp : S.perm (v, S.slot j) = ((G.perm (v, j)).1, S.slot (G.perm (v, j)).2) :=
    expand_in S.wire G.perm (v, j)
  have hm : C.lane (S.offset (v, S.slot j)) = G.mask (v, j) := by
    rw [offset, C.lane.apply_symm_apply]
    exact S.wire.injective.extend_apply _ _ (v, j)
  simp only [route, hp, line, read_wire, S.bundle_slot]
  rw [← hm, ← map_add]
  rfl

/-! Local and global semantics -/

def term (z : s.Lane → α) (w : Bundle C G d) (x : Site C G) : ℤ :=
  S.table (S.state (S.loc x).1) (S.pins.read ((layout C α).pins z) (S.loc x))
    (fun i => line w (x, i)) (fun i => line w (S.route (x, i)))

theorem term_bundle z y v h r :
    S.term z (S.bundle y) ((v, h), r) =
      ∏ b : Low C, G.weight (fun l => bits (z l)) y (C.lane (h, r, b)) v := by
  rw [term, table, ite_eq_left (S.bundle_pad y _)]
  have st : S.state (S.loc ((v, h), r)).1 = S.label v := S.state_node (v, h)
  simp only [st, label, lift_pack3, S.read_pin, S.from_wire]
  simp [line, read_wire, S.bundle_slot, weight]

private theorem contract_as_finsum {V : Type} [Fintype V] (p : V × Fin d → V × Fin d) w t :
    contract p w t =
      ∑ᶠ y : ∀ a, Fin (w a) → Bool,
        ∏ v, t v (fun i => msg y (v, i)) (fun i => msg y (p (v, i))) := by
  rw [contract, finsum_eq_sum_of_fintype]

theorem semantics z :
    S.schema.tensor S.rack (fun x => S.state x.1) ((layout C α).pins z) =
      G.eval (fun l => bits (z l)) := by
  let := Fintype.ofFinite G.V
  erw [S.placed.tensor (S := S.schema)]
  symm
  rw [contract_as_finsum]
  change _ = ∑ᶠ w : Bundle C G d, ∏ x, S.term z w x
  simp only [eval, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  refine Fintype.sum_of_injective S.bundle S.bundle_inj _ _ ?_ (fun y => ?_)
  · intro w hw
    by_contra hn
    refine hw (S.bundle_image _ fun x => ?_)
    by_contra hp
    exact Finset.prod_ne_zero_iff.mp hn x (Finset.mem_univ _) (ite_eq_right hp)
  · rw [Finset.prod_comm]
    simp only [Site, Shell, Fintype.prod_prod_type, S.term_bundle]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Equiv.prod_comp C.lane.toEquiv, Fintype.prod_prod_type]
    simp only [Fintype.prod_prod_type]
    rfl

theorem fits (h : 1 ≤ s.b)
    (hcard : Nat.card Truth * s.f ^ 4 ≤ 2^s.b) : S.schema.Fits s.b where
  pins := by
    change Fintype.card Unit ≤ _
    simpa only [Fintype.card_unit]
  states := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Truth × (Stub → Low C)) ≤ _
    have hlow : Nat.card (Stub → Low C) = s.f ^ 4 := by
      rw [Nat.card_fun, Nat.card_congr C.bit, Nat.card_fin, Nat.card_fin]
    rwa [Nat.card_prod, hlow]
  width _ _ := Nat.le_mul_of_pos_right _ h

theorem active_count : Nat.card S.rack.Active * s.f = Nat.card G.V * s.H := by
  rw [← Nat.card_congr S.placed.toFills.activeEquiv, ← s.card_lane,
    ← Nat.card_congr C.lane.toEquiv, ← Nat.card_fin s.f, ← Nat.card_congr C.bit]
  simp [Site, Shell, High, Nat.card_prod, mul_assoc]

end Setup

end OAI.Geometry.Langlands.EF.Shrink.Seed
