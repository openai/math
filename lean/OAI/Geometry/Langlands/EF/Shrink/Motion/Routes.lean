module

public import OAI.Geometry.Langlands.EF.Shrink.Links.LinkOps
public import OAI.Geometry.Langlands.EF.Shrink.Planner.API
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Desk.Symbols

/-!
# EF Shrink: column access to links

We use a TCGrid fitting columns indexed by a node and a pair of light indices.
Pairs of row masks fit within the key universe, but (node,row) need not fit.
A `Route` thus grants the pull and mask columns separately.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

open Page Planner Desk

/-- Light alphabet, e.g. slots. -/
abbrev Light (s : Scale) (S : Type) := Nat.card S ≤ s.b^6

structure Space (s : Scale) (g : TCGrid) : Prop where
  word : g.w = s.h^2
  positive : 1 ≤ s.b
  boolean : Light s Bool
  wide : s.b^6 * s.b^6 ≤ g.w
  triples : (s.b^6 * s.b^6) * s.b^6 ≤ g.N
  rowWidth : width (Row s) ≤ g.w
  row : Nat.card (Row s) ≤ g.N
  rows : Nat.card (Row s × Row s) ≤ g.N
  crowd : Nat.card (Node s) * (s.b^6 * s.b^6) ≤ g.N

variable {s : Scale}
variable {S T U : Type}

namespace Space

variable {g : TCGrid} (h : Space s g)

include h

theorem square : s.b^6 ≤ s.b^6 * s.b^6 := by
  simpa only [mul_one] using Nat.mul_le_mul_left (s.b^6) (one_le_pow₀ h.positive (n := 6))

theorem pairs : s.b^6 * s.b^6 ≤ g.N := by
  refine le_trans ?_ h.triples
  simpa only [mul_one] using Nat.mul_le_mul_left (s.b^6 * s.b^6)
    (one_le_pow₀ h.positive (n := 6))

theorem cap (hs : Light s S) : Nat.card S ≤ g.N := hs.trans (h.square.trans h.pairs)

theorem two (hs : Light s S) (ht : Light s T) : Nat.card (S × T) ≤ g.N := by
  rw [Nat.card_prod]
  exact (Nat.mul_le_mul hs ht).trans h.pairs

theorem three (hs : Light s S) (ht : Light s T) (hu : Light s U) :
    Nat.card ((S × T) × U) ≤ g.N := by
  rw [Nat.card_prod, Nat.card_prod]
  exact (Nat.mul_le_mul (Nat.mul_le_mul hs ht) hu).trans h.triples

theorem unit : Light s Unit := by
  rw [Light, Nat.card_unique]
  exact one_le_pow₀ h.positive

theorem stubs (hs : Light s S) : Nat.card (Node s × S) ≤ g.N := by
  rw [Nat.card_prod]
  exact (Nat.mul_le_mul_left _ (hs.trans h.square)).trans h.crowd

theorem nodes : Nat.card (Node s) ≤ g.N := by
  simpa using h.stubs h.unit

theorem stubs₂ (hs : Light s S) (ht : Light s T) :
    Nat.card (Node s × S × T) ≤ g.N := by
  rw [Nat.card_prod, Nat.card_prod]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hs ht)).trans h.crowd

theorem stubs₂' (hs : Light s S) (ht : Light s T) :
    Nat.card ((Node s × S) × T) ≤ g.N := by
  rw [Nat.card_congr (Equiv.prodAssoc ..)]
  exact h.stubs₂ hs ht

theorem narrow (hs : Light s S) : Nat.card S ≤ g.w := hs.trans (h.square.trans h.wide)

theorem testWidth [Finite S] (hs : Light s S) : width (S → Bool) ≤ g.w := by
  rw [width_fun, width_bool, mul_one]
  exact h.narrow hs

theorem nodeWidth : width (BitVec (s.h^2)) ≤ g.w := by rw [width_bitVec, h.word]

end Space

open scoped Classical

namespace Desk

variable [Fees] {γ : Type} {D : Desk γ} {i j : ℕ}
variable [Finite S] [Finite T]

structure Route (D : Desk γ) (i : ℕ) (l : γ → Links s S) : Prop where
  pull : D.Symbol i (fun a x => (l a).pull x)
  mask : D.Symbol i (fun a x => (l a).mask x)

variable [Fees.Laws] {l : γ → Links s S} {r : γ → Links s T}

theorem Route.mono (hl : D.Route i l) (h : i ≤ j) : D.Route j l :=
  ⟨hl.pull.mono h, hl.mask.mono h⟩

theorem route (D : Desk γ) (l : Links s S) (rows : D.Rows (Node s × S)) :
    D.Route 0 (fun _ => l) :=
  ⟨D.symbols _ rows, D.symbols _ rows⟩

private theorem merge (rows : D.Rows (Node s × (S ⊕ T)))
    {f : γ → Node s × (S ⊕ T) → U}
    (fl : D.Symbol i (fun a (x : Node s × S) => f a (x.1, .inl x.2)))
    (fr : D.Symbol j (fun a (x : Node s × T) => f a (x.1, .inr x.2))) :
    D.Symbol (i+j+2) f := by
  let e := Equiv.prodSumDistrib (Node s) S T
  refine casesColumn e rows fl fr
    (fun a x y h => congrArg (f a) (e.symm_apply_eq.mpr h.symm))
    (fun a x y h => congrArg (f a) (e.symm_apply_eq.mpr h.symm))

theorem Route.addL (hl : D.Route i l) (hr : D.Route j r)
    (rows : D.Rows (Node s × (S ⊕ T))) :
    D.Route (i+j+2) (fun a => (l a).addL (r a)) :=
  ⟨merge rows (hl.pull.map (fun x => (x.1, Sum.inl x.2)))
      (hr.pull.map (fun x => (x.1, Sum.inr x.2))),
    merge rows hl.mask hr.mask⟩

theorem Route.chain (hl : D.Route i l) (hr : D.Route j r)
    (h : Space s D.g) (hs : Light s S) (ht : Light s T) :
    D.Route (2*i+j+5) (fun a => (l a).chain (r a)) := by
  let start (x : Node s × S × T) := (x.1, x.2.1)
  have rows := h.stubs₂ hs ht
  have arrival := hl.pull.reindex start rows
  have onward := (arrival.map Prod.fst).zip (D.symbols (fun x => x.2.2) rows) (h.stubs ht)
  constructor
  · have both := (onward.read hr.pull).zip (arrival.map Prod.snd) (h.stubs₂' ht hs)
    exact (both.map (fun y => (y.1.1, y.2, y.1.2))).mono (by omega)
  · have both := (hl.mask.reindex start rows).zip (onward.read hr.mask) h.rows
    exact (both.map (fun y => y.1 + y.2)).mono (by omega)

theorem Route.walks {S : Type} [Fintype S] {l : γ → Links s S} (hl : D.Route i l)
    (h : Space s D.g) (hs : Light s S) (n : ℕ) (hs' : ∀ j ≤ n, Light s (Links.Paths S j)) :
    D.Route (n*(2*i+7)) (fun a => (l a).walks n) := by
  have idle := D.route Links.emptyL (h.stubs h.unit)
  induction n with
  | zero => rw [zero_mul]; exact idle
  | succ n ih =>
    have hx := hl.chain (ih (fun j hj => hs' j (by omega))) h hs (hs' n (by omega))
    rw [Nat.succ_mul]
    exact (idle.addL hx (h.stubs (hs' (n+1) le_rfl))).mono (by omega)

private def nodeCode (x : Node s) : BitVec (s.h^2) := BitVec.ofNat _ x.val

omit [Fees] [Fees.Laws] in
private theorem nodeCode_inj {g : TCGrid} (h : Space s g) :
    Function.Injective (@nodeCode s) := by
  have val (x : Node s) : (nodeCode x).toNat = x.val := by
    have hsize := h.nodes.trans_lt g.fits
    rw [Nat.card_fin, h.word] at hsize
    rw [nodeCode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (x.isLt.trans hsize)]
  intro x y e
  apply Fin.ext
  rw [← val, ← val, e]

private def test (x y : S) := decide (x = y)

omit [Fees] [Fees.Laws] [Finite S] in
private theorem test_inj : Function.Injective (@test S) := by
  intro x y e
  simpa [test] using congrFun e y

theorem Route.code (hl : D.Route i l) (h : Space s D.g) (hs : Light s S) :
    D.WireRep (3*i+2) (fun a => encodeLinks (l a)) := by
  have hn := (hl.pull.map (fun x => nodeCode x.1)).send h.nodeWidth
  have ht := (hl.pull.map (fun x => test x.2)).send (h.testWidth hs)
  exact (hn.zip (ht.zip (hl.mask.send h.rowWidth))).curry.weaken (by omega)

theorem routeOfCode (h : Space s D.g) (hs : Light s S)
    (hw : D.WireRep i (fun a => encodeLinks (l a))) :
    D.Route (2*i+6) l := by
  have rows := h.stubs hs
  have col := hw.uncurry
  constructor
  · have hn : D.Symbol (i+2) (fun a x => ((l a).pull x).1) :=
      receive rows h.nodes _ (nodeCode_inj h) h.nodeWidth (col.post .fst)
    have ht : D.Symbol (i+2) (fun a x => ((l a).pull x).2) :=
      receive rows (h.cap hs) _ test_inj (h.testWidth hs) (col.post (.comp .fst .snd))
    exact (hn.zip ht rows).mono (by omega)
  · exact ((col.post (.comp .snd .snd)).symbol rows h.row h.rowWidth).mono (by omega)

omit [Fees] [Fees.Laws] in
theorem boolWidth (D : Desk γ) : width Bool ≤ D.g.w := by
  rw [width_bool]
  exact (by decide : 1 ≤ 1000).trans D.g.large

theorem Symbol.bundle [Finite U] {f : γ → U × T → S} (hf : D.Symbol i f)
    (h : Space s D.g) (rows : D.Rows U) (ht : Light s T)
    (hs : Light s S) (ha : Light s (T → S)) :
    D.Symbol (i+2) (fun a x y => f a (x, y)) :=
  hf.pack rows (h.cap ha) (h.narrow hs) ((Nat.mul_le_mul ht hs).trans h.wide)

end Desk
end Motion

end OAI.Geometry.Langlands.EF.Shrink
