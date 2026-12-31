module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.Passes
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Routes
import OAI.Geometry.Langlands.EF.DSLClosure

/-!
# EF Shrink: charging a poll

Packages the five coarse data representation obligations and the extra
size margins for representing our two polls.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

open Page Planner Desk

variable {s : Scale}

def fieldDepth (r : ℕ) : ℕ := 10000*(r+1)

def totalDepth (r : ℕ) : ℕ := 5*fieldDepth r + 5

namespace Poll

abbrev Domain (a : Bank s) (I : Type) := a.Γ × Audit.Claims s I

abbrev desk (g : TCGrid) (a : Bank s) (I : Type) [Finite I] :
    Desk (Domain a I) where
  g := g
  X := a.B × Audit.Claims s I
  enc x := (a.enc x.1, x.2)

variable [Fees] {a b : Bank s} {I C T L : Type}
variable (p : Poll a b I C T L) [Fintype I] [Fintype T] [Fintype L]

structure Board (g : TCGrid) (i : ℕ) : Prop where
  ok : (desk g a I).WireRep i (fun x => (p.resolve x.1 x.2).1)
  new : (desk g a I).WireRep i (fun x => b.enc (p.resolve x.1 x.2).2.1)
  wave : (desk g a I).WireRep i (fun x => (p.resolve x.1 x.2).2.2)
  tag : (desk g a I).Symbol i (fun x => p.tag x.1)
  links : (desk g a I).WireRep i (fun x => encodeLinks ((p.links x.1).addL (Audit.links s)))

variable [Fees.Laws] [Fintype C]

theorem cheap {r : ℕ} {g : TCGrid}
    (room : Space s g) (cost : g.cost (Fees.fee (totalDepth r)) ≤ s.tiny 80)
    (small : Light s T) (board : p.Board g (fieldDepth r)) :
    p.step.Cheap (s.tiny 80) := by
  have tag := (board.tag.map indicator).send (room.testWidth small)
  have claims : (desk g a I).WireRep 0 (fun x => x.2) :=
    (desk g a I).encoded.snd
  have tags := tag.zip ((board.wave.tile (Node s)).zip claims)
  have wire : (desk g a I).WireRep (totalDepth r) p.step.coarse :=
    (board.ok.pair (board.new.pair (tags.pair board.links))).weaken (by unfold totalDepth; omega)
  obtain ⟨t, tc, eq⟩ := wire
  exact ⟨t, tc.mono cost, eq⟩

end Poll

/-! ## Room for representing both passes -/

abbrev Walk (d r : ℕ) := Links.Paths (Dir d) r

abbrev Reports (d k : ℕ) := Dir d → Fin d × Face k

/-- Ready in addition to the semantics-only `Room`. -/
structure Ready (s : Scale) (u k d r d' : ℕ) (A : Type) : Prop
    extends room : Room s u k d r where
  curSlot : Light s (Fin d)
  dir : Light s (Dir d)
  walk (i : ℕ) : i ≤ r → Light s (Walk d i)
  face : Light s (Face k)
  atom : Light s (Fin d × Face k)
  reports : Light s (Reports d k)
  label : Light s (Label d k)
  stamp : Light s (Bool × Patch d k r)
  nextSlot : Light s (Fin d')
  block : Light s A
  test : Light s (Setup.Test s u k)

namespace Ready

variable {u k d r d' : ℕ} {A : Type} (h : Ready s u k d r d' A)

include h

theorem light {T : Type} (small : Nat.card T ≤ s.b^3) : Light s T :=
  small.trans ((Nat.le_add_right ..).trans h.slot)

theorem tagLight : Light s (Setup.Tag k) := h.light h.tagSize

theorem probeLight : Light s (Probe d k r) := h.light h.probe

theorem patchLight : Light s (Patch d k r) := h.light h.patch

theorem axis : Light s (Audit.Axis s) := by
  rw [Light, Nat.card_fin]
  exact (Nat.le_add_left ..).trans h.slot

theorem merged : Light s (Probe d k r ⊕ Audit.Axis s) := by
  rw [Light, Nat.card_sum, Nat.card_fin]
  exact (Nat.add_le_add_right h.probe _).trans h.slot

end Ready

theorem benchSize {u} (f : Fibration s u) : Nat.card f.B ≤ Nat.card (Node s) :=
  Nat.card_le_card_of_injective (fun x : f.B => f.node (x, 0))
    (fun _ _ h => congrArg Prod.fst (f.node.injective h))

namespace Space

variable {g : TCGrid} (h : Space s g)

include h

theorem smallWidth : s.b ≤ g.w := by
  calc
    _ ≤ s.b^6 := by simpa using Nat.pow_le_pow_right h.positive (by decide : 1 ≤ 6)
    _ ≤ _ := h.square.trans h.wide

variable {u : ℕ} (f : Fibration s u)

theorem benches : Nat.card f.B ≤ g.N := (benchSize f).trans h.nodes

theorem benchRows {T : Type} (ht : Light s T) : Nat.card (f.B × T) ≤ g.N := by
  refine le_trans ?_ (h.stubs ht)
  rw [Nat.card_prod, Nat.card_prod]
  exact Nat.mul_le_mul_right _ (benchSize _)

theorem pinSlots {d} {S : Schema s d u} (fit : S.Fits (s.b^2)) : Light s S.P := by
  rw [Light, Nat.card_eq_fintype_card]
  exact fit.pins.trans (Nat.pow_le_pow_right h.positive (by decide))

end Space

/-! ## Summing within groups -/

namespace Desk

variable [Fees] [Fees.Laws] {γ : Type} {D : Desk γ} {i : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]

open scoped Classical

theorem Count.group {f : γ → I → ℕ} (hf : D.Count i f)
    (group : I → J) (rows : D.Rows J) :
    D.Count (i+1) (fun a x => ∑ y, if group y = x then f a y else 0) := by
  have ask := D.number _ rows (numberOf_fits rows)
  have key := ask.reindex group hf.rows
  refine ((ask.sumEq key hf).congr (fun a x => ?_)).mono (by omega)
  simp only [numberOf_inj.eq_iff]

theorem Count.byFirst {f : γ → I × J → ℕ} (hf : D.Count i f) (rows : D.Rows I) :
    D.Count (i+1) (fun a x => ∑ y, f a (x, y)) := by
  refine (hf.group Prod.fst rows).congr (fun a x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem Count.bySecond {f : γ → I × J → ℕ} (hf : D.Count i f) (rows : D.Rows J) :
    D.Count (i+1) (fun a y => ∑ x, f a (x, y)) := by
  refine (hf.group Prod.snd rows).congr (fun a y => ?_)
  simp [Fintype.sum_prod_type]

theorem Count.total {f : γ → I → ℕ} (hf : D.Count i f) (rows : D.Rows Unit) :
    D.Count (i+1) (fun a (_ : Unit) => ∑ x, f a x) := by
  refine (hf.group (fun _ => ()) rows).congr (fun a x => ?_)
  simp

theorem Symbol.every {p : γ → I × J → Bool} (hp : D.Symbol i p) (rows : D.Rows I) :
    D.Symbol (i+2) (fun a x => decide (∀ y, p a (x, y) = true)) := by
  have s := (hp.map (!·)).toNat.byFirst rows
  refine (s.compare (D.zeros rows)).congr (fun a x => ?_)
  simp

end Desk

end Motion
end OAI.Geometry.Langlands.EF.Shrink
