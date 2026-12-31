module

public import OAI.Geometry.Langlands.EF.Assembly.Outer.Fabric
import OAI.Geometry.Langlands.EF.Universal.Pad

/-!
# Constructing a router fabric by layout
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Outer

structure Sized (d : Shape) (α : Type) [Bits α] : Prop where
  span : d.span * d.s.H = src d.s * d.s.Q
  cable : d.busWidth * d.s.H = bus d.s d.m * d.s.Q
  axis : d.x * d.span = d.s.e / d.s.H
  side : d.y * d.span = width α + 2 * d.busWidth
  reply : d.x * (slots d.s * d.s.Q) = d.s.r + d.s.r / d.s.T
  address : d.count * slots d.s ≤ G d.s

namespace Layout

variable (d : Shape)

abbrev StripPos := Fin d.span
abbrev CablePos := Fin d.busWidth
abbrev SidePos (α : Type) [Bits α] := pos α ⊕ (Bool × CablePos d)
abbrev AllPos (α : Type) [Bits α] := pos (d.Port α) ⊕ (Bool × CablePos d)
abbrev Block {α : Type} [Bits α] (p : Page.Layout d.s (d.Port α)) :=
  Fin p.high × PartId d.s

variable {d} {α : Type} [Bits α] {p : Page.Layout d.s (d.Port α)} {e : Flatten d.s}

def lane (p : Page.Layout d.s (d.Port α)) (e : Flatten d.s) :
    Block d p × Fin d.s.Q ≃ d.s.Lane :=
  (Equiv.prodAssoc ..).trans (((Equiv.refl _).prodCongr e.symm).trans p.lane)

structure Plan (d : Shape) {α : Type} [Bits α] (p : Page.Layout d.s (d.Port α)) where
  axis : Fin d.x × StripPos d ≃ pos d.AxisWord
  side : Fin d.y × StripPos d ≃ SidePos d α
  cable : CablePos d × Block d p ≃ Fin (bus d.s d.m)
  srcs : Fin (src d.s) ≃ StripPos d × Block d p

theorem plan (h : Sized d α) (p : Page.Layout d.s (d.Port α)) (e : Flatten d.s) :
    Nonempty (Plan d p) := by
  have hq : 0 < d.s.Q := by rw [d.s.Q_eq]; exact Nat.two_pow_pos _
  have hl : Nat.card (Block d p) * d.s.Q = d.s.H := by
    simpa only [Nat.card_prod, Nat.card_fin, Scale.card_lane] using Nat.card_congr (lane p e)
  refine ⟨⟨Classical.choice (Finite.card_eq.mp ?_), Classical.choice (Finite.card_eq.mp ?_),
    Classical.choice (Finite.card_eq.mp ?_), Classical.choice (Finite.card_eq.mp ?_)⟩⟩
  · change _ = width d.AxisWord
    simpa [StripPos, Shape.AxisWord, Nat.card_prod] using h.axis
  · simpa [SidePos, StripPos, CablePos, width, Nat.card_prod, Nat.card_sum,
      show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] using h.side
  · apply Nat.eq_of_mul_eq_mul_right hq
    simpa only [CablePos, Nat.card_prod, Nat.card_fin, mul_assoc, ← hl] using h.cable
  · apply Nat.eq_of_mul_eq_mul_right hq
    simpa only [StripPos, Nat.card_prod, Nat.card_fin, mul_assoc, ← hl] using h.span.symm

namespace Plan

variable (P : Plan d p)

open Equiv

def arrange : d.Index × StripPos d ≃ AllPos d α :=
  (sumProdDistrib ..).trans <| (sumCongr
    ((prodAssoc ..).trans (((Equiv.refl _).prodCongr P.axis).trans (sigmaEquivProd ..).symm))
    P.side).trans (sumAssoc ..).symm

def coord : AllPos d α × Block d p ≃ Coord d.s d.m p.count :=
  (sumProdDistrib ..).trans <| sumCongr
    ((prodAssoc ..).symm.trans (p.packet.symm.prodCongr (.refl _)))
    ((prodAssoc ..).trans ((Equiv.refl _).prodCongr P.cable))

def map : d.Index × Fin (src d.s) ≃ Coord d.s d.m p.count :=
  ((Equiv.refl _).prodCongr P.srcs).trans <| (prodAssoc ..).symm.trans <|
    (P.arrange.prodCongr (.refl _)).trans P.coord

def cablePoint (e : Flatten d.s) :
    Fin (bus d.s d.m) × Fin d.s.Q ≃ d.s.Lane × CablePos d :=
  (P.cable.symm.prodCongr (.refl _)).trans <| (prodAssoc ..).trans <|
    ((Equiv.refl _).prodCongr (lane p e)).trans (prodComm ..)

def tie (e : Flatten d.s) : (d.s.Lane → d.Cable) ≃ Bus d.s d.m :=
  (curry ..).symm.trans <| (arrowCongr (P.cablePoint e).symm (.refl Bool)).trans (curry ..)

theorem tie_eq (b) (k : CablePos d) (i : Block d p) (a) :
    P.tie e b (P.cable (k,i)) a = b (lane p e (i,a)) k := by
  let t := P.cable.symm (P.cable (k,i))
  change b (lane p e (t.2,a)) t.1 = _
  simp [t]

def get (z : d.Port α) (b : d.Cable) : AllPos d α → Bool :=
  Sum.elim (bits z) (fun t => b t.2)

theorem get_coord (z : d.s.Lane → d.Port α) (b : d.s.Lane → d.Cable)
    (k : AllPos d α) (i : Block d p) (a) :
    get (z (lane p e (i,a))) (b (lane p e (i,a))) k =
    stream e (p.pins z) (P.tie e b) (P.coord (k,i)) a := by
  rcases k with k|⟨_,k⟩
  · change bits _ k = (p.pins z) (p.packet.symm (k,i.1))
      (e.symm (i.2,a)).1 (e.symm (i.2,a)).2
    rw [Page.Layout.pins, Equiv.apply_symm_apply]
    rfl
  · exact (P.tie_eq b k i a).symm

def feed (j : d.Index) (y : d.Port α × d.Cable) : d.Strip :=
  fun k => get y.1 y.2 (P.arrange (j,k))

theorem feed_wire (j) : Rewire (P.feed j) := by
  unfold feed
  refine Rewire.pi fun k => ?_
  cases P.arrange (j,k) with
  | inl i => exact (Rewire.eval i).comp (Rewire.bitFunc.comp .fst)
  | inr i => exact (Rewire.eval i.2).comp .snd

def sideways (i : Fin d.y) (t : α) (b : d.Cable) : d.Strip :=
  fun k => Sum.elim (bits t) (fun r => b r.2) (P.side (i,k))

theorem feed_side (i z b) : P.feed (.inr i) (z,b) = P.sideways i z.2 b := by
  funext k
  change get z b ((sumAssoc ..).symm (.inr (P.side (i,k)))) =
    Sum.elim (bits z.2) _ (P.side (i,k))
  cases P.side (i,k) <;> rfl

def unpack (e : Flatten d.s) (s : d.s.Lane → d.Strip) (j : Fin (src d.s)) :
    Chunk d.s :=
  fun a => s (lane p e ((P.srcs j).2,a)) (P.srcs j).1

end Plan

end Layout

theorem fabric {d : Shape} {α : Type} [Bits α] (h : Sized d α)
    (p : Page.Layout d.s (d.Port α)) (e : Flatten d.s) :
    Nonempty (Fabric d p e) := by
  obtain ⟨P⟩ := Layout.plan h p e
  have hb : width (Fin d.x → d.Reply) = width (BitVec d.s.r × d.Spill) := by
    simpa [Shape.Spill, Shape.Reply, Chunk] using h.reply
  obtain ⟨g, -, hg⟩ := Universal.rewire_equiv hb
  refine ⟨{
    bundle := g
    bundle_wire := hg
    map := P.map
    addr := ?_
    tie := P.tie e
    feed := P.feed
    feed_wire := P.feed_wire
    unpack := P.unpack e
    unpack_wire := Rewire.pi fun j => Rewire.pi fun a =>
      (Rewire.eval (P.srcs j).1).comp (.eval (Layout.lane p e ((P.srcs j).2,a)))
    unpack_eq := ?_
    stripe := fun i r k => bits r (P.axis (i,k))
    sideways := P.sideways
    axis := fun _ _ _ _ => rfl
    side := P.feed_side
  }⟩
  · refine (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb ?_)
    simpa [Nat.card_prod] using h.address
  · intro z b i j
    funext a
    exact P.get_coord (e := e) z b (P.arrange (i,(P.srcs j).1)) (P.srcs j).2 a

end OAI.Geometry.Langlands.EF.Assembly.Outer
