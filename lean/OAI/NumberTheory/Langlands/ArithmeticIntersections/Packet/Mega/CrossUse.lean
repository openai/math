module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Cross
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports

/-! # Cross consequences -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith
open scoped Pointwise

theorem LocatedIn.fst {P Q : Type*} [SMul Sym P] [SMul Sym Q] {x : P × Q} {z}
    (h : LocatedIn z x) : LocatedIn z x.1 :=
  let ⟨t,a,b,c⟩ := h
  ⟨t,a,b,fun g h => congrArg Prod.fst (c g h)⟩

theorem LocatedIn.snd {P Q : Type*} [SMul Sym P] [SMul Sym Q] {x : P × Q} {z}
    (h : LocatedIn z x) : LocatedIn z x.2 :=
  let ⟨t,a,b,c⟩ := h
  ⟨t,a,b,fun g h => congrArg Prod.snd (c g h)⟩

variable {R : Arith} {W : Wires R} {M : Mega W} [M.Quality]

theorem exists_split (M : Mega W) [M.Quality] {P Q : Type*} [SMul Sym P] [SMul Sym Q]
    {p : P} {q : Q} (d : Apart p q) :
    ∃ z, Zone z ∧ Zone zᶜ ∧ LocatedIn z p ∧ LocatedIn zᶜ q ∧ Nonempty (M.Split z) := by
  obtain ⟨s,t,a,b,c,f,h⟩ := d
  obtain ⟨z,i,j,k,l⟩ := exists_zone a b h
  exact ⟨z,i,j,⟨s,a,k,c⟩,⟨t,b,l,f⟩,M.quality.split i j⟩

variable {g : M.space.Gauge} {A B X Y : Cut M.space}

theorem Realizes.height_cross [HaveCross] (r : M.Realizes g)
    (hX : X ≤ A) (hY : Y ≤ B) (d : Apart (A,X) (B,Y)) (hab : A.Bare ∨ B.Bare)
    (ha : g.cut A ≠ ⊤) (hb : g.cut B ≠ ⊤) (hx : g.cut X ≠ ⊤) (hy : g.cut Y ≠ ⊤) :
    (g.cut (X ⊗ᵤ B ⊔ A ⊗ᵤ Y) : EReal) =
      ↑((g.cut X).toReal * (B.rk - Y.rk) +
        (A.rk - X.rk) * (g.cut Y).toReal +
        (g.cut A).toReal * Y.rk + X.rk * (g.cut B).toReal) := by
  obtain ⟨_,_,_,sa,sb,⟨c⟩⟩ := M.exists_split d
  exact (HaveCross.cross c r hX hY hab sa.fst sb.fst sa.snd sb.snd ha hb hx hy).height

variable [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
    {z : Set Wire} {c : M.Split z} {v : M.S.Place}
    (s : Specialization v) [s.Good]

theorem Cross.marginLaw (h : Cross c g A B X Y)
    (p : v.system c.tillL) (q : v.system c.tillR) :
    M.margin s (c.pointLR p q) (X ⊗ᵤ B ⊔ A ⊗ᵤ Y) =
      M.margin s (c.pointL p) X * (B.rk - Y.rk) +
        (A.rk - X.rk) * M.margin s (c.pointR q) Y +
        M.margin s (c.pointL p) A * Y.rk + X.rk * M.margin s (c.pointR q) B := by
  have hc := h.prize s (BT.shift p (-Ranked.rk p)) (BT.shift q (-Ranked.rk q))
  simpa only [margin_eq, Split.pointLR, Split.pointL, Split.pointR, Port.rk_sys,
    LMS.rk_act, LMS.rk_mul, neg_add, LMS.shift_mul_shift, LMS.act_shift, Port.sys_shift] using hc

theorem Realizes.margin_zero [HaveCross] (r : M.Realizes g)
    (p : v.system c.tillL) (sy : LocatedIn zᶜ Y) (hy : g.cut Y ≠ ⊤) :
    M.margin s (c.pointL p) Y = 0 := by
  have su : LocatedIn z (Cut.unit : Cut M.space) :=
    ⟨∅, Local.empty, Set.empty_subset _, Supports.unitK⟩
  have hu : g.cut Cut.unit ≠ ⊤ := by rw [RawPP.Height.cut_unit]; exact ENNReal.zero_ne_top
  have h := (HaveCross.cross c r le_rfl le_rfl (.inl Cut.bare_unit) su sy su sy hu hy hu hy).marginLaw
    s p 0
  rw [sup_idem, Cut.unit_tensor, c.pointLR_zero_right, show c.pointR 0 = 0 from Port.sys_zero ..,
    ← Cut.axis_singleton_zero] at h
  simpa using h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
