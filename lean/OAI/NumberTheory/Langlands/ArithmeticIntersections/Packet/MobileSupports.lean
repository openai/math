module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosed

/-!
Predicate subsystems for supports and apartness.

For direct proofs use
`h.imp (fun g e => by simp [e])` for a unary operation,
`(h.prod k).imp (by simp; intro g e e'; simp [e,e'])` for binary
(adapt second tactic e.g. if `simp` finished).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {R : Type} [CommRing R] [LinearOrder R]

theorem RawSpace.supported (S : RawSpace R) {a} (p : S.pred a) : Supported p :=
  S.exists_local p

namespace MobilePP

variable (S : MobilePP R)

def supportedOn (s : Set Wire) : S.Closed where
  mem := Supports s
  top := .of_fixed (by simp)
  bot := .of_fixed (by simp)
  sup hp hq := fun g hg => by rw [S.smul_sup, hp g hg, hq g hg]
  inf hp hq := fun g hg => by rw [S.smul_inf, hp g hg, hq g hg]
  map f _ hp := hp.imp (fun g e => by simp [e])
  pre f _ hq := hq.imp (fun g e => by simp [e])

@[simp] theorem supportedOn_mem (s) {a} (p : S.pred a) :
    (S.supportedOn s).mem p ↔ Supports s p := .rfl

variable {X : Type*} [MulAction Sym X]

def away (x : X) (hx : Supported x) : S.Closed where
  mem p := Apart x p
  top := hx.apart (.of_fixed (by simp))
  bot := hx.apart (.of_fixed (by simp))
  sup hp hq := (hp.prod hq).imp (by simp; intro g e e'; simp [e,e'])
  inf hp hq := (hp.prod hq).imp (by simp; intro g e e'; simp [e,e'])
  map f _ hp := hp.imp (fun g e => by simp [e])
  pre f _ hq := hq.imp (fun g e => by simp [e])

@[simp] theorem away_mem (x : X) (hx) {a} (p : S.pred a) :
    (S.away x hx).mem p ↔ Apart x p := .rfl

end MobilePP
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
