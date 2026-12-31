module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bid
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport

/-!
# Launching an ordinary horizontal motion

The room comparison must land at the same *total scale* on both sides
(usually all scales are 1).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG Probe Lab

variable {I J D ι : Type} [AddCommGroup D] {M : Machine I} {N : Machine J}
variable {P : Playbill M D ι} {Q : Playbill N D ι}
variable {G H : Graph}

namespace Leg

variable {T : Type} [SmallCategory T]
variable (a : Leg P G T) (L : Lab ι) (m : Seal.Mode)

abbrev rep := ((P.scene L).gen m).pre a.seed

def Dense := (P.scene L).Dense m a.seed

end Leg

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
variable {a : Leg P G (Line ℚ d)} {b : Leg Q H (Line ℚ d)}
variable {B : Bridge M N} {v : G.Obj → H.Obj}

def Leg.Paid (a : Leg P G (Line ℚ d)) (s : Stencil σ ι) (r : ℝ) :=
  a.count.Valid P s r a.seed ∧
  s.route.Enters (orthant σ) P.test.cone

namespace Trip

def Fair (L : Lab ι) (t : Trip B v a b) :=
  (∃ n, P.Polished L n) ∧
  (∃ n, Q.Polished L n) ∧
  ∃ s x y r u, s.Covers L ∧ a.Paid s x ∧ b.Paid s y ∧
    0 < r ∧ 0 < u ∧ t.post.L.Scales r ∧ t.post.R.Scales u ∧ x*r = y*u

variable {L : Lab ι} {m : Seal.Mode}

def PaidOff (a : Leg P G (Line ℚ d)) (k : Bid v (b.rep L m))
    (F : ((P.scene L).sec m).C ⟶ ((Q.scene L).sec m).C) :=
  ((P.scene L).sec m).Passport ((Q.scene L).sec m) (.id _) 1 F ∧
  Nonempty ((a.rep L m).post F.h ≅ k.rep)

end Trip

class SailLaw : Prop where
  sail {I J D ι : Type} [AddCommGroup D] {M : Machine I} {N : Machine J}
    {P : Playbill M D ι} {Q : Playbill N D ι}
    {G H : Graph} {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Leg P G (Line ℚ d)} {b : Leg Q H (Line ℚ d)}
    {B : Bridge M N} {v : G.Obj → H.Obj}
    {t : Trip B v a b} {L : Lab ι} (m : Seal.Mode) (h : t.Fair L) :
    t.right.Crisp (b.rep L m) (probeHigh d) ∧
    (a.Dense L m → ∀ k : Bid v (b.rep L m), k.Solves t.rein → ∃ F, Trip.PaidOff a k F)

def Trip.route [SailLaw] {t : Trip B v a b} {L : Lab ι} {m : Seal.Mode}
    (h : t.Fair L) {k : Bid v (b.rep L m)} (ok : k.Solves t.rein)
    (F : ((P.scene L).sec m).C ⟶ ((Q.scene L).sec m).C)
    (i : (a.rep L m).post F.h ≅ k.rep) :
    t.rein.Route (a.rep L m) (b.rep L m) (probeHigh d) F.h :=
  ⟨(SailLaw.sail m h).1, ok.ride, i⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
