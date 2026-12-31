module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares.Project
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Downstairs

/-!
Fixed set-theoretic model of loading in an EP cabin. We define the
cut through the raw cloud; a construction by arrows yields this set as
soon as their ranges have these raw spreads.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares
noncomputable section
open scoped Ac
open LatticeModifications Place Display Yard Cloud Dust

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}

open Showroom
variable (m : Actual B p) (c : Cabin) (w : Height)

abbrev spot (X : static m c) :=
  (loft m c).W.aperture w X

abbrev localSpot (X : static m c) (j : c.J) :=
  m.A.op.W.aperture w (room m.A c.V j X)

def load (X : static m c)
    (s : ∀ j, Sb (localSpot m c w X j)) : Sb (spot m c w X) :=
  ((loft m c).spread w X).symm
    (sendSub m.A c.V w X (fun j => m.A.op.spread w _ (s j)))

theorem spread_load (X : static m c) (s : ∀ j, Sb (localSpot m c w X j)) :
    (loft m c).spread w X (load m c w X s) =
      sendSub m.A c.V w X (fun j => m.A.op.spread w _ (s j)) :=
  OrderIso.apply_symm_apply ..

abbrev pagePort := (m.armor.port w).pull m.wire

def Packs : Prop :=
  ∃ s : Pack c.J (pagePort m w) (loftPort m c w),
    ∀ (X : B.N.op) u, s.sp u = load m c w (spool m c X) u

def Packs.pack {m : Actual B p} {c : Cabin} {w : Height} (h : Packs m c w) :
    Pack c.J (pagePort m w) (loftPort m c w) where
  sp {X} := load m c w (spool m c X)
  sends f a b := by
    have e := h.choose_spec
    have g := h.choose.sends (a := a) (b := b) f
    rw [e,e] at g
    exact g
  cyl Y a := by
    have e := h.choose_spec
    have g := h.choose.cyl Y a
    rw [e,e] at g
    exact g

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares
