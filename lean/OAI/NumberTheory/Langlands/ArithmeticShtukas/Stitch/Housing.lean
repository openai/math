module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Powered
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Terms
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut

/-!
# Booking house syntax
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain
open UpperHalfPlane

structure House (W : Type) (Y : Dial) where
  fee : W → (Y.C.Obj → ℝ)
  home : ℚ → Set Y.C.Obj

def Fair (Y : Dial) (p : Y.C.Obj → ℝ) : Prop :=
  IsCharge (C := Y.C.triCat) p ∧ ∃ m ≥ (0:ℝ), ∀ v, |p v| ≤ m * (Y.price I).mass v

structure Booth (W M : Type) (Y : Dial) where
  cache : Dial
  house : House W cache
  badge : Rigging
  parcel : Parcel M cache Y
  terms : Terms M W

variable {W M : Type} {Y : Dial}

structure Booth.OK (b : Booth W M Y) (K : Set W) (j : House W Y) : Prop where
  ready : b.badge.OK
  meter : b.badge.meter.g ≤ b.terms.grid.g
  grid : b.terms.grid.ready (heights b.cache)
  fees (w) : Fair b.cache (b.house.fee w)
  okay (w) : w ∈ b.terms.ok
  lights {w} : w ∈ K → w ∈ b.terms.light
  backs : Cargo b.parcel b.terms b.house.fee j.fee

section
variable {X : Dial}
structure Bridge (X C : Dial) where
  send : X.C ⟶ C.C
  back : C.C ⟶ X.C

structure Bridge.Fits {C : Dial} (i : House W X) (j : House W C) (p : Bridge X C) : Prop where
  send : X.Shows C p.send 1
  back : C.Shows X p.back 1
  fees (w v) : i.fee w (p.back.obj v) = j.fee w v
  sent (w v) : j.fee w (p.send.obj v) = i.fee w v
  scalary : Scalary (heights C) (p.back ≫ p.send).h 1
  home (t) {v} : v ∈ i.home t → ∃ v' ∈ j.home t, Nonempty (p.send.obj v ≅ v')
end

/-- Choice of S for each submask, including the main mask. The
T tick y is fixed together with the task t.mask etc. -/
structure Lotron (d : ℕ) (M : Type) (C Y : Dial) where
  S : M → Nick M C.C Y.C
  T : Nick M C.C C.C
  line : Cable d C Y

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
