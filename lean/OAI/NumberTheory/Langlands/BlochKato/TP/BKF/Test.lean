module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.LocalBasic
public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Sets.Closeds

/-!
## Input algebra for cospecialization

An aligned-edge test for period comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open TopologicalSpace

variable (p : ℕ) [Fact p.Prime]

structure Test (R : Type*) [CommRing R] where
  x : AinfC p →+* R
  y : AinfC p →+* R
  mask : Clopens (Gp p) → Localization.Away (x (z p))

variable {p} {R : Type*} [CommRing R]

namespace Test

variable (T : Test p R)

abbrev Z := T.x (z p)
abbrev Y := T.y (z p)
abbrev S := Localization.Away T.Z
abbrev loc := algebraMap R T.S

/-- Integral closeness after clopen splitting. -/
def Close : Prop := ∀ (a b : unitBall (Tilt p (Cp p))) (g : Gp p),
  b.val = g • a.val →
  ∃ (U : Clopens (Gp p)), g ∈ U ∧ ∃ L : ℕ, ∀ n : ℕ,
    ∃ r : R, r ∈ (Ideal.span {↑p, T.Z}) ^ n ∧
      T.loc r = T.mask U * T.loc (T.Z ^ L *
        (T.y (WittVector.teichmuller p a) - T.x (WittVector.teichmuller p b)) ^ n)

def RatioBound (h : R) : Prop :=
  (∃ n : ℕ, h ∣ T.Z ^ n) ∧ (∀ m : ℕ, T.Z ^ m ∣ h * T.Y ^ m)

/-- Condition on the least frequency at which one can transport. -/
def Clean (i : ℤ) : Prop := ∀ j : ℤ, i ≤ j → Associated (T.x (ξ p j)) (T.y (ξ p j))

structure Sound : Prop where
  regular : IsRegular (p : R)
  regular_z (a : R) : (p : R) ∣ T.Z * a → (p : R) ∣ a
  complete : IsAdicComplete (Ideal.span {(p : R), T.Z}) R
  mask_bot : T.mask ⊥ = 0
  mask_top : T.mask ⊤ = 1
  mask_inf (U V) : T.mask (U ⊓ V) = T.mask U * T.mask V
  mask_compl (U) : T.mask Uᶜ = 1 - T.mask U
  close : T.Close
  ratio : ∃ h, T.RatioBound h
  ratio_rev : ∃ c : ℕ, ∀ m : ℕ, T.Y ^ m ∣ T.Z ^ (m + c)
  clean : ∃ i, T.Clean i

/-- Cost to split into the indicated clopens, e.g. a finite Galois quotient. -/
def MaskBound (A : Finset (Clopens (Gp p))) (g : R) : Prop :=
  (∃ n : ℕ, g ∣ T.Z ^ n) ∧
  (∀ U ∈ A, ∃ r : R, T.loc r = T.loc g * T.mask U)

end Test
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
