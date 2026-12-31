module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Performance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Crosswalk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pickup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.MotorAct

/-!
# Zebra requirements

The two comparison goals outstanding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

variable {w : Street g K L}

namespace Estate

variable (b : Estate w)

variable {I : Type} {U : UFrame I}

open scoped Classical in
/-- Unrestricted donor index for crosswalk statements. -/
def fare (S : Finset Nat.Primes) (s : Stage g.d.N)
    (p : Spark g) (i : (w.G S s).Pad U) (c : I → Multiplier) (d : Donor K) :
    ((w.G S s).hub w.D p.face i).C.Obj → ℂ :=
  if hd : d.p ∉ g.S₀ then (b.tips S s d hd).read c p i else 0

lemma fare_eq (S s p) (i : (w.G S s).Pad U) (c d) (hd : d.p ∉ g.S₀) :
    b.fare S s p i c d = (b.tips S s d hd).read c p i := by
  unfold fare; rw [dite_eq_left hd]

structure Zebra : Prop where
  pickup {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) (s) (d : Donor K) (hd : d.p ∉ S) :
    (w.Q d (at_base hS hd)).Pickup S (w.traffic S s) d
      (w.r d (at_base hS hd)) (w.h S s d (at_base hS hd)) (b.a d (at_base hS hd))
  crosswalk {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) (s)
      {I : Type} {U : UFrame I} {p : Spark g} {i : (w.G S s).Pad U} :
    p.Short → (w.G S s).GApt (p.ramp I) i → ∀ c,
    Crosswalk b.galaxy S s (b.fare S s p i c)
      (fun x z => ((w.traffic S s).turn w.D p i z).h.obj x)

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
