module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Band.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisLog

/-!
# Hypotheses on branches and logarithm

For transport we work on a single "branch": a set of labels
supporting the two-point comparison, ultimately a part of the
profile over which the period prescription is single-valued.

We also take the logarithmic offsets as input, including at the boundary.
(This is only needed beyond the crystalline case.)

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open Common.Hodge BSD.P3 AInf Function Filter

variable {p : Nat.Primes} {R S : Type} [CommRing R] [CommRing S]

/-- Logarithm input for period evaluation at a leg. -/
def logLeg (p : Nat.Primes) (i : ℤ) : BDRPlus p :=
  algebraMap _ _ ((p:ℚ_[p])^(-i)) * BDRPlus.lambda p

namespace Band

variable (u : Band p R)

/-- Labels for comparison. -/
structure Labels where
  L : Set (Gp p)
  covered : u.Covered L
  constants {i} {S : Type} [CommRing S] {f : R →+* S} {x y : BDRPlus p →+* S}
    (t : u.Twin i f x y)
    (a b : PadicAlgCl p) (hab : ∀ g ∈ L, g b = a) :
    x (algebraMap _ _ a) = y (algebraMap _ _ b)

/-- Logarithmic shift, both on disks and as a sequence (scaled
by the growing powers of p). -/
structure Shift where
  b (c : Cut p) : u.H c
  res {c d : Cut p} (le : d.a ≤ c.a) : u.resH le (b c) = b d
  phase : u.horizon.B
  proj (n : ℕ) : u.horizon.proj n phase =
    (p:u.rimN n) ^ u.m n * u.rim (u.stage n) (b (u.stage n))

variable {u}

structure Shift.TrueLog (s : u.Shift) : Prop where
  twin (c : Cut p) {i} (hi : i < c.j)
    {S : Type} [CommRing S] (f : u.H c →+* S) {x y : BDRPlus p →+* S}
    (t : u.Twin i (f.comp (u.hole c)) x y) :
    f (s.b c) = y (logLeg p i) - x (logLeg p i)
  arc {S : Type} [CommRing S] [IsLocalRing S] [IsAdicComplete (pIdeal p S) S]
    (hs : IsRegular (p:S)) (f : u.horizon.B →+* S)
    {g} (hg : u.Near (u.shadow f) g) :
    f s.phase = f (u.arc .toX (kappa p g • ACris.t p))

def Shift.Pole (s : u.Shift) (w : R) (c : Cut p) : Prop :=
  ∀ n : ℕ, u.hole c w * s.b c ^ n ∈ (u.punct c).range

variable (u)

/-! ## Trivial data for crystalline comparison -/

def noShift : u.Shift where
  b _ := 0
  res _ := map_zero _
  phase := 0
  proj _ := by rw [map_zero, map_zero, mul_zero]

def allLabels (h : u.Covered Set.univ) : u.Labels where
  L := Set.univ
  covered := h
  constants t a b hab := by
    have e : b = a := hab 1 trivial
    subst b
    obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr (fun _ => hab _ trivial)
    rw [← IsScalarTower.algebraMap_apply]
    exact (t.rat _).symm

end Band
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
