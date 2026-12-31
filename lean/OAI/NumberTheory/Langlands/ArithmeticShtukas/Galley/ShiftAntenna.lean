module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail

/-!
# Inlet antennas

To shift paired apertures by an oar, prefix their reel comparison
by the bud comparison at that word (with unit payload).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}
    {F : Face} {L N : Layout S}
    {D : Dock z F N} {E : Dock w F N} {θ : Enh D.D E.D}

variable {σ : Type} {d : σ → ℕ} {a : Aperture z F d} {a' : Aperture w F d}

abbrev Oar.folio (T : Wake H D E θ) (k : Oar z F L N) :=
  (T.bud (k.v.enlarge k.roles) (tUnit _) (tUnit _) H.helm.unit).box

@[instance_reducible]
def Antenna.shift (r : Antenna H a a') (T : Wake H D E θ) (k : Oar z F L N) :
    Antenna H (a.shift k.v) (a'.shift (k.shadow T).v) where
  agreement := by
    simp only [Aperture.shift, r.agreement]
    rfl
  stamp := r.stamp
  reel t := (k.folio T).mul (r.reel t)
  tick f := by exact (r.tick f).wl (k.folio T)

@[instance_reducible]
def Strap.inlet (s : Strap z g F L N) (T : Wake H D E θ) (r : Antenna H a a') :
    Antenna H (s.left.inlet a) ((s.right T).inlet a') :=
  match s with
  | .boost _ | .lay .. => r
  | .insert _ k _ => r.shift T k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
