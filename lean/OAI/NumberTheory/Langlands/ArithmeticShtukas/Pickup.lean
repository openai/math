module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Straight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Toll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionEndShelter

/-!
Pickup guarantee used when trying to retrieve at a larger finite level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

/-- Presentation of `V` as `W` years followed by horizontal Main. -/
structure Manifest {H : Type} (V : UFrame J) (W : UFrame H) where
  flat : (W.bind fun _ => mainU).Reindex V
  bij : Function.Bijective flat
  row : J → H
  read (i k) : row (flat ⟨i,k⟩) = i

namespace Manifest
variable {H : Type} {W : UFrame H} (M : Manifest V W)

def Meets (b : U.Branch V) :=
  ∃ t : H → I, ∀ i k, b.base (M.flat ⟨i, k⟩) = t i

def Main (t : Tempo V) :=
  ∀ᶠ i in W.f, t.Sync (fun j => M.flat ⟨i, j⟩) mainTempo

end Manifest

namespace Service

def Pickup (S : Finset Nat.Primes) (u : Traffic R G s)
    (d : Donor K) (Q : Service g.setup L d.p) (r : Q.RHitch R)
    (h : Q.GHitch K G s) (a : Q.film.Tariff D) : Prop :=
  ∀ {I J H : Type} {U : UFrame I} {V : UFrame J} {W : UFrame H}
    (b : U.Branch V) (M : Manifest V W) (x y : Lander g K s H) (v : H → Vista g K)
    (c : I → Multiplier) (p : Spark g) (i : G.Pad U) (j : R.Pad V),
  let lead := x.map M.row
  let land : County g K J := .long (lead.solo (v ∘ M.row))
  let q := (p.spin V (y.lag ∘ M.row)).toRamp

  W.CI → M.Meets b → x.d = d → x.Parks y W v → y.Parks x W v →
  g.Soars S s b lead → Lags.Fresh b lead.k → p.Short →
  g.Twine s b lead.motion (p.ramp I) q →
  G.GApt (p.ramp I) i → R.RApt land q j →
  i.tempo.roll b ≤ j.tempo → M.Main j.tempo →
  (D.dispatch (u.fly b lead.motion) (R.rPatch land q) p.face p.face i j).pull
      (Q.toll r a (c ∘ b.base) p.face q lead.visit j) =
    (Q.tips d h a).read c p i

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
