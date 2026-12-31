module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tips
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ParadeRhythm.Rhythm
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.ScanSleeve

/-!
# Tip persistence for the motion method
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

structure Tips.Resilient (a : Tips D G) : Prop where
  through {I : Type} {U : UFrame I} {p : Spark g} {i : G.Pad U} :
    p.Short → G.GApt (p.ramp I) i → ∀ c,
    (G.hub D p.face i).Through (orth p.face).base (a.read c p i)
  walk {I : Type} {U : UFrame I} {p : Spark g} {i j : G.Pad U} :
    p.Short → G.GApt (p.ramp I) i → G.GApt (p.ramp I) j → i.tempo ≤ j.tempo → ∀ c,
    (D.walk (G.years I) (G.gPatch (p.ramp I)) p.face p.face i j).pull
      (a.read c p j) = a.read c p i
  echo {I J : Type} {U : UFrame I} {V : UFrame J} {p : Spark g} {i : G.Pad U}
      {f : V.Reindex U} {t : Tempo V} :
    p.Short → G.GApt (p.ramp I) i → G.GApt (p.ramp J) (i.piece f t) →
    i.tempo.Sync f t → ∀ c,
    (D.echo (G.years I) f p.face i.data).pull
      (a.read (c ∘ f) p (i.piece f t)) = a.read c p i
  scan {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M} {V : ∀ k, UFrame (J k)}
      {r : ParadeRhythm X V U} {p : Spark g} {i : G.Pad U} :
    p.Short → G.GApt (p.ramp I) i → X.CI → Function.Bijective r.f →
    (∀ᶠ k in X.f, G.GApt (p.ramp (J k)) (r.pad G i k)) →
    (∀ᶠ k in X.f, i.tempo.Sync (r.row k) (r.beat k)) → ∀ c,
    D.ScanSleeve (G.years I) r.f p.face i.data (a.read c p i)
      (fun k => a.read (c ∘ r.row k) p (r.pad G i k))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
