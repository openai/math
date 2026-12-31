module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ClaimSample
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spray

/-!
# Sample through a constant schedule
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

variable {P : Nat.Primes} {D : Depot L}

namespace Service

variable (Q : Service g.setup L P)

open Rush.Film Lab

variable {y : ℕ → g.setup.QuakeShape}
variable {r : Q.RHitch R} {h : Q.GHitch K G s}

variable {Q} {a : Q.film.Tariff D} {A B : Face} {v : ℝ}
variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

variable {H : Type} {X : UFrame H} {I' J' : H → Type}
    {U' : ∀ h, UFrame (I' h)} {V' : ∀ h, UFrame (J' h)}
    {f : (X.bind U').Reindex U} {z : (X.bind V').Reindex V}
    {t : ∀ h, Tempo (U' h)} {v' : H → ℝ}
variable [SplitLaw]

abbrev aft (U : UFrame I) (V : UFrame J) :=
  UFrame.Branch.left U (fun _ => V)

lemma spreadClaim {α : h.Guide} (m : J → s.Packet → TimeGroup K) (c : I → Multiplier)
    (T : J → Terrain Q.scope y) {i : G.Pad U}
    (u : Q.GSlip α a (aft U V) (fun x => m x.2) (c ∘ Sigma.fst) A B (fun x => T x.2) i v)
    (l : D.Law) (ci : X.CI) (bf : Function.Bijective f)
    (pos : PosRate X v') (sync : ∀ᶠ h in X.f, i.tempo.Sync (f.piece h) (t h))
    (rows : ∀ᶠ h in X.f,
      Q.GSlip α a (aft (U' h) V) (fun x => m x.2)
        ((c ∘ f.piece h) ∘ Sigma.fst) A B (fun x => T x.2) (i.piece (f.piece h) (t h)) (v' h)) :
    D.ScanSleeve (G.years I) f A i.data (Q.gClaim h a (aft U V)
        (fun x => m x.2) (c ∘ Sigma.fst) A B (fun x => T x.2) i)
      (fun j => Q.gClaim h a (aft (U' j) V) (fun x => m x.2)
        ((c ∘ f.piece j) ∘ Sigma.fst) A B (fun x => T x.2) (i.piece (f.piece j) (t j))) := by
  have e := u.sample_gClaim (b' := fun j => aft (U' j) V) l ci bf (spray_bij V bf) pos sync
    (.of_forall fun j => .left (fun _ => V) (fun _ => V) (f.piece j)
      (g := fun _ => id) (fun _ => tendsto_id)) rows
  exact e

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
