module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.ScanSleeve
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip.SlipSample

/-!
Claim samples.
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

private abbrev scatter (f : (X.bind U').Reindex U) :
    (X.bind (fun h => Draw.frame (U' h))).Reindex (Draw.frame U) :=
  f.spreadsSample (fun _ => UFrame.omega)

omit [Serre.Available] [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [SplitLaw] in
private lemma scatter_bij (hf : Function.Bijective f) :
    Function.Bijective (scatter f) := by
  constructor
  · rintro ⟨i, x, n⟩ ⟨j, y, m⟩ e
    have e' : (⟨i, x⟩ : Sigma I') = ⟨j, y⟩ := hf.1 (congrArg Sigma.fst e)
    cases e'
    have e'' : n = m := congrArg (fun z : Draw.Ix I => z.2) e
    cases e''
    rfl
  · rintro ⟨i, n⟩
    obtain ⟨⟨h, x⟩, rfl⟩ := hf.2 i
    exact ⟨⟨h, x, n⟩, rfl⟩

namespace RSlip

variable {α : r.Guide} {c : I → Multiplier} {T : I → Terrain Q.scope y}
    {i : R.Pad U} (u : Q.RSlip α a c A B T i v)
include u

lemma sample_rClaim (l : D.Law) (ci : X.CI) (bij : Function.Bijective f)
    (pos : PosRate X v') (sync : ∀ᶠ h in X.f, i.tempo.Sync (f.piece h) (t h))
    (rows : ∀ᶠ h in X.f, Q.RSlip α a (c ∘ f.piece h) A B (T ∘ f.piece h)
      (i.piece (f.piece h) (t h)) (v' h)) :
    D.ScanSleeve (R.years I) f A i.data (Q.rClaim r a c A B T i)
      (fun h => Q.rClaim r a (c ∘ f.piece h) A B (T ∘ f.piece h)
        (i.piece (f.piece h) (t h))) := by
  have q := u.sample (f := f) (b' := fun _ => Draw.after _) l ci bij (scatter_bij bij) pos sync
    (.of_forall fun _ => Draw.bridges _ _ _) rows
  exact q

end RSlip

namespace GSlip

variable {α : h.Guide} {c : J → Multiplier} {T : J → Terrain Q.scope y}
    {i : G.Pad U} {b : U.Branch V} {m : J → s.Packet → TimeGroup K}
    (u : Q.GSlip α a b m c A B T i v)
include u

lemma sample_gClaim {b' : ∀ h, (U' h).Branch (V' h)}
    (l : D.Law) (ci : X.CI) (bf : Function.Bijective f) (bij : Function.Bijective z)
    (pos : PosRate X v') (sync : ∀ᶠ h in X.f, i.tempo.Sync (f.piece h) (t h))
    (br : ∀ᶠ h in X.f, b.Bridges (b' h) (f.piece h) (z.piece h))
    (rows : ∀ᶠ h in X.f,
      Q.GSlip α a (b' h) (m ∘ z.piece h) (c ∘ z.piece h) A B (T ∘ z.piece h)
        (i.piece (f.piece h) (t h)) (v' h)) :
    D.ScanSleeve (G.years I) f A i.data (Q.gClaim h a b m c A B T i)
      (fun j => Q.gClaim h a (b' j) (m ∘ z.piece j) (c ∘ z.piece j) A B (T ∘ z.piece j)
        (i.piece (f.piece j) (t j))) := by
  have q := u.sample (f := f) (b' := fun j => (b' j).trans (Draw.after _))
    l ci bf (scatter_bij bij) pos sync
    (br.mono fun _ g => g.seq (Draw.bridges _ _ _)) rows
  exact q

end GSlip

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
