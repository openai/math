module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ClaimSample
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FlyFlag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Proxy
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.ShadowRate

/-!
# Sampling row-constant tariffs with proxy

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

variable {H : Type} {X : UFrame H} {M : Manifest V X} {t : Tempo V}

omit [Serre.Available] in
lemma Manifest.pull_slice (M : Manifest V X) {N : Type*} (c : H → N) (k) :
    (c ∘ M.row) ∘ M.flat.piece k = fun _ => c k := by
  funext l
  change c (M.row (M.slice k l)) = _
  rw [M.row_slice]

namespace Service

open Lab Rush.Film

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [SplitLaw]
variable {P : Nat.Primes} {Q : Service g.setup L P} {a : Q.film.Tariff D}
    {r : Q.RHitch R} {α : r.Guide} {y : ℕ → g.setup.QuakeShape}
variable {c : H → Multiplier} {T : H → Terrain Q.scope y} {A B : Face}
    {i : R.Pad V} {v : ℝ} {v' : H → ℝ}

lemma rate_rows
    (s : Q.RSlip α a (c ∘ M.row) A B (T ∘ M.row) i v)
    (rows : ∀ᶠ k in X.f,
      Q.RSlip α a (fun _ => c k) A B (fun _ => T k) (M.post R i k) (v' k))
    (l : D.Law) (ci : X.CI) (pos : PosRate X v') (main : M.Main i.tempo)
    {u w} (p : R.Proxy D (M.beat t) A i u w) :
    Tendsto (fun k => Q.rClaim r a (fun _ => c k) A B (fun _ => T k) (M.post R i k) (w k))
      X.f (𝓝 (Q.rClaim r a (c ∘ M.row) A B (T ∘ M.row) i u)) := by
  have sl := s.sample_rClaim l ci M.bij pos (t := fun _ => mainTempo) main
    (rows.mono fun k hk => by rw [M.pull_slice, M.pull_slice]; exact hk)
  simp only [M.pull_slice] at sl
  exact sl.rate p

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
