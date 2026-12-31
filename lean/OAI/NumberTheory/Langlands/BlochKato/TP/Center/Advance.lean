module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Center.Echo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Center.Recital
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.SecureProof

/-!
# Reindex and harvest joint data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Center

open ArithmeticGeometry.Langlands

open TP.Script ED ArithmeticGeometry.Langlands.Script
open scoped Ac

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable {I : Type} {U : UFrame I} {C : StageCat}
variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
open Join Spike

variable [Serre.Available.{0}] [IsOrderedAddMonoid P]

def CompleteRank : Prop :=
  ∀ {I : Type} (U : UFrame I) [U.CI] (C : StageCat),
    LengthComplete (StageCat.rank U (fun _ => C)).cat

variable {D S : Type} [AddCommGroup S] [Preorder S]

theorem advance (complete : CompleteRank) (path : PathAPI) [CanAPI]
    (A : I → Raw C.cat P) (γ : ∀ i, ℕ → Pigment V (A i).Y)
    (ha : Raw.Sound U (fun p => max (Poles.width p) 0) A)
    {h : V → ℝ}
    (law : ∀ n, Raw.PigmentLaw U.f Poles.width h A (fun i => γ i n))
    (b : Piers P) (hb : ∀ p, b.mass p = Poles.width p)
    (cache : Cached U.f b A)
    (dom : GD U A γ)
    {c : Catalog D S} {μ : Catalog.MixedRate D V} {j : S → P}
    (hj : Monotone j) (he : Echo U A γ c μ j)
    (L : LAND.Region) (cl : L.Closed) (inL : L C.cat) (lens : AllLengths C.cat) :
    ∃ E : Environment P V, E.Ready L b h ∧ E.Genuine c μ j := by
  obtain ⟨I', U', ci, r, gs⟩ := secure_all U A γ (fun h => ha.mono h) dom
  refine ⟨env (ha.reindex r) (fun i => γ (r i)), ?_, genuine _ hj (he.reindex r)⟩
  refine ready _ _ ?_ gs (complete _ _) path b hb (cache.comp r.tendsto) L cl inL lens
  intro n
  exact {
    rank := fun _ _ hl => ((law n).rank _ _ hl).comp r.tendsto
    trace := fun _ _ hl hs => r.tendsto.eventually ((law n).trace _ _ hl hs)
    detect := fun _ hl => r.tendsto.eventually ((law n).detect _ hl)
    vanish := fun _ h => r.tendsto.eventually ((law n).vanish _ h)
    hit := fun _ _ h k => r.tendsto.eventually ((law n).hit _ _ h k) }

end OAI.NumberTheory.Langlands.BlochKato.TP.Center
