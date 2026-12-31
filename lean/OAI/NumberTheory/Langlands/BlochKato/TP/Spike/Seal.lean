module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Realized
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Genuine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardLink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Challenge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Seats

/-!
# Registry comparison API

* Finite-stage: extend plain budget to local poles with precise fees.
* World-stage: preserve sharp and mixed measurements on every pair plate.

Hypothesis is coherence of the environment, expressed via Boolean matching
witnesses to minimize dependencies. For world-stage also need genuineness
(small-pole pair measurements on native boards).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open ArithmeticGeometry.Langlands.Script Script Script.Registry ED Pad

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]

structure Seal (s : Setup P V) : Prop where
  upgrade : UpgradeTask s
  post {w} {W : World (Chart.ofPoles P) w s.h}
    {D A : Type} [AddCommGroup A] [Preorder A] [Module ℝ A]
    {j : A → P} {H : A} {c : Catalog D A} {μ : Catalog.MixedRate D V}
    (hj : ∀ a t, j (a + t • H) = j a + Poles.strip t)
    (hg : s.env.Genuine c μ j)
    (hw : Engraved s W)
    (i : Bool ↪ ℕ) :
    c.Post μ j W.E H s.h (W.m ∘ i) (fun p => {x | x ∈ W.B.box (seat i p) ∧ W.B.Static x})

def SealAPI : Prop :=
  ∀ {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] [IsOrderedAddMonoid P]
    [AddCommGroup V] [Module Torsion.P V] (s : Setup P V),
    s.env.Valid s.h →
    (∀ e, ∃ (D : StageCat) (d : Board D.cat Bool P V),
        LengthComplete D.cat ∧ d.Valid s.h ∧ d.Witnessed ∧
        (s.env.pair e).Matches d (Function.Embedding.refl _)) →
    Seal s

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
