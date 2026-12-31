module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Input
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Realized

/-!
# Sharpness and mixed bounds on plates

Positive bands; two active axes seated as Bool, varying on a plateau
where their widths are constant in frequency. Spectator factor as
in `Pad.Chart.rate`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Pad ED

variable {P D R V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [CommRing R] [Algebra K0 R] [Division] [TorsionData]

def Panels (c : Catalog D P) (A : Chart P) (w : Widths)
    (B : Budget R (Cost P)) (E : Point) [Module E.R R]
    (h : V → ℝ) (m : ℕ → V → Mark R) (μ : MixedRate D V) : Prop :=
  ∀ (i : Bool ↪ ℕ) {I : Band} {s d : Cost P},
    I.Pos → A.Flat w (row i) s → (∀ j, A.gw (.inl (i j)) d = 0) →
    c.Realized μ E A.H h (m ∘ i) (fun p => B.ribbon I s (d + seat i p))
      (A.rate w I (row i) s d)

theorem Panels.panes {c : Catalog D P} {A : Chart P} {w : Widths}
    {B : Budget R (Cost P)} {E : Point} [Module E.R R]
    {h : V → ℝ} {m : ℕ → V → Mark R} {μ : MixedRate D V}
    (hp : c.Panels A w B E h m μ) : c.Panes A w B E := by
  intro i I s d hi hf hz
  exact (hp i hi hf hz).sharp

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
