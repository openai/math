module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Transfer
public import OAI.NumberTheory.Langlands.BlochKato.SR.Ink.Ink
public import OAI.Probability.Langlands.Cov.LDL
import OAI.Probability.Langlands.Cov.Order

/-!
# Transfer windows

Paired log **precision** coordinates (s,r). Also specify a
universal `Atlas` statement for docking. The parameters in a
window are pitch (relative to tile slide), label matrix, and any
additional parameters in a normed space. The normalized covariance
after initial heat is to be given in these parameters by a C¹
map Q, with central value strictly below I.

This setup lets us obtain missions — and hence apply transfer —
at **uniform cost** even with an arbitrarily long heat, and with
optional final second-block cooling.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands Probability.Langlands

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder Topology
open Ink

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pass from normalization back to actual covariance. -/
def window (s r : ℝ) : Cov.Frame (PairIx ι) :=
  (Cov.scaling (-s/2)).prod (Cov.scaling (-r/2))

/-- The corresponding covariance (not precision). -/
def rect (s r : ℝ) : MainCov ι :=
  window (ι := ι) s r • (1 : MainCov ι)

lemma split_one {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (1 : Cov.Point ι).prod (1 : Cov.Point κ) = 1 :=
  Cov.Point.ext Matrix.fromBlocks_one

lemma rect_split (s r : ℝ) :
    (rect s r : MainCov ι) =
      (Cov.scale (-s/2) (1 : Cov.Point ι)).prod (Cov.scale (-r/2) (1 : Cov.Point ι)) := by
  rw [rect, ← split_one (ι := ι) (κ := ι), window, Cov.prod_smul_prod, Cov.scaling_smul,
    Cov.scaling_smul]

lemma rect_axis (s r : ℝ) :
    ((rect s r : MainCov ι).prod 1)⁻¹ = axisPt s r := by
  rw [rect_split, Cov.inv_prod, Cov.inv_prod, Cov.inv_scale, Cov.inv_scale]
  simp only [Cov.inv_one_point, neg_div, neg_neg]
  rw [Cov.scale_one, Cov.scale_one, ← Cov.diag_zero,
    Cov.prod_diag, Cov.prod_diag]
  rfl

lemma Ports.main_rect {G : Ground} (p : Ports ι G) (x : G.X) (s r) :
    p.main x (rect s r) = p.ax x s r := by rw [main, atCov, rect_axis]; rfl

variable (R : Spectrum ι)

def Spectrum.mainRow (z : R.Time) : Matrix ι (PairIx ι) ℂ :=
  Matrix.fromCols ((Age.rt z)⁻¹ • R.U z.2) 1

abbrev Hue (ι : Type) := ℝ × Matrix ι ι ℂ

def Spectrum.hue (z : R.Time) : Hue ι := (z.1.toAdd, R.U z.2)

/-- The window covariance after heat at age point z. -/
def Spectrum.heated (P : MainCov ι) (s r t : ℝ) (z : R.Time) : MainCov ι :=
  (window (ι := ι) s r)⁻¹ • Cov.hot P (R.mainRow z) t

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Output for a fixed tile after choosing the neighborhood W. -/
def Outpost (Q : E × Hue ι → MainCov ι) (W : Set (E × Hue ι)) (K B : ℝ) (f : Age R.G) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : E)
    (_ : ∀ z, f z ≠ 0 → (p,R.hue z) ∈ W)
    (u : ℝ) (P : MainCov ι) (s r t : ℝ), 0 ≤ t →
    (∀ z, f z ≠ 0 → R.heated P s r t (R.shift u * z) = Q (p,R.hue z)) →
    ∀ h ℓ n : ℝ, 0 ≤ h → t ≤ n → ℓ*h ≤ n^2 →
      Mission R K B (f.slide u) P (rect s (r-2*h)) ℓ n C

def Atlas : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E × Hue ι → MainCov ι) (x : E × Hue ι),
    InkAt x Q → (1 - (Q x).val).PosDef →
    ∃ W ∈ 𝓝 x, ∀ K B, 0 ≤ K → 0 ≤ B → ∀ f, R.Tile f →
      Outpost R Q W K B f

end OAI.NumberTheory.Langlands.BlochKato.SR
