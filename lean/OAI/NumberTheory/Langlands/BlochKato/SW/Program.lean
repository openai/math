module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Projection

/-!
# Program for an assay

The profiles (spectral billing facts) and rigged acts of an assay, putting
a hall in a position to run the pressure argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
  {r : Roll K} {R : Theater B.C r}

/-- Physical tape heard by the assay (as script tones). -/
structure Hall.Notated (H : Hall B T) {k}
    (s : Script (B.C.surface r k).D (Tape B T k)) : Prop where
  rel : s.rel = H.sound .rel
  axis (j p) : s.axis j p = H.sound (.axis j p)

/-- Rigged assay acts. -/
abbrev Rig (W : Wave B) (R : Theater B.C r) (T : Type) [Fintype T] :=
  ∀ i, Act (W.engine R i).remote (Tape B T (W.k i))

abbrev Rig.plan (A : Rig W R T) := fun i => (A i).plan

structure Program (E : Env H W R) (d : Drum T) (ε : ℝ)
    (A : Rig W R T) (M : Bool → ℝ) : Prop where
  fits : ∃ f, d.Fits H r f
  total (j) : M j ≤ d.total H j
  notated : ∀ᶠ i in W.U.f, H.Notated (A i).s
  powered : ∃ C, Powered W.U (W.engine R) A.plan E.center 1
    ε H.t⁻¹ (bulk n) C (d.pay n) M (d.feeCap n)

/-- Powered for small pressures. -/
def Env.Programs (E : Env H W R) (d : Drum T) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ A M, Program E d ε A M

/-- Assay calculation to be proved. -/
def ProfitLaw : Prop :=
  ResponseLaw →
    ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
      {r : Roll K} {R : Theater B.C r}
      {E : Env H W R} {d : Drum T},
      E.Sound → E.Programs d → H.Profitable d

end OAI.NumberTheory.Langlands.BlochKato.SW
