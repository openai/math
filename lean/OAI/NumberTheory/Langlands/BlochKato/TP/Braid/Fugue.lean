module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Bound
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Pi

/-! # Scalar-to-elliptic comparison specifications -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {dye : D.Pigment}
namespace Braid
variable (B : Braid D dye) (T : TanShift D.E)


abbrev twin (d) : ACloud T.target (Bool → B.keys.Plot T d) :=
  ACloud.pi fun _ => B.keys.cloud T d

/-- A choice of comparison, away from axis z, with chosen even base n. -/
structure Fugue (z n C : ℕ) where
  beta (d) : (Bool → B.keys.Plot T d) →ₗ[T.target.R] B.Plot T d
  rise {d v : ℕ →₀ Pole K} : d z = 0 → v z = 0 → BoxHigh D.b d → d ≤ v → ∀ x,
    B.rise T d v (beta d x) = beta v (fun i => B.keys.rise T d v (x i))
  forward {d : ℕ →₀ Pole K} : d z = 0 → ∀ {H : ℝ}, 2 ≤ H →
    (B.twin T d).Bound (B.cloud T d) (beta d) (H^C) (C * boxVol D.b d / H)
  reverse {d : ℕ →₀ Pole K} : d z = 0 → ∀ r,
    T.target.h ((B.cloud T d).ball r) (beta d '' (B.twin T d).ball r) ≤
      .ofReal (C * boxVol D.b d)
  inj {d : ℕ →₀ Pole K} : d z = 0 → ∀ x, (∀ i, x i ∈ (B.keys.cloud T d).tame) →
    beta d x = 0 → x = 0
  iso {d : ℕ →₀ Pole K} : d z = 0 →
    ∃ e : (Bool → (B.keys.cloud T d).tame) ≃ₗ[T.target.R] (B.cloud T d).tame,
      ∀ x, (e x).val = beta d fun i => (x i).val
  f (d) : (D.piano d).Full →ₗ[D.E.R] (D.tower d).Full
  g (d) : (D.piano d).Full →ₗ[D.E.R] (D.tower d).Full
  lat {d : ℕ →₀ Pole K} : d z = 0 → ∀ x : Bool → T.copy (D.piano d).Full,
    beta d (fun i => (B.alto d).lat T (x i)) =
      (B.bass d).lat T (T.extend (f d) (x false) + T.extend (g d) (x true))
  proj {d : ℕ →₀ Pole K} : d z = 0 → ∀ x : Bool → T.copy (D.piano d).Full,
    beta d (fun i => (B.alto d).proj T (x i)) =
      (B.bass d).proj T (T.extend (f d) (x false) + T.extend (g d) (x true))
  residue {d : ℕ →₀ Pole K} : d z = 0 → ∀ k : ℕ, ∀ [NeZero (n^k)],
    ∃ e : ((D.piano d).V (n^k) × (D.piano d).V (n^k)) ≃ₗ[D.E.R] (D.tower d).V (n^k),
      ∀ x y, e ((D.piano d).proj _ x,(D.piano d).proj _ y) =
        (D.tower d).proj _ (f d x + g d y)

def Crossed : Prop :=
  ∀ n : ℕ, 2 ≤ n → 2 ∣ n → ∃ C : ℕ, 2 ≤ C ∧ ∀ z, D.b z = 1 →
    Nonempty (B.Fugue T z n C)

end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
