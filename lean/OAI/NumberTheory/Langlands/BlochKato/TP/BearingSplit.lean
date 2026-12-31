module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Bearing

/-! # Variant splitting off a guaranteed rank / length contribution

Companion of BearingTheory.bound. Here reflected regions are required
to yield an injection into the rational K-test which is further killed
by the given shaving map. We assume code of the shaving map (tower
morphism), thus get the rank lower bound on the post-transfer kernel.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function Filter CMP Tower
open scoped ENNReal Topology

class BearingSplit : Prop where
  split : ∀ {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ink p ι κ}
    {S : Finset VPlace} {h : ℝ} {J : Finset ℕ}
    (c : B.Checked b) (hs : Scene S h) (v : ↥S) (hi : I.Good S v) (_ : 4 ≤ J.card)
    {ι' : Type} {u : Ultrafilter ι'} {s : ι' → ℝ≥0∞} {μ : ι' → Cardinal.{0}}
    {k : ι' → ℕ} (P : Point.Transfer (fun _ => E) u s μ)
    (_ : Tendsto k u atTop)
    (_ : Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1))
    (D : Blades E.R) (_ : D.Valid p)
    (T' : Tower E.R) (g : D.T ⟶t T') (_ : T'.Thin p)
    (f : (c.toOperates.examTower hs v hi J).L p →ₗ[E.R] D.T.L p)
    (w : ↥S) (r : ℕ), B.Lit → 2 ≤ S.card → I.Seed w r →
    (D.L p).K ≤ LinearMap.range f →
    (∀ x, c.toOperates.Reflected hs v hi J w x →
      g.L p (f x) = 0 ∧ f x ∈ (D.L p).K ∧ (f x = 0 → x = 0)) →
    P.target.length (P.grindstone D k).K ≤ ENNReal.ofReal (B.rate S h v I J) ∧
      r ≤ P.target.length ↥((P.grindstone D k).K ⊓ LinearMap.ker (P.lin fun i => g.f (k i)))

  fee : ∀ {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ink p ι κ}
    {S : Finset VPlace} {h : ℝ} {J : Finset ℕ}
    (c : B.Checked b) (hs : Scene S h) (v : ↥S) (hi : I.Good S v) (_ : 4 ≤ J.card)
    {ι' : Type} {u : Ultrafilter ι'} {s : ι' → ℝ≥0∞} {μ : ι' → Cardinal.{0}}
    {k : ι' → ℕ} (P : Point.Transfer (fun _ => E) u s μ)
    (_ : Tendsto k u atTop)
    (_ : Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1)),
    P.target.length (P.Obj fun i => (c.toOperates.examTower hs v hi J).X (k i)) =
      ENNReal.ofReal (B.rate S h v I J)

  steam : ∀ {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ink p ι κ}
    {S : Finset VPlace} {h : ℝ} {J : Finset ℕ}
    (c : B.Checked b) (hs : Scene S h) (v : ↥S) (hi : I.Good S v) (_ : 4 ≤ J.card)
    {ι' : Type} {u : Ultrafilter ι'} {s : ι' → ℝ≥0∞} {μ : ι' → Cardinal.{0}}
    {k : ι' → ℕ} (P : Point.Transfer (fun _ => E) u s μ)
    (_ : Tendsto k u atTop)
    (_ : Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1))
    (D : Blades E.R) (_ : D.Valid p)
    (f : (c.toOperates.examTower hs v hi J).L p →ₗ[E.R] D.T.L p),
    (D.L p).K ≤ LinearMap.range f →
    ∃ (A : Submodule P.target.R (P.Obj fun i => (c.toOperates.examTower hs v hi J).X (k i)))
      (g : A →ₗ[P.target.R] (P.grindstone D k).K), Surjective g

end OAI.NumberTheory.Langlands.BlochKato.TP
