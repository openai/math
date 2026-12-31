module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Hilt
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.ExamTower
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Benchmark

/-!
# Slope to scaled test: interface to FIN

Requested RC conclusions on compact-exam entropy rates and the scaled
length of fixed positive-primitive tests.

* `converge`: existence of normalized length limit.
* `sync`: exact match given rational sync.
* `bound`: one-sided match given rational witness, with an additional
  term for the columns at a chosen place (typically ∞).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function Filter
open scoped ENNReal Topology

namespace CMP

section Columns
variable {p : ℕ} [Fact p.Prime] {ι κ : Type}

/-- r independent invariant columns, primitively. -/
def Ink.Seed [Fintype ι] (I : Ink p ι κ) (w : VPlace) (r : ℕ) : Prop :=
  ∃ A : Matrix ι (Fin r) ℤ_[p], (∀ k, I.ρ (w.loc.galMap k) * A = A) ∧
    ∃ B : Matrix (Fin r) ι ℤ_[p], B * A = 1

end Columns

namespace Album

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]

section Reflection
variable {R : Type} [Ring R] {W : Nominal R} {B : Album W} (o : B.Operates)
structure Lit (B : Album W) : Prop where
  vertex_beam {M T : Coef} (i : ℕ) (v : VPlace) (f : AbsGal ℚ → T →+ M) :
    IsLocallyConstant f → (∀ g k, f (g * v.loc.galMap k) = f g) →
      let X := (Fan.vertex i).test
      let a := fun g : Labels => f (g i)
      B.Illuminates X v a (B.beam X v a) ∧
        ∀ x, B.beam X v a x ∈ (B.fil M X).tail v 0

variable {I : Ink p ι κ} {S : Finset VPlace} {h : ℝ}
variable (hs : Scene S h) (v : ↥S) (hi : I.Good S v) (J : Finset ℕ)


/-- An exam tuple reflected from the nonnegative depth part at w. -/
def Operates.Reflected (w : ↥S) (x : (o.examTower hs v hi J).L p) : Prop :=
  ∃ g : ∀ i : ↥J, (o.laurent p ι (Fan.vertex i).test w).lim,
    (∀ (i : ↥J) n, (o.laurent p ι (Fan.vertex i).test w).π n (g i) ∈
      (B.fil (digits p n ι) (Fan.vertex i).test).tail w 0) ∧
    o.inspect hs v hi J x = (0, fun i : ↥J =>
      (o.lightHom p ι S (Fan.vertex i) w).L p
        ((o.laurent p ι (Fan.vertex i).test w).lim.inc p (g i)))

end Reflection

variable {E : Point} {W : Nominal E.R} (B : Album W)

def avg (S : Finset VPlace) (h : ℝ) (v : ↥S) (I : Ink p ι κ) (J : Finset ℕ) (n : ℕ) : ℝ :=
  (E.length (B.exam S h (I.a n) v (I.l n) J)).toReal / (n * Real.log p)

def rate (S : Finset VPlace) (h : ℝ) (v : ↥S) (I : Ink p ι κ) (J : Finset ℕ) : ℝ :=
  limUnder atTop (B.avg S h v I J)

end Album
end CMP

open CMP

class BearingTheory : Prop where
  converge : ∀ {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ink p ι κ}
    {S : Finset VPlace} {h : ℝ} {J : Finset ℕ}
    (_ : B.Checked b) (_ : Scene S h) (v : ↥S) (_ : I.Good S v) (_ : 4 ≤ J.card),
    Tendsto (B.avg S h v I J) atTop (𝓝 (B.rate S h v I J)) ∧ 0 ≤ B.rate S h v I J

  sync : ∀ {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ink p ι κ}
    {S : Finset VPlace} {h : ℝ} {J : Finset ℕ}
    (c : B.Checked b) (hs : Scene S h) (v : ↥S) (hi : I.Good S v) (_ : 4 ≤ J.card)
    {ι' : Type} {u : Ultrafilter ι'} {s : ι' → ℝ≥0∞} {μ : ι' → Cardinal.{0}}
    {k : ι' → ℕ} (P : Point.Transfer (fun _ => E) u s μ)
    (_ : Tendsto k u atTop)
    (_ : Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1))
    (D : Blades E.R) (_ : D.Valid p)
    (f : (c.toOperates.examTower hs v hi J).L p →ₗ[E.R] D.T.L p),
    Injective f → LinearMap.range f = (D.L p).K →
    P.target.length (P.grindstone D k).K = ENNReal.ofReal (B.rate S h v I J)

  bound : ∀ {E : Point} {W : Nominal E.R} {B : Album W} {b : ℕ → ℝ}
    {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ink p ι κ}
    {S : Finset VPlace} {h : ℝ} {J : Finset ℕ}
    (c : B.Checked b) (hs : Scene S h) (v : ↥S) (hi : I.Good S v) (_ : 4 ≤ J.card)
    {ι' : Type} {u : Ultrafilter ι'} {s : ι' → ℝ≥0∞} {μ : ι' → Cardinal.{0}}
    {k : ι' → ℕ} (P : Point.Transfer (fun _ => E) u s μ)
    (_ : Tendsto k u atTop)
    (_ : Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1))
    (D : Blades E.R) (_ : D.Valid p)
    (f : (c.toOperates.examTower hs v hi J).L p →ₗ[E.R] D.T.L p)
    (w : ↥S) (r : ℕ), B.Lit → 2 ≤ S.card → I.Seed w r →
    (D.L p).K ≤ LinearMap.range f →
    (∀ x, c.toOperates.Reflected hs v hi J w x → f x = 0) →
    P.target.length (P.grindstone D k).K + r ≤ ENNReal.ofReal (B.rate S h v I J)

end OAI.NumberTheory.Langlands.BlochKato.TP
