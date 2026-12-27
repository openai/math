module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Taylor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

namespace Propagation

open scoped BSD.Common.Analytic PowerSeries
open Filter

variable {T : Tower}

/-- Readings of ordinary sections; for the given table but using the reference
pencil for section coordinates. -/
structure Reading (S U : DivTable T) where
  view {n : ℕ+} {w : ℚ} {k : ℕ} (a : U.Index n) :
    (S.Col n w k → ℂ) →ₗ[ℂ] (ℂ → ℂ)

namespace Reading
variable {S U : DivTable T}

def read (R : Reading S U) {n : ℕ+} {w : ℚ} {k : ℕ}
    (a : U.Index n) (z : S.Col n w k → ℂ) : ℂ⟦X⟧ :=
  taylor 0 (R.view a z)

/-- Reading coefficients below the requested depth. -/
def coeffs (R : Reading S U) {n : ℕ+} {w : ℚ} {k : ℕ}
    (a : U.Index n) (f : ℝ) (z : S.Col n w k → ℂ)
    (i : Fin ⌊k * (U.depth w a * f)⌋₊) : ℂ :=
  PowerSeries.coeff i.val (R.read a z)

/-- Single-point corrections for a large subspace, to depth factor f,
at rate c, relative codimension budget q. -/
def Correction (R : Reading S U) (σ : Emb) (n : ℕ+) (w : ℚ) (k : ℕ)
    (f c q : ℝ) : Prop :=
  ∃ V : Submodule ℂ (S.Col n w k → ℂ), Masks.DimGE V (1-q) ∧
    ∀ z ∈ V, ∀ a : U.Index n, ∃ y,
      ‖y‖ ≤ Real.exp (k * c) * ‖R.coeffs a f z‖ ∧
      Masks.JetZero (S.pencil n) (S.width n w) σ k (S.point n a.pt)
        (U.depth w a * f) (z-y)

/-- Arbitrarily small codimension budget suffices at every depth, cost quadratic. -/
def Deep (R : Reading S U) (σ : Emb) (K : ℝ) : Prop :=
  ∀ (n : ℕ+) {w : ℚ}, 0 < w → ∀ {f : ℝ}, 1 ≤ f →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in atTop, R.Correction σ n w (Nat.factorial m) f (K * f^2 / 4 * w) ε

end Reading

namespace Scene

variable {C : Scene T} {σ : Emb} {n : ℕ+} {U : DivTable T}

/-- Lifting a scene to level n. -/
def Access.Lift (A : C.Access σ) (g : C.D → (T.X n).pt σ) : Prop :=
  Continuous g ∧ ∀ x, (T.p n).app σ (g x) = T.j.app σ (A.π x)

def Mark.Touches (N : C.Mark U) (g : C.D → (T.X n).pt σ) (a : U.Index n) : Prop :=
  g (N.d a.base 0) = (T.X n).map σ rfl a.pt

def Mark.disk (N : C.Mark U) : Set ℂ := Metric.closedBall 0 (N.r/2)

end Scene

section
open Real (exp)
variable {S U : DivTable T} {C : Scene T} {σ : Emb} {n : ℕ+}

/-- Basic bounds, including coefficient expense for Cauchy from the disk of
radius N.r/2 (we bound the geometric factor so the estimate can
equally be used on arbitrary expressions). -/
structure Price (N : C.Mark U) (P : Reading S U) (K : ℝ) : Prop where
  large : exp (-K) ≤ N.r/2
  mult {n : ℕ+} (a : U.Index n) : (a.mult : ℝ) ≤ K
  size {n : ℕ+} (a : U.Index n) : Real.log (N.r/2) * a.mult ≥ -(K/4)
  an {n : ℕ+} {w : ℚ} {k : ℕ} (a : U.Index n) (z : S.Col n w k → ℂ) :
    AnalyticOnNhd ℂ (P.view a z) N.disk
  bound (n : ℕ+) {w : ℚ} : 0 < w →
    ∀ᶠ m in atTop,
      let k := Nat.factorial m
      ∀ (a : U.Index n) (z : S.Col n w k → ℂ), ∀ x ∈ N.disk,
        ‖P.view a z x‖ ≤ exp (k * (K*w)) * ‖z‖

def Recovers (M : C.Mark S) (R : Reading S S) (K : ℝ) : Prop :=
  ∀ (n : ℕ+) {w : ℚ}, 0 < w →
    ∀ᶠ m in atTop,
      let k := Nat.factorial m
      ∀ (z : S.Col n w k → ℂ) {H : ℝ}, 0 ≤ H →
        (∀ a, ∀ x ∈ M.disk, ‖R.view a z x‖ ≤ H) →
        ‖z‖ ≤ exp (k * (K*w)) * H

def mass (keep : Set (S.Index n)) : ℝ :=
  (∑ a, keep.indicator (fun b => (b.mult : ℝ)) a) / T.deg n

/-- Local bounded holomorphic coefficient. Log budget V. -/
structure Scene.Bobbin (C : Scene T) (R V : ℝ) (f : C.D → ℂ) : Prop where
  an {p s} (hp : IsPlot C.π p s) : ∀ z ∈ s, p z ∈ C.explore R → AnalyticAt ℂ (f ∘ p) z
  bound : ∀ x ∈ C.explore R, ‖f x‖ ≤ exp V

lemma Scene.Bobbin.zero {R V : ℝ} : C.Bobbin R V 0 where
  an _ _ _ _ := analyticAt_const
  bound _ _ := by simp; positivity

lemma Scene.Bobbin.one {R V : ℝ} (hv : 0 ≤ V) : C.Bobbin R V 1 where
  an _ _ _ _ := analyticAt_const
  bound _ _ := by simpa using Real.one_le_exp hv

lemma Scene.Bobbin.mono {R K V : ℝ} {f} (h : C.Bobbin R V f) (hk : K ≤ R) :
    C.Bobbin K V f :=
  ⟨fun hp z m e => h.an hp z m (C.explore_mono hk e),
    fun x e => h.bound x (C.explore_mono hk e)⟩

/-- Alignment with coefficients at selected centers. -/
def Align (M : C.Mark S) (R : ℝ) (keep : Set (S.Index n)) (c : S.Index n → C.D → ℂ)
    (g : C.D → (T.X n).pt σ) (f : C.D → ℂ) : Prop :=
  ∀ l : C.Word, l.length ≤ R → ∀ a, M.Touches (g ∘ C.act l) a → a ∈ keep →
    Set.EqOn (f ∘ C.act l) (c a) (C.explore R)

/-- Gluing estimate at given degree. On retaining any subset of
source centers we have:

* peaks spanning ≥ corresponding mass minus η;
* for any multiplier given locally there, a linear map simulating the
  multiplication.

Through any lift, compare with multiplication by any local holomorphic f,
provided it aligns with prescriptions through the words reaching retained
centers. The final argument tests (z,y,g,f,D) to ask for discrepancy y−fz
on lift g small at log cost D; requested with D = V+E, thus
**gain** −E relative to multiplier cost. -/
def Thread (A : C.Access σ) (M : C.Mark S) (n : ℕ+) (ι : Type) [Fintype ι] (η R E : ℝ)
    (small : (ι → ℂ) → (ι → ℂ) →
      (C.D → (T.X n).pt σ) → (C.D → ℂ) → ℝ → Prop) : Prop :=
  ∃ B : S.Index n → Submodule ℂ (ι → ℂ), ∀ keep : Set (S.Index n),
    Masks.DimGE (⨆ a ∈ keep, B a) (mass keep - η) ∧
    ∀ {V : ℝ}, 0 ≤ V → ∀ c, (∀ a ∈ keep, C.Bobbin R V (c a)) →
      ∃ Y : (ι → ℂ) →ₗ[ℂ] (ι → ℂ), (c = 0 → Y = 0) ∧
        ∀ z ∈ ⨆ a ∈ keep, B a, ‖z‖ ≤ 1 →
          ∀ g, A.Lift g → ∀ f, C.Bobbin R V f → Align M R keep c g f →
            small z (Y z) g f (V+E)

/-- Measure discrepancy by destination disks on a lift. -/
def FitDisk (N : C.Mark U) (P : Reading S U) {w : ℚ} {k : ℕ}
    (z y : S.Col n w k → ℂ) (g : C.D → (T.X n).pt σ) (f : C.D → ℂ) (D : ℝ) : Prop :=
  ∀ a, N.Touches g a → ∀ x ∈ N.disk,
    ‖P.view a y x - f (N.d a.base x) * P.view a z x‖ ≤ exp D

variable {ι : Type} {W : ι → DivTable T}

/-- Gluing estimate with **simultaneous** tests on all target disks. -/
def DiskThread (back : Backdrop S W) (A : back.scene.Access σ) (src : Reading S S)
    (dst : ∀ i, Reading S (W i)) (K : ℝ) (n : ℕ+) (w : ℚ) (k J : ℕ) (η : ℝ) : Prop :=
  Thread A back.source n (S.Col n w k) η (K*J^2) (k * (K*w/4 - J*η*w)) (fun z y g f D =>
    FitDisk back.source src z y g f D ∧ ∀ i, FitDisk (back.dest i) (dst i) z y g f D)

def Spins (back : Backdrop S W) (A : back.scene.Access σ) (src : Reading S S)
    (dst : ∀ i, Reading S (W i)) (K : ℝ) : Prop :=
  ∀ (n : ℕ+) {w : ℚ}, 0 < w → ∀ {J : ℕ}, 1 ≤ J → ∀ {η : ℝ}, 0 < η → η ≤ 1/3 →
    ∀ᶠ m in atTop, DiskThread back A src dst K n w (Nat.factorial m) J η

end

/-- Package valid for every sector, staged only in finitely many ways. -/
structure Package (S : DivTable T) {ι : Type} (U : ι → DivTable T) {Y : Sch ℚ}
    (f : T.O ⟶ Y.bc (algebraMap ℚ Ω)) where
  K : ℝ
  ge : 1 ≤ K
  back : Emb → Backdrop S U
  back_finite : (Set.range back).Finite
  back_dep : ∃ s : Set Ω, s.Finite ∧ ∀ σ τ : Emb, Set.EqOn σ τ s → back σ = back τ
  access (σ) : (back σ).scene.Access σ
  agree (σ) (x) :
    target f σ ((access σ).π x) =
      target f (back σ).scene.τ ((back σ).scene.π x)
  visits_src (σ) : (access σ).Visits (back σ).source
  visits (σ i) : (access σ).Visits ((back σ).dest i)
  src : Emb → Reading S S
  dst : Emb → ∀ i, Reading S (U i)
  price_src (σ) : Price (back σ).source (src σ) K
  price (σ i) : Price ((back σ).dest i) (dst σ i) K
  deep (σ i) : (dst σ i).Deep σ K
  recovers (σ) : Recovers (back σ).source (src σ) K
  spins (σ) : Spins (back σ) (access σ) (src σ) (dst σ) K

end Propagation
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
