module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Bench
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Score
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bearing

/-!
## Conclusions at fixed test parameters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench
open scoped ENNReal Topology

variable (Q : Bench A p I)
variable (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t')

abbrev Bond :=
  ∀ i, (((Q.mill w t t' le).t i)).Cart

open Classical in
/-- Mill test: K (unshaven). -/
def band (n : ℕ) : Submodule A.E.R (Q.Warm n) :=
  if h : Q.Bond w t t' le then (((Q.mill w t t' le).blade h).stage n).K else ⊥

structure Trim (rate : ℝ) (r : ℕ) : Prop where
  bond : Q.Bond w t t' le
  covers (n) : Q.rawTest.goal n ≤ Q.band w t t' le n
  bounds {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {κ : ι → Cardinal.{0}}
    (P : Point.Transfer (fun _ => A.E) u s κ) (k : ι → ℕ) :
    Tendsto k u atTop →
    Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1) →
    let H := P.submodule fun i => Q.band w t t' le (k i)
    modLen P.target H ≤ ENNReal.ofReal rate ∧
      r ≤ modLen P.target ↥(H ⊓ LinearMap.ker (P.lin fun i => Q.shave (k i)))

/-- The transferred band is a quotient of a submodule of the transferred exam. -/
def Steam (X : ℕ → Ob A.E.R) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {s : ι → ℝ≥0∞} {κ : ι → Cardinal.{0}}
    (P : Point.Transfer (fun _ => A.E) u s κ) (k : ι → ℕ),
    Tendsto k u atTop →
    Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1) →
    let H := P.submodule fun i => Q.band w t t' le (k i)
    ∃ (S : Submodule P.target.R (P.Obj fun i => X (k i)))
      (f : S →ₗ[P.target.R] H), Function.Surjective f

end Bench

namespace Criteria

variable (A p)
variable {W : Nominal A.E.R} {ι κ : Type} [Fintype ι] [Fintype κ]
  (B : Album W) (ink : Ink p ι κ)
  (tier : ENV.Staff (A.spools.warp p) I)
  (S : Finset VPlace) (h : ℝ) (J : Finset ℕ) (v : ↥S)

def V (r : ℕ) : Prop :=
  ∀ᶠ b in boards, ∀ᶠ D in atTop,
    ∀ w ∈ S, w ≠ arch →
      ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t',
        Bench.Trim ⟨⟨J,S,b,D⟩,tier⟩ w t t' le (B.rate S h v ink J) r ∧
        Bench.Steam ⟨⟨J,S,b,D⟩,tier⟩ w t t' le
          (fun n => Ob.of _ (B.exam S h (ink.a n) v (ink.l n) J))

def Tate : Prop :=
  ∀ᶠ b in boards, ∀ᶠ D in atTop,
    ∀ w ∈ S, w ≠ arch →
      ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t',
        Rack.Detect (Bench.rack ⟨⟨J,S,b,D⟩,tier⟩ w t t' le) p (B.rate S h v ink J)

end Criteria
