module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Experiment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Probe

/-!
# Observable sequences

Two scales: inner thermal limit within one frame, then outer macro limit along
frames. Within a frame, readings are limits of probe volumes with eventually
bounded budgets. Tensoring probes adds their readings and budgets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

structure Frame (ι : Type*) where
  K : SubNF
  S : ι → Set (GalAbs ℚ)
  ρ : ℝ
  δ : ℝ
  M : ℝ
  R : ℝ
  radius : 0 < ρ
  nonempty : ∀ i, (S i).Nonempty
  scale : 0 < R

variable {p : Place} {ι : Type*}

namespace Frame

variable (F : Frame ι)

structure Valid : Prop where
  finite : FiniteDimensional ℚ F.K
  inside : F.ρ < 1
  density : 1 ≤ F.δ
  height : 1 ≤ F.M
  thick : ∀ i, Thick F.K (F.S i) F.δ

abbrev On (a : Draw p) (i) := a.On F.ρ (F.S i)
abbrev Bounds (p) (E : Experiment) (C : ℝ) :=
  E.Bounded p F.K F.ρ F.S (C*F.M) (C*F.R)

/-- f can be measured as a limit of probe volumes with budget L. -/
def Reads (f : Draw p → ℝ) (L : ℝ) : Prop :=
  ∃ X : ℕ → Probe,
    (∀ᶠ n in p.u, (X n).Ready F.K (p.lam n) L) ∧
    ∀ a i, F.On a i →
      (∀ᶠ n in p.u, (X n).Full a.g (a.z n)) ∧
      Tendsto (fun n => (X n).vol (a.P n) a.g (a.z n)) p.u (𝓝 (f a))

end Frame

structure Scene (ι : Type*) where
  U : Ultrafilter ℕ
  top : (U : Filter ℕ) ≤ atTop
  frame : ℕ → Frame ι
  valid : ∀ᶠ n in U, (frame n).Valid
  small : Tendsto (fun n => (frame n).δ * (frame n).M / (frame n).R) U (𝓝 0)

namespace Scene

variable (S : Scene ι)

def On (a : ℕ → Draw p) (i) := ∀ n, (S.frame n).On (a n) i

abbrev R (n) := (S.frame n).R
def Goes (f : ℕ → ℝ) (x : ℝ) := Tendsto (fun n => f n / S.R n) S.U (𝓝 x)

structure Good (f : ℕ → Draw p → ℝ) : Prop where
  reads : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in S.U, (S.frame n).Reads (f n) (C * (S.frame n).M)
  converges : ∀ a i, S.On a i → ∃ x, S.Goes (fun n => f n (a n)) x

/-- Can amortize the arithmetic costs of this experiment. -/
def Bonds (p : Place) (E : ℕ → Experiment) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in S.U, (S.frame n).Bounds p (E n) C

/-- Test has the same limit in these two draws. -/
def Same (a b : ℕ → Draw p) (f : ℕ → Draw p → ℝ) : Prop :=
  ∃ x, S.Goes (fun n => f n (a n)) x ∧ S.Goes (fun n => f n (b n)) x

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
