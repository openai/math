module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System

/-!
# Surgery on a sleeve of Reg metrics

This file: interface for Ma3 surgery in the echo/Render setting.
The disk includes both the metric and the auxiliary dials (controls).
With fixed reading order, the infinite-rank test need only be made for
a retraction of fixed input order, independent of any higher orders
needed for restoration or for keeping the perturbed family on a thin sleeve.

* `Disc` is the full-rank disk we want.
* `CanProbe`: hypothesis under which we will provide symbolic probe rules.
* `Active`: the local criterion for surgery.
* `Sleeve.avoid`: perturb a family to avoid a set, when hitting such a set
  with full rank has been ruled out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Render Filter
open scoped Topology ContDiff FastInstances

abbrev Cell (p n : ℕ) := Cyc p n (EAlg.Ten ℝ)
abbrev toll := Render.loss 4

variable {A X Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Restored disk on which the readings advance exactly by y. -/
def Disc (α : ℝ) (p h : ℕ) (f : Fabric → A → Y) (g : Fabric) (a : A) : Prop :=
  ∃ d : Y → Cell p h × A, (d 0).1.val = g ∧ (d 0).2 = a ∧ ContDiffAt ℝ 1 d 0 ∧
    ∀ᶠ y in 𝓝 0, f (d y).1.val (d y).2 = f g a + y ∧ Render.Reg α p (d y).1.val

def Stationary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : Prop :=
  fderiv ℝ f x = 0 ∧ FiniteDimensional ℝ (fderiv ℝ (fderiv ℝ f) x).range

/-- Stationarity and finite-rank Hessian on the retraction, C² ambient reading.
`proj` admits a C² correction map taking a small residual which need only match
on the equation region. -/
def CanProbe (α : ℝ) (p n : ℕ) (F : Cell p n → ℝ) (g : Fabric) : Prop :=
  ContDiffAt ℝ 2 F (Cyc.lift p n g) ∧
  ∃ g' : Cell p (n + toll), g'.val = g ∧
    ∃ proj : Cell p (n + toll) → Cell p n,
      (proj g').val = g ∧ ContDiffAt ℝ 2 proj g' ∧ Stationary (F ∘ proj) g' ∧
      ∃ Δ : Cell p (n + toll) × Cell p (n + toll - 2) → Cell p n,
        ContDiffAt ℝ 2 Δ (g', 0) ∧
        (∀ᶠ x in 𝓝 g', Δ (x, 0) = 0) ∧
        (∀ᶠ z in 𝓝 (g', 0), Cap α (grav z.1.val - z.2.val) →
          (proj z.1).val = z.1.val + (Δ z).val)

/-- Low-level Hessian criterion at the center. X is for auxiliaries that aren't
to be tuned; A for the controls. -/
structure Active (α : ℝ) (p n : ℕ) (f : Fabric → X → A → Y)
    (g : Fabric) (x : X) (a : A) : Prop where
  cd : ContDiffAt ℝ 2
    (fun z : Cell p n × X × A => f z.1.val z.2.1 z.2.2) (Cyc.lift p n g, x, a)
  test (r : Y →L[ℝ] ℝ) :
    fderiv ℝ (fun b => r (f g x b)) a = 0 →
    CanProbe α p n (fun G => r (f G.val x a)) g → r = 0

/-- Local criterion that a locus is avoidable by rank surgery.
`l` describes metrics on the locus (e.g. map metric from nhdsWithin).
It suffices to check at actual hits if locus relatively closed.
At such a hit, choose readings with `Active`; all nearby hits should
carry the same readings (with slightly changed auxiliaries) but `Disc` is ruled out. -/
def Thin (α : ℝ) (p n h : ℕ) (g : Fabric) (l : Filter Fabric) : Prop :=
  l = ⊥ ∨ ∃ (X A Y : Type)
    (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
    (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : FiniteDimensional ℝ Y)
    (f : Fabric → X → A → Y) (x : X) (a : A),
      Active α p n f g x a ∧ ∀ V ∈ 𝓝 (x, a), ∀ᶠ g' in l,
        ∃ z ∈ V, ¬Disc α p h (fun G => f G z.1) g' z.2

namespace Thin

variable {α : ℝ} {p n h : ℕ} {g : Fabric} {l : Filter Fabric}

theorem intro [FiniteDimensional ℝ X] [FiniteDimensional ℝ A] [FiniteDimensional ℝ Y]
    {f : Fabric → X → A → Y} {x : X} {a : A}
    (hf : Active α p n f g x a)
    (hn : ∀ V ∈ 𝓝 (x, a), ∀ᶠ g' in l, ∃ z ∈ V, ¬Disc α p h (fun G => f G z.1) g' z.2) :
    Thin α p n h g l :=
  .inr ⟨X, A, Y, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f, x, a, hf, hn⟩

theorem mono (ht : Thin α p n h g l) {l' : Filter Fabric} (le : l' ≤ l) :
    Thin α p n h g l' := by
  rcases ht with e | ⟨X, A, Y, _, _, _, _, _, _, _, _, _, f, x, a, hf, hn⟩
  · exact .inl (le_bot_iff.mp (le.trans e.le))
  · exact intro hf fun V hV => (hn V hV).filter_mono le

end Thin

class Sleeve : Prop where
  avoid {α : ℝ} {p n j h : ℕ} (hp : 0 < p)
      (hn : coreLevel ≤ n) (hj : n ≤ j) (hh : j ≤ h)
      {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {K : Set B} (hk : IsCompact K)
      {g : B → Cell p (j + toll)} (hc : ContinuousOn g K)
      (hg : ∀ b ∈ K, Render.Reg α p (g b).val ∧ Damping.Damped (h + toll) (g b).val)
      {S : Set (B × Cell p j)}
      (ht : ∀ b ∈ K, Thin α p n h (g b).val
        (map (fun z => z.2.val) (𝓝[S] (b, Cyc.lower (Nat.le_add_right _ _) (g b)))))
      {ε : ℝ} (hε : 0 < ε) :
      ∃ u : B → Cell p j, ContinuousOn u K ∧ ∀ b ∈ K,
        Render.Reg α p (u b).val ∧
        dist (u b) (Cyc.lower (Nat.le_add_right _ _) (g b)) < ε ∧
        (b, u b) ∉ S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe
