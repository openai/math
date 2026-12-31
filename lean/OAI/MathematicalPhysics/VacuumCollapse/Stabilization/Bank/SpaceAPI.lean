module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.LoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareTube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank

open Stabilization

/-!
# Loading the cyclic gauge

`load` takes jointly `C^(j+m)` plots of fields, on `eastWindow`, to
`C^m` plots in the cyclic gauge of order `j`. This API expresses just
what that gives for postcomposition and for zeroth-order convergence,
so doesn't require a concrete target Banach space integral to the statement.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open Set Filter
open scoped Topology ContDiff
open SmoothBranching.Ground SmoothBranching.Stab Stabilization.Branching.Stab

structure Sends (P : ℝ) (j m : ℕ) {X E ι : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter ι) (f : ι → X → Ground E) (f₀ : X → Ground E) (x : X) : Prop where
  mem : (Cyclic P j).mem (f₀ x)
  tendsto : (Cyclic P j).Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (f₀ x)
  tendsto_base : (Cyclic P j).Tendsto f₀ (𝓝 x) (f₀ x)
  through {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (G : Ground E → Y) {d : ℕ} (h : (Cyclic P j).SmoothNear Gauge.ofNorm d G (f₀ x))
      (lt : m < d) : TendsCAt m l (fun i y => G (f i y)) (fun y => G (f₀ y)) x

class SpaceAPI : Prop where
  load_sends {X E ι : Type}
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {l : Filter ι} {f : ι → X → V 4 → E} {f₀ : X → V 4 → E} {x : X}
      {P : ℝ} {j m : ℕ} (hp : 0 < P)
      (ht : ∀ z ∈ eastWindow, TendsCAt (j+m : ℕ) l
        (fun i z => f i z.1 z.2) (fun z => f₀ z.1 z.2) (x,z)) :
    Sends P j m l (fun i y => load P (f i y)) (fun y => load P (f₀ y)) x
  load_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : V 4 → E} {P : ℝ} {j : ℕ} (hp : 0 < P)
      (hf : ∀ z ∈ eastWindow, ContDiffAt ℝ j f z) :
    (Cyclic P j).mem (load P f)
  load_tendsto {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {l : Filter ι} {f : ι → V 4 → E} {f₀ : V 4 → E}
      {P : ℝ} {j : ℕ} (hp : 0 < P) (ht : TendsCOn j l f f₀ eastWindow) :
    (Cyclic P j).Tendsto (fun i => load P (f i)) l (load P f₀)
  load_bounded {A E : Type} [AddCommGroup A] [Module ℝ A]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {P : ℝ} {j : ℕ} (hp : 0 < P) {p : Gauge A} (h : p.Valid)
      (L : A →ₗ[ℝ] (V 4 → E))
      (ht : TendsCOn j (p.around 0) L 0 eastWindow) :
    (p.op (Cyclic P j)).mem (fun y => load P (L y))
  tendsto_cyclic {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {l : Filter ι} {f : ι → Ground E} {f₀ : Ground E} {P : ℝ} {j : ℕ}
      (hp : 0 < P) (ht : TendsCOn j l (fun i => (f i).uncurry) f₀.uncurry univ)
      (hf : ∀ᶠ i in l, (f i).Per univ ∧ Function.Periodic (f i) P)
      (hg : f₀.Per univ ∧ Function.Periodic f₀ P) :
    (Cyclic P j).mem f₀ ∧ (Cyclic P j).Tendsto f l f₀

export SpaceAPI (load_sends load_mem load_tendsto load_bounded)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank
