module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.Local
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Arc.Center

/-!
Detecting rates on a page
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator

variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} [QForm C.T]
variable {X D : Type} [Var X] [QForm X] [TopologicalSpace D]
variable {u : D → X} {d} {g : D × ℂ → C.T} {z}
variable (P : Page C)

lemma Pool.read (p : Pool u d g z) (inU : z ∈ P.U) (zero : ∀ i ∈ P.b, P.z z i = 0)
    (inside : ∀ x, g x ∈ range C.u)
    {v : X → C.T} (qv : QMorphAt v (u d)) (e : v (u d) = z)
    (i : P.I) :
    ∃ (n : ℕ) (w : X → ℂ), (n ≠ 0 ↔ i ∈ P.b) ∧ QMorphAt w (u d) ∧
    ∀ᶠ x in comap u (qnhds (u d)), (i ∉ P.b → w (u x) = P.z (v (u x)) i) ∧
      (i ∈ P.b → w (u x) ≠ 0 ∧
        Tendsto (fun y => P.z (g y) i / y.2 ^ n) (tip x) (𝓝 (w (u x)))) := by
  have q := (P.qz inU).apply i
  by_cases h : i ∈ P.b
  case neg =>
    subst z
    exact ⟨0,_,by simp [h],q.comp qv,.of_forall fun _ => ⟨fun _ => rfl, fun m => (h m).elim⟩⟩

  obtain ⟨n,ne,w,c⟩ := p.lead q ((p.settle P.zo P.defined inU).mono
    fun x m => (self_of_znhds (P.chart m).mem).mp (inside x) i h) (zero i h)
  refine ⟨n,w,iff_of_true ne h,c.1,?_⟩
  simpa [h,Function.comp_def] using c.2.2

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
