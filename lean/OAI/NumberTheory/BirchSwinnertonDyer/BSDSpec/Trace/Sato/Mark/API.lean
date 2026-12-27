module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Mark
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Apply
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Stow.Bridge

/-!
# Box criterion for the Sato–Tate theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Abelian Common
open scoped Kronecker Topology

variable {K : Type} [Field K] [NumberField K] [Places K]
  [Algebra K ℂ] {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}
  {D : Type} [Group D] [Fintype D] [DecidableEq D]

theorem Mark.box (M : Mark A η) (h : A.IsAV) :
    Box (standard K) M.rho (fun v => A.Good ((standard K).index v)) := by
  exact (M.stow h).some.box

theorem Mark.fan_yoke (M : Mark A η) (h : A.IsAV)
    (π : Galois K →* D) (ho : IsOpen (π.ker : Set (Galois K))) :
    Fan (standard K) (fun c => yoke (M.rho c) π)
      (fun v => A.Good ((standard K).index v) ∧ (standard K).inertia v ≤ π.ker)
      (M.formC ⊗ₖ 1) := by
  exact (M.fan h).joint π ho

theorem Mark.box_yoke (M : Mark A η) (h : A.IsAV)
    (π : Galois K →* D) (ho : IsOpen (π.ker : Set (Galois K))) :
    Box (standard K) (fun c => yoke (M.rho c) π)
      (fun v => A.Good ((standard K).index v) ∧ (standard K).inertia v ≤ π.ker) := by
  exact ((M.stow h).some.joint π ho).box

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
