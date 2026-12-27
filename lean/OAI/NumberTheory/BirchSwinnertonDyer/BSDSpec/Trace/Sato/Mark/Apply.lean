module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Common
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Marked
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Mark
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Cabin

/-!
# Packing common tensors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Abelian Common
open scoped Kronecker Topology

variable {K : Type} [Field K] [NumberField K] [Places K] [Algebra K ℂ]
  {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}

theorem Mark.stow (M : Mark A η) (h : A.IsAV) :
    Nonempty (Stow M.rho (fun v => A.Good ((standard K).index v))
      M.form (wheel M.periods.P)) := by
  obtain ⟨c⟩ := M.cabin h
  exact ⟨{
    j := c.j
    cont := c.cont
    openMap := c.opens
    route := c.route
    cyc := c.cyclo _
    skew := M.skew
    fan := M.fan h
    shell := .ofBare c.bare
    cloak := c.cloak.some }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
