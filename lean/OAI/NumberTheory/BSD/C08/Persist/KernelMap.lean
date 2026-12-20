module

public import OAI.NumberTheory.BSD.C08.KernelDefs
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.C03.Strong.Map
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD

variable {A A' : AC} {G : PhaseGroup}

namespace Kernel

variable (T : Kernel A G)

section
variable (F : AC.Map A A') (c : ℝ)

/-- Transport kernel data along a functor that scales lengths by `c`. -/
@[implicit_reducible] def map : Kernel A' G where
  tape w := F.bundle (T.tape w)
  K w P := F.G.cut (T.K w P)
  rho := c * T.rho

theorem map_tape (w : ℝ) : (T.map F c).tape w = F.bundle (T.tape w) := rfl

theorem map_K (w : ℝ) (P : Profile G) : (T.map F c).K w P = F.G.cut (T.K w P) := rfl

@[simp] theorem map_rho : (T.map F c).rho = c * T.rho := rfl

end

variable [A.Tensor] (N : A.Bundle)

/-- Amplification by an auxiliary bundle (neutral spectator). -/
@[implicit_reducible] def rten : Kernel A G where
  tape w := T.tape w ⊗ᵦ N
  K w P := T.K w P ⊗ₛ ⊤
  rho := N.rank * T.rho

theorem rten_tape (w : ℝ) : (T.rten N).tape w = T.tape w ⊗ᵦ N := rfl

theorem rten_K (w : ℝ) (P : Profile G) : (T.rten N).K w P = T.K w P ⊗ₛ ⊤ := rfl

@[simp] theorem rten_rho : (T.rten N).rho = N.rank * T.rho := rfl

end Kernel

namespace AC.Map

/-- Link between kernel data, with no rho constraint. -/
@[ext] structure KLink (F : Map A A') (T : Kernel A G) (T' : Kernel A' G) where
  tape (w : ℝ) : F.Link (T.tape w) (T'.tape w)
  K (w : ℝ) (P : Profile G) : (tape w).fiber.relCut (T.K w P) (T'.K w P)

@[implicit_reducible] def kRoot (F : Map A A') (T : Kernel A G) (c : ℝ) :
    F.KLink T (T.map F c) where
  tape w := F.root (T.tape w)
  K w P := F.G.root_cut (T.K w P)

namespace KLink

variable {F : Map A A'}
variable {T : Kernel A G} {T' : Kernel A' G}

theorem cut_K (l : F.KLink T T') (w) (P) : (l.tape w).fiber.cut (T.K w P) = T'.K w P :=
  l.K w P

@[implicit_reducible] def id (T : Kernel A G) : (Map.id A).KLink T T where
  tape _ := .id _
  K _ _ := AddFun.Link.id_cut _

end KLink
end AC.Map
end OAI.NumberTheory.BSD
