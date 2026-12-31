module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spin.WeylBase
public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrCartanDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Weyl spinors

A real-linear model for the Weyl fiber and differential Bianchi symbol,
for use both at infinity and on the compact part in the Kerr estimates.

Think of `ψ : Spin` as a symmetric spinor ψ_ABCD. Indices range over
0 and 1. We store five complex components, indexed by the number of 1's;
real then imaginary part.

We identify a real vector (t,x,y,z) with the Hermitian matrix
`σ(v)^{AA'} = [[t+z,x−iy],[x+iy,t−z]]`. A Lorentz generator m (boost B and
axial rotation R) corresponds to the traceless 2×2 matrix
H(m) = (B−iR)·Pauli / 2, so σ(mv)=Hσ(v)+σ(v)H†. Then H acts on ψ by
contragredient action on all four slots (`act`). The divergence condition
`∂^{AA'} ψ_ABCD=0` (vector derivative raised by inverse Minkowski
metric and converted via σ) is imposed on a prospective derivative as
`Good`. We use explicit polynomial formulas throughout; the above
spinor interpretation is motivation only.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff

noncomputable section
namespace BlackHoleFormation.Kerr.Spin
open scoped SmoothBranching.PolyFamily
open SmoothBranching.CEFE

@[expose] public section
open SmoothBranching

variable {α : Type}

def row2 (x y : α) (j : Fin 2) : α :=
  if j.val == 0 then x else y

def row5 (a b c d e : α) (j : Fin 5) : α :=
  if j.val == 0 then a
  else if j.val == 1 then b
  else if j.val == 2 then c
  else if j.val == 3 then d
  else e

def jC (z : V 2) : V 2 := row2 (-z 1) (z 0)

def mulC (z w : V 2) : V 2 := z 0 • w + z 1 • jC w

/-- Complex vector B−iR of a Lorentz generator. -/
def axial (m : LorAlg) (j : Fin 3) : V 2 :=
  row2 (m.1 j) (-m.2 j)

/-- Infinitesimal Lorentz action: writing H = [[h,l],[r,−h]], component j is
`−(4−2j)h ψ_j − j l ψ_{j−1} − (4−j)r ψ_{j+1}`. -/
def act (m : LorAlg) (ψ : Spin) : Spin :=
  let a := (1/2 : ℝ) • axial m
  let h := a 2
  let l := a 0 - jC (a 1)
  let r := a 0 + jC (a 1)
  row5
    ((-4 : ℝ) • (mulC h (ψ 0) + mulC r (ψ 1)))
    ((-2 : ℝ) • mulC h (ψ 1) - mulC l (ψ 0) - (3 : ℝ) • mulC r (ψ 2))
    ((-2 : ℝ) • (mulC l (ψ 1) + mulC r (ψ 3)))
    ((2 : ℝ) • mulC h (ψ 3) - (3 : ℝ) • mulC l (ψ 2) - mulC r (ψ 4))
    ((4 : ℝ) • (mulC h (ψ 4) - mulC l (ψ 3)))

/-- Two equations for each consecutive pair, in a fixed z-axis frame. -/
def chain (d : Fin 4 → Spin) (j : Fin 4) : Fin 2 → V 2 :=
  row2
    (-d 0 j.castSucc + d 3 j.castSucc + d 1 j.succ + jC (d 2 j.succ))
    (d 1 j.castSucc - jC (d 2 j.castSucc) - d 0 j.succ - d 3 j.succ)

def Good (d : Fin 4 → Spin) : Prop := chain d = 0

end -- public

poly_compile [row2, row5, jC, mulC, axial, act, chain]

public section
open scoped SmoothBranching.VRing

theorem bilin_act : IsBilinearMap ℝ act := by poly_fam

theorem lin_chain : IsLinearMap ℝ chain := by poly_fam

theorem Good.zero : Good 0 := lin_chain.map_zero

theorem Good.add {u v} (hu : Good u) (hv : Good v) : Good (u + v) := by
  unfold Good at *
  rw [lin_chain.map_add, hu, hv, add_zero]

theorem Good.smul {u} (hu : Good u) (a : ℝ) : Good (a • u) := by
  unfold Good at *
  rw [lin_chain.map_smul, hu, smul_zero]

@[expose] def good : Submodule ℝ (Fin 4 → Spin) where
  carrier := {d | Good d}
  zero_mem' := Good.zero
  add_mem' := Good.add
  smul_mem' a _ h := Good.smul h a

theorem act_br (m n : LorAlg) (ψ : Spin) :
    act (m.br n) ψ = act m (act n ψ) - act n (act m ψ) := by
  vring

theorem act_good (m : LorAlg) (d : Fin 4 → Spin) (hd : Good d) :
    Good (fun i => act m (d i) - ∑ j, m.act (e4 i) j • d j) := by
  simp only [Good, Fin.sum_univ_four]
  vring_mod [m, hd]

/-- Wave equation from Bianchi, at the principal-symbol level. -/
theorem trace (d : Fin 4 → Fin 4 → Spin)
    (hg : ∀ i, Good (d i)) (hs : ∀ i j, d i j = d j i) :
    -d 0 0 + d 1 1 + d 2 2 + d 3 3 = 0 := by
  vring_mod [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, hg 0, hg 1, hg 2, hg 3]

end
end BlackHoleFormation.Kerr.Spin

end

end OAI.MathematicalPhysics.VacuumCollapse
