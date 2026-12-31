module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket

/-!
# Clean gate kernel

At any station the leading quartic output as a function of four incident
amplitudes at the mark. In logic this is the mixed-source algebraic symbol.
In writing it is the residue (Cc4). See Cn, Cs for their use for actual
transport/emission.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false
@[expose] public section

noncomputable section

open Ultra Stab Code EAlg
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

def vac (u : Ten ℝ) : Reduced.Param × WJ.Jet2 (Ten ℝ) :=
  (0, (u, 0), 0)

variable [Bench] [Scope] [Colors] [UIdx]
  (st : Station) (g : Gate) (c : ℤ)

def bg : Ten ℝ :=
  (Scope.u st).uncurry (Colors.mark st g c)

def zeta (i : Fin 4) : V 4 :=
  Hb.sign i • grad (Colors.face st (.arm (.into ⟨g, i⟩)) c).phase (Colors.mark st g c)

def slope : V 4 :=
  if g.kind = .write then
    (Colors.red st g c).a • grad (Colors.red st g c).V (Colors.mark st g c)
  else 0

def den : Finset (Fin 4) → ℝ :=
  Cc.denom (Reduced.psym (bg st g c)) (zeta st g c) (g.kind = .write) (slope st g c)

/-- Inputs already signed (last two supplied conjugated). Echo zero. -/
def kick : (Fin 4 → Ten ℂ) → Ten ℂ :=
  Cc.kernel (Cc.taylor Reduced.form (vac (bg st g 0)))
    (zeta st g 0) (den st g 0) (g.kind = .write)

theorem kick_slotLinear : Cc.SlotLinear ℂ Finset.univ (kick st g) :=
  Cc.kernel_slotLinear _ _ _ _

def kickM : MultilinearMap ℂ (fun _ : Fin 4 => Ten ℂ) (Ten ℂ) :=
  (kick_slotLinear st g).bundled

theorem kickM_apply (v : Fin 4 → Ten ℂ) : kickM st g v = kick st g v := rfl

theorem kick_smul (a : Fin 4 → ℂ) (v : Fin 4 → Ten ℂ) :
    kick st g (fun i => a i • v i) = (∏ i, a i) • kick st g v :=
  Cc.kernel_smul _ _ _ _ _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad
