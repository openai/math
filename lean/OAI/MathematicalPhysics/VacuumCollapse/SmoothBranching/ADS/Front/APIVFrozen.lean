module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysDefs

/-!
# Reading a spatial operator on packets

An operator satisfying a single-scale kernel criterion has its action on
packets determined, up to small error, by evaluation of its symbol on their
phase-space labels. This works for slices, not involving time derivatives.
It is used both for realizing the scalar phase and for the propagation and
current calculations in ADS X–Y.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

variable {I J : Type}

namespace Rake

variable (r : Rake) (t : ℝ) (sg : I → Sense) (q : ℝ)
  (a : Page.space.Sym I J)

/-- Block diagonal display of the symbol on the moving phase-space labels.
Uses the sign of the input component; we use this for sign-preserving
symbols or with signs assigned constant. `q` is the symbol's frequency
normalization. -/
def display : MatOp (Fin r.n × I) (Fin r.n × J) :=
  ⟨fun j i => if j.1 = i.1 then
    a (r.pos t (sg i.2) i.1) (q⁻¹ • r.freq t (sg i.2) i.1) j.2 i.2 else 0⟩

theorem display_get (j i) :
    (r.display t sg q a).get j i = if j.1 = i.1 then
      a (r.pos t (sg i.2) i.1) (q⁻¹ • r.freq t (sg i.2) i.1) j.2 i.2 else 0 := rfl

end Rake

variable [Request] [Design] [Scene] [RakeData]

/--
Contract: packet estimate. For convenient use with rows of different
signs, allow component-dependent sign assignments `sg`, `tg`. The
freeze error scale has the frequency and position uncertainty costs.
Here `p` is the packet frequency; `q` the symbol normalization; `r`
the Lipschitz rate.
-/
class FreezeAPI : Prop where
  snap {I J : Type} [Fintype I] [Fintype J]
    {p R tc t : Hy ℝ} (hp : RakeScale p R) (ht : Ev (|t - tc| ≤ 0.003 * R))
    {X : Hy (SOp I J)} {a : Hy (Page.space.Sym I J)}
    {A q r : Hy ℝ} (hA : Ev (0 ≤ A)) (hq : Ev (1 ≤ q)) (hr : Ev (1 ≤ r)) (hrq : r ≲[faint] q)
    (hX : Snap .space faint A q r 128 1 X a)
    (sg : Hy (I → Sense)) (tg : Hy (J → Sense))
    (hs : Ev (∀ x ξ j i, a x ξ j i ≠ 0 → tg j = sg i)) :
    let w : Hy ℝ := rakeWidth p R
    let d : Hy ℝ := A * ((q * w)⁻¹ + r * w)
    let b : Hy Rake := rake p R tc
    OMB faint 1 1 (b.readFiber t tg ⊚ X - b.display t sg q a ⊚ b.readFiber t sg) d ∧
    OMB faint 1 1 (X ⊚ (b.readFiber t sg)† - (b.readFiber t tg)† ⊚ b.display t sg q a) d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
