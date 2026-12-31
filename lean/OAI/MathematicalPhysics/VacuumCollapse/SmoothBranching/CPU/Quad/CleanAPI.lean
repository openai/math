module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.DriverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned

/-!
# Clean wave coefficients at gates

See Cn and Cs. At gates we use a Taylor surrogate near the mark,
including first-order variation using the normalized reader.

Here are the LC polynomials; also used for writing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Ultra Stab Code WJ EAlg Param Feas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable [Cal.Device] [Bench] [Stock] [Scope] [Annual] [Colors]

abbrev LCPoly := V 4 → LC SymIx ℝ

section

variable [UIdx] (g : Gate) (c : ℤ)

def nom : LCPoly :=
  let st := ticket (cal.label c)
  cut st g c (linT st)

def vary (m : Fld) : LCPoly :=
  let st := ticket (cal.label c)
  cut st g c (dlinT st m)

def clean (h : ℝ) (m : Fld) : LCPoly :=
  nom g c + h • vary g c m

theorem isPoly_nom : Taylor.IsPoly quadOrder (nom g c) :=
  isPoly_cut ..

theorem isPoly_vary (m : Fld) : Taylor.IsPoly quadOrder (vary g c m) :=
  isPoly_cut ..

theorem isPoly_clean (h : ℝ) (m : Fld) : Taylor.IsPoly quadOrder (clean g c h m) :=
  (isPoly_nom g c).add ((isPoly_vary g c m).const_smul _)

end

structure CleanResult [Scale] (g : Hy Gate) (c : Hy ℤ) : Prop where
  matched : Match (scene g c).mark (nom g c) (linT (ticket (cal.label c)))
  mild : Mild (nom g c)
  nom_unit {x : Hy (V 4)} : ‖x‖ ≲[sub] 1 → ‖nom g c x‖ ≲[sub] 1
  vary_unit {m : Hy Fld} {x : Hy (V 4)} : ReadCost 0 m → ‖x‖ ≲[sub] 1 → ‖vary g c m x‖ ≲[sub] 1
  poly : ReadPoly (vary g c)

variable [Cal.Program] [Built]

class CleanOK : Prop where
  result [Scale] {g : Hy Gate} {c : Hy ℤ} :
    AliveCycle c → Ev (g ∈ circuit.gates) → CleanResult g c
  nom_comp [Session] {p : Precision} {W : Work} {g : Hy Gate} {c : Var ℤ} {x : Var (V 4)} :
    Ev (g ∈ circuit.gates) → Trial.Feasible p W (actual (cal.label c)) →
    Comp (plan p) W x → Comp (plan p) W (nom g c x)
  vary_comp [Session] {p : Precision} {W : Work} {g : Hy Gate} {c : Var ℤ}
    {m : Var Fld} {x : Var (V 4)} :
    Ev (g ∈ circuit.gates) → Trial.Feasible p W (actual (cal.label c)) →
    ReadExec p W (cal.time c) m → Comp (plan p) W x → Comp (plan p) W (vary g c m x)

class CleanAgrees [Clock] [Drum] : Prop where
  approx [Scale] {g : Hy Gate} {c : Hy ℤ} {h : Hy ℝ} {m n : Hy Fld} {x : Hy (V 4)} :
    AliveCycle c → Ev (g ∈ circuit.gates) → Ev (0 < h) → h ≐[sub] hh →
    ReadCost 0 m → ValidN n → ReaderHere (scene g c).mark h m n →
    ‖x‖ ≲[sub] hh ^ q0 →
    ‖lc n ((scene g c).mark + x) - clean g c h m x‖ ≲[sub] hh ^ (1.995 * (A : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad
