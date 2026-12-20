module

public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Mat

/-!
# Tests of matrix-valued charts

After fixing a phase we take arbitrary tests by dot product,
or probes (evaluate a rank-one form in a block).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Energy

variable {C : Sheet} {S : Shell C}

section
variable {ι V : Type*} (c : Chart S (ι → V)) (i : ι)

def phase : Chart S V :=
  c.map (fun g => g i)

theorem reg_phase : (c.phase i).Reg = c.Reg := rfl

theorem deg_phase (A X) : (c.phase i).deg A X = c.deg A X i := rfl

theorem d_phase (A) : (c.phase i).d A = c.d A i := rfl

end

variable {B : Blocks} {v : Dims B} (c : Chart S (Form v)) (X : Form v) (p : Probe v)

def test : Chart S ℝ :=
  c.map X.dot

def probe : Chart S ℝ :=
  c.map (fun g => g.ev p.idx p.vec p.vec)

theorem test_sq : c.test p.sq = c.probe p :=
  congrArg c.map (funext fun g => Form.sq_dot p.idx p.vec g)

theorem reg_test : (c.test X).Reg = c.Reg := rfl

theorem deg_test (A x) : (c.test X).deg A x = X.dot (c.deg A x) := rfl

theorem d_test (A) : (c.test X).d A = X.dot (c.d A) := rfl

theorem reg_probe : (c.probe p).Reg = c.Reg := rfl

theorem deg_probe (A x) :
    (c.probe p).deg A x = (c.deg A x).ev p.idx p.vec p.vec := rfl

theorem d_probe (A) : (c.probe p).d A = (c.d A).ev p.idx p.vec p.vec := rfl

end OAI.NumberTheory.BSD.RADCOM.Chart
