module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepProblem
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Time translation -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

@[expose] public section

def Pt.shift (a : ℝ) (p : Pt) : Pt := ((p.v + a,p.w),p.u)

variable (a e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt)

@[simp] lemma Pt.shift_v : (p.shift a).v = p.v + a := rfl
@[simp] lemma Pt.shift_w : (p.shift a).w = p.w := rfl
@[simp] lemma Pt.shift_u : (p.shift a).u = p.u := rfl

lemma Pt.shift_add : p.shift a = p + ((a,0),0) :=
  Prod.ext (Prod.ext rfl (add_zero _).symm) (add_zero _).symm

lemma D_shift (f : Pt → ℂ) :
    D e (fun q => f (q.shift a)) p = D e f (p.shift a) := by
  unfold D
  simp only [Pt.shift_u]
  simp only [Pt.shift_add, fderiv_comp_add_right]

lemma curl_shift (f : Pt → Row) (i j) :
    curl e (fun q => f (q.shift a)) p i j = curl e f (p.shift a) i j := by
  rw [curl, curl, D_shift a e p (fun q => f q j), D_shift a e p (fun q => f q i)]

lemma nab_shift (j) :
    nab e (fun q => s (q.shift a)) p j = nab e s (p.shift a) j := by
  rw [nab, nab, D_shift a e p (fun q => (s q).ψ j), Pt.shift_w]

lemma A_shift (j) :
    A e (fun q => s (q.shift a)) p j = A e s (p.shift a) j := by
  simp only [A, nab_shift, Pt.shift_w]

lemma B_shift (j) :
    B e (fun q => l (q.shift a)) (fun q => s (q.shift a)) p j =
      B e l s (p.shift a) j := by
  simp only [B, nab_shift, Pt.shift_w]

lemma F_shift :
    F e (fun q => l (q.shift a)) (fun q => s (q.shift a)) p =
      F e l s (p.shift a) := by
  funext i j k
  simp only [F, Fa, Fb, Fc, Ft, Fq, Fy, Pt.shift_w,
    curl_shift a e p (fun q => (s q).a), curl_shift a e p (fun q => (s q).b),
    curl_shift a e p (fun q => (s q).c), curl_shift a e p (fun q => (s q).t),
    curl_shift a e p (fun q => (s q).q), curl_shift a e p (fun q => y (l q))]

variable {a e l s p}

lemma FullAt.shift (h : FullAt e l s (p.shift a)) :
    FullAt e (fun q => l (q.shift a)) (fun q => s (q.shift a)) p where
  good := h.good
  curv i j := by rw [F_shift]; exact h.curv i j
  a j hj := by rw [A_shift]; exact h.a j hj
  b j hj := by rw [B_shift]; exact h.b j hj

lemma ScriAt.shift (h : ScriAt e l s (p.shift a)) :
    ScriAt e (fun q => l (q.shift a)) (fun q => s (q.shift a)) p where
  good := h.good
  curv i j hi hj := by rw [F_shift]; exact h.curv i j hi hj
  b j hj := by rw [B_shift]; exact h.b j hj
  gauge := h.gauge

lemma AxisAt.shift (h : AxisAt e l s (p.shift a)) :
    AxisAt e (fun q => l (q.shift a)) (fun q => s (q.shift a)) p where
  good := h.good
  curv j := by rw [F_shift]; exact h.curv j
  a j hj := by rw [A_shift]; exact h.a j hj

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
