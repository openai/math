module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Graded changes of variables for AP residuals -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open scoped Topology
open Filter

section

@[expose] public section

/-- Relate two AP fields by a change of variables respecting a grading.
We compare equation values at p and p'. Thus we require field equality
just locally, and the derivative weights just for scalar composition at p'. -/
structure Change (g : Grade) (e e' : ℝ) (l l' : Pt → ℝ) (s s' : Pt → State)
    (p p' : Pt) where
  T : Pt → Pt
  S : State → State
  center : T p' = p
  depth : g.W (-g.d) p.w p'.w
  scale : g.W (g.h + g.bar g.h) ((e : ℂ)^2 / 2) ((e' : ℂ)^2 / 2)
  rel (x) : g.Rel x (S x)
  pull (f : Pt → ℂ) (hf : DifferentiableAt ℝ f p) (i) :
    g.W (g.idx i) (D e f p i) (D e' (f ∘ T) p' i)
  ds : DifferentiableAt ℝ s p
  dl : DifferentiableAt ℝ l p
  state : s' =ᶠ[𝓝 p'] S ∘ s ∘ T
  lapse : l' =ᶠ[𝓝 p'] l ∘ T

end
namespace Change

variable {g : Grade} {e e' : ℝ} {l l' : Pt → ℝ} {s s' : Pt → State} {p p' : Pt}

private lemma D_zero (i) : D e (0 : Pt → ℂ) p i = 0 := by
  unfold D
  simp only [fderiv_zero, Pi.zero_apply, zero_apply, mul_zero, sub_self, add_zero, zero_div]
  fin_cases i <;> rfl

private lemma D_of_mul {f f' : Pt → ℂ} {c : ℂ} (h : f' =ᶠ[𝓝 p] c • f) (i) :
    D e f' p i = c * D e f p i := by
  unfold D
  have d : fderiv ℝ f' p = c • fderiv ℝ f p := by
    rw [h.fderiv_eq]
    by_cases hc : c = 0
    · rw [hc, zero_smul, zero_smul, fderiv_zero, Pi.zero_apply]
    let := invertibleOfNonzero hc
    exact fderiv_const_smul_of_invertible _
  simp only [d, smul_apply, smul_eq_mul]
  rw [mul_left_comm Complex.I c, ← mul_sub, ← mul_add]
  fin_cases i
  · rfl
  · simp only [show (⟨1,_⟩ : Fin 4) = 1 from rfl, quad_1, mul_div_assoc]
    rw [mul_left_comm]
  · simp only [show (⟨2,_⟩ : Fin 4) = 2 from rfl, quad_2, mul_div_assoc]
    rw [mul_left_comm]
  · rfl

variable (C : g.Change e e' l l' s s' p p')

include C
public section

lemma point : g.Rel (s p) (s' p') := by
  simp only [C.state.self_of_nhds, Function.comp_apply, C.center]
  exact C.rel _

lemma lapse_point : l' p' = l p := by
  rw [C.lapse.self_of_nhds, Function.comp_apply, C.center]

/-- Differentiate a scalar component of weight k. -/
lemma deriv (k : ℤ) (f : State → ℝ → ℂ)
    (hf : DifferentiableAt ℝ (fun q => f (s q) (l q)) p)
    (hw : ∀ x m, g.W k (f x m) (f (C.S x) m)) :
    g.Lower k (D e (fun q => f (s q) (l q)) p)
      (D e' (fun q => f (s' q) (l' q)) p') := by
  let t := fun q => f (s q) (l q)
  have he : (fun q => f (s' q) (l' q)) =ᶠ[𝓝 p'] g.z ^ k • (t ∘ C.T) := by
    filter_upwards [C.state, C.lapse] with q hs hl
    rw [hs, hl]
    exact (hw ..).eq
  intro i
  rw [D_of_mul he]
  have h := C.pull t hf i
  by_cases hz : g.z = 0 ∧ k < 0
  · have hv : D e t p i = 0 := by
      have ht : t = 0 := funext fun q => (hw (s q) (l q)).vanish hz.1 hz.2
      rw [ht, D_zero]
    rw [h.zero_of_left hv, mul_zero]
    change g.W _ (D e t p i) 0
    rw [hv]; exact .zero ..
  · have hk : g.W k 1 (g.z ^ k) :=
      ⟨(mul_one _).symm, fun h₁ h₂ => (hz ⟨h₁,h₂⟩).elim⟩
    simpa only [one_mul] using hk.mul h

lemma curl_weight (k : ℤ) (f : State → ℝ → Row)
    (hf : DifferentiableAt ℝ (fun q => f (s q) (l q)) p)
    (hw : ∀ x m, g.Lower k (f x m) (f (C.S x) m))
    (i j) :
    g.W (k + g.idx i + g.idx j)
      (curl e (fun q => f (s q) (l q)) p i j)
      (curl e' (fun q => f (s' q) (l' q)) p' i j) := by
  have h (n) := C.deriv (k + g.idx n) (fun x m => f x m n)
    (differentiableAt_pi.mp hf n) (fun x m => hw x m n)
  exact ((h j i).change (by omega)).sub (h i j)

end
end Change
end

/-! ## Residual covariance -/

@[expose] public section

/-- Connection weight of the component with given index in F. -/
def curvature (g : Grade) (k : Fin 6) : ℤ :=
  if k.val == 0 then 0
  else if k.val == 1 then -g.h
  else if k.val == 2 then g.h
  else if k.val == 3 then g.d - g.h
  else if k.val == 4 then g.d
  else -g.idx 0

namespace Change
variable {g : Grade} {e e' : ℝ} {l l' : Pt → ℝ} {s s' : Pt → State} {p p' : Pt}
variable (C : g.Change e e' l l' s s' p p')
include C

section
variable (i j : Fin 4)

lemma Fa_weight : g.W (0 + g.idx i + g.idx j)
    (Fa e l s p i j) (Fa e' l' s' p' i j) := by
  rw [Fa, Fa, C.lapse_point]
  exact (C.curl_weight _ (fun x _ => x.a)
    (State.aL.differentiableAt.comp p C.ds) (fun x _ => (C.rel x).a) i j).add
    (C.point.fa C.depth _ i j C.scale)

lemma Fb_weight : g.W (-g.h + g.idx i + g.idx j)
    (Fb e l s p i j) (Fb e' l' s' p' i j) := by
  rw [Fb, Fb, C.lapse_point]
  exact (C.curl_weight _ (fun x _ => x.b)
    (State.bL.differentiableAt.comp p C.ds) (fun x _ => (C.rel x).b) i j).add
    (C.point.fb C.depth _ i j)

lemma Fc_weight : g.W (g.h + g.idx i + g.idx j)
    (Fc e l s p i j) (Fc e' l' s' p' i j) := by
  rw [Fc, Fc, C.lapse_point]
  exact (C.curl_weight _ (fun x _ => x.c)
    (State.cL.differentiableAt.comp p C.ds) (fun x _ => (C.rel x).c) i j).add
    (C.point.fc C.depth _ i j)

lemma Ft_weight : g.W (g.d - g.h + g.idx i + g.idx j)
    (Ft e l s p i j) (Ft e' l' s' p' i j) := by
  rw [Ft, Ft, C.lapse_point]
  exact (C.curl_weight _ (fun x _ => x.t)
    (State.tL.differentiableAt.comp p C.ds) (fun x _ => (C.rel x).t) i j).add
    (C.point.ft C.depth _ i j)

lemma Fq_weight : g.W (g.d + g.idx i + g.idx j)
    (Fq e l s p i j) (Fq e' l' s' p' i j) := by
  rw [Fq, Fq, C.lapse_point]
  exact (C.curl_weight _ (fun x _ => x.q)
    (State.qL.differentiableAt.comp p C.ds) (fun x _ => (C.rel x).q) i j).add
    (C.point.fq C.depth _ i j)

lemma Fy_weight : g.W (-g.idx 0 + g.idx i + g.idx j)
    (Fy e l s p i j) (Fy e' l' s' p' i j) := by
  rw [Fy, Fy, C.lapse_point]
  exact (C.curl_weight _ (fun _ m => y m)
    (yL.differentiableAt.comp p C.dl) (fun _ m => Rel.y g m) i j).add
    (C.point.fy _ i j)

lemma F_weight (k : Fin 6) :
    g.W (g.curvature k + g.idx i + g.idx j)
      (F e l s p i j k) (F e' l' s' p' i j k) := by
  fin_cases k
  · exact C.Fa_weight i j
  · exact C.Fb_weight i j
  · exact C.Fc_weight i j
  · exact C.Ft_weight i j
  · exact C.Fq_weight i j
  · exact C.Fy_weight i j

end

lemma nab_weight (j : ℕ) :
    g.Lower (g.weyl j) (nab e s p j) (nab e' s' p' j) :=
  (C.deriv _ (fun x _ => x.ψ j)
    ((State.ψL j).differentiableAt.comp p C.ds)
    (fun x _ => (C.rel x).ψ j)).add (C.point.nabLow C.depth j)

lemma A_weight (j : ℕ) :
    g.W (g.weyl j + g.d) (A e s p j) (A e' s' p' j) :=
  (C.nab_weight j 3).sub
    ((weigh_pair (C.nab_weight (j+1)) (C.point.Z C.depth)).change
      (show _ = g.weyl j + g.d by rw [weyl_succ, sub_add_cancel]))

lemma B_weight (j : ℕ) :
    g.W (g.weyl j + g.bar g.h) (B e l s p j) (B e' l' s' p' j) := by
  rw [B, B, C.lapse_point]
  exact ((weigh_pair (C.nab_weight (j+1)) (C.point.Y C.depth _)).change
    (by rw [weyl_succ, show g.idx 0 = g.h + g.bar g.h - g.d from rfl]; omega)).sub
      (weigh_pair (C.nab_weight j) (C.point.Zbar C.depth))

lemma good : (s' p').Good p'.w (l' p') ↔ (s p).Good p.w (l p) := by
  rw [State.Good, State.Good, C.point.det C.depth, C.lapse_point]

lemma F_zero {i j} (h : F e l s p i j = 0) : F e' l' s' p' i j = 0 :=
  funext fun k => (C.F_weight i j k).zero_of_left (congrFun h k)

lemma full (h : FullAt e l s p) : FullAt e' l' s' p' where
  good := C.good.mpr h.good
  curv i j := C.F_zero (h.curv i j)
  a j hj := (C.A_weight j).zero_of_left (h.a j hj)
  b j hj := (C.B_weight j).zero_of_left (h.b j hj)

end Change
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade
