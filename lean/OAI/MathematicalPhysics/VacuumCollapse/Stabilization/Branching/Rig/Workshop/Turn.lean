module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreApparatus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Turn

/-!
# A rotation for frame construction

A Cholesky factor C is useful for constructing frames; the
rotation below adjusts this normalization so it sees a specified
unit vector n: it sends n to the direction of C n. We use a
Cayley transform, avoiding a choice of tangent frame. The
formula is smooth and orthogonal even inside the unit ball;
we give jet estimates to use it also at far ends of rays.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open scoped SmoothBranching.Ultra.Grow Vec

variable {k : ℕ}

/-! ## Cayley transform -/

def cayley (S : Mat k k) : Mat k k :=
  (1-S)⁻¹ * (1+S)

section
variable {S : Mat k k} (h : Sᵀ = -S)
include h

lemma cayley_dot (v : V k) :
    v ⬝ᵥ ((1-S) *ᵥ v) = rad v ^ 2 := by
  have e : v ⬝ᵥ (S *ᵥ v) = - (v ⬝ᵥ (S *ᵥ v)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  rw [sub_mulVec,one_mulVec,dotProduct_sub,rad_sq]
  linarith only [e]

lemma cayley_det : IsUnit (1-S).det := by
  apply isUnit_iff_ne_zero.mpr
  intro e
  obtain ⟨v,ne,g⟩ := exists_mulVec_eq_zero_iff.mpr e
  apply ne
  exact rad_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← cayley_dot h v, g, dotProduct_zero]))

lemma cayley_map {v w : V k} (g : S *ᵥ (w+v) = w-v) : cayley S *ᵥ v = w := by
  have e : (1+S) *ᵥ v = (1-S) *ᵥ w := by
    rw [mulVec_add] at g
    rw [add_mulVec,sub_mulVec,one_mulVec,one_mulVec,eq_sub_iff_add_eq,
      add_assoc,add_comm (S *ᵥ v),g]; abel
  rw [cayley, ← mulVec_mulVec, e, mulVec_mulVec,nonsing_inv_mul _ (cayley_det h),one_mulVec]

lemma cayley_orth : (cayley S)ᵀ * cayley S = 1 := by
  suffices cayley S * (cayley S)ᵀ = 1 from mul_eq_one_comm.mp this
  have t : (1-S)ᵀ = (1+S) := by rw [transpose_sub,transpose_one,h,sub_neg_eq_add]
  have i : (1-S)ᵀ * ((1-S)⁻¹)ᵀ = 1 := by
    rw [← transpose_mul,nonsing_inv_mul _ (cayley_det h),transpose_one]
  have e : (1+S) * (1+S)ᵀ = (1-S) * (1-S)ᵀ := by
    rw [t,transpose_add,transpose_one,h]
    simp only [← sub_eq_add_neg, mul_add, add_mul, one_mul, mul_one, sub_mul, mul_sub]
    abel
  rw [cayley,transpose_mul,mul_assoc,← mul_assoc (1+S),e,mul_assoc (1-S),i,
    mul_one,nonsing_inv_mul _ (cayley_det h)]

end

/-! ## Rotation -/

def weight (n u : V k) : ℝ := u ⬝ᵥ u + (1 - n ⬝ᵥ n)

def d (C : Mat k k) (n : V k) : ℝ := √(weight n (C *ᵥ n))

def midpoint (C : Mat k k) (n : V k) := C *ᵥ n + d C n • n

def step (C : Mat k k) (n : V k) := C *ᵥ n - d C n • n

def wedge (C : Mat k k) (n : V k) : Mat k k :=
  let W := vecMulVec (step C n) (midpoint C n)
  (weight n (midpoint C n))⁻¹ • (W - Wᵀ)

def rotation (C : Mat k k) (n : V k) : Mat k k := cayley (wedge C n)

structure Good (C : Mat k k) (n : V k) : Prop where
  start : 0 < weight n (C *ᵥ n)
  mid : 0 < weight n (midpoint C n)

lemma skew (C : Mat k k) (n : V k) : (wedge C n)ᵀ = -wedge C n := by
  simp [wedge, ← smul_neg]

lemma orth (C : Mat k k) (n : V k) : (rotation C n)ᵀ * rotation C n = 1 :=
  cayley_orth (skew ..)

lemma at_one (n : V k) : rotation 1 n = 1 := by
  simp [rotation,cayley,wedge,step,d,weight]

variable {C : Mat k k} {n : V k}

lemma Good.scale (h : Good C n) : 0 < d C n := Real.sqrt_pos.mpr h.start

lemma Good.map (h : Good C n) (u : rad n = 1) :
    rotation C n *ᵥ (d C n • n) = C *ᵥ n := by
  have r : n ⬝ᵥ n = 1 := by rw [← rad_sq,u,one_pow]
  have dd : d C n ^ 2 = (C *ᵥ n) ⬝ᵥ (C *ᵥ n) := by
    rw [d, Real.sq_sqrt h.start.le,weight,r,sub_self,add_zero]
  have e : step C n ⬝ᵥ midpoint C n = 0 := by
    rw [step,midpoint,sub_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_comm (d C n • n) (C *ᵥ n),smul_dotProduct,
      dotProduct_smul _ n,r,smul_eq_mul,smul_eq_mul,mul_one,← sq,dd]
    abel
  apply cayley_map (skew ..)
  change wedge C n *ᵥ midpoint C n = step C n
  have l : midpoint C n ⬝ᵥ midpoint C n = weight n (midpoint C n) := by
    rw [weight,r,sub_self,add_zero]
  simp [wedge,smul_mulVec,sub_mulVec,transpose_vecMulVec,vecMulVec_mulVec,e,l,
    inv_smul_smul₀ h.mid.ne']

/-!
## Estimates
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : Budget} {x : Hy E}

lemma cayley_jet {S : Hy (E → Mat k k)} (h : AllJetAt β 1 S x)
    (g : Ev ((S x)ᵀ = -S x)) :
    AllJetAt β 1 (fun y => cayley (S y)) x := by
  have u : AllJetAt β 1 (fun y => 1 - S y) x := by rijet [h]
  have b : Sound β (1 - S x) := by
    refine .of_lower u.val fun v => ?_
    rigrow [g.mono (fun g => cayley_dot g v)]
  unfold cayley
  rijet [inverse_jet u b,h]

lemma weighted {n : Hy (V k)} (u : Ev (rad n ≤ 1)) {C : Hy (Mat k k)} (h : Sound β C) :
    Ev (0 < weight n (C *ᵥ n)) ∧ weight n (C *ᵥ n) ≐[β] 1 := by
  simp only [weight,← rad_sq]
  have v : Ev (rad n ^ 2 ≤ 1) := u.mono fun u => pow_le_one₀ (rad_nonneg _) u
  rigrow [v,h.apply n]

lemma dyad_jet {f g : Hy (E → V k)} (hf : AllJetAt β 1 f x) (hg : AllJetAt β 1 g x) :
    AllJetAt β 1 (fun y => vecMulVec (f y) (g y)) x := by
  refine matrix_jet fun i j => ?_
  simp only [vecMulVec_apply]
  rijet [hf,hg]

theorem rotation_jet {f : Hy (E → Mat k k)} {g : Hy (E → V k)}
    (hf : AllJetAt β 1 f x) (hg : AllJetAt β 1 g x)
    (u : Ev (rad (g x) ≤ 1)) (b : Sound β (f x))
    (shift : ∀ t : Hy ℝ, Ev (0 ≤ t) → t ≲[β] 1 → Sound β (f x + t • 1)) :
    Ev (Good (f x) (g x)) ∧
    AllJetAt β 1 (fun y => rotation (f y) (g y)) x := by
  obtain ⟨p,s⟩ := weighted u b
  have D : AllJetAt β 1 (fun y => d (f y) (g y)) x := by
    have w : AllJetAt β 1 (fun y => weight (g y) (f y *ᵥ g y)) x := by
      unfold weight; rijet [hf,hg]
    exact (jet_sqrt w p s.2).mono (by ugrow [p,s])
  have m := weighted u (shift (d (f x) (g x)) (.of_forall (Real.sqrt_nonneg _)) (by ugrow [D.val]))
  simp only [add_mulVec,smul_mulVec,one_mulVec] at m
  change Ev (0 < weight (g x) (midpoint (f x) (g x))) ∧
    weight (g x) (midpoint (f x) (g x)) ≐[β] 1 at m
  refine ⟨(p.and m.1).mono fun e => ⟨e.1,e.2⟩, cayley_jet ?_ (.of_forall (skew ..))⟩
  have M : AllJetAt β 1 (fun y => midpoint (f y) (g y)) x := by unfold midpoint; rijet [hf,hg,D]
  have S : AllJetAt β 1 (fun y => step (f y) (g y)) x := by unfold step; rijet [hf,hg,D]
  have H : AllJetAt β 1 (fun y => weight (g y) (midpoint (f y) (g y))) x := by
    unfold weight; rijet [M,hg]
  simp only [wedge]
  rijet [dyad_jet S M,H,m]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Turn
