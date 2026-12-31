module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Label.Offset
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI

/-!
# Comparing shear

Work on a fixed spacetime equipped with Cartan orthogonal tractor
connection and **two** round markings as in the intrinsic boundary
system (GAPI). Their scale tractors coincide (slot L). Let
`p` denote a point in the new marking and prime the new slots;
unprimed slots are evaluated at `map p`.

* Compute E' by differentiating the position tractor ξ' = a ξ.
* Then ⟨N,E'⟩ is the time drift. Compute an angular derivative of
  this identity, using compatibility with the tractor pairing.
* Take trace-free parts. The new shear is the conformally weighted
  pullback plus the explicit kinematical offset.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching

open SmoothBranching.News SmoothBranching.NP Filter
open Set hiding pair_comm
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open SmoothBranching.NP.G SmoothBranching.Cartan

variable {p : V 4}

lemma cov_pair {a : Mat 6 6} {f g : V 4 → V 6}
    (hs : skew a) (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g p) (i : Fin 3) :
    da i (fun x => pair (f x) (g x)) p =
      pair (da i f p + a *ᵥ f p) (g p) + pair (f p) (da i g p + a *ᵥ g p) := by
  rw [pair_add_left, pair_add_right, skew_iff_pair.mp hs, add_add_add_comm, neg_add_cancel, add_zero]
  unfold da pair
  rw [fderiv_bil (differentiableAt_const tau) df dg, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_bil, zero_add]

lemma cov_smul {c : V 4 → ℝ} {f : V 4 → V 6}
    (dc : DifferentiableAt ℝ c p) (df : DifferentiableAt ℝ f p) (a : Mat 6 6) (i : Fin 3) :
    da i (fun p => c p • f p) p + a *ᵥ (c p • f p) =
      da i c p • f p + c p • (da i f p + a *ᵥ f p) := by
  rw [da, fderiv_fun_smul dc df, add_apply, add_comm ((c p • fderiv ℝ f p) _) _,
      add_assoc, smul_add, Matrix.mulVec_smul]
  rfl

lemma eval_sum (a : Fiber) (f : Fin 3 → V 4) :
    evalOne a (∑ j, f j) = ∑ j, evalOne a (f j) := by
  let L : V 4 →ₗ[ℝ] Mat 6 6 := ⟨⟨evalOne a, evalOne_add a⟩, evalOne_smul a⟩
  exact map_sum L _ _

/-- Two simultaneous traces at matched points of one geometry. -/
public structure Seam (l : Label) (A : Conn)
    (T : SkyFrame) (z : V 4 → V 4) (w : V 4 → ℝ) (v : V 4 → V 4) (σ : News)
    (T' : SkyFrame) (z' : V 4 → V 4) (w' : V 4 → ℝ) (v' : V 4 → V 4) (σ' : News) : Prop where
  old {p : V 4} : p ∈ cyl → ConfigAt T A z w v σ (l.map p)
  new {p : V 4} : p ∈ cyl → ConfigAt T' A z' w' v' σ' p
  point {p : V 4} : p ∈ cyl → z' p = z (l.map p)
  weight {p : V 4} : p ∈ cyl → w' p = l.a (sp p) * w (l.map p)
  scale {p : V 4} : p ∈ cyl → T'.L p = T.L (l.map p)

namespace Seam

variable {l : Label} {A : Conn} {T T' : SkyFrame} {z z' v v' : V 4 → V 4}
variable {w w' : V 4 → ℝ} {σ σ' : News}
variable (s : Seam l A T z w v σ T' z' w' v' σ')
include s

lemma position (hp : p ∈ cyl) : T'.ξ p = l.a (sp p) • T.ξ (l.map p) := by
  rw [(s.new hp).adapted.ξ, (s.old hp).adapted.ξ, s.weight hp, smul_smul]

lemma potential (hp : p ∈ cyl) (i : Fin 3) :
    alongE A z' p i =
      da i l.u p • alongL A z (l.map p) +
      ∑ j, l.J (sp p) i j • alongE A z (l.map p) j := by
  have d := (s.old hp).cdZ.differentiableAt infinity
  have e : EqOn z' (z ∘ l.map) cyl := fun _ => s.point
  have k := da_congr hp e.eventuallyEq_nhdsWithin ((s.new hp).cdZ.differentiableAt infinity)
    (d.comp _ (l.df hp)) i
  rw [alongE, s.point hp, k, l.da_comp hp d, evalOne_add, evalOne_smul, eval_sum]
  simp only [evalOne_smul]
  rfl

lemma cov_pull (hp : p ∈ cyl) {f : V 4 → V 6} (d : DifferentiableAt ℝ f (l.map p)) (i : Fin 3) :
    da i (f ∘ l.map) p + alongE A z' p i *ᵥ f (l.map p) =
      da i l.u p • (pd 0 f (l.map p) + alongL A z (l.map p) *ᵥ f (l.map p)) +
      ∑ j, l.J (sp p) i j • (da j f (l.map p) + alongE A z (l.map p) j *ᵥ f (l.map p)) := by
  rw [l.da_comp hp d, s.potential hp, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sum_mulVec, add_add_add_comm, ← smul_add, ← Finset.sum_add_distrib]
  simp only [Matrix.smul_mulVec, ← smul_add]

lemma angular (hp : p ∈ cyl) (i : Fin 3) :
    T'.E i p = da i (l.a ∘ sp) p • T.ξ (l.map p) +
      l.a (sp p) • (da i l.u p • T.L (l.map p) + ∑ j, l.J (sp p) i j • T.E j (l.map p)) := by
  have e : EqOn T'.ξ (fun x => (l.a ∘ sp) x • (T.ξ ∘ l.map) x) cyl := fun _ => s.position
  have dc := ((l.cd_a hp).comp p contDiff_sp.contDiffAt).differentiableAt infinity
  have d := (s.old hp).smooth.cdξ.differentiableAt infinity
  have dh := d.comp _ (l.df hp)
  have k := da_congr hp e.eventuallyEq_nhdsWithin ((s.new hp).smooth.cdξ.differentiableAt infinity)
    (dc.smul dh) i
  rw [← (s.new hp).rows.eξ, k, e hp, cov_smul dc dh]
  simp only [Function.comp_apply, s.cov_pull hp d, (s.old hp).rows.lξ, (s.old hp).rows.eξ]

lemma drift (hp : p ∈ cyl) (j : Fin 3) :
    pair (T.N (l.map p)) (T'.E j p) = l.drift j p := by
  have b := (s.old hp).basis
  have nξ := (pair_comm ..).trans b.ξN
  have nL := (pair_comm ..).trans b.LN
  rw [s.angular hp]
  simp only [pair_add_right, pair_smul_right, pair_sum_right, nξ, nL, b.NE,
    mul_zero, mul_one, zero_add, Finset.sum_const_zero, add_zero, Label.drift]

lemma position_E (hp : p ∈ cyl) (j : Fin 3) :
    pair (T.ξ (l.map p)) (T'.E j p) = 0 := by
  have b := (s.old hp).basis
  rw [s.angular hp]
  simp only [pair_add_right, pair_smul_right, pair_sum_right, b.ξξ, b.ξL, b.ξE,
    mul_zero, Finset.sum_const_zero, add_zero]

lemma Y_E (hp : p ∈ cyl) (j : Fin 3) :
    pair (T.Y (l.map p)) (T'.E j p) = da j (l.a ∘ sp) p := by
  have b := (s.old hp).basis
  have yξ := (pair_comm ..).trans b.ξY
  rw [s.angular hp]
  simp only [pair_add_right, pair_smul_right, pair_sum_right, yξ, b.YL, b.YE,
    mul_one, mul_zero, Finset.sum_const_zero, add_zero]

lemma E_E (hp : p ∈ cyl) (i j : Fin 3) :
    pair (T.E i (l.map p)) (T'.E j p) = l.a (sp p) * l.J (sp p) j i := by
  have b := (s.old hp).basis
  have e := congrArg (fun m : Mat 3 3 => m j i) (mul_q (l.J_radial hp))
  rw [pair_comm, s.angular hp]
  simp only [pair_add_left, pair_smul_left, pair_sum_left, b.ξE, b.LE, b.EE,
    mul_zero, zero_add]
  exact congrArg (_ * ·) e

/- Differentiate the pairing giving the drift. -/

lemma left (hp : p ∈ cyl) (i j : Fin 3) :
    pair (da i (T.N ∘ l.map) p + alongE A z' p i *ᵥ T.N (l.map p)) (T'.E j p) =
      da i l.u p * (-da j (l.a ∘ sp) p) +
      l.a (sp p) * l.act (sp p) (σ (l.map p)) i j := by
  have d := (s.old hp).smooth.cdN.differentiableAt infinity
  have r := (s.old hp).rows
  rw [s.cov_pull hp d]
  simp only [r.lN, r.eN, pair_add_left, pair_smul_left, pair_neg_left, pair_sum_left,
    pair_sub_left, s.position_E hp, s.Y_E hp, s.E_E hp, mul_zero, add_zero, sub_zero]
  rw [Label.act, mul_assoc (l.J (sp p)), Matrix.mul_apply, Finset.mul_sum]
  apply congrArg ((· + ·) _)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm (l.a (sp p)), Matrix.mul_apply, Finset.mul_sum _ _ (l.a (sp p))]
  apply congrArg ((· * ·) _)
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma right (hp : p ∈ cyl) (i j : Fin 3) :
    pair (T.N (l.map p)) (da i (T'.E j) p + alongE A z' p i *ᵥ T'.E j p) =
      -(sp p j * l.drift i p) - σ' p i j - q p i j * pair (T.N (l.map p)) (T'.Y p) := by
  have b := (s.old hp).basis
  have nξ := (pair_comm ..).trans b.ξN
  have nL := (pair_comm ..).trans b.LN
  rw [(s.new hp).rows.eE, s.scale hp, s.position hp]
  simp only [pair_sub_right, pair_neg_right, pair_smul_right, s.drift hp,
    nL, nξ, mul_zero, mul_one, sub_zero]

omit s in
lemma rearrange {d u a m n x y q : ℝ} (h : d = u * -a + m + (-n - x - q*y)) :
    x - m = -(a*u + n + d) - y*q := by
  rw [h]; ring

lemma compare (hp : p ∈ cyl) :
    σ' p - l.a (sp p) • l.act (sp p) (σ (l.map p)) =
      l.error p - pair (T.N (l.map p)) (T'.Y p) • q p := by
  ext i j
  have e : EqOn (l.drift j)
      (fun x => pair ((T.N ∘ l.map) x) (T'.E j x)) cyl :=
    fun _ h => (s.drift h j).symm
  have hs : skew (alongE A z' p i) :=
    skew_evalOne _ (s.new hp).regular.good.sk _
  have cn := (s.old hp).smooth.cdN.comp p (l.cd hp)
  have ce := (s.new hp).smooth.cdE j
  have h := da_congr hp e.eventuallyEq_nhdsWithin ((l.cd_drift j hp).differentiableAt infinity)
    ((cd_pair cn ce).differentiableAt infinity) i
  rw [cov_pair hs (cn.differentiableAt infinity) (ce.differentiableAt infinity),
      Function.comp_apply, s.left hp, s.right hp] at h
  exact rearrange h

public theorem law (hl : l.Admissible) (hp : p ∈ cyl) :
    σ' p - l.a (sp p) • l.act (sp p) (σ (l.map p)) = l.offset p := by
  have t : (q p).trace = 2 := q_trace hp
  have a := (s.old hp).angular
  have e := congrArg Matrix.trace (s.compare hp)
  rw [Matrix.trace_sub, (s.new hp).angular.trace, Matrix.trace_smul, hl.trace_act hp a.tangent,
      a.trace, smul_zero, smul_zero, sub_zero, Matrix.trace_sub, Matrix.trace_smul, t,
      smul_eq_mul] at e
  rw [s.compare hp, Label.offset, sub_eq_zero.mp e.symm, mul_div_cancel_right₀ _ (by norm_num)]

end Seam

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames
