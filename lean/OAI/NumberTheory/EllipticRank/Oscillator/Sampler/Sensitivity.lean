module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Coupling
public import OAI.NumberTheory.RankCircuits.Leaf.Fano

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

section Standard

variable {P R B : Type} [Finite P] [Nonempty P] [Finite R] [Nonempty R]

omit [Finite P] [Nonempty P] in
def conditional (s : P × R → B) (x : P) := law (fun b => s (x,b))

private theorem drawCouple [Finite B] (s t : P × R → B) :
    ∃ u : P × R → B, (∀ x, conditional u x = conditional t x) ∧
      miss s u ≤ TV (conditional s) (conditional t) := by
  choose v a b using fun x => tv_couple (fun i => s (x,i)) (fun i => t (x,i))
  refine ⟨fun p => v p.1 p.2,a,?_⟩
  rw [miss,← prod_unif,Prob.event_prod]
  exact (unif P).avg_mono b

end Standard

@[internal] def drawMiss (s t : Draw E B) : ℝˢ := ★(miss s t)
@[internal] def drawTV (s t : Draw E B) : ℝˢ := ★(TV (conditional s) (conditional t))

@[internal] def feeAt (I r : ℝˢ) := 4*W*(I*r + 2*hsqrt r)

namespace Console

variable [Oven V] (c : Console E V) [f : HFinite B] {s t : Draw E B} {r : ℝˢ}

theorem sample_miss (x : WideArrow s) (y : WideArrow t) (h : drawMiss s t ≤ r) :
    ((c.sample s).d (c.sample t)).val^2 ≤ₐ[sampleS.v] feeAt (info B) r := by
  have m : 2*(2*hH (joint s t)-hH s-hH t) ≤ 4*(info B*r + 2*hsqrt r) := by
    standardize with f h
    norm_num
    linarith only [miss_twin s t h]
  unfold feeAt; rw [mul_comm 4, mul_assoc]
  trop [c.sample_joint x y,mul_le_mul_of_nonneg_left m (show 0 ≤ W by trop)]

theorem sample_tv (x : WideArrow s) (y : WideArrow t) (h : drawTV s t ≤ r) :
    ((c.sample s).d (c.sample t)).val^2 ≤ₐ[sampleS.v] feeAt (info B) r := by
  obtain ⟨u,z,e,m⟩ : ∃ u, WideArrow u ∧ Twin u t ∧ drawMiss s u ≤ drawTV s t := by
    have a : ∃ u, Twin u t ∧ drawMiss s u ≤ drawTV s t := by
      standardize with f; exact drawCouple s t
    exact ⟨★(Classical.choose a),by brief,★(Classical.choose_spec a)⟩
  have k := (Arena.Pt.Near.refl (c.sample s)).d_sq (c.sample_twins z y e) (c.sample_mod x z)
  rtrop [c.sample_miss x z (m.trans h)]

end Console

theorem fee_add {I r d : ℝˢ} (i : sampleS.Mod I) (b : 0 ≤ r) (p : 0 ≤ d) (e : sampleS.Tiny d) :
    feeAt I (r+d) ≤ₐ[sampleS.v] feeAt I r := by
  have h : hsqrt (r+d) ≤ hsqrt r + hsqrt d := by
    standardize with b p
    apply Real.sqrt_le_iff.mpr
    rw [add_sq,Real.sq_sqrt b,Real.sq_sqrt p]
    exact ⟨by positivity,add_le_add_left (by simp; positivity) _⟩
  have : feeAt I (r+d) ≤ feeAt I r + feeAt I d := by
    unfold feeAt; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by trop)
  unfold feeAt at *
  trop
