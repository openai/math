module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Cut

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt
variable {A : Arena topS} {V : A.Obj}
variable {d : ℕˢ}

private def tip (k : ℕˢ) := topS.res (((2:ℝˢ)^k)⁻¹)

private theorem hl (k : ℕˢ) : 0 ≤ ((2:ℝˢ)^k)⁻¹ ∧ ((2:ℝˢ)^k)⁻¹ ≤ 1 := by
  standardize
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

private theorem tip_succ (k : ℕˢ) : tip (k+1) = tip k / 2 := by
  have : ((2:ℝˢ)^(k+1))⁻¹ = (2^k)⁻¹ / 2 := by
    standardize; rw [pow_succ]; push_cast; ring
  unfold tip; rtrop [hl k]

private theorem halve (x y : V.Pt) (k : ℕˢ) :
    x.seg y (tip k / 2) = (x.seg y (tip k)).seg x (1/2) := by
  have b : 0 ≤ tip k ∧ tip k ≤ 1 := by unfold tip; rtrop [hl k]
  flat x y
  rw [max_eq_left b.1,min_eq_left b.2,max_eq_left (by cash),min_eq_left (by cash),
    max_eq_left (by cash), min_eq_left (by cash)]
  ring

open Classical in
theorem bake_dot (a : d ≤ full) (x y : V.Pt) (f : ℕˢ → V.Pt)
    (e : ∀ j < 2^d, f j = if j = 0 then y else x) :
    bake d f = x.seg y (topS.res (((2:ℝˢ)^d)⁻¹)) := by
  have : Legal tip :=
    Scale.legal_res_of_mod (by legal) (fun k => by trop [hl k])
  refine Fired.bake a ⟨fun k j => if j = 0 then x.seg y (tip (d-k)) else x,
    ⟨by legal,fun {k j} hk _ => ?_⟩, ?_, fun j hj => ?_⟩
  · rw [ite_eq_right (show j+2^k ≠ 0 by standardize; positivity)]
    split
    · rw [show d-k = (d-(k+1))+1 by standardize with hk; omega,tip_succ,halve]
    · simp
  · simp [tip,show d-0=d by standardize; omega]
  · rw [e _ hj]
    simp [tip,show (2:ℝˢ)^(0:ℕˢ)=1 by standardize; simp]
