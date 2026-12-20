module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Chord

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

namespace Console

variable [Oven V] (c : Console E V) {s t : Draw E B} {n : ℕˢ}

@[internal] private def factor (i : ℕˢ) : ℝˢ := ★[l := spool](2 ^ min i l)

private theorem factor_mod (i : ℕˢ) : 0 ≤ factor i ∧ topS.Mod (factor i) := by
  have e : 0 ≤ factor i ∧ factor i ≤ Q 1100000 := by
    rw [Q_pow_two]
    standardize
    norm_num; exact pow_le_pow_right₀ (by norm_num) (min_le_right ..)
  trop

theorem fades (x : WideArrow s) (h : n < spool) :
    topS.res ((2:ℝˢ)^n) * c.width s (spool-n)^2 ≤ c.width s spool^2 := by
  have l : Legal (fun i => topS.res (factor i)) :=
    Scale.legal_res_of_mod (by legal) fun _ => (factor_mod _).2
  have f : factor n = (2:ℝˢ)^n := by standardize with h; simp [h.le]
  rw [← f]
  refine (fall_total (cube_mod (h.le.trans spool_full))
    (fun i => topS.res (factor i) * c.width s (spool-i)^2)
    (by legal) ?_).trans (by simp [show factor 0 = 1 by standardize; simp])
  intro i hi
  have v : factor (i+1) = factor i * 2 := by
    standardize with h hi
    rw [min_eq_left (by omega),min_eq_left (by omega),pow_succ]; norm_num
  rw [v,Scale.res_mul (factor_mod i).2 (by trop),Scale.res_ofNat,
    mul_assoc,mul_comm 2,show spool-i=spool-(i+1)+1 by standardize with h hi; omega]
  apply mul_le_mul_of_nonneg_left _ (by rtrop [factor_mod i])
  apply c.shrink x (by standardize with h hi; omega)
  standardize with h hi; norm_num
  omega

open Arena.Pt

theorem low (x : WideArrow s) (y : WideArrow t) (z : Twin s t)
    (h : n < spool) :
    (c.line s (spool-n) 0).d (c.sample t) ≤
      c.width s (spool-n) + c.width t (spool-n) := by
  let k := spool-n
  have p : k ≤ spool := by standardize; omega
  have u : (1:ℕˢ) < 2^k := by standardize with h; norm_num; omega
  have r : (0:ℕˢ) < 2^k := by standardize with u; omega
  have a := c.across p r u zero_ne_one x y z
  apply le_trans (d_triangle _ (c.line t k 1) _)
  refine add_le_add a.le ?_
  unfold sample play
  rw [bake_cut spool_full (by legal) p, ← bake_const (p.trans spool_full) (c.line t k 1)]
  apply d_bake (p.trans spool_full) (by legal) (by legal)
  intro j hj
  by_cases e : 1 = j
  · subst j
    exact (d_self _).le.trans (d_nonneg ..)
  exact (c.across p u hj e y y (.refl _)).le
