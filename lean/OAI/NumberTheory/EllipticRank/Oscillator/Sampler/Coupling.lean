module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Resolution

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

open Arena.Pt

namespace Quarry

variable (q : Quarry E V) {X : Read E B} {Y : Read E C}

theorem note_refine_pair (x : WideArrow X) (y : WideArrow Y) (f : hFactors X Y) :
    (q.note X).pair (q.note Y) = topS.res (W * hH X) := by
  rw [← primary_h X]
  exact (q.gold.nested (by standardize with f; exact fun _ _ e => f e)
    (primary_wide x) (primary_wide y)).1

theorem note_refine (x : WideArrow X) (y : WideArrow Y) (f : hFactors X Y) :
    (q.note X).d (q.note Y) ^ 2 = topS.res (W * (hH Y - hH X)) := by
  rw [d_sq,q.note_sq x,q.note_sq y,q.note_refine_pair x y f,mul_sub,
    Scale.res_sub (by trop [info_feed E]) (by trop [info_feed E])]
  ring

end Quarry

namespace Console

variable [Oven V] (c : Console E V) {s : Draw E B} {t : Draw E C}

theorem sample_refine (x : WideArrow s) (y : WideArrow t) (f : hFactors s t) :
    (c.sample s).d (c.sample t) ^ 2 ≤ topS.res (W * (hH t - hH s)) := by
  obtain ⟨j,hj,e⟩ := worse_d spool_full
    (f:=fun i => c.center + c.note (coupons s i))
    (g:=fun i => c.center + c.note (coupons t i))
    (by legal) (by legal)
  rw [← coupon_h t hj,← coupon_h s hj,
    ← c.note_refine (coupon_wide x hj) (coupon_wide y hj)
      (by standardize with f; exact fun _ _ e => f e)]
  apply pow_le_pow_left₀ (d_nonneg ..)
  refine e.trans ?_
  simpa using d_add c.center c.center (c.note (coupons s j)) (c.note (coupons t j))

theorem sample_joint (x : WideArrow s) (y : WideArrow t) :
    ((c.sample s).d (c.sample t)).val^2 ≤ₐ[sampleS.v]
      W * (2*(2*hH (joint s t) - hH s - hH t)) := by
  let u := joint s t
  have z : WideArrow u := by brief
  have a := c.sample_refine x z (by standardize; exact fun _ _ e => (Prod.mk.inj e).1)
  have b := c.sample_refine y z (by standardize; exact fun _ _ e => (Prod.mk.inj e).2)
  have d : (c.sample s).d (c.sample t) ^ 2 ≤
      2*((c.sample s).d (c.sample u)^2+(c.sample t).d (c.sample u)^2) := by
    rw [d_comm (c.sample t)]
    apply (pow_le_pow_left₀ (d_nonneg ..) (d_triangle _ (c.sample u) _) _).trans
    linarith only [sq_nonneg ((c.sample s).d (c.sample u) - (c.sample u).d (c.sample t))]
  rw [show W * _ = 2*(W*(hH u - hH s) + W*(hH u - hH t)) by unfold u; ring]
  rtrop [info_draw (E:=E)]
