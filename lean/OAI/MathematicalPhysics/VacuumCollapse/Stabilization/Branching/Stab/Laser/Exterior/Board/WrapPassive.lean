module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.WrapFold
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

/-!
# Accuracy after clipping at passive receivers

We need C⁰ accuracy of the *Eulerian variation* here: off lanes,
on the exterior, the dressed field agrees with its slow profile to
negligible error, likewise the Eulerian variation. (Separate from
the estimates on moving slow **films**.) This includes throughout
the sector even if lanes accumulate nearby.

This is a direct consequence of clipping change estimates, negligible
wing estimates, and the support conditions on the fast wave.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf} {B : Board θ}

namespace Negative

variable {l dl : Lilt θ} {a b : TenField} {y : Sp}

lemma follow_add (da db : TenField)
    (ha : DifferentiableAt ℝ a (l.Y y)) (hb : DifferentiableAt ℝ b (l.Y y)) :
    l.follow dl (a+b) (da+db) y = l.follow dl a da y + l.follow dl b db y := by
  simp only [Lilt.follow, along, Pi.add_apply, fderiv_add ha hb,
    add_apply]
  exact add_add_add_comm ..

lemma follow_sub (da db : TenField)
    (ha : DifferentiableAt ℝ a (l.Y y)) (hb : DifferentiableAt ℝ b (l.Y y)) :
    l.follow dl (a-b) (da-db) y = l.follow dl a da y - l.follow dl b db y := by
  simp only [Lilt.follow, along, Pi.sub_apply, fderiv_sub ha hb,
    sub_apply]
  exact sub_add_sub_comm ..

lemma slot {r : Parade θ} {K d e : ℝ} (dr : Parade θ) (x : Sp)
    (hs : B.Showtime r) (hx : B.X x ∈ B.E)
    (hf : DifferentiableAt ℝ (B.fold K d r) (r.l.Y (B.X x))) :
    r.l.follow dr.l (B.fresh K d r - r.u K) (B.dfresh K d e r dr - r.du dr K) (B.X x) =
      r.l.follow dr.l (B.fold K d r) (B.dfold K d e r dr) (B.X x) - B.dlong r dr K x := by
  have hy : r.l.Y (B.X x) ∈ B.now r.l := ⟨_,hx,rfl⟩
  have hu := (hs.cd_u (K := K) hy).differentiableAt (by simp)
  have hc := (hs.cd_cusp hy).differentiableAt (by simp)
  have hm := hs.scroll.lilt.lit.under.differentiable (by simp) (r.l.Y (B.X x))
  rw [fresh,plain,dfresh,dplain,
    follow_sub _ _ ((hm.add hf).add hc) hu, follow_add _ _ (hm.add hf) hc,
    follow_add _ _ hm hf]
  simp only [dlong,dTail,Function.comp_apply,Pi.sub_apply]
  abel

end Negative

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [Cusp.Engine]
variable {φ : Scalar} {U : Set P} {r : Hy (P → Parade θ)} {m : Hy (P → EnvFn)}
variable {z : Hy ℂ} {dr : Hy (P → Duo (Parade θ))}
variable {dm : Hy (P → Duo EnvFn)} {q : Hy (P → Duo TenField)} {d e : Hy ℝ}
variable (h : B.Pleat φ U r m d)
variable (g : B.PleatD z U r m d dr dm q e)
variable {p : Hy P} {x : Hy Sp} (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E))

local notation "β" => B.ω.poly
local notation "K" => B.ω.K
local notation "px" => (p, x)
local notation "py" => (p, Lilt.Y (Scroll.l (Parade.toScroll (r p))) x)

local notation "fareX" => B.fee z x

namespace Pleat

variable [FiniteDimensional ℝ P] [Capsule.ClipAPI] [Capsule.ForwardAPI]

include h g hp hx

lemma dchange_tiny (i : Bool) {k : ℕ} (hk : ((k+1 : ℕ) : ℝ) ≤ B.baseDrop) :
    Frail β k fareX (fun u => B.dfresh K d e (r u.1) (dr u.1 i) u.2 -
      (r u.1).du (dr u.1 i) K u.2) py := by
  by_cases hc : 1 ≲ ‖B.tag.coord x‖
  · exact (Frail.of_jet JetAt.zero (w := 0) (by ugrow [B.feePos z x])).congr
      ((h.raw_d g hp hx hc i).mono fun he => he.mono fun _ hu => sub_eq_zero.mpr hu)
  have hs := h.axle.tiny_sector (hx.mono fun t => t.1) hc
  refine (h.motion β).frail_d (dl := fun t => (dr t i).l) hp
    (f := fun t => B.fresh K d (r t) - (r t).u K)
    (g := fun t => B.dfresh K d e (r t) (dr t i) - (r t).du (dr t i) K)
    (h.change_film hp hx hs hk) ?_ (g.jet_dξ hp x _ i k) (.of_ev_eq (.of_forall (one_mul _)))
  have hα : 0 < θ.α := by unfold Turf.α; positivity
  have hk' := le_trans (Nat.cast_le.mpr k.le_succ) <| (hk.trans (h.lead hp)).trans
    (le_add_of_nonneg_right (show 0 ≤ 0.1 * θ.α by positivity))
  have hj := (h.cut.trimmedD (g.cut i) g.order).change.jet (.of_forall h.openU)
    h.axle.sector_valid.wvalid k (.of_forall hk') hp hs
  refine h.from_slot_frail hp hx hs
    (f := fun t => (r t).l.follow (dr t i).l
      (B.fresh K d (r t) - (r t).u K)
      (B.dfresh K d e (r t) (dr t i) - (r t).du (dr t i) K))
    ?_ (Frail.of_jet hj ?_)
  · filter_upwards [h.showtime, h.dsector g i, h.diff_fold] with _ ht eqn hf p hp a ha
    have hm := h.axle.sector_sub ⟨_,ha,rfl⟩
    rw [Function.comp_apply, Negative.slot _ _ (ht p hp) hm (hf p hp _ ⟨_,hm,rfl⟩)]
    exact congrArg (· - _) (eqn p hp ha)
  · have hl := gauge_power g.pos (g.cut i).torque.tiny (show 0 < 0.01 * θ.α by positivity)
    change e ^ (0.01 * θ.α) * fareX ≺[β] fareX
    ugrow [hl, B.feePos z x]

lemma deval_tiny (i : Bool) {k : ℕ} (hk : ((k+1 : ℕ) : ℝ) ≤ B.baseDrop) :
    Frail β k fareX (fun u => B.dfresh K d e (r u.1) (dr u.1 i) u.2 -
      ((dr u.1 i).l.g u.2 + (r u.1).w.dfast (dr u.1 i).w K u.2)) py := by
  refine ((h.dchange_tiny g hp hx i hk).add (h.dwing g hp hx i k (.inr hk))).congr
    (.of_forall (.of_forall fun _ => ?_))
  simp [Parade.du, ← sub_sub]

end Pleat

omit [Cusp.Engine] in
lemma negative_value {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Budget} {a : Hy ℝ} {f : Hy (X → Y)} {x : Hy X} {y : Hy Y}
    (h : Frail b 0 a f x) (e : Ev (y = f x)) : ‖y‖ ≺₀[b] a := by
  obtain ⟨_,ha,j⟩ := h.smaller
  have en : Ev (‖y‖ = ‖f x‖) := e.mono (congrArg norm)
  ugrow [ha,j.val,en]

namespace Pleat
open scoped SmoothBranching.Ultra.UPar

variable [FiniteDimensional ℝ P] [Capsule.ClipAPI] [Capsule.ForwardAPI]
variable (hl : Ev (x ∉ B.fleet.lanes))
include h hp hx hl

omit [Capsule.ForwardAPI] in
lemma passive {f : Hy TenField}
    (hf : Ev (f ((r p).l.Y x) = B.fresh K d (r p) ((r p).l.Y x))) :
    ‖(f - (r p).l.g) ((r p).l.Y x)‖ ≺₀[β] 1 := by
  apply negative_value (h.eval_tiny hp hx (by unfold baseDrop; upar at h.valid.tower))
  filter_upwards [h.fit,hp,hx,hl,h.roll.shine zero_lt_one,hf] with _ fit hp hx hl a hf
  have off : x ∉ B.rays 2 := fun h => hl h.2.1
  have he := h.axle.fast_off (fit p hp) (a p hp) hx off (by norm_num) (by norm_num) K
  rw [Pi.sub_apply,hf,he.self_of_nhds,Pi.zero_apply,add_zero]

include g in
lemma passive_d (i : Bool) {f : Hy TenField}
    (hf : Ev (f ((r p).l.Y x) = B.dfresh K d e (r p) (dr p i) ((r p).l.Y x))) :
    ‖(f - (dr p i).l.g) ((r p).l.Y x)‖ ≺₀[β] fareX := by
  apply negative_value (h.deval_tiny g hp hx i (by unfold baseDrop; upar at h.valid.tower))
  filter_upwards [h.fit,hp,hx,hl,h.roll.shine zero_lt_one,g.roll.shine zero_lt_one,hf]
    with _ fit hp hx hl a b hf
  have off : x ∉ B.rays 2 := fun h => hl h.2.1
  have he := h.axle.dfast_off (fit p hp) (a p hp) hx off (by norm_num) (by norm_num) (b p hp i) K
  rw [Pi.sub_apply,hf,he.self_of_nhds,Pi.zero_apply,add_zero]

end Pleat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
