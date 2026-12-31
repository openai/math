module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreLines
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreCrossing
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Properties on the tested cones

For tested launches the flight continues to the crossing of
latitude roof (clipped future) or indefinitely, and carries
the trail and clearance certificates.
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
open scoped SmoothBranching.Ultra.Grow

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

lemma low_mac [Bench] [Brief] : low ≤ mac := low_light.trans light_mac

lemma low_subp [Bench] [Brief] [Zoom] [Early] : low ≤ subp :=
  low_mac.trans mac_subp

lemma age_tick [Zoom] [Depth] [Early] [Slow] {x : Hy (V 4)} {q a : Hy ℝ}
    (hx : Ev (x ∈ X)) (a0 : Ev (0 ≤ a)) (ha : a ≲ T)
    (g : q-x 0 ≲[mac] rad x * Real.exp a) :
    age x q ≲ T := by
  have e : Ev (1+|q-x 0|/rad x ≤ T * Real.exp a) := by
    ugrow [g,T_tick,hx.mono rad_pos_iff.mpr,a0.mono Real.one_le_exp]
  have p : Ev (0 ≤ age x q ∧ age x q ≤ T+a) := by
    filter_upwards [e,x_pos hx,T_tick.1] with _ e p t
    unfold age
    refine ⟨Real.log_nonneg (by simp; positivity), (Real.log_le_log (by positivity) e).trans ?_⟩
    rw [Real.log_mul t.ne' (Real.exp_pos _).ne',Real.log_exp]
    exact add_le_add_left (Real.log_le_self t.le) a
  ugrow [ha,p]

namespace Station
open scoped Vec

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

lemma ceiling : Ev (Rising h.D.g roof) := by
  filter_upwards [h.fake,h.collar_roof] with _ f c
  exact c.2.2.2.elim (fun b => Workshop.rising f.base b.1) rising_full

variable {k : Hy Half} {x : Hy (V 4)} {p : Hy (V 3)} {q : Hy ℝ}

lemma shift (r : Ev (Reach h.D.g x p q)) :
    ‖pos h.D.g x p q - x‖ ≐[low] q-x 0 := by
  obtain ⟨C,b,c⟩ := h.bank.model.velocity
  have e : Ev (|q-x 0| ≤ ‖pos h.D.g x p q - x‖ ∧
      ‖pos h.D.g x p q - x‖ ≤ C * |q-x 0|) := by
    filter_upwards [c,r] with _ c r
    refine ⟨norm_le_pi_norm (pos h.D.g x p q - x) 0, ?_⟩
    nth_rw 2 [← pos_start (x:=x) (g:=h.D.g) (p:=p)]
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ m => (r.sub m).deriv.hasDerivWithinAt) _ (convex_Icc ..)
      left_mem_uIcc right_mem_uIcc
    intro t m
    have v := (r.sub m).reverse
    simpa [tang] using c.2 _ v.start _ (tang_null v.regular.sliced v.nonzero).le
  rigrow [e,b,spare_low]

structure Warrant (k : Hy Half) (x : Hy (V 4)) (p : Hy (V 3)) : Prop where
  local_x : Local low h.D.v.x x
  fired : Ev (launch d i k x p)

namespace Warrant

variable {h} (w : h.Warrant k x p)
include w

lemma unit : Ev (rad p * rad x = 1) := w.fired.mono fun g => g.2.unit

lemma cone : Ev (Flight.Cone d.mid budget (rate S) h.D.g k x p) :=
  (h.cones.and w.fired).mono fun g => g.1.cone _ _ _ _ g.2

lemma low_x : Ev (lat x ≤ roof) := (h.near_land w.local_x).lat_le

section

variable (s : Ev (Segment roof h.D.g k x p q))
include s

omit w in
lemma mid : Ev (Segment d.mid h.D.g k x p q) :=
  (s.and h.collar_roof).mono fun g => seg_mono g.1 g.2.2.2.1.le

lemma lens : Ev (Lens budget (rate S) h.D.g x p q) :=
  (w.cone.and (mid s)).mono fun g => g.1.lens _ g.2

lemma radius_est : radius h.D.g x p q ≐[low] rad x + |q-x 0| := by
  have b := (w.cone.and (mid s)).mono fun g => g.1.bounds _ g.2
  unfold radius
  rigrow [b.mono Bounds.upper,b.mono Bounds.lower,B_tick]

lemma arc (a : age x q ≲ T) : Arc h.D.g x p q :=
  (h.air.mono low_subp).arc (s.mono seg_reach)
    (by rigrow [w.unit]) ((w.cone.and (mid s)).mono fun g _ m => g.1.bounds _ (seg_sub g.2 m))
    (by rigrow [B_tick,low_subp]) (.refl _) a

lemma weak_clear (e : weak = true) :
    Ev (d.Agree budget (pos h.D.g x p q) ∧ ∀ j, d.has j → i ≠ j →
      ¬Around budget⁻¹ (d.vertex j).x (pos h.D.g x p q)) := by
  filter_upwards [w.fired,mid s,h.weakTests e] with _ f s t
  rw [launch,sky,e,ite_eq_left rfl] at f
  exact t.clear _ _ _ _ f _ s

lemma land : Land d i (pos h.D.g x p q) := by
  refine ⟨s.mono (fun s => (seg_reach s).finish), s.mono seg_alt, ?_, fun e => ?_⟩
  · cases e : weak
    · exact (h.fake_eq e).mono fun f => congrFun f _
    · filter_upwards [(w.weak_clear s e).left,B_tick.1] with _ a b
      exact a _ (by rw [Around,sub_self,norm_zero]; exact mul_nonneg (by positivity) (rad_nonneg _))
  · have f : Ev (δ ≤ budget⁻¹) := by rigrow [margin_tick,low_light,B_tick]
    filter_upwards [(w.weak_clear s e).right,f] with _ g f j hj ne m
    exact g _ hj ne.symm (m.trans (mul_le_mul_of_nonneg_right f (rad_nonneg _)))

end

lemma unclipped (e : Ev (¬ Clipped roof k)) (l : Ev (0 ≤ k.sign * (q-x 0))) :
    Ev (Segment roof h.D.g k x p q) := by
  filter_upwards [h.ceiling,h.collar_roof,w.low_x,w.cone,e,l] with _ c m s g e l
  exact c.unclipped m.2.2.1.le s g.toGood e l

abbrev stop (_ : h.Warrant k x p) : Hy ℝ := crossing h.D.g roof x p

variable (f : Ev (Clipped roof k))
include f

lemma stop_at :
    Ev (Segment roof h.D.g k x p w.stop ∧ altitude h.D.g x p w.stop = roof ∧
      w.stop-x 0 ≤ budget * rad x) := by
  filter_upwards [h.ceiling,w.cone,w.low_x,f,h.collar_roof] with _ c g l f m
  unfold stop
  rw [f.2] at g ⊢
  exact c.traverse m.2.2.1.le ((m.2.2.2.resolve_right f.1.asymm).2) l g.toGood

lemma gap :
    Ev (0 < w.stop-x 0) ∧ w.stop-x 0 ≐[low] rad x := by
  have g := w.stop_at f
  have d := h.shift (g.left.mono seg_reach)
  have z : Ev (0 ≤ w.stop-x 0) :=
    (f.and g.left).mono fun p => by simpa [p.1.2,stop] using p.2.1
  have k : ¬ w.stop-x 0 ≺[low] rad x := by
    intro tiny
    have l : Local low x (pos h.D.g x p w.stop) := ⟨by rigrow [tiny,d]⟩
    have e := g.right.left
    unfold altitude at e
    exact ev_not.mp (by
      filter_upwards [h.collar_roof,(h.behind (w.local_x.trans l)).1] with _ c g
      exact (g.trans (c.1.trans c.2.1)).ne) e
  rigrow [k,z,x_pos w.local_x.right,g.right.right,B_tick]

lemma stop_radius : radius h.D.g x p w.stop ≐[low] rad x := by
  rigrow [w.radius_est (w.stop_at f).left,w.gap f]

lemma last_part (l : Ev (q ∈ uIcc (x 0) w.stop)) (t : q-w.stop ≺[low] rad x) :
    Ev (protectMargin < altitude h.D.g x p q) := by
  let y : Hy (V 4) := pos h.D.g x p w.stop
  have r := (w.stop_at f).left.mono seg_reach
  have s := (r.and l).mono fun g => g.1.sub g.2
  have d := h.shift ((r.and s).mono fun g => g.1.changeStart g.2)
  have e := (r.and s).mono fun g => g.1.pos_go g.2
  simp only [pos_time] at d
  have sy : rad y ≐[low] rad x := w.stop_radius f
  have e' := e.mono fun e => congrArg (· - y) e
  have a : Local low y (pos h.D.g x p q) := ⟨by rigrow [d,e',t,sy]⟩
  have g : roof-protectMargin ≐[low] 1 := by
    have k : Ev (roof-protectMargin=(cap0-cap)/12) :=
      .of_forall (by intro; unfold roof protectMargin; ring)
    rigrow [k,latitude_tick]
  have b : Ev (lat y = roof) := (w.stop_at f).right.left
  have e0 : Ev (lat (pos h.D.g x p q)-protectMargin =
      lat (pos h.D.g x p q)-lat y + (roof-protectMargin)) :=
    b.mono fun b => by rw [b]; ring
  unfold altitude; rigrow [e0,a.lat_near,g,h.collar_roof.right.left]

end Warrant

lemma stop_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : Hy (E → V 4)} {p : Hy (E → V 3)} {z : Hy E}
    (w : h.Warrant k (x z) (p z)) (f : Ev (Clipped roof k))
    (b : ‖z‖ ≲[subp] 1) (jx : AllJetAt subp (rad (x z)) x z) (jp : AllJetAt subp (rad (x z))⁻¹ p z) :
    AllJetAt subp (rad (x z)) (fun t => crossing h.D.g roof (x t) (p t)) z := by
  have a := w.arc (w.stop_at f).left (age_tick w.local_x.right (a:=0) (.of_forall le_rfl)
    (by ugrow []) (by simp only [Real.exp_zero,mul_one]; rigrow [w.gap f,low_mac]))
  have g := (w.stop_at f).right.left
  refine (crossing_jet b h.ceiling jx jp a.toHop g ?_).mono (by rigrow [w.stop_radius f,low_subp])
  have e : radius h.D.g (x z) (p z) w.stop * ascent h.D.g (x z) (p z) w.stop ≐[spare] 1 :=
    h.bank.rise (a.reach.mono Reach.finish)
      (a.reach.mono fun r => r.reverse.nonzero) (by
        unfold altitude at g
        filter_upwards [g,h.collar_roof,f] with _ g c f
        rw [g]
        exact (c.2.2.2.resolve_right f.1.asymm).1)
  rigrow [e,spare_low,low_subp]

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
