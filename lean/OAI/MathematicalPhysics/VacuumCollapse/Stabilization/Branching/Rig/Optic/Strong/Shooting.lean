module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong.Reel
import Mathlib.Analysis.Calculus.ImplicitContDiff
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong

open scoped Names

open_stabilization_methods

/-!
# Strong-leg shooting: linear constraints (Mu2).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar Branching.Billing SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
# Race — A leg test, clearance and flights from the middle
-/

section

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {β : Budget} {L : Hy (E →L[ℝ] F)}

lemma measured (hl : UnitOn β L) (x : Hy E) :
    ‖x‖ ≲[β] ‖L x‖ := by
  have e : Ev (x = L.inverse (L x)) := hl.isInvertible.mono fun i => (i.inverse_apply_self x).symm
  vgrow [e,hl.bound]

lemma unit_raise {γ : Budget} (hl : UnitOn β L) (h : β ≤ γ) : UnitOn γ L :=
  ⟨hl.isInvertible,hl.bound.mono h⟩

lemma unit_test [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ x : Hy E, Ev (‖x‖ = 1) → 1 ≲[β] ‖L x‖) : UnitOn β L := by
  have m (x : Hy E) : ‖x‖ ≲[β] ‖L x‖ := by
    rcases ev_or.mp (show Ev (x = 0 ∨ x ≠ 0) from .of_forall (em _)) with hx|hx
    · vgrow [hx]
    have u : Ev (‖‖x‖⁻¹ • x‖ = 1) :=
      hx.mono fun a => by rw [norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_cancel₀]
                          exact norm_ne_zero_iff.mpr a
    have i := h _ u
    simp only [map_smul,norm_smul,Real.norm_eq_abs] at i
    ugrow [i]
  have p : Ev (∀ x, L x = 0 → x = 0) :=
    ev_forall.mpr fun x => ev_imp.mpr fun i => by
      have : Ev (‖x‖ = 0) := by vgrow [m x,i]
      exact this.mono fun j => norm_eq_zero.mp j
  have hi : Ev L.IsInvertible := p.mono fun k => by
    have h' : Function.Injective L.toLinearMap := (injective_iff_map_eq_zero _).mpr k
    exact ⟨(LinearEquiv.ofBijective _
      ⟨h',(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp h'⟩).toContinuousLinearEquiv,rfl⟩
  exact ⟨hi,op_bound fun y hy => by
    have e : Ev (L (L.inverse y) = y) := hi.mono (·.self_apply_inverse y)
    vgrow [e,m (L.inverse y),hy]⟩

end

lemma dot_bound (x y : Hy (V 3)) : x ⬝ᵥ y ≲ ‖x‖*‖y‖ := by
  change (dotProductB x y) ≲ _
  have h : ‖dotProductB (n := Fin 3)‖ ≲ 1 := by ugrow []
  vgrow [h]

lemma dot_sq (x : V 3) : x ⬝ᵥ x = rad x ^ 2 := by
  exact (Real.sq_sqrt (show 0 ≤ x ⬝ᵥ x from Finset.sum_nonneg (fun i _ => mul_self_nonneg _))).symm

lemma dot_unit {x : Hy (V 3)} (hx : Solid x) :
    Ev (0 < x ⬝ᵥ x) ∧ x ⬝ᵥ x ≐[mac] 1 := by
  simp only [dot_sq]
  ugrow [hx.radius]

def rule (a : Tip) (L : ℝ) : V 3 →L[ℝ] ℝ × V 2 :=
  (L⁻¹ • dotProductB a.u).prod a.T

lemma rule_eq (a : Tip) (L : ℝ) (y : V 3) :
    rule a L y = a.linear L y := by
  simp [rule,dotProductB_apply, Tip.linear, div_eq_inv_mul]

structure Rule (a : Hy Tip) (L : Hy ℝ) : Prop where
  scale : Ev (0 < L) ∧ L ≐[mac] 1
  u : ‖a.u‖ ≲[mac] 1
  T : ‖a.T‖ ≲[mac] 1
  span : UnitOn mac (rule a L)

namespace Rule

variable {a : Hy Tip} {L : Hy ℝ} (h : Rule a L)
include h

lemma bound (y : Hy (V 3)) : ‖rule a L y‖ ≲[mac] ‖y‖ := by
  simp only [rule_eq, Tip.linear]
  vgrow [dot_bound a.u y,h.u,h.T,h.scale]

lemma tiny (y : Hy (V 3)) (ht : ‖a.T y‖ ≺[mac] 1) (hu : a.u ⬝ᵥ y ≺[mac] 1) :
    ‖y‖ ≺[mac] 1 := by
  have i := measured h.span y
  simp only [rule_eq, Tip.linear] at i
  vgrow [i,ht,hu,h.scale]

lemma norm : ‖rule a L‖ ≲[mac] 1 := op_bound fun y p => (h.bound y).trans p

lemma solid : Solid a.u := by
  let y : Hy (V 3) := (rule a L).inverse (1,0)
  have m : Ev (a.u ⬝ᵥ y / L = 1) := by
    filter_upwards [h.span.isInvertible] with _ i
    have e : rule a L y = (1,0) := i.self_apply_inverse _
    rw [rule_eq] at e
    exact congrArg Prod.fst e
  have ys : ‖y‖ ≲[mac] 1 := by unfold y; vgrow [h.span.bound]
  unfold Solid
  ugrow [dot_bound a.u y,m,ys,h.scale,h.u]

end Rule

structure Race extends Leg where
  k : Stock
  B : ℝ

namespace Race

variable (R : Race)
def d : ℝ := R.t-R.s

def m : ℝ := R.s + R.d/2
abbrev path := R.model R.k.model

abbrev z := R.path R.m
abbrev rowL := rule R.row R.L
abbrev colL := rule R.col R.L
end Race

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout

set_option linter.unusedSectionVars false

variable {n : ℕ} {R : Hy Race} {P : Hy Show}

/-- Readiness of a test. -/
structure Racer (n : ℕ) (R : Hy Race) : Prop where
  basis : Basis n R.k
  width : Width R.B
  test : Ev (Leg.Test R.B b r R.k.d R.k.H R.toLeg)

abbrev Over (R : Hy Race) := Stop R.s R.t

/-- Availability of an observation from well inside the leg. -/
structure Inside (R : Hy Race) (a : Hy ℝ) : Prop where
  over : Over R a
  row : R.d ≲[mac] a-R.s
  col : R.d ≲[mac] a-R.t

def Distant (R : Hy Race) (a : Hy ℝ) :=
  (Ev (R.row.site = none) ∨ R.d ≲[mac] a-R.s) ∧
    (Ev (R.col.site = none) ∨ R.d ≲[mac] a-R.t)

variable {a t u : Hy ℝ}

lemma Inside.distant (h : Inside R a) : Distant R a :=
  ⟨.inr h.row,.inr h.col⟩

abbrev GoodEnd (R : Hy Race) (p : Hy Tip) (f : Half) :=
  Ev (Tip.Good R.B r R.k.d R.k.H R.L f p)

namespace Racer

variable (g : Racer n R)
include g

lemma station : Station R.k.d.cap R.k.model := g.basis.station

lemma duration : Ev (0 < R.d ∧ b^500 ≤ R.d) := by
  have i : Ev (b^500 ≤ R.d) := g.test.mono (·.length)
  tune [i]

lemma scale : Ev (0 < R.L) ∧ R.L ≐[mac] 1 :=
  g.width.range (g.test.mono (·.scale))
lemma gain : Ev (0 < R.gain) ∧ R.gain ≐[mac] 1 :=
  g.width.range (g.test.mono (·.gain))

lemma row : GoodEnd R R.row .future := g.test.mono (·.row)
lemma col : GoodEnd R R.col .past := g.test.mono (·.col)

lemma frame {p : Hy Tip} {f : Half} (i : GoodEnd R p f) : Rule p R.L where
  scale := g.scale
  u := by tune [i.mono (·.u),g.width.size]
  T := by tune [i.mono (·.T),g.width.size]
  span := unit_test (by simp [V]) fun y hy => by
    simp only [rule_eq]
    tune [hy,i.mono (·.spans y),g.width.size]

lemma start : ‖R.e - (sp R.row.x,R.row.u)‖ ≲[poly] r := by
  have i := g.test.mono (·.initial)
  simp only [dist_eq_norm] at i
  tune [i]

lemma finish : ‖R.path R.t - (sp R.col.x,R.gain⁻¹ • R.col.u)‖ ≲[poly] r := by
  have i : Ev (dist (R.path R.t) (sp R.col.x,R.gain⁻¹ • R.col.u) ≤ r/b^5000) :=
    g.test.mono (·.final)
  simp only [dist_eq_norm] at i
  tune [i]

lemma row_momentum : ‖R.e.2 - R.row.u‖ ≲[poly] r := g.start.vsnd
lemma col_momentum : ‖(R.path R.t).2 - R.gain⁻¹ • R.col.u‖ ≲[poly] r := g.finish.vsnd

lemma trip : Trip R.k.d.cap R.k.model R.s R.e R.t :=
  g.station.trip (.of_window g.width (g.test.mono (·.through)))
    ((g.frame g.row).solid.perturb (by tune [g.row_momentum]))

lemma time : TimeScale R.d :=
  ⟨g.duration.left,g.trip.length,by tune [g.duration]⟩

lemma forward : Ev (R.s ≤ R.t) :=
  g.duration.mono fun i => (sub_pos.mp i.1).le

lemma over_iff : Over R a ↔ Ev (a ∈ Icc R.s R.t) :=
  ⟨fun h => filter_all _ => by simpa [uIcc_of_le ¡(g.forward)] using ¡h,
   fun h => h.mono (fun i => mem_uIcc.mpr (.inl i))⟩

lemma midpoint : Inside R R.m := by
  have e : Ev (R.m ∈ Icc R.s R.t ∧ R.m-R.s = R.d/2 ∧ R.m-R.t = -(R.d/2)) :=
    g.forward.mono fun i => by
      unfold Race.m Race.d
      rw [mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, by ring,by ring⟩
  exact ⟨g.over_iff.mpr e.left, by ugrow [e.right], by ugrow [e.right]⟩

lemma interior (h : Ev (a ∈ R.middle R.B)) : Inside R a := by
  have w : Ev (a ∈ Icc R.s R.t ∧ R.d/R.B ≤ a-R.s ∧ R.d/R.B ≤ -(a-R.t)) := by
    filter_upwards [g.duration,g.width.pos,h] with _ i j k
    change R.s+R.d/R.B ≤ a ∧ a ≤ R.t-R.d/R.B at k
    have := div_pos i.1 j
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine ⟨g.over_iff.mpr w.left,?_,?_⟩ <;>
    tune [w.right,g.duration,g.width.pos,g.width.size]

lemma center : Mark R.k.d.cap R.m R.z :=
  g.trip.mark g.midpoint.over

end Racer

lemma span (ha : Over R a) (ht : Over R t) : t-a ≲[mac] R.d := by
  unfold Race.d
  tune [span_bound ha ht]

lemma Racer.link (g : Racer n R) (ha : Over R a) (ht : Over R t) :
    Ev (R.k.ref a (R.path a) t = R.path t) :=
  (g.trip.sub ha).toTrail.comp (g.trip.sub ht).toTrail

structure Heat (n : ℕ) (R : Hy Race) (P : Hy Show) : Prop extends Racer n R where
  live : Live n R.k P

lemma facing (ha : Inside R a) (ht : Over R t) (hu : Stop a t u) :
    u-t ≲[mac] u-R.s ∧ u-t ≲[mac] u-R.t := by
  have k : (Stop u R.s t ∨ Stop u R.s a) ∧ (Stop u R.t t ∨ Stop u R.t a) := by
    have i : Ev ((t ∈ uIcc u R.s ∨ a ∈ uIcc u R.s) ∧ (t ∈ uIcc u R.t ∨ a ∈ uIcc u R.t)) := by
      filter_upwards [ha.over,ht,hu] with _ i j k
      simp only [mem_uIcc] at *
      grind
    exact ⟨ev_or.mp i.left,ev_or.mp i.right⟩
  have m := span ht (stop_part ha.over ht hu)
  constructor
  · rcases k.1 with h|h
    · tune [span_bound h stop_left,flip u R.s]
    · tune [span_bound stop_right h,ha.row,m,flip u R.s]
  · rcases k.2 with h|h
    · tune [span_bound h stop_left,flip u R.t]
    · tune [span_bound stop_right h,ha.col,m,flip u R.t]

namespace Heat

variable (h : Heat n R P) {x : Hy (V 3)}
include h

lemma shadow (ht : Over R t) (p : ‖x - (R.path t).1‖ ≲[mac] b^700)
    (q : P.D (tx t x) ≺[mac] b^600) :
    ((¬Ev (R.row.site = none)) ∧ t-R.s ≲[mac] P.D (tx t x)) ∨
      ((¬Ev (R.col.site = none)) ∧ t-R.t ≲[mac] P.D (tx t x)) := by
  have m : Solid (tx t (R.path t).1) := (h.trip.stage ht).solid
  have d : ‖tx t x - tx t (R.path t).1‖ ≲[mac] b^700 := by simpa only [tx_dif]
  have sx : Solid (tx t x) := m.perturb (by tune [d])
  obtain ⟨i,hi,k⟩ := site_near (d := R.k.d) sx (by tune [h.live.rel sx,q])
  have j := k.trans (h.live.rel sx)
  have tiny : Ev (‖tx t (R.path t).1 - (R.k.d.vertex i).x‖ < b^500) := by
    have y := d.vsymm
    have w : ‖tx t (R.path t).1 - (R.k.d.vertex i).x‖ ≺[mac] b^500 :=
      (show ‖tx t (R.path t).1 - tx t x‖ ≺[mac] b^500 by tune [y]).vtrans (by tune [j,q])
    tune [w]
  have endpt : Ev (R.row.site = some i ∨ R.col.site = some i) := by
    filter_upwards [h.test,h.over_iff.mp ht,hi,tiny] with _ a b c d
    exact or_iff_not_imp_left.mpr fun e => by
      by_contra f; exact d.not_ge (a.clear _ b _ c e f)
  have l (w : Hy Tip) {f} (g : GoodEnd R w f) (e : Ev (w.site = some i)) :
      (¬Ev (w.site = none)) ∧ t-w.x 0 ≲[mac] P.D (tx t x) := by
    have c : Ev (t-w.x 0 = tx t x 0 - (R.k.d.vertex i).x 0) :=
      filter_all _ => by simp [((¡g).vertex i ¡e).2.1]
    constructor
    · intro a; obtain ⟨_,p,q⟩ := (e.and a).exists; simp [p] at q
    · tune [c,time_sub (tx t x) (R.k.d.vertex i).x,j]
  exact (ev_or.mp endpt).imp (l _ h.row) (l _ h.col)

lemma wide (ht : Over R t) (dt : Distant R t) (p : ‖x - (R.path t).1‖ ≲[mac] b^700) :
    P.D (tx t x) ≐[poly] 1 := by
  have m : Solid (tx t (R.path t).1) := (h.trip.stage ht).solid
  have sx : Solid (tx t x) := m.perturb (by simp only [tx_dif]; tune [p])
  by_cases q : P.D (tx t x) ≺[mac] b^600
  · rcases h.shadow ht p q with k|k
    · tune [dt.1.resolve_left k.1, k.2,q,h.duration]
    · tune [dt.2.resolve_left k.1, k.2,q,h.duration]
  tune [(h.live.size sx).tick,q]

end Heat

/-- Path using entrance anywhere well inside. -/
structure Entry (n : ℕ) (R : Hy Race) (P : Hy Show)
    (a : Hy ℝ) (e : Hy Phase) : Prop extends Heat n R P where
  inside : Inside R a
  close : ‖e-R.path a‖ ≲[mac] b^2000

namespace Entry

variable {e : Hy Phase} (h : Entry n R P a e)
include h

lemma entrance : Mark R.k.d.cap a e :=
  (h.trip.mark h.inside.over).perturb (show ‖e-R.path a‖ ≺[mac] 1 by tune [h.close])

lemma width_in : P.D (tx a e.1) ≐[poly] 1 :=
  h.wide h.inside.over h.inside.distant (h.close.vfst.trans (by tune []))

lemma ref_cmp (ht : Over R t) :
    Trip R.k.d.cap R.k.model a e t ∧
    ‖R.k.ref a e t - R.path t‖ ≲[mac] ‖e-R.path a‖ :=
  let p := h.station.nearby (q := R.path a) (p := e) (h.trip.part h.inside.over ht)
    (by tune [h.close])
  ⟨p.1,p.2.vright (h.link h.inside.over ht)⟩

lemma blade (ht : Over R t) : Blade n R.k P a e t := by
  refine h.live.blade (h.ref_cmp ht).1 h.width_in (fun u hu x hx _ q => ?_)
  have over := stop_part h.inside.over ht hu
  have p : ‖x - (R.path u).1‖ ≲[mac] b^700 :=
    hx.vtrans ((h.ref_cmp over).2.vfst.trans (by tune [h.close]))
  have f := facing h.inside ht hu
  exact (h.shadow over p q).elim (fun i => f.1.trans i.2) (fun i => f.2.trans i.2)

lemma near (ht : Over R t) : ‖P.path a e t - R.path t‖ ≲[subp] b^(0.4:ℝ) :=
  let i := h.blade ht
  (i.both.1.trans i.tail_small).vtrans (by tune [(h.ref_cmp ht).2,h.close])

lemma position (ht : Over R t) : ‖(P.path a e t).1 - (R.path t).1‖ ≲[mac] b^700 :=
  ((h.ref_cmp ht).2.vfst.trans (by tune [h.close]) :
    ‖(R.k.ref a e t).1 - (R.path t).1‖ ≲[mac] b^700).vsymm.vtrans
    (by tune [(h.blade ht).position.vsymm]) |>.vsymm

lemma box (ht : Over R t) (dt : Distant R t) :
    P.box a e t ≐[poly] 1 :=
  h.wide ht dt (h.position ht)

lemma away (ht : Over R t) (dt : Distant R t) :
    ‖P.path a e t - R.k.ref a e t‖ ≺[poly] 1 := by
  have i := (h.blade ht).both.1
  unfold tail at i
  tune [i,h.box ht dt,(h.blade ht).tick]

end Entry

namespace Heat

lemma dress (h : Heat n R P) {e : Hy Phase} (ha : Inside R a)
    (p : ‖e-R.path a‖ ≲[mac] b^2000) :
    Ev (P.start a (P.c.dress a e) = e) ∧ ‖P.c.dress a e-e‖ ≺[poly] 1 :=
  let m : Entry n R P a e := ⟨h,ha,p⟩
  let i := m.entrance
  ⟨h.live.initial_dress i.stage, by
    tune [(h.live.slip i.stage).dress (h.live.seat i.stage) i.solid,
      fall_plain (h.live.size i.stage.solid) m.width_in]⟩

/-- Transfer very close raw data between interior times. -/
lemma transfer (h : Heat n R P) {e : Hy Phase} (ha : Inside R a)
    (p : ‖e-R.path a‖ ≲[mac] b^10000) (ht : Inside R t) :
    ‖ray P.g a e t - R.path t‖ ≲[mac] b^10000 :=
  let ⟨he,dx⟩ := h.dress ha (p.trans (by tune []))
  have w : ‖P.c.dress a e - R.path a‖ ≲[mac] b^10000 :=
    p.vsymm.vtrans (by tune [dx.vsymm]) |>.vsymm
  let i : Entry n R P a (P.c.dress a e) := ⟨h,ha,w.trans (by tune [])⟩
  have j := (i.ref_cmp ht.over).2.trans w
  (j.vsymm.vtrans (by tune [(i.away ht.over ht.distant).vsymm])
    (z := P.path a (P.c.dress a e) t)).vsymm.vleft
    (he.mono fun m => by rw [Show.path,m])

end Heat

namespace Race

variable (R : Race) (P : Show)
def speed := R.z.2
abbrev seat := slide R.d R.z

abbrev launch (y : Phase) := P.start R.m (R.seat y)
abbrev flight (t : ℝ) (y : Phase) := P.path R.m (R.seat y) t
abbrev screen (t : ℝ) (y : Phase) := P.rayP R.m (R.seat y) t
abbrev frame (t : ℝ) := reel R.k.proj R.d R.m R.z t

end Race

/-- The leg flight using midpoint seat with a small displacement. -/
structure Lap (n : ℕ) (R : Hy Race) (P : Hy Show) (y : Hy Phase) : Prop
    extends Heat n R P where
  small : ‖y‖ ≲[mac] b^3000

namespace Lap

variable {y : Hy Phase} (h : Lap n R P y)
include h

lemma shift : ‖R.seat y - R.z‖ ≲[mac] ‖y‖/R.d := h.time.shift _ _

lemma entry : Entry n R P R.m (R.seat y) :=
  ⟨h.toHeat,h.midpoint,h.shift.trans (by tune [h.small,h.duration])⟩

lemma slip : ‖R.launch P y - R.seat y‖ ≺[poly] 1 := by
  have i := h.entry.entrance
  have d : ‖R.launch P y - R.seat y‖ ≲[subp] fall r b (P.D (tx R.m (R.seat y).1)) :=
    (h.live.slip i.stage).undress i.solid
  tune [d,fall_plain (h.live.size i.stage.solid) h.entry.width_in]

lemma blade (ht : Over R t) : Blade n R.k P R.m (R.seat y) t :=
  h.entry.blade ht

lemma travel (ht : Over R t) :
    Trip R.k.d.cap P.g R.m (R.launch P y) t :=
  (h.blade ht).trip

lemma watch (ht : Over R t) : Ev (R.screen P t y = normed (R.flight P t y)) :=
  (h.blade ht).raw

lemma close (ht : Over R t) : ‖R.flight P t y - R.path t‖ ≲[subp] b^(0.4:ℝ) :=
  h.entry.near ht

lemma launch_cd (k : ℕ) : Ev (ContDiffAt ℝ k (R.launch P) y) := by
  have i := h.entry.entrance
  exact filter_all _ =>
    ((¡((h.live.seat i.stage).symm.reg k)).cd_on_slice ¡(i.solid.nz)).comp y
      (slide_cd _ _ _).contDiffAt

lemma cd (ht : Over R t) (k : ℕ) : Ev (ContDiffAt ℝ k (R.flight P t) y) :=
  filter_all _ => (¡((h.travel ht).cd h.live.arena k)).comp y
    (f := fun w => (R.m,R.launch P w,t))
    (contDiffAt_const.prodMk ((¡(h.launch_cd k)).prodMk contDiffAt_const))

lemma screen_cd (ht : Over R t) (k : ℕ) : Ev (ContDiffAt ℝ k (R.screen P t) y) :=
  ((h.blade ht).raw_cd k).mono fun i => i.comp y (slide_cd _ _ _).contDiffAt

lemma osc (ht : Over R t) :
    AllOsc subp r (probe r (fun w => (R.flight P t w).1) y) 0 :=
  (h.blade ht).slide_osc h.time (span h.midpoint.over ht)

lemma array (ht : Over R t) (v : Hy Phase) :
    ‖(fderiv ℝ (R.screen P t) y v).1 - (R.frame t v).1‖ ≲[subp] b^(0.4:ℝ)*‖v‖ ∧
    (Distant R t → Ev ((fderiv ℝ (R.screen P t) y v).1 = 0) →
      ‖(fderiv ℝ (R.screen P t) y v).2 - (R.frame t v).2‖ ≲[subp]
        b^(0.4:ℝ)*‖v‖/R.d) := by
  have j := h.blade ht
  have e : Ev (fderiv ℝ (R.screen P t) y v = reel P.rayP R.d R.m (R.seat y) t v) :=
    (j.raw_cd 1).mono fun i => DFunLike.congr_fun
      (reelD (i.differentiableAt (by simp))).fderiv v
  obtain ⟨p,q⟩ := j.follows h.time (span h.midpoint.over ht)
    (z := R.z) (h.trip.part h.midpoint.over ht)
    (by tune [h.shift,h.small,h.duration]) v
  exact ⟨p.vleft (e.mono (congrArg Prod.fst)),fun dt k =>
    (q (h.entry.box ht dt) (filter_all _ => by rw [← ¡e]; exact ¡k)).vleft
      (e.mono (congrArg Prod.snd))⟩

end Lap

/-- Negligible displacement. -/
structure Close (n : ℕ) (R : Hy Race) (P : Hy Show) (y : Hy Phase) : Prop
    extends Heat n R P where
  tiny : ‖y‖ ≺[poly] 1

namespace Close

variable {y : Hy Phase} (h : Close n R P y)
include h

lemma lap : Lap n R P y := ⟨h.toHeat,by tune [h.tiny]⟩

lemma seat : ‖R.seat y - R.z‖ ≺[poly] 1 := by tune [h.lap.shift,h.duration,h.tiny]

lemma launch : ‖R.launch P y - R.z‖ ≺[poly] 1 := h.lap.slip.vtrans h.seat

lemma ref_cmp (ht : Over R t) :
    ‖R.k.ref R.m (R.seat y) t - R.path t‖ ≺[poly] 1 := by
  have i : ‖R.seat y - R.path R.m‖ ≺[poly] 1 := h.seat
  tune [(h.lap.entry.ref_cmp ht).2,i]

lemma position (ht : Over R t) :
    ‖(R.flight P t y).1 - (R.path t).1‖ ≺[poly] 1 :=
  (h.lap.blade ht).position.vtrans (h.ref_cmp ht).vfst

lemma away (ht : Over R t) (dt : Distant R t) :
    ‖R.flight P t y - R.path t‖ ≺[poly] 1 :=
  (h.lap.entry.away ht dt).vtrans (h.ref_cmp ht)

end Close

lemma Heat.center_lap (h : Heat n R P) : Close n R P 0 :=
  ⟨h,by simp; tune []⟩

end

/-!
# Dial — Invertibility of leg constraints

First use the lens condition and the contact identity to solve on
the model ray with data at the row. Then recut at the midpoint,
imposing a radial gauge.
-/

section

open SmoothBranching.Hb (Ends)

lemma unit_right {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {β : Budget} {L : Hy (E →L[ℝ] F)}
    (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ y : Hy F, ∃ x : Hy E, Ev (L x = y) ∧ ‖x‖ ≲[β] ‖y‖) : UnitOn β L := by
  have p : Ev (Function.Surjective L) := ev_forall.mpr fun y =>
    let ⟨x,e,_⟩ := h y
    ev_exists.mpr ⟨x,e⟩
  have hi : Ev (Function.Injective L) := p.mono fun hp =>
    show Function.Injective L.toLinearMap from
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr hp
  apply unit_test dim
  intro x hx
  obtain ⟨z,e,j⟩ := h (L x)
  have w : Ev (z = x) := filter_all _ => (¡hi) ¡e
  vgrow [w,j,hx]

lemma cancel_scale (d : ℝ) (hd : d ≠ 0) (v : Phase) :
    rescaleL d⁻¹ (rescaleL d v) = v := by
  apply Prod.ext
  · rfl
  · exact inv_smul_smul₀ hd v.2

lemma slice_fix {p : Hy (V 3)} (hp : Solid p) (v : Hy (V 3)) (z : Hy ℝ) :
    ∃ c : Hy ℝ, Ev (p ⬝ᵥ (v+c • p) = z) ∧ c ≲[mac] z - p ⬝ᵥ v := by
  refine ⟨(z - p ⬝ᵥ v) / (p ⬝ᵥ p),?_,by ugrow [dot_unit hp]⟩
  exact (dot_unit hp).1.mono fun h => by
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ h.ne']
    ring

abbrev Data := Ends × ℝ

namespace Race

variable (R : Race)

abbrev entrance := R.toLeg.tangent R.k.model
abbrev advance (t : ℝ) := phaseD R.k.ref R.s R.e t
abbrev view (t : ℝ) := phaseD R.k.proj R.s R.e t
abbrev stride (t : ℝ) := reel R.k.ref R.d R.s R.e t

def gauge : Phase →L[ℝ] ℝ :=
  (dotProductB R.speed).comp (.snd ..)

/-- Data obtained from row variation. -/
def rowData : Phase →L[ℝ] Data :=
  ((R.rowL.comp (.fst ..)).prod
    ((R.col.T.comp (.fst ..)).comp (R.stride R.t))).prod
    ((dotProductB R.e.2).comp (.snd ..))

lemma rowData_eq (v : Phase) :
    (R.rowData v).1 = R.entrance (rescaleL R.d⁻¹ v) :=
  Prod.ext (rule_eq _ _ _) rfl

/-- Midpoint differential expressed using projective arrays.
Only positions enter. -/
def dial : Phase →L[ℝ] Data :=
  (((R.rowL.comp (.fst ..)).comp (R.frame R.s)).prod
    ((R.col.T.comp (.fst ..)).comp (R.frame R.t))).prod R.gauge

end Race

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout

set_option linter.unusedSectionVars false

variable {n : ℕ} {R : Hy Race} {P : Hy Show}

lemma dim_data : Module.finrank ℝ Phase = Module.finrank ℝ Data := by
  simp [Phase,Data,Ends,V]

namespace Racer

variable (g : Racer n R) {t : Hy ℝ}
include g

lemma stride (ht : Over R t) (v : Hy Phase) :
    ‖(R.stride t v).1‖ ≲[mac] ‖v‖ ∧
    ‖(R.stride t v).2‖ ≲[mac] ‖v‖/R.d :=
  g.time.model (span stop_left ht) g.station (g.trip.sub ht) false v

lemma lens {w : Hy (V 3)} (wb : ‖w‖ ≲[mac] 1)
    (perp : Ev (R.e.2 ⬝ᵥ w = 0))
    (k : ‖R.col.T (R.stride R.t (0,w)).1‖ ≺[mac] 1) :
    ‖w‖ ≺[mac] 1 := by
  let x : Hy (V 3) := (R.stride R.t (0,w)).1
  have bnd : ‖x‖ ≲[mac] 1 :=
    (g.stride stop_right (0,w)).1.trans (by vgrow [wb])
  have taut : Ev ((R.path R.t).2 ⬝ᵥ x = 0) :=
    g.trip.lives.mono fun i =>
      (i.taut_ray (0,R.d⁻¹ • w)).trans (dotProduct_zero _)
  have e : Ev (((R.path R.t).2 - R.gain⁻¹ • R.col.u) ⬝ᵥ x =
      -(R.gain⁻¹ * (R.col.u ⬝ᵥ x))) := taut.mono fun j => by
    rw [sub_dotProduct,j,smul_dotProduct,smul_eq_mul,zero_sub]
  have xs := (g.frame g.col).tiny x k (by
    tune [dot_bound ((R.path R.t).2 - R.gain⁻¹ • R.col.u) x,g.col_momentum,bnd,e,g.gain])
  have i : Ev (R.d * ‖R.d⁻¹ • w‖ ≤ R.B * ‖x‖) :=
    filter_all _ => (¡(g.test)).lens _ (by rw [dotProduct_smul,¡perp,smul_zero])
  vtempo [i,xs,g.duration,g.width.size]

lemma lens_approx {w : Hy (V 3)} (wb : ‖w‖ ≲[mac] 1)
    (perp : R.e.2 ⬝ᵥ w ≺[mac] 1)
    (k : ‖R.col.T (R.stride R.t (0,w)).1‖ ≺[mac] 1) :
    ‖w‖ ≺[mac] 1 := by
  obtain ⟨c,e,d⟩ := slice_fix g.trip.initial.solid w 0
  have u : ‖c • R.e.2‖ ≺[mac] 1 := by vgrow [g.trip.initial.solid.size,perp,d]
  have x : Ev (R.col.T (R.stride R.t (0,w+c • R.e.2)).1 =
      R.col.T (R.stride R.t (0,w)).1 + R.col.T (R.stride R.t (0,c • R.e.2)).1) :=
    .of_forall (by
      intro
      rw [← map_add, ← Prod.fst_add, ← map_add]
      simp)
  have m := g.lens (by vgrow [u,wb]) e
    (by vgrow [x,(g.frame g.col).T,k,u,(g.stride stop_right (0,c • R.e.2)).1])
  vgrow! [m,u]

lemma rowUnit : UnitOn mac R.rowData := by
  apply unit_test dim_data
  intro v hv
  by_contra h
  have k : ‖((R.rowL v.1,R.col.T (R.stride R.t v).1),R.e.2 ⬝ᵥ v.2)‖ ≺[mac] 1 :=
    show ‖R.rowData v‖ ≺[mac] 1 by ugrow [h]
  have r : ‖v.1‖ ≲[mac] ‖R.rowL v.1‖ := measured (g.frame g.row).span _
  have k₁ : ‖v.1‖ ≺[mac] 1 := by vgrow [k,r]
  have x : Ev (R.col.T (R.stride R.t (0,v.2)).1 =
      R.col.T (R.stride R.t v).1 - R.col.T (R.stride R.t (v.1,0)).1) :=
    .of_forall (by
      intro
      rw [← map_sub, ← Prod.fst_sub, ← map_sub,
        show v - (v.1,0) = (0,v.2) from Prod.ext (sub_self _) (sub_zero _)])
  have m := g.lens_approx (w := v.2) (by vgrow [hv]) (by vgrow [k])
    (by vgrow [x,k,k₁,(g.stride stop_right (v.1,0)).1,(g.frame g.col).T])
  exact h (by vgrow! [k₁,m,hv])

lemma view_first (ht : Over R t) (v : Hy Phase) :
    Ev ((R.view t v).1 = (R.advance t v).1) :=
  (g.trip.sub ht).lives.mono (·.p_phaseD_fst v)

lemma follow (ht : Over R t) (v : Hy Phase) :
    Ev (phaseD R.k.proj R.m R.z t (R.advance R.m v) = R.view t v) := by
  filter_upwards [(g.trip.sub ht).lives,(g.trip.sub g.midpoint.over).lives,
    (g.trip.part g.midpoint.over ht).lives,g.link g.midpoint.over ht] with _ i j k e
  change phaseD (pRay R.k.model) R.m (ray R.k.model R.s R.e R.m) t
    (phaseD (ray R.k.model) R.s R.e R.m v) = phaseD (pRay R.k.model) R.s R.e t v
  change ray R.k.model R.m (ray R.k.model R.s R.e R.m) t = ray R.k.model R.s R.e t at e
  rw [k.p_phaseD_eq,i.p_phaseD_eq,e,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply
      (phaseD (ray R.k.model) R.m _ t), j.comp_phaseD i]

lemma project (ht : Over R t) (w : Hy Phase) (c : Hy ℝ) :
    Ev (R.frame t (w + c • radial R.z) = R.frame t w) := by
  filter_upwards [(g.trip.part g.midpoint.over ht).lives] with _ i
  have e : rescaleL R.d⁻¹ (radial R.z) = R.d⁻¹ • radial R.z :=
    Prod.ext (smul_zero _).symm rfl
  have k : R.frame t (radial R.z) = 0 := by
    rw [Race.frame, reel,ContinuousLinearMap.comp_apply,e,map_smul]
    exact smul_eq_zero_of_right _ i.p_phaseD_radial
  rw [map_add,map_smul,k,smul_zero,add_zero]

/-- Row input to meet a gauge, with exact projective observation identity. -/
lemma seat_for (v : Hy Phase) (z : Hy ℝ) :
    ∃ y : Hy Phase,
      Ev (R.dial y = (R.entrance v,z)) ∧
      (∀ t : Hy ℝ, Over R t → Ev (R.frame t y = R.view t v)) ∧
      ‖y‖ ≲[mac] (|z| + ‖rescaleL R.d (R.advance R.m v)‖) := by
  let w : Hy Phase := rescaleL R.d (R.advance R.m v)
  have solid : Solid R.speed := g.center.solid
  obtain ⟨c,e,k⟩ := slice_fix solid w.2 z
  let y : Hy Phase := w + c • radial R.z
  have f (t : Hy ℝ) (ht : Over R t) : Ev (R.frame t y = R.view t v) := by
    filter_upwards [g.project ht w c,g.follow ht v,g.duration] with _ p q d'
    refine p.trans ?_
    rw [Race.frame,reel,ContinuousLinearMap.comp_apply]
    unfold w
    rw [cancel_scale _ d'.1.ne',q]
  refine ⟨y,?_,f,?_⟩
  · filter_upwards [e,f _ stop_left,f _ stop_right,g.view_first stop_left v,
      g.view_first stop_right v] with _ e a b i j
    change R.gauge y = z at e
    refine Prod.ext (Prod.ext ?_ ?_) e
    · change rule R.row R.L (R.frame R.s y).1 = R.row.linear R.L v.1
      rw [a,i,rule_eq,Race.advance,Stock.ref,phaseD_self]
      rfl
    · change R.col.T (R.frame R.t y).1 = R.col.T (R.advance R.t v).1
      rw [b,j]
  · change ‖w + c • (0,R.speed)‖ ≲[mac] (|z| + ‖w‖)
    vgrow [solid.size,k,dot_bound R.speed w.2]

lemma unit : UnitOn mac R.dial := by
  apply unit_right dim_data
  intro z
  let v : Hy Phase := R.rowData.inverse z
  have f : Ev (R.rowData v = z) := g.rowUnit.isInvertible.mono (·.self_apply_inverse z)
  have vn : ‖v‖ ≲[mac] ‖z‖ := by unfold v; vgrow [g.rowUnit.bound]
  obtain ⟨y,e,-,k⟩ := g.seat_for (rescaleL R.d⁻¹ v) z.2
  change ‖y‖ ≲[mac] (|z.2| +
    ‖((R.stride R.m v).1,R.d • (R.stride R.m v).2)‖) at k
  refine ⟨y,?_,by vgrow [vn,g.stride g.midpoint.over v,k]⟩
  filter_upwards [e,f] with _ i j
  rw [i,← R.rowData_eq,j]

lemma array (ht : Over R t) (v : Hy Phase) :
    ‖(R.frame t v).1‖ ≲[mac] ‖v‖ ∧ ‖(R.frame t v).2‖ ≲[mac] ‖v‖/R.d :=
  g.time.model (span g.midpoint.over ht) g.station (g.trip.part g.midpoint.over ht) true v

end Racer

/-! ## Shooting -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {β : Budget}

lemma seg_norm {x y z : Hy E} {A : Hy ℝ}
    (hx : ‖x‖ ≲[β] A) (hy : ‖y‖ ≲[β] A) (hz : Ev (z ∈ segment ℝ x y)) :
    ‖z‖ ≲[β] A := by
  have i : Ev (‖z‖ ≤ ‖x‖+‖y‖) := hz.mono fun h =>
    (convexOn_univ_norm (E := E) |>.convex_le _)
      |>.segment_subset (show x ∈ _ from ⟨trivial,le_add_of_nonneg_right (norm_nonneg y)⟩)
        (show y ∈ _ from ⟨trivial,le_add_of_nonneg_left (norm_nonneg x)⟩) h |>.2
  ugrow [i,hx,hy]

lemma rate_segment {f : Hy (E → F)} {L : Hy (E →L[ℝ] F)} {x y : Hy E}
    {A : Hy ℝ}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z-L‖ ≲[β] A) :
    ‖(f x-f y)-L (x-y)‖ ≲[β] A*‖x-y‖ := by
  obtain ⟨C,c,_,k⟩ := β.uniform (· ∈ segment ℝ x y) (fun z => ‖fderiv ℝ f z-L‖)
    (fun _ => A) (fun z hz => (h z hz).2)
  have d : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  have e : Ev (‖(f x-f y)-L (x-y)‖ ≤ (C*|A|)*‖x-y‖) := by
    filter_upwards [d,k] with _ d k
    exact (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le'
      d (fun z hz => (le_abs_self _).trans (k z hz)) (right_mem_segment ..) (left_mem_segment ..)
  ugrow [e,c]

lemma rate_slope {f : Hy (E → F)} {L : Hy (E →L[ℝ] F)} {x y : Hy E}
    {A : Hy ℝ} (u : UnitOn β L) (ha : A ≺[β] 1)
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z-L‖ ≲[β] A) :
    ‖x-y‖ ≲[β] ‖f x-f y‖ := by
  vgrow! [measured u (x-y),ha,rate_segment h]

lemma rate_cont {f : Hy (E → F)} {x : Hy E}
    (h : ∀ y : Hy E, ‖y-x‖ ≲[β] 1 → ‖f y-f x‖ ≲[β] ‖y-x‖) :
    Ev (ContinuousAt f x) := by
  obtain ⟨C,_,_,p⟩ := β.uniform (‖·-x‖ < 1) (fun y => ‖f y-f x‖) (fun y => ‖y-x‖)
    (fun y hy => h y (by ugrow [hy]))
  filter_upwards [p] with _ p
  have e : Tendsto (fun y => C * |‖y-x‖|) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun y => C * |‖y-x‖|) x by fun_prop).tendsto
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero_norm' ?_ e)
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [dist_eq_norm,Real.norm_eq_abs]
  exact p y (by simpa [Metric.mem_ball,dist_eq_norm] using hy)

def seek (f : E → F) (w : F) : E :=
  Classical.epsilon (fun y => f y = w ∧ ∀ y', ‖y'‖ ≤ ‖y‖ → f y' = w → y' = y)

lemma seek_eq {f : Hy (E → F)} {w : Hy F} {y : Hy E}
    (h : Ev (f y = w)) (i : ∀ z : Hy E, Ev (f z = w) → Ev (‖z‖ ≤ ‖y‖) → Ev (z = y)) :
    Ev (seek f w = y) := by
  have j : Ev (∀ z, ‖z‖ ≤ ‖y‖ → f z = w → z = y) :=
    ev_forall.mpr fun z => ev_imp.mpr fun u => ev_imp.mpr fun v => i z v u
  filter_upwards [h,j] with _ h j
  have k : f (seek f w) = w ∧ ∀ z, ‖z‖ ≤ ‖seek f w‖ → f z = w → z = seek f w :=
    Classical.epsilon_spec (p := fun y => f y = w ∧ ∀ z, ‖z‖ ≤ ‖y‖ → f z = w → z = y)
      ⟨y,h,j⟩
  exact (le_total ‖y‖ ‖seek f w‖).elim (fun l => (k.2 _ l h).symm)
    (fun l => j _ l k.1)

lemma funded_map {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : Hy (F →L[ℝ] G)} {f : Hy (E → F)} {x : Hy E} {A : Hy ℝ}
    (h : AllOsc β A f x) (hL : ‖L‖ ≲[β] 1) (ha : A ≲[β] 1) :
    AllOsc β A (fun y => L (f y)) x :=
  (h.chain (.of_clm hL) ha).mono (by ugrow [])

end

abbrev Reach {E : Type} [Norm E] (w : Hy E) := ‖w‖ ≲[poly] 1

namespace Race

variable (R : Race)

/-- Joint endpoint coordinates. -/
def read (x : ℝ → Phase) : Ends :=
  (R.rowL ((x R.s).1 - sp R.row.x), R.col.T ((x R.t).1 - sp R.col.x))

/-- Shot constraints with general metric/correction (for implicit variation too). -/
def shot (G : Met) (c : Corr) (y : Phase) : Data :=
  (R.read (ray G R.m (c.undress R.m (R.seat y))), R.gauge y)

abbrev shoot (P : Show) := R.shot P.g P.c

/-- Solved midpoint displacement with prescribed joint coordinates (= r*q),
gauge zero. -/
def aim (P : Show) (r : ℝ) (q : Ends) :=
  seek (R.shoot P) (r • q,0)

end Race

namespace Lap

variable {y : Hy Phase} (h : Lap n R P y)
include h

lemma shotOsc : AllOsc subp r (probe r (R.shoot P) y) 0 :=
  let a := h.frame h.row
  let c := h.frame h.col
  have g : ‖R.gauge‖ ≲[subp] 1 := by
    refine op_bound fun v hv => ?_
    have i : Solid R.speed := h.center.solid
    change ‖R.speed ⬝ᵥ v.2‖ ≲[subp] 1
    simp only [Real.norm_eq_abs]
    vtempo [i.size,dot_bound R.speed v.2,hv]
  ((funded_map (L := R.rowL) ((h.osc stop_left).sub (.const (sp R.row.x)))
    (a.norm.mono mac_subp) (by tune [])).prodMk
   (funded_map (L := R.col.T) ((h.osc stop_right).sub (.const (sp R.col.x)))
    (c.T.mono mac_subp) (by tune []))).prodMk
  (funded_map (L := R.gauge) (.affine y r) g (by tune []))

lemma diffShot : Ev (DifferentiableAt ℝ (R.shoot P) y) :=
  filter_all _ =>
    ((R.rowL.differentiableAt.comp y
        (((¡(h.screen_cd stop_left 1)).differentiableAt (by simp)).fst.sub_const _)).prodMk
      (R.col.T.differentiableAt.comp y
        (((¡(h.screen_cd stop_right 1)).differentiableAt (by simp)).fst.sub_const _))).prodMk
      R.gauge.differentiableAt

lemma puncture (v : Hy Phase) :
    Ev (fderiv ℝ (R.shoot P) y v =
      ((R.rowL (fderiv ℝ (R.screen P R.s) y v).1,
        R.col.T (fderiv ℝ (R.screen P R.t) y v).1),R.gauge v)) := by
  filter_upwards [h.screen_cd stop_left 1,h.screen_cd stop_right 1] with _ i j
  have s := R.rowL.hasFDerivAt.comp y
    ((i.differentiableAt (by simp)).hasFDerivAt.fst.sub_const (sp R.row.x))
  have t := R.col.T.hasFDerivAt.comp y
    ((j.differentiableAt (by simp)).hasFDerivAt.fst.sub_const (sp R.col.x))
  exact DFunLike.congr_fun (((s.prodMk t).prodMk R.gauge.hasFDerivAt).fderiv) v

lemma rate : ‖fderiv ℝ (R.shoot P) y - R.dial‖ ≲[subp] b^(0.4:ℝ) := by
  refine op_bound fun v hv => ?_
  let w : Hy (ℝ → V 3) := fun t =>
    (fderiv ℝ (R.screen P t) y v).1 - (R.frame t v).1
  have i : Ev ((fderiv ℝ (R.shoot P) y - R.dial) v =
      ((R.rowL (w R.s),R.col.T (w R.t)),0)) :=
    (h.puncture v).mono fun p => by
      unfold w
      rw [sub_apply,p,map_sub,map_sub]
      exact Prod.ext rfl (sub_self _)
  have k (t : Hy ℝ) (ht : Over R t) :
      ‖w t‖ ≲[subp] b^(0.4:ℝ) := (h.array ht v).1.trans (by tune [hv])
  have x : ‖R.rowL‖ ≲[mac] 1 := (h.frame h.row).norm
  vtempo [i,k _ stop_left,k _ stop_right,x,(h.frame h.col).T]

lemma shotUnit : UnitOn subp (fderiv ℝ (R.shoot P) y) :=
  (unit_raise h.unit mac_subp).perturb (by tune [h.rate])

lemma slope {z : Hy Phase} (j : Lap n R P z) :
    ‖y-z‖ ≲[subp] ‖R.shoot P y - R.shoot P z‖ :=
  rate_slope (A := b^(0.4:ℝ)) (unit_raise h.unit mac_subp) (by tune []) fun _ w =>
    let i : Lap n R P _ := ⟨h.toHeat,seg_norm h.small j.small w⟩
    ⟨i.diffShot,i.rate⟩

lemma unique {z : Hy Phase} (j : Lap n R P z)
    (k : Ev (R.shoot P y = R.shoot P z)) : Ev (y = z) := by
  have e : Ev (R.shoot P y - R.shoot P z = 0) := k.mono fun a => sub_eq_zero.mpr a
  have t : Ev (‖y-z‖ = 0) := by vgrow [e,h.slope j]
  exact t.mono fun i => sub_eq_zero.mp (norm_eq_zero.mp i)

end Lap

variable {q : Hy Ends}

structure Shot (n : ℕ) (R : Hy Race) (P : Hy Show) (q : Hy Ends) : Prop
    extends Close n R P (R.aim P r q) where
  reach : Reach q
  hit : Ev (R.shoot P (R.aim P r q) = (r • q,0))

lemma path_row : Ev (R.path R.s = R.e) := .of_forall (ray_self ..)

lemma Heat.low (h : Heat n R P) : ‖R.shoot P 0‖ ≺[poly] 1 := by
  have x : ‖(R.flight P R.s 0).1 - sp R.row.x‖ ≺[poly] 1 :=
    (h.center_lap.position stop_left).vtrans
      ((show ‖R.e.1 - sp R.row.x‖ ≺[poly] 1 by
        have x : ‖R.e.1 - sp R.row.x‖ ≲[poly] r := h.start.vfst
        tune [x]).vleft (path_row.mono (congrArg Prod.fst)))
  have y : ‖(R.flight P R.t 0).1 - sp R.col.x‖ ≺[poly] 1 :=
    (h.center_lap.position stop_right).vtrans (by
      have y : ‖(R.path R.t).1 - sp R.col.x‖ ≲[poly] r := h.finish.vfst
      tune [y])
  have z : ‖R.rowL‖ ≲[mac] 1 := (h.frame h.row).norm
  change ‖((R.rowL ((R.flight P R.s 0).1 - sp R.row.x),
    R.col.T ((R.flight P R.t 0).1 - sp R.col.x)),R.gauge 0)‖ ≺[poly] 1
  simp only [map_zero]
  vtempo [x,y,z,(h.frame h.col).T]

lemma Heat.shoot (h : Heat n R P) (hq : Reach q) : Shot n R P q := by
  let f : Hy (Phase → Data) := fun y => R.shoot P y - (r • q,0)
  have m : ‖f 0‖ ≺[poly] 1 := by unfold f; unfold Reach at hq; vtempo [h.low,hq]
  obtain ⟨y,e,p,_⟩ := (unit_raise h.unit mac_subp).solve
    (f := f) (y := 0) (f' := fderiv ℝ (R.shoot P)) .rfl (fun z j =>
      have k : Lap n R P z := ⟨h,by simp only [sub_zero] at j; tune [j,m]⟩
      ⟨k.diffShot.mono (fun i => i.hasFDerivAt.sub_const _),by tune [k.rate]⟩)
  simp only [sub_zero] at p
  have v : Close n R P y := ⟨h,by tune [m,p]⟩
  have s : Ev (R.shoot P y = (r • q,0)) := e.mono fun i => sub_eq_zero.mp i
  have eq : Ev (R.aim P r q = y) := seek_eq s fun z j k =>
    let vz : Lap n R P z := ⟨h,by tune [v.tiny,k]⟩
    vz.unique v.lap (filter_all _ => (¡j).trans (¡s).symm)
  exact ⟨⟨h,by vgrow [eq,v.tiny]⟩,hq,filter_all _ => by rw [¡eq]; exact ¡s⟩

lemma Reach.move {E : Type} [NormedAddCommGroup E] {x y : Hy E} (p : Reach x)
    (h : ‖y-x‖ ≲[poly] 1) : Reach y := by
  unfold Reach at *
  vgrow! [p,h]

lemma Reach.germ {E : Type} [NormedAddCommGroup E] {x : Hy E} (p : Reach x)
    {F : Hy (E → Prop)} (h : ∀ y : Hy E, Reach y → Ev (F y)) :
    Ev (∀ᶠ w in 𝓝 x, F w) := by
  have i : Ev (∀ y, ‖y-x‖ < 1 → F y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun k => h y (p.move (by tune [k]))
  exact i.mono fun k =>
    Filter.Eventually.mono (Metric.ball_mem_nhds x zero_lt_one) fun y hy =>
      k y (by simpa [Metric.mem_ball,dist_eq_norm] using hy)

namespace Shot

variable (h : Shot n R P q)
include h

lemma germ : Ev (∀ᶠ w in 𝓝 q, R.shoot P (R.aim P r w) = (r • w,0)) :=
  h.reach.germ fun _ z => (h.shoot z).hit

lemma cont : Ev (ContinuousAt (R.aim P r) q) := by
  refine rate_cont (β := subp) ?_
  intro w i
  have v := h.shoot (h.reach.move (i.mono subp_poly))
  have eq : Ev (R.shoot P (R.aim P r w) - R.shoot P (R.aim P r q) = (r • (w-q),0)) :=
    filter_all _ => by rw [¡(v.hit),¡(h.hit),smul_sub]; exact Prod.ext rfl (sub_self _)
  vtempo [v.lap.slope h.lap,eq]

lemma aim : AllOsc subp r (R.aim P r) q := by
  have p : AllOsc subp r (fun w : Ends => ((r • w,0) : Data)) q :=
    AllOsc.prodMk (((AllOsc.id (x := q)).const_smul (.refl r)).mono (by tune [])) (.const _)
  exact p.lift_scaled h.lap.shotOsc (by tune []) h.lap.shotUnit h.cont h.germ

end Shot

namespace Race

variable (R : Race) (P : Show) (r : ℝ)

abbrev pilot (q : Ends) := R.launch P (R.aim P r q)

abbrev sail (q : Ends) := ray P.g R.m (R.pilot P r q)

/-- Constraint on any launch at the midpoint. -/
def Route (G : Met) (r : ℝ) (q : Ends) (e : Phase) : Prop :=
  R.read (ray G R.m e) = r • q

lemma hit_eq (y : Phase) (q : Ends) :
    R.shoot P y = (r • q,0) ↔ R.Route P.g r q (R.launch P y) ∧ R.gauge y = 0 :=
  Prod.ext_iff

end Race

lemma Race.Route.rescale {R : Race} {G : Met} {e : Phase} {q : Ends} {r c : ℝ}
    (h : R.Route G r q e) (p : 0 < c) : R.Route G r q (rescale c e) := by
  rwa [Race.Route,Race.read,ray_rescale p,ray_rescale p,rescale_fst,rescale_fst]

lemma Racer.align (g : Racer n R) {e : Hy Phase} (k : ‖e-R.z‖ ≲[mac] b^3000) :
    ∃ (c : Hy ℝ) (y : Hy Phase), Ev (0 < c ∧ R.seat y = rescale c e ∧ R.gauge y = 0) ∧
      ‖y‖ ≲[mac] b^3000 := by
  have s := g.center.solid
  let B : Hy ℝ := R.z.2 ⬝ᵥ e.2
  let A : Hy ℝ := R.z.2 ⬝ᵥ R.z.2
  have i : Ev (B-A = R.z.2 ⬝ᵥ (e.2 - R.z.2)) := .of_forall (by simp [dotProduct_sub,B,A])
  have p : B-A ≲[mac] b^3000 := by
    tune [dot_bound R.z.2 (e.2 - R.z.2),i,s.size,k.vsnd]
  have j : Ev (0 < A ∧ 0 < B) ∧ B ≐[mac] 1 := by
    have d : Ev (0 < A) ∧ A ≐[mac] 1 := dot_unit s
    tune [p,d]
  let c : Hy ℝ := A/B
  let y : Hy Phase := rescaleL R.d (rescale c e - R.z)
  refine ⟨c,y,?_,?_⟩
  · filter_upwards [g.duration,j.1] with _ d j
    refine ⟨div_pos j.1 j.2,?_,?_⟩
    · unfold y Race.seat slide
      rw [cancel_scale _ d.1.ne',add_sub_cancel]
    · change R.z.2 ⬝ᵥ (R.d • (c • e.2-R.z.2)) = 0
      rw [dotProduct_smul,dotProduct_sub,dotProduct_smul]
      change R.d * (A/B*B-A) = 0
      rw [div_mul_cancel₀ _ j.2.ne',sub_self,mul_zero]
  · have a : Ev (c-1 = -(B-A)/B) := j.1.mono fun t => by
      unfold c
      field_simp [t.2.ne']
      ring
    have cc : c - 1 ≲[mac] b^3000 := by tune [a,p,j]
    have z : Ev (c • e.2-R.z.2 = c • (e.2-R.z.2) + (c-1) • R.z.2) :=
      .of_forall (by intro; rw [smul_sub, sub_smul, one_smul]; abel)
    change ‖(e.1-R.z.1,R.d • (c • e.2-R.z.2))‖ ≲[mac] _
    vtempo [z,cc,s.size,g.time.length,k.vfst,k.vsnd]

namespace Shot

variable (h : Shot n R P q)
include h

lemma pilot : Ev (R.Route P.g r q (R.pilot P r q)) :=
  h.hit.mono fun i => ((R.hit_eq ..).mp i).1

lemma first {e : Hy Phase} (k : ‖e-R.z‖ ≲[mac] b^3000)
    (w : Ev (R.Route P.g r q e)) :
    Ev (normed e = normed (R.pilot P r q)) := by
  have m : ‖e-R.path R.m‖ ≲[mac] b^2000 := k.trans (by tune [])
  obtain ⟨t,p⟩ := h.dress h.midpoint m
  have d : ‖P.c.dress R.m e-R.z‖ ≲[mac] b^3000 :=
    k.vsymm.vtrans (by tune [p.vsymm]) |>.vsymm
  obtain ⟨c,y,s,bnd⟩ := h.align d
  have j := h.center.perturb (q := P.c.dress R.m e) (by tune [d])
  have e₁ : Ev (R.launch P y = rescale c e) := by
    filter_upwards [s,t,(h.live.seat j.stage).fiber] with _ s t f
    unfold Race.launch Show.start
    rw [s.2.1,f.undress_rescale s.1.le]
    exact congrArg (rescale c) t
  have l : Lap n R P y := ⟨h.toHeat,bnd⟩
  have eq := l.unique h.lap (filter_all _ => by
    rw [¡(h.hit),R.hit_eq,¡e₁]
    exact ⟨(¡w).rescale (¡s).1,(¡s).2.2⟩)
  filter_upwards [eq,e₁,s] with _ eq i g
  rw [Race.pilot,← eq,i,normed_rescale g.1]

lemma project {e : Hy Phase} (k : ‖e-R.z‖ ≲[mac] b^3000)
    (w : Ev (R.Route P.g r q e)) :
    Ev (∀ t, normed (ray P.g R.m e t) = normed (R.sail P r q t)) :=
  (h.first k w).mono fun i t => by
    change pRay _ _ _ _ = pRay _ _ _ _
    rw [← pRay_normed,i,pRay_normed]

end Shot

end

/-!
# Delay — Travel delay by metric integration
-/

section

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout

set_option linter.unusedSectionVars false

variable {n : ℕ} {R : Hy Race} {P : Hy Show}

open SmoothBranching.Hb (Ends)

lemma unit_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (E → ℝ)) (hf : Ev (∀ (c : ℝ) M, f (c • M) = c * f M))
    (hp : ∀ M : Hy E, Solid M → ‖f M‖ ≲[mac] 1)
    (M : Hy E) : f M ≲[mac] ‖M‖ := by
  rcases ev_or.mp (show Ev (M = 0 ∨ M ≠ 0) from .of_forall (em _)) with hx|hx
  · have h : Ev (f M = 0) := filter_all _ => by rw [¡hx]; simpa using (¡hf) 0 0
    ugrow [h]
  have u : Ev (‖‖M‖⁻¹ • M‖ = 1) :=
    hx.mono fun a => by rw [norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_cancel₀]
                        exact norm_ne_zero_iff.mpr a
  have hd : Solid (‖M‖⁻¹ • M) := by unfold Solid; ugrow [u]
  have h := hp _ hd
  simp only [Real.norm_eq_abs] at h
  have j : Ev (‖M‖ ≠ 0) := hx.mono (norm_ne_zero_iff.mpr ·)
  ugrow [h,j,hf.mono (fun p => p ‖M‖⁻¹ M)]

lemma ham_bound {G : Hy (Mat 4 4)} {p : Hy (V 3)}
    (hg : Sound G) (hp : Solid p) (M : Hy (Mat 4 4)) :
    hamVar G p M ≲[mac] ‖M‖ := by
  refine unit_scalar (hamVar G p) (.of_forall (hamVar_smul G p)) (fun _ hd => ?_) M
  exact
    ((hg.halo.prod (hp.halo.prod hd.halo)).map
      (t := univ) (f := fun y : Mat 4 4 × V 3 × Mat 4 4 => hamVar y.1 y.2.1 y.2.2)
      (by rintro ⟨_,_,_⟩ i; exact (cd_hamVar (k := 0) i.1 i.2.1).continuousAt)
      (fun _ _ => trivial)).bound

/-- Budget for travel delay. -/
def latency : Hy ℝ := r / b^(1.1:ℝ)

/-- L¹ cost in a metric direction. -/
def Cost (M : Hy Met) :=
  ∀ {s t : Hy ℝ} {z : Hy (ℝ → V 4)}, Voyage s t z →
    ∃ f : Hy (ℝ → ℝ), Bill subp latency s t f ∧
      ∀ u : Hy ℝ, Stop s t u → ‖M (z u)‖ ≲[subp] f u

lemma Cost.action_bound {M : Hy Met} (h : Cost M) {cap s t : Hy ℝ} {e : Hy Phase} {g : Hy Met}
    (co : ∀ z : Hy (V 4), Stage cap z → Ev (ContinuousAt M z))
    (a : Arena cap g) (p : Trip cap g s e t) :
    action g M s e t ≲[subp] latency := by
  obtain ⟨f,bnd,k⟩ := h (p.voyage a)
  have d : Ev (Along g s e t (ContinuousAt M)) :=
    ev_forall.mpr fun u => ev_imp.mpr fun i => co _ (p.stage i)
  let l : Hy (ℝ → ℝ) := fun u => ‖actionRate g M u (ray g s e u)‖
  have r : Ev (Rate s t l) :=
    filter_all _ => ⟨((¡(p.lives)).continuous_actionRate ¡d).norm,fun _ _ => norm_nonneg _⟩
  have b := bnd.of_bound r (fun u i => by
    have m : actionRate g M u (ray g s e u) ≲[mac] ‖M (event g s e u)‖ :=
      ham_bound (a (p.stage i)).sound (p.mark i).solid _
    simp only [l,Real.norm_eq_abs]; tune [k u i,m])
  have w : Ev (‖action g M s e t‖ ≤ charge s t l) :=
    .of_forall (norm_integral_le_charge ..)
  simp only [Real.norm_eq_abs] at w
  ugrow [w,b.bound]

lemma Basis.cost₁ {S : Hy Stock} (h : Basis n S) : Cost (S.mild - S.model) := by
  intro s t z p
  refine ⟨_,h.sharp.time p,fun u _ => ?_⟩
  simp only [Stock.mild,Stock.model,Pi.sub_apply,met,← map_sub]
  vgrow []

lemma Basis.cost₂ {S : Hy Stock} (h : Basis n S) : Cost (S.actual - S.mild) := by
  intro s t z p
  have inv := h.inv_rel p
  have j := inv.scale (A := latency) r (by unfold latency; tune [])
  have w := (h.remainder.time (subp_poly.trans poly_far) p).slack
    (γ := subp) (A := latency) (by unfold latency; tune [])
  refine ⟨_,j.add w,fun u hu => ?_⟩
  have hx := p.solid hu
  have e : Ev ((S.actual-S.mild) (z u) =
      met S.shell (z u) + mat (S.w (z u)) + met S.p (z u)) :=
    (h.waves hx).mono fun i => by
      have k : (met S.G - S.mild) (z u) = met S.shell (z u) + mat (S.w (z u)) := i.self_of_nhds
      rw [← k,Stock.actual,met_plus]
      simp only [Pi.add_apply,Pi.sub_apply]; abel
  vtempo [e,rel_tick S.d (z u),(h.shellJet hx).value,(h.perturb.solid hx).val]

/-! ### Affine metric homotopies -/

def line (S : ℝ → Show) (a : ℝ) := (S a).g

structure Ramp (n : ℕ) (R : Hy Race) (S : Hy (ℝ → Show)) (M : Hy Met) : Prop where
  affine : Ev (∀ a, line S a = line S 0 + a • M)
  low : Cost M
  heat {a : Hy ℝ} : a ≲[mac] 1 → Heat n R (S a)

variable {S : Hy (ℝ → Show)} {M : Hy Met} {a : Hy ℝ}

namespace Ramp

variable (h : Ramp n R S M)
include h

lemma var (a : Hy ℝ) : Ev (varMet (line S) a 1 = M) :=
  h.affine.mono fun i => by
    funext z
    have d : HasDerivAt (fun x => line S x z) (M z) a := by
      have e : (fun x => line S x z) = (fun x => line S 0 z + x • M z) :=
        funext fun x => congrFun (i x) z
      rw [e]
      simpa using (((hasDerivAt_id' a).smul_const (M z)).const_add (line S 0 z))
    exact d.deriv

lemma zero : Heat n R (S 0) := h.heat (by ugrow [])
lemma one : Heat n R (S 1) := h.heat (by ugrow [])

lemma cd {z : Hy (V 4)} (hz : Stage R.k.d.cap z) : Ev (ContDiffAt ℝ 2 M z) := by
  filter_upwards [h.affine,(h.zero.live.arena hz).cd 2,(h.one.live.arena hz).cd 2] with _ i j k
  rw [show M = line S 1-line S 0 from by rw [i 1,one_smul,add_sub_cancel_left]]
  exact k.sub j

lemma family (ha : a ≲[mac] 1) {z : Hy (V 4)} (hz : Stage R.k.d.cap z) :
    Ev (FamilyAt 2 (line S) (a,z)) := by
  have d : Ev (∀ y : ℝ × V 4, ‖y-(a,z)‖ < b → Sliced (line S y.1 y.2)) :=
    ev_forall.mpr fun y => ev_imp.mpr fun i =>
      have j : ‖y-(a,z)‖ ≲[mac] b := by tune [i]
      have k : ‖y.1-a‖ ≲[mac] b := j.vfst
      have l : ‖y.2-z‖ ≲[mac] b := j.vsnd
      ((h.heat (a := y.1) (by simp only [Real.norm_eq_abs] at k; tune [ha,k])).live.arena
        (hz.perturb (by tune [l]))).sound.sliced
  filter_upwards [d,show Ev (0 < b) by tune [], h.affine,h.cd hz,(h.zero.live.arena hz).cd 2]
    with _ d p i j k
  constructor
  · have e : (fun y : ℝ × V 4 => line S y.1 y.2) =
        (fun y => line S 0 y.2 + y.1 • M y.2) :=
      funext fun y => congrFun (i y.1) y.2
    rw [e]
    exact (k.comp (a,z) (f := Prod.snd) contDiffAt_snd).add (contDiffAt_fst.smul (j.comp (a,z) (f := Prod.snd) contDiffAt_snd))
  · filter_upwards [Metric.ball_mem_nhds (a,z) p] with y m
    exact d y (by simpa [Metric.mem_ball,dist_eq_norm] using m)

end Ramp

/-! ### The frozen-connection variation

The correction need not vary continuously in a homotopy. Keep it
frozen at the current metric and use uniqueness near raw launches to
identify the recorded arrival with the arrival along the frozen IFT.
-/

section
omit [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

lemma freeze {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a : ℝ} {y : E} {f : ℝ × E → F}
    (cd : ContDiffAt ℝ 1 f (a,y)) (h : (fderiv ℝ (fun z => f (a,z)) y).IsInvertible) :
    ∃ Y : ℝ → E, Y a = y ∧ DifferentiableAt ℝ Y a ∧
      ∀ᶠ x in 𝓝 a, f (x,Y x) = f (a,y) := by
  have i : (fderiv ℝ f (a,y) ∘L .inr ℝ ℝ E).IsInvertible := by
    have e := ((cd.differentiableAt (by simp)).hasFDerivAt.comp y (f := fun z => (a,z))
      ((hasFDerivAt_const a y).prodMk (hasFDerivAt_id _))).fderiv
    exact e ▸ h
  exact ⟨_,cd.implicitFunction_apply_self one_ne_zero i,
    (cd.contDiffAt_implicitFunction one_ne_zero i).differentiableAt (by simp),
    cd.eventually_apply_implicitFunction one_ne_zero i⟩

structure Vary (G : ℝ → Met) (a s : ℝ) (e : Phase) (t : ℝ) : Prop where
  lives : Lives (G a) s e t
  along : Along (G a) s e t (fun z => FamilyAt 2 G (a,z))

def arrive (G : ℝ → Met) (s t : ℝ) (p : ℝ × Phase) :=
  (ray (G p.1) s p.2 t).1

lemma Vary.cd {G : ℝ → Met} {a s t : ℝ} {e : Phase} (h : Vary G a s e t) :
    ContDiffAt ℝ 1 (arrive G s t) (a,e) :=
  ((h.lives.cd_param (k := 1) le_rfl (by simp) h.along).comp (a,e)
    (f := fun p => (p.1,s,p.2,t))
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk
      (contDiffAt_snd.prodMk contDiffAt_const)))).fst

lemma Vary.response {G : ℝ → Met} {a s t : ℝ} {e : Phase}
    (h : Vary G a s e t) {E : ℝ → Phase} (ee : E a = e)
    (d : DifferentiableAt ℝ E a) :
    ∃ w, HasDerivAt (fun x => arrive G s t (x,E x)) w a ∧
      (ray (G a) s e t).2 ⬝ᵥ w = e.2 ⬝ᵥ (deriv E a).1 +
        action (G a) (varMet G a 1) s e t := by
  subst e
  obtain ⟨w,dw⟩ : ∃ w, HasDerivAt (fun x => arrive G s t (x,E x)) w a :=
    ⟨_, ((h.cd.differentiableAt (by simp)).comp a (f := fun x => (x,E x))
      (differentiableAt_id.prodMk d)).hasDerivAt⟩
  have k := h.lives.variation_curve (G := G) (a := id) (x := a) (s := fun _ => s) (e := E)
    (t := fun _ => t) (w := tx 0 w) h.along (hasDerivAt_id _) (hasDerivAt_const ..)
    d.hasDerivAt (hasDerivAt_const ..)
    ((txCLE 3).hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_const a t).prodMk dw))
  refine ⟨w,dw,?_⟩
  simpa only [dot_tx_zero,cov,sp_wav,id_eq] using k

abbrev Race.lag (R : Race) (P : Show) (r : ℝ) (q : Ends) :=
  (R.sail P r q R.t).1

abbrev Race.watchLag (R : Race) (S : ℝ → Show) (r : ℝ) (q : Ends) :=
  fun x => R.lag (S x) r q

structure Latent (R : Race) (S : ℝ → Show) (r a : ℝ) (q : Ends) (B : ℝ) : Prop where
  row : Vary (line S) a R.m (R.pilot (S a) r q) R.s
  col : Vary (line S) a R.m (R.pilot (S a) r q) R.t
  launch : ContDiffAt ℝ 1 (R.launch (S a)) (R.aim (S a) r q)
  inv : (fderiv ℝ (R.shoot (S a)) (R.aim (S a) r q)).IsInvertible
  hit : R.shoot (S a) (R.aim (S a) r q) = (r • q,0)
  rowUnit : R.rowL.IsInvertible
  strict : ‖R.pilot (S a) r q - R.z‖ < B
  germ : ∀ᶠ x in 𝓝 a, ∀ e, ‖e-R.z‖ < B → R.Route (line S x) r q e →
    R.watchLag S r q x = arrive (line S) R.m R.t (x,e)

namespace Latent

variable {R : Race} {S : ℝ → Show} {r a : ℝ} {q : Ends} {B : ℝ} (h : Latent R S r a q B)
include h

lemma curve : ∃ E : ℝ → Phase, E a = R.pilot (S a) r q ∧ DifferentiableAt ℝ E a ∧
    ∀ᶠ x in 𝓝 a, R.Route (line S x) r q (E x) := by
  have k : ContDiffAt ℝ 1 (fun p : ℝ × Phase => R.shot (line S p.1) (S a).c p.2)
      (a,R.aim (S a) r q) :=
    have i : ContDiffAt ℝ 1 (fun p : ℝ × Phase => (p.1,R.launch (S a) p.2))
        (a,R.aim (S a) r q) :=
      contDiffAt_fst.prodMk (h.launch.comp (a,R.aim (S a) r q) (f := Prod.snd) contDiffAt_snd)
    (((R.rowL.contDiff.comp_contDiffAt _
        ((cdComp i h.row.cd).sub (contDiffAt_const (c := sp R.row.x)))).prodMk
      (R.col.T.contDiff.comp_contDiffAt _ ((cdComp i h.col.cd).sub (contDiffAt_const (c := sp R.col.x))))).prodMk
      (R.gauge.contDiff.comp_contDiffAt _ contDiffAt_snd))
  obtain ⟨Y,e,d,p⟩ := freeze k h.inv
  exact ⟨R.launch (S a) ∘ Y,congrArg (R.launch (S a)) e,
    DifferentiableAt.comp a (by rw [e]; exact h.launch.differentiableAt (by simp)) d,
    p.mono fun x i => congrArg Prod.fst (i.trans h.hit)⟩

lemma rate :
    DifferentiableAt ℝ (R.watchLag S r q) a ∧
    R.col.T (deriv (R.watchLag S r q) a) = 0 ∧
    (R.sail (S a) r q R.t).2 ⬝ᵥ deriv (R.watchLag S r q) a =
      action (line S a) (varMet (line S) a 1) R.m (R.pilot (S a) r q) R.t -
      action (line S a) (varMet (line S) a 1) R.m (R.pilot (S a) r q) R.s := by
  obtain ⟨E,e,d,p⟩ := h.curve
  obtain ⟨v,dv,x⟩ := h.row.response e d
  obtain ⟨w,dw,y⟩ := h.col.response e d
  have i : R.rowL v = 0 :=
    (R.rowL.hasFDerivAt.comp_hasDerivAt a (dv.sub_const (sp R.row.x))).unique
      ((hasDerivAt_const a (r • q.1)).congr_of_eventuallyEq (p.mono fun _ k =>
        congrArg Prod.fst k))
  have j : R.col.T w = 0 :=
    (R.col.T.hasFDerivAt.comp_hasDerivAt a (dw.sub_const (sp R.col.x))).unique
      ((hasDerivAt_const a (r • q.2)).congr_of_eventuallyEq (p.mono fun _ k =>
        congrArg Prod.snd k))
  have zero : v = 0 := by rw [← h.rowUnit.inverse_apply_self v,i,map_zero]
  rw [zero,dotProduct_zero] at x
  have b : ∀ᶠ z in 𝓝 a, ‖E z-R.z‖ < B :=
    (d.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (show ‖E a-R.z‖ < B by rw [e]; exact h.strict))
  have k : HasDerivAt (R.watchLag S r q) w a := dw.congr_of_eventuallyEq (by
    filter_upwards [p,b,h.germ] with _ t u g using g _ u t)
  rw [k.deriv]
  exact ⟨k.differentiableAt,j,y.trans (by rw [eq_neg_of_add_eq_zero_left x.symm]; abel)⟩

end Latent
end

variable {q : Hy Ends}

lemma Shot.lag {e : Hy Phase} (h : Shot n R P q)
    (k : ‖e-R.z‖ ≲[mac] b^3000) (w : Ev (R.Route P.g r q e)) :
    Ev (R.lag P r q = (ray P.g R.m e R.t).1) :=
  (h.project k w).mono fun i => let j := congrArg Prod.fst (i R.t).symm; j

lemma Shot.small (h : Shot n R P q) : Ev (‖R.pilot P r q-R.z‖ < b^3000) := by
  unfold Race.pilot; tune [h.launch]

lemma Shot.measure (h : Shot n R P q) (v : Hy (V 3)) (k : Ev (R.col.T v = 0)) :
    ‖v‖ ≲[mac] (R.sail P r q R.t).2 ⬝ᵥ v := by
  let w : Hy (V 3) := (R.sail P r q R.t).2 - R.gain⁻¹ • R.col.u
  have i : ‖(R.sail P r q R.t).2 - (R.path R.t).2‖ ≲[subp] b^(0.4:ℝ) :=
    (h.lap.close stop_right).vsnd
  have d : ‖w‖ ≺[mac] 1 :=
    show ‖(R.sail P r q R.t).2 - R.gain⁻¹ • R.col.u‖ ≺[mac] 1 from
      (show ‖(R.sail P r q R.t).2 - (R.path R.t).2‖ ≺[mac] 1 by tune [i]).vtrans
        (by tune [h.col_momentum])
  have m := measured (h.frame h.col).span v
  simp only [rule_eq,Tip.linear] at m
  have e : Ev (w ⬝ᵥ v = (R.sail P r q R.t).2 ⬝ᵥ v - R.gain⁻¹ * (R.col.u ⬝ᵥ v)) :=
    .of_forall (by simp [w,sub_dotProduct,smul_dotProduct])
  vgrow [d,m,k,dot_bound w v,e,h.gain,h.scale]

namespace Ramp

variable (h : Ramp n R S M) (p : Reach q)
include h p

lemma latent (ha : a ≲[mac] 1) : Ev (Latent R S r a q (b^3000)) := by
  have v := (h.heat ha).shoot p
  have vary (t : Hy ℝ) (ht : Over R t) :
      Ev (Vary (line S) a R.m (R.pilot (S a) r q) t) :=
    let j := v.lap.travel ht
    have k : Ev (Along (line S a) R.m (R.pilot (S a) r q) t
        (fun z => FamilyAt 2 (line S) (a,z))) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun i => h.family ha (j.stage i)
    filter_all _ => ⟨¡(j.lives),¡k⟩
  have gm : Ev (∀ x, |x-a| < 1 → ∀ e, ‖e-R.z‖ < b^3000 → R.Route (line S x) r q e →
      R.watchLag S r q x = arrive (line S) R.m R.t (x,e)) := by
    simp only [ev_forall,ev_imp]
    intro x hx e k w
    exact ((h.heat (a := x) (by ugrow [ha,hx])).shoot p).lag (by tune [k]) w
  exact filter_all _ => ⟨¡(vary _ stop_left),¡(vary _ stop_right),¡(v.lap.launch_cd 1),
    ¡(v.lap.shotUnit.isInvertible),¡(v.hit),¡((v.frame v.row).span.isInvertible),¡(v.small),
    Filter.Eventually.mono (Metric.ball_mem_nhds a zero_lt_one) (fun x i =>
      (¡gm) x (by simpa [Metric.mem_ball, Real.dist_eq] using i))⟩

lemma rate (ha : a ≲[mac] 1) :
    Ev (DifferentiableAt ℝ (R.watchLag S r q) a) ∧
    ‖fderiv ℝ (R.watchLag S r q) a‖ ≲[subp] latency := by
  have d := (h.latent p ha).mono (·.rate)
  have v := (h.heat ha).shoot p
  have pay (t : Hy ℝ) (ht : Over R t) :
      action (line S a) (varMet (line S) a 1) R.m (R.pilot (S a) r q) t ≲[subp] latency := by
    have k : action (line S a) M R.m (R.pilot (S a) r q) t ≲[subp] latency :=
      Cost.action_bound h.low (fun _ i => (h.cd i).mono (·.continuousAt))
        v.live.arena (v.lap.travel ht)
    ugrow [k,(h.var a).mono (congrArg (fun m => action (line S a) m R.m (R.pilot (S a) r q) t))]
  refine ⟨d.left,?_⟩
  simp only [← norm_deriv_eq_norm_fderiv]
  tune [v.measure _ d.right.left,d.right.right,pay _ stop_left,pay _ stop_right]

lemma length :
    ‖R.lag (S 1) r q - R.lag (S 0) r q‖ ≲[subp] latency := by
  have k := lip_seg (x := 1) (y := 0) (fun x i => h.rate p (by
    have j : ‖x‖ ≲[mac] 1 := seg_norm (by ugrow []) (by ugrow []) i
    simp only [Real.norm_eq_abs] at j; ugrow [j]))
  simpa only [sub_zero,norm_one,mul_one] using k

end Ramp

def Race.joint (R : Race) (r : ℝ) := r⁻¹ • R.read R.path

namespace Racer

variable (g : Racer n R)
include g

lemma row_gap : ‖(R.path R.s).1 - sp R.row.x‖ ≲[poly] r :=
  g.start.vfst.vleft (path_row.mono (congrArg Prod.fst))

lemma col_gap : ‖(R.path R.t).1 - sp R.col.x‖ ≲[poly] r := g.finish.vfst

lemma joint : Reach (R.joint r) := by
  have k : ‖R.rowL‖ ≲[mac] 1 := (g.frame g.row).norm
  unfold Reach Race.joint Race.read
  vtempo [k,(g.frame g.col).T,g.row_gap,g.col_gap]

lemma ramp₁ : Ramp n R (R.k.beginShow r dial) (R.k.mild-R.k.model) :=
  ⟨.of_forall (by
    intro _ a
    change R.k.leg₁ a = R.k.leg₁ 0 + _
    simp [Stock.leg₁]), g.basis.cost₁,fun i => ⟨g,g.basis.doBegin i⟩⟩

lemma ramp₂ : Ramp n R (R.k.endShow r dial) (R.k.actual-R.k.mild) :=
  ⟨.of_forall (by
    intro _ a
    change R.k.leg₂ a = R.k.leg₂ 0 + _
    simp [Stock.leg₂]), g.basis.cost₂,fun i => ⟨g,g.basis.doEnd i⟩⟩

lemma model_lag (h : Heat n R P) (p : Ev (P.g = R.k.model)) :
    Ev (R.lag P r (R.joint r) = (R.path R.t).1) := by
  have w (t : Hy ℝ) (ht : Over R t) : Ev (ray P.g R.m R.z t = R.path t) :=
    filter_all _ => by rw [¡p]; exact ¡(g.link g.midpoint.over ht)
  have m : Ev (R.Route P.g r (R.joint r) R.z) := by
    filter_upwards [w _ stop_left,w _ stop_right,show Ev (r ≠ 0) by tune []] with _ i j u
    rw [Race.Route,Race.joint,smul_inv_smul₀ u,Race.read,i,j]
    rfl
  exact filter_all _ =>
    (¡((h.shoot g.joint).lag (by simp; tune []) m)).trans (congrArg Prod.fst ¡(w _ stop_right))

end Racer

/-- Final leg propagation (actual show). -/
abbrev finalShow (R : Hy Race) : Hy Show := R.k.showActual r dial

namespace Racer

variable (g : Racer n R)
include g

lemma final : Heat n R (finalShow R) := ⟨g,g.basis.doActual⟩

lemma lag :
    ‖R.lag (finalShow R) r (R.joint r) - (R.path R.t).1‖ ≲[subp] latency := by
  have e (R : Race) (r L : ℝ) : R.k.endShow r L 0 = R.k.beginShow r L 1 := by
    simp [Stock.endShow,Stock.beginShow,Stock.leg₁,Stock.leg₂]
  have i := g.ramp₂.length g.joint
  simp only [Stock.end_one,e] at i
  exact (i.vtrans (g.ramp₁.length g.joint)).vright
    (g.model_lag g.ramp₁.zero (.of_forall (by intro; change R.k.leg₁ 0 = _; simp [Stock.leg₁])))

end Racer

lemma Shot.walk {t : Hy ℝ} (h : Shot n R P q) (ht : Over R t) :
    AllOsc subp r (fun w => (R.sail P r w t).1) q :=
  h.aim.probe_after (h.lap.osc ht) (by tune [])

lemma Racer.output (g : Racer n R) (p : Reach q) :
    ‖R.lag (finalShow R) r q - sp R.col.x‖ ≲[poly] r := by
  have i := lip_seg (f := R.lag (finalShow R) r) (x := q) (y := R.joint r)
    (fun _ h => let k := (g.final.shoot (seg_norm p g.joint h)).walk stop_right
                ⟨(k 1).cd.mono (·.differentiableAt (by simp)),k.deriv_value⟩)
  have j : ‖R.lag (finalShow R) r q - R.lag (finalShow R) r (R.joint r)‖ ≲[poly] r := by
    have k := g.joint
    unfold Reach at p k
    vtempo [p,k,i]
  exact (j.vtrans ((g.lag.mono subp_poly).trans (by unfold latency; tune []))).vtrans g.col_gap

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong
