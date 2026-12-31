module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong.Shooting
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharFlight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong

open scoped Names

open_stabilization_methods

/-!
# Strong-leg shooting: phase cuts (Mu3).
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
# Aria — Physical phase equation near a leg tip
-/

section

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout

set_option linter.unusedSectionVars false

variable {n : ℕ} {R : Hy Race} {P : Hy Show}

open SmoothBranching.Hb (Ends)

/-- Actual path at a leg test. -/
abbrev boat (R : Hy Race) (q : Hy Ends) : Hy (ℝ → Phase) := R.sail (finalShow R) r q

abbrev wake (R : Hy Race) (q : Hy Ends) : Hy (ℝ → V 4) :=
  fun t => tx t (boat R q t).1

structure Terminal (n : ℕ) (R : Hy Race) (T : Hy Tip) (f : Half) (a : Hy ℝ) : Prop
    extends Racer n R where
  tip : GoodEnd R T f
  over : Over R (T.x 0)
  gate : Ev (T.site = none) → Distant R (T.x 0)
  half : Ev (R.m - T.x 0 = f.sign * (R.d/2))
  mom : ‖(R.path (T.x 0)).2 - a • T.u‖ ≲[poly] r
  gap {q : Hy Ends} : Reach q → ‖(boat R q (T.x 0)).1 - sp T.x‖ ≲[poly] r
  freq : Plus a

abbrev Race.vertex (R : Race) := R.k.d.vertex

abbrev Race.sheet (R : Race) (i : Lift) := panel (R.vertex i)
abbrev Race.kick (R : Race) (i : Lift) := R.k.k i.1
abbrev Race.phase (R : Race) (i : Lift) := R.k.H i.1

structure Chime (n : ℕ) (R : Hy Race) (T : Hy Tip) (f : Half) (a : Hy ℝ)
    (i : Hy Lift) (m : Hy (V 3)) : Prop extends Terminal n R T f a where
  big : Ev (R.k.d.big i)
  point : Ev (T.x = (R.vertex i).x)
  unit : Ev (rad m = 1)
  pitch : Ev (T.u = (R.vertex i).pitch m)
  tuning : Ev (∀ y, T.cut.coord (sp T.x + r • y) =
    (R.phase i f m ((R.vertex i).plane y)/R.L, T.T y))

variable {T : Hy Tip} {f : Half} {a : Hy ℝ} {i : Hy Lift} {m : Hy (V 3)}

variable {q : Hy Ends}

lemma Terminal.wake_end (h : Terminal n R T f a) (p : Reach q) :
    ‖wake R q (T.x 0) - T.x‖ ≲[poly] r := by
  have e : Ev (T.x = tx (T.x 0) (sp T.x)) := .of_forall (by intro; simp)
  exact (show ‖wake R q (T.x 0) - tx (T.x 0) (sp T.x)‖ ≲[poly] r by
    simp only [wake,tx_dif]; exact h.gap p).vright (e.mono Eq.symm)

lemma Terminal.stage (h : Terminal n R T f a) : Stage R.k.d.cap T.x :=
  have k : Stage R.k.d.cap (wake R (R.joint r) (T.x 0)) :=
    ((h.final.shoot h.joint).lap.travel h.over).finish
  k.perturb (by tune [(h.wake_end h.joint).vsymm])

lemma Terminal.chime (h : Terminal n R T f a) : Ev (T.site = none) ∨
    ∃ (i : Hy Lift) (m : Hy (V 3)), Chime n R T f a i m := by
  have p : Ev (T.site = none ∨ ∃ i, T.site = some i) :=
    .of_forall (by intro; cases T.site <;> simp)
  refine (ev_or.mp p).imp_right fun q => ?_
  obtain ⟨i,s⟩ := ev_exists.mp q
  have k := (h.tip.and s).mono fun x => x.1.vertex i x.2
  obtain ⟨m,u⟩ := ev_exists.mp k.right.right
  exact ⟨i,m,h,k.left,k.right.left,u.left,u.right.left,u.right.right⟩

structure Inner (T : Hy Tip) (f : Half) (z : Hy (V 4)) : Prop where
  close : ‖z-T.x‖ ≲[poly] r
  sign : Ev (0 ≤ f.sign * (z 0 - T.x 0))

abbrev Race.voice (R : Race) (r : ℝ) (i : Lift) (a : ℝ) (f : Half) (m : V 3) :=
  (R.sheet i).wave r a (R.phase i f m)

abbrev Race.imageG (R : Race) (r : ℝ) (i : Lift) :=
  (R.sheet i).full r (R.kick i)

def accent (T : Hy Tip) (z : Hy (V 4)) : Hy ℝ :=
  Real.sqrt b * r * knot r (T.x 0) (z 0)

variable {z : Hy (V 4)}

lemma accent_tick (p : Inner T f z) :
    accent T z ≲[subp] Real.sqrt b ∧ accent T z ≐[poly] 1 := by
  unfold accent
  tune [p.close,time_sub z T.x,knot_value (T.x 0) (z 0)]

-- Budget conversion as in `RigM.Adj.Cabin`.

lemma bnat (n : ℕ) : Ev (0 < b^n ∧ b^n ≤ 1) ∧ b^n ≐[poly] 1 := by
  constructor
  · exact (b_pos.and b_lt).mono fun e => ⟨pow_pos e.1 _, pow_le_one₀ e.1.le e.2.le⟩
  · exact ⟨by simpa only [one_pow] using b_poly.1.pow n,
      by simpa only [one_pow] using b_poly.2.pow n⟩

lemma pick_power {x y : Hy ℝ} (h : x ≲[poly] y) :
    ∃ n : ℕ, Ev (b^n * |x| ≤ |y|) := by
  obtain ⟨t, ht, c⟩ := b_huge.bound_poly_iff.mp h
  obtain ⟨d, e⟩ := std_zero_iff.mp ht
  obtain ⟨n, p⟩ := exists_nat_gt d
  refine ⟨n, ?_⟩
  filter_upwards [c, e, b_pos, b_lt] with _ c e hb hb'
  rw [e] at c
  rw [← le_inv_mul_iff₀ (pow_pos hb n), ← inv_pow, ← Real.rpow_natCast]
  exact c.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by rw [one_le_inv₀ hb]; exact hb'.le) p.le) (abs_nonneg _))

namespace Chime

variable (h : Chime n R T f a i m)
include h

lemma scene (p : Inner T f z) : Stage R.k.d.cap z :=
  h.stage.perturb (by tune [p.close])

lemma resident : Frame R.k.model (R.vertex i) :=
  h.basis.frame_at (h.big.mono (·.1)) (h.stage.solid.congr h.point)

lemma staff (z : Hy (V 4)) : Sheet.Staff subp r (R.sheet i) z :=
  h.resident.staff mac_subp (by tune []) _

lemma phase : Phase.Strong (R.k.d.profile i.1) (R.k.d.strongAmp b i.1)
    (R.kick i) (R.phase i) :=
  h.basis.phase _ h.big

lemma reach (p : Inner T f z) : ‖(R.sheet i).arg r z‖ ≲[poly] 1 := by
  unfold Race.sheet
  tune [h.resident.arg (R := r) (by tune []) z,p.close.vright h.point]

lemma side (p : Inner T f z) : Phase.Side f ((R.sheet i).arg r z) :=
  h.resident.side (by tune []) (filter_all _ => by rw [← ¡(h.point)]; exact ¡(p.sign))

lemma note (p : Inner T f z) :
    Sheet.Note subp (accent T z) r (R.sheet i) a m (R.kick i) (R.phase i f m) z := by
  have pay : Real.sqrt b / Phase.M ((R.sheet i).arg r z) ≲[subp] accent T z := by
    have t : z 0 - T.x 0 ≲ ‖z-(R.vertex i).x‖ := by
      have e : Ev (z 0 - T.x 0 = z 0 - (R.vertex i).x 0) :=
        h.point.mono (congrArg (fun x : V 4 => z 0 - x 0))
      ugrow [e,time_sub z (R.vertex i).x]
    unfold Race.sheet accent
    tune [h.resident.M (R := r) (by tune []) z,t,knot_value (T.x 0) (z 0)]
  exact ⟨h.staff z, by tune [accent_tick p], h.freq,h.unit,
    (h.phase.size (h.reach p)).mono pay,
    (h.phase.small h.unit (h.side p) (h.reach p)).mono pay,
    fun j => filter_all _ => ((¡(h.phase.cd j)) f m ¡(h.unit)).contDiffAt⟩

lemma flat : Ev (∀ y, (R.sheet i).flat y = R.k.model T.x) :=
  filter_all _ => by rw [¡(h.point)]; exact ¡(h.resident.flat)

lemma center (p : Inner T f z) :
    BJet poly r r (R.k.model - (R.sheet i).flat) z := by
  have mk {x : Hy (V 4)} (hx : Stage R.k.d.cap x) : AllOsc poly 1 R.k.model x :=
    (h.station.jet hx).osc.mono_budget (mac_subp.trans subp_poly)
  have k : ‖R.k.model z - R.k.model T.x‖ ≲[poly] r :=
    (lip_seg (x := z) (y := T.x) (fun _ i =>
      let d := mk (h.stage.perturb (on_segment i (by tune [p.close])))
      ⟨(d 1).cd.mono (·.differentiableAt (by simp)),d.deriv_value⟩)).trans
      (by tune [p.close])
  have osc : AllOsc poly r (probe r R.k.model z) 0 :=
    ((AllOsc.affine z r).chain ((mk (h.scene p)).congr_point
      (.of_forall (by intro; simp))) (by tune [])).mono (by tune [])
  exact ((osc.sub (.const (R.k.model T.x))).jet (by simpa only [probe_zero])).congr
    (h.flat.mono fun i => .of_forall fun y => by simp [probe,i])

lemma shell (p : Inner T f z) :
    BJet poly r r (met R.k.shell - (R.sheet i).variant r (R.kick i)) z := by
  refine (((h.resident.staff (mac_subp.trans subp_poly) (R := r) (by tune []) z).variantJet
    (h.basis.shell.inner _ h.big _ (h.reach p)))).congr_f ?_
  filter_upwards [h.resident.length.ne,h.resident.det,show Ev (r ≠ 0) by tune []] with _ hl he hr
  rw [← panel_variant hl he hr]
  exact .of_forall fun y => by simp [Race.sheet,Race.vertex,Sheet.variant,sub_pull]

lemma scoreG (p : Inner T f z) :
    BJet subp (r^(0.8:ℝ)) r (R.k.actual - R.imageG r i) z := by
  have hz := (h.scene p).solid
  have m : BJet poly r r ((R.k.mild-R.k.model) +
      (R.k.model-(R.sheet i).flat) + (met R.k.shell-(R.sheet i).variant r (R.kick i))) z :=
    (((h.basis.mildLow hz).probe_at (by tune [])).add (h.center p)).add (h.shell p)
  have u := (h.basis.perturb.solid hz).probe_at (s := r) (by tune [])
  refine BJet.congr_f (f := ((R.k.mild-R.k.model) +
      (R.k.model-(R.sheet i).flat) + (met R.k.shell-(R.sheet i).variant r (R.kick i))) +
        met R.k.w + met R.k.p)
    (((m.slack (by tune [])).add ((h.basis.wJet hz).slack (by tune []))).add
      (u.slack (by tune []))) ?_
  filter_upwards [h.basis.waves hz] with _ i
  filter_upwards [i] with y e
  simp only [Stock.K,Stock.actual,met_plus,Race.imageG,Sheet.full,Pi.add_apply,Pi.sub_apply] at e ⊢
  rw [sub_eq_iff_eq_add.mp e]; abel

lemma waveJet (p : Inner T f z) : BJet subp (accent T z) r
    (fun y => spat (R.voice r i a f m) y - a • T.u) z := by
  refine ((h.note p).bendJet.map (spCLM 3)).congr ?_
  filter_upwards [h.pitch,h.resident.pitch a m] with _ hp v
  rw [hp]
  exact .of_forall fun y => by
    simp only [probe,map_sub]
    exact congrArg (fun x => _ - x) (v _).symm

lemma backJet (p : Inner T f z) : BJet subp (accent T z) r
    (fun y => R.k.actual y - R.k.model T.x) z := by
  refine (((h.scoreG p).mono (B := accent T z) (by tune [accent_tick p])).add
    (h.note p).variantJet).congr ?_
  filter_upwards [h.flat] with _ e
  exact .of_forall fun y => by
    simp [probe,Race.imageG,Sheet.full,e,← sub_sub]

lemma defectJet (p : Inner T f z) (j : ℕ) :
    BJet subp (b^j) r (defect R.k.actual (R.voice r i a f m)) z :=
  let k := h.note p
  BJet.change (k.transfer (h.phase.error h.unit (h.side p) (h.reach p) j))
    ((defect_perturb k.halo mac_subp k.fullJet k.gradJet (h.scoreG p)
      (by tune [])).mono (by tune [bnat j]))

end Chime

lemma osc_gradient {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {x : Hy E}
    {c : Hy F} {A : Hy ℝ} (h : BJet subp A r (fun y => f y-c) x) :
    ‖fderiv ℝ f x‖ ≲[subp] r⁻¹*A := by
  have k := (h.fder (by tune [])).value
  simpa only [fderiv_sub_const] using k

namespace Chime

variable (h : Chime n R T f a i m) (p : Inner T f z)
include h p

lemma spat_close : ‖spat (R.voice r i a f m) z - a • T.u‖ ≲[subp] accent T z :=
  (h.waveJet p).value

lemma score {A : Hy ℝ} (ha : 1 ≲[poly] A) :
    Score subp subp R.k.actual (R.voice r i a f m) z
      (Real.sqrt b * knot r (T.x 0) (z 0)) (A * knot r (T.x 0) (z 0)) := by
  have w : r⁻¹ * accent T z ≲[subp] Real.sqrt b * knot r (T.x 0) (z 0) := by
    unfold accent; tune []
  refine ⟨(h.note p).waveCd 2,(h.note p).waveSolid,(osc_gradient (h.waveJet p)).trans w,
    (osc_gradient (h.backJet p)).trans w,?_⟩
  have inv : r⁻¹ ≲[poly] A * knot r (T.x 0) (z 0) := by
    have i := accent_tick p
    unfold accent at i
    tune [i,ha]
  obtain ⟨j,e⟩ := pick_power inv
  exact ((h.defectJet p j).fder (by tune [])).value.trans (by tune [e,bnat j])

end Chime

/-! ## The two terminals -/

lemma Racer.left (g : Racer n R) : Terminal n R R.row .future 1 where
  toRacer := g
  tip := g.row
  over := stop_left
  gate p := ⟨.inl p,.inr <| show R.d ≲[mac] R.s-R.t by unfold Race.d; tune [flip R.s R.t]⟩
  half := .of_forall (by intro; simp [Race.m,Half.sign,Leg.s])
  mom := by
    change ‖(R.path R.s).2 - _‖ ≲[poly] _
    simp only [one_smul]
    exact g.row_momentum.vleft (path_row.mono (congrArg Prod.snd))
  gap {q} p := by
    let y : Hy (V 3) := (boat R q R.s).1 - sp R.row.x
    have e : Ev (rule R.row R.L y = r • q.1) :=
      (g.final.shoot p).pilot.mono (congrArg Prod.fst)
    unfold Reach at p
    change ‖y‖ ≲[poly] r
    vtempo [p,e,measured (g.frame g.row).span y]
  freq := Plus.one

lemma Racer.right (g : Racer n R) : Terminal n R R.col .past R.gain⁻¹ where
  toRacer := g
  tip := g.col
  over := stop_right
  gate p := ⟨.inr (.refl R.d),.inl p⟩
  half := .of_forall (by intro; unfold Race.m Race.d Leg.t; simp only [Half.sign]; ring)
  mom := g.col_momentum
  gap := g.output
  freq := (Plus.make g.gain.1 g.gain.2).inv

lemma Terminal.mom_gate (h : Terminal n R T f a) (p : Reach q) (k : Ev (T.site = none)) :
    ‖(boat R q (T.x 0)).2 - a • T.u‖ ≺[poly] 1 :=
  ((h.final.shoot p).away h.over (h.gate k)).vsnd.vtrans (by tune [h.mom])

/-! ## Entering the polynomial zone -/

lemma low_coeff {s t A : Hy ℝ} {f : Hy (ℝ → ℝ)} {β : Budget}
    (h : Bill β A s t f) (a : A ≺[β] 1) :
    Coeff β β s t f where
  rate := h.rate
  bound C _ hc := by
    have k : Ev (C * charge s t f ≤ 1) := by ugrow [hc,h.bound,a]
    have i : Ev (0 < Real.exp (C * charge s t f) ∧ Real.exp (C * charge s t f) ≤ Real.exp 1) :=
      k.mono fun i => ⟨Real.exp_pos _,Real.exp_le_exp.mpr i⟩
    ugrow [i]

lemma tiny_test {x : Hy ℝ} (h : ∀ A : Hy ℝ, Ev (0 < A ∧ A ≤ 1) → A ≐[poly] 1 →
    x ≲[subp] A) : x ≺[poly] 1 := by
  intro i
  obtain ⟨j,k⟩ := pick_power i
  have p := h _ (bnat (j+1)).1 (bnat (j+1)).2
  simp only [pow_succ] at p
  show False
  tune [k,p,bnat j]

/-- Look back from a tip. Allowed test targets for negligibility in `poly`. -/
structure PickUp (R : Hy Race) (T : Hy Tip) (A u : Hy ℝ) : Prop where
  small : Ev (0 < A ∧ A ≤ 1)
  rate : A ≐[poly] 1
  stop : Stop R.m (T.x 0) u
  far : r/A^10 ≐[mac] u - T.x 0

variable {u t A : Hy ℝ}

namespace Terminal

variable (h : Terminal n R T f a)
include h

lemma pick (hp : Ev (0 < A ∧ A ≤ 1)) (k : A ≐[poly] 1) :
    ∃ u : Hy ℝ, PickUp R T A u := by
  have d : Ev (0 < r/A^10 ∧ r/A^10 ≤ R.d/2) := by tune [hp,k,h.duration]
  let u : Hy ℝ := T.x 0 + f.sign * (r/A^10)
  have i : Ev (u ∈ uIcc R.m (T.x 0) ∧ |u - T.x 0| = r/A^10) := by
    unfold u
    filter_upwards [d,h.half] with _ d e
    rw [mem_uIcc,add_sub_cancel_left,abs_mul,abs_of_pos d.1]
    have : f.sign = 1 ∨ f.sign = -1 := by cases f <;> simp [Half.sign]
    rcases this with p|p
    · rw [p] at e ⊢
      exact ⟨.inr ⟨by linarith,by linarith⟩,by simp⟩
    · rw [p] at e ⊢
      exact ⟨.inl ⟨by linarith,by linarith⟩,by simp⟩
  exact ⟨u,hp,k,i.left,by ugrow [i.right]⟩

lemma front (ht : Stop R.m (T.x 0) t) : Ev (0 ≤ f.sign * (t-T.x 0)) := by
  filter_upwards [ht,h.half,h.duration] with _ i j k
  have : f.sign = 1 ∨ f.sign = -1 := by cases f <;> simp [Half.sign]
  rw [mem_uIcc] at i
  rcases this with p|p <;> rw [p] at j ⊢ <;> rcases i with i|i <;> linarith

lemma period (j : PickUp R T A u) (ht : Stop u (T.x 0) t) : Over R t :=
  stop_part h.midpoint.over h.over (stop_of_right j.stop ht)

lemma inner (p : Reach q) (j : PickUp R T A u) (ht : Stop u (T.x 0) t) :
    Inner T f (wake R q t) where
  sign := by simpa [wake] using h.front (stop_of_right j.stop ht)
  close :=
    have d : ‖wake R q t - wake R q (T.x 0)‖ ≲[mac] t - T.x 0 :=
      ((h.final.shoot p).lap.travel h.over).lip h.final.live.arena stop_right
        (stop_of_right j.stop ht)
    (h.wake_end p).vsymm.vtrans (by
      tune [d.vsymm,j.far,j.rate,span_bound stop_right ht,flip u (T.x 0)]) |>.vsymm

lemma nominal_mom (j : PickUp R T A u) :
    ‖(R.path u).2 - a • T.u‖ ≲[poly] r := by
  have k := h.period j stop_left
  have d : ‖R.path u - R.path (T.x 0)‖ ≲[mac] u-T.x 0 :=
    (h.station.disp (h.trip.part h.over k)).vleft ((h.link h.over k).mono Eq.symm)
  exact h.mom.vsymm.vtrans (by tune [d.vsymm.vsnd,j.far,j.rate]) |>.vsymm

end Terminal

namespace Chime

variable (h : Chime n R T f a i m) (p : Reach q) (j : PickUp R T A u)
include h p j

lemma see :
    r / A^10 ≲[mac] (finalShow R).D (wake R q u) :=
  let k := h.inner p j stop_left
  let s := (h.scene k).solid
  have v := h.basis.nearest s h.big (by tune [k.close.vright h.point])
  j.far.1.trans ((show u - T.x 0 ≲[mac] R.k.d.rel r (wake R q u) by
    have e : Ev (u - T.x 0 = wake R q u 0 - (R.vertex i).x 0) :=
      h.point.mono fun j => by simp [wake,j]
    change _ ≐[mac] r + ‖wake R q u - (R.vertex i).x‖ at v
    tune [time_sub (wake R q u) (R.vertex i).x,v,e]).trans (h.final.live.rel s))

lemma pick_mom : ‖(boat R q u).2 - a • T.u‖ ≲[subp] A :=
  let t := h.period j stop_left
  let k := h.final.shoot p
  let w := k.lap.blade t
  have d : ‖boat R q u - R.path u‖ ≲[subp] A :=
    (w.both.1.trans (show tail r b ((finalShow R).D (wake R q u)) ≲[subp] A by
      have v := h.final.live.size (h.scene (h.inner p j stop_left)).solid
      unfold tail
      tune [v.tick,j.small,h.see p j])).vtrans (by tune [k.ref_cmp t,j.rate])
  d.vsnd.vtrans (by tune [h.nominal_mom j,j.rate])

lemma pick_close :
    ‖(boat R q u).2 - spat (R.voice r i a f m) (wake R q u)‖ ≲[subp] A :=
  (h.pick_mom p j).vtrans ((h.spat_close (h.inner p j stop_left)).vsymm.trans (by
    simp only [accent,wake,tx_zero]
    tune [knot_value (T.x 0) u,j.small,j.far]))

omit j in
lemma voice_mom :
    ‖(boat R q (T.x 0)).2 -
      spat (R.voice r i a f m) (wake R q (T.x 0))‖ ≺[poly] 1 := by
  apply tiny_test
  intro C c cp
  obtain ⟨u,j⟩ := h.pick c cp
  have k := knot_bill (span (h.period j stop_left) h.over |>.trans h.time.length) (T.x 0)
  refine tracking h.final.live.arena mac_subp
    (fun _ ht => (h.final.shoot p).lap.travel (h.period j ht))
    (low_coeff (k.mul (show Ev (0 ≤ Real.sqrt b) from .of_forall (Real.sqrt_nonneg _)))
      (by tune []))
    ((k.mul (c.mono fun i => i.1.le)).mono (by ugrow []))
    (fun _ ht => ?_) (h.pick_close p j) stop_right
  exact h.score (h.inner p j ht) cp.2

end Chime

end

/-!
# Address — Cut coordinates and momentum measurements
-/

section

open SmoothBranching.Bichar.Cut (Pos)
open SmoothBranching.Hb (Ends)

/-- Pairs of maps use physical positions and positions scaled by r. -/
def spot (T : Tip) (r : ℝ) (y : V 3) := sp T.x + r • y
def place (T : Tip) (r : ℝ) (x : V 3) := r⁻¹ • (x - sp T.x)

def label (T : Tip) (r : ℝ) : V 3 → Pos := T.cut.coord ∘ spot T r
def site (T : Tip) (r : ℝ) : Pos → V 3 := place T r ∘ T.cut.space

section
variable {T : Tip} {r : ℝ}

lemma spot_place (hr : r ≠ 0) (x : V 3) : spot T r (place T r x) = x := by
  rw [spot,place,smul_inv_smul₀ hr,add_sub_cancel]

lemma place_spot (hr : r ≠ 0) (y : V 3) : place T r (spot T r y) = y := by
  rw [place,spot,add_sub_cancel_left,inv_smul_smul₀ hr]

lemma label_place (hr : r ≠ 0) (x : V 3) :
    label T r (place T r x) = T.cut.coord x :=
  congrArg T.cut.coord (spot_place hr x)

lemma label_site (hr : r ≠ 0) (h : T.cut.Global) (x : Pos) :
    label T r (site T r x) = x :=
  (label_place hr _).trans (h.there x).eq

lemma site_label (hr : r ≠ 0) (h : T.cut.Global) (y : V 3) :
    site T r (label T r y) = y :=
  (congrArg (place T r) (h.here _).eq).trans (place_spot hr y)

lemma placeD (x : V 3) :
    HasFDerivAt (place T r) (r⁻¹ • (.id ℝ (V 3) : V 3 →L[ℝ] V 3)) x :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (sp T.x)).const_smul r⁻¹

lemma labelD (h : T.cut.Global) (y : V 3) (v : V 3) :
    fderiv ℝ (label T r) y v = fderiv ℝ T.cut.coord (spot T r y) (r • v) :=
  DFunLike.congr_fun ((((h.here _).coord.differentiableAt (by simp)).hasFDerivAt.comp y
    (f := spot T r) (((hasFDerivAt_id y).const_smul r).const_add _)).fderiv) v

lemma label_right (hr : r ≠ 0) (h : T.cut.Global) (x : V 3) (v : Pos) :
    fderiv ℝ (label T r) (place T r x) (r⁻¹ • fderiv ℝ T.cut.space (T.cut.coord x) v) = v := by
  rw [labelD h,spot_place hr,smul_inv_smul₀ hr]
  simpa only [(h.here x).eq] using (h.there (T.cut.coord x)).d_right v

def panelPlane (v : Vertex) : V 3 →L[ℝ] V 4 :=
  ruler v ∘L (txCLE 3).toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ ℝ (V 3)

lemma plane_pitch (v : Vertex) (m y : V 3) :
    Profile.U m (v.plane y) = v.pitch m ⬝ᵥ y := by
  rw [Profile.U,Vertex.plane,Vertex.pitch,dotProduct_smul,smul_dotProduct,
    Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,dot_tx_zero]; rfl

lemma voice_sound {R : Race} {i : Lift} {a : ℝ} {f : Half} {m : V 3}
    (hr : r ≠ 0) (hl : R.L ≠ 0) (hg : T.cut.Global)
    (hx : T.x = (R.vertex i).x)
    (ht : ∀ y, (label T r y).1 = R.phase i f m ((R.vertex i).plane y) / R.L)
    (x v : V 3)
    (d : DifferentiableAt ℝ (R.voice r i a f m) (tx (T.x 0) x)) :
    spat (R.voice r i a f m) (tx (T.x 0) x) ⬝ᵥ v =
      (a * R.L) * (fderiv ℝ (label T r) (place T r x) v).1 := by
  have e : (R.voice r i a f m) ∘ tx (T.x 0) =
      (fun x => (a*r*R.L) • (T.cut.coord x).1) := by
    funext z
    let y := place T r z
    have ez : tx (T.x 0) z = (R.vertex i).x + r • tx 0 y := by
      calc
        _ = tx (T.x 0 + r*0) (sp T.x + r • y) := by
          rw [mul_zero,add_zero,show sp T.x + r • y = z from spot_place hr z]
        _ = _ := by rw [tx_add,tx_smul]; simp [hx]
    rw [Function.comp_apply,ez,Race.voice,Sheet.wave,Race.sheet,panel_arg hr,
      ← label_place hr z,ht]
    change _ = a*r*R.L * (R.phase i f m ((R.vertex i).plane y) / R.L)
    field_simp
  rw [spat,← dot_tx_zero,grad_dot,labelD hg,spot_place hr,map_smul,Prod.smul_fst]
  have j : HasFDerivAt (tx (T.x 0))
      ((txCLE 3).toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ ℝ (V 3)) x :=
    (txCLE 3).hasFDerivAt.comp x ((hasFDerivAt_const (T.x 0) x).prodMk (hasFDerivAt_id x))
  have k := d.hasFDerivAt.comp x j
  rw [e] at k
  refine (DFunLike.congr_fun (k.unique
    (((hg.here x).coord.differentiableAt (by simp)).hasFDerivAt.fst.const_smul (a*r*R.L))) v).trans ?_
  change a*r*R.L * (fderiv ℝ T.cut.coord x v).1 = _
  rw [smul_eq_mul]
  ring

end

lemma wave_error {β : Budget} {H : Hy (V 4 → ℝ)} {m : Hy (V 3)} {A : Hy ℝ}
    {z : Hy (V 4)} (cd : ∀ j : ℕ, Ev (ContDiff ℝ j H))
    (j : AllJetAt β A (fun y => grad H y - seed m) z)
    (k : H z - Profile.U m z ≲[β] A) :
    AllJetAt β A (H - Profile.U m) z := by
  have f : AllJetAt β A (fderiv ℝ (H - Profile.U m)) z :=
    (j.map dotProductB).congr ((cd 1).mono fun h => .of_forall fun y => by
      have d : HasFDerivAt (Profile.U m) (dotProductB (seed m)) y :=
        (dotProductB (seed m)).hasFDerivAt
      dsimp only
      rw [(((h.contDiffAt.differentiableAt (by simp)).hasFDerivAt.sub d)).fderiv,map_sub]
      have e : dotProductB (grad H y) = fderiv ℝ H y :=
        ContinuousLinearMap.ext fun v => grad_dot ..
      rw [e])
  exact (AllOsc.of_fder (fun l => (cd l).mono fun h =>
    h.contDiffAt.sub (dotProductB (seed m)).contDiff.contDiffAt) f).jet (by
      simp only [Real.norm_eq_abs]; change |H z - Profile.U m z| ≲[β] A; ugrow [k])

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout

set_option linter.unusedSectionVars false

variable {n : ℕ} {R : Hy Race} {P : Hy Show}

variable {T : Hy Tip} {f : Half} {a : Hy ℝ} {i : Hy Lift} {m : Hy (V 3)}
variable {y : Hy (V 3)} {q : Hy Ends}

namespace Chime

variable (h : Chime n R T f a i m)
include h

lemma seam (y : Hy (V 3)) : Phase.Side f ((R.vertex i).plane y) := by
  refine ⟨_,temporal_of_halo h.resident.basis.time,?_⟩
  have e : Ev ((R.vertex i).E 0 ⬝ᵥ (R.vertex i).plane y = 0) := by
    filter_upwards [h.resident.length.ne,h.resident.det] with _ l d
    have k := congrFun (ruler_inv l d (tx 0 y)) 0
    rw [tx_zero] at k
    exact (mul_eq_zero.mp k).resolve_left l
  have k : Ev (max 0 (-f.sign * ((R.vertex i).E 0 ⬝ᵥ (R.vertex i).plane y)) = 0) :=
    e.mono fun j => by rw [j,mul_zero,max_self]
  ugrow [k]

lemma plane_error (hy : Reach y) :
    AllJetAt subp (Real.sqrt b)
      (fun x => R.phase i f m ((R.vertex i).plane x) - T.u ⬝ᵥ x) y := by
  have n : ‖(R.vertex i).plane y‖ ≲[poly] 1 := by
    unfold Reach at hy; tune [h.resident.plane y,hy]
  have s := h.seam y
  have e := wave_error
    (fun j => filter_all _ => (¡(h.phase.cd j)) f m ¡(h.unit))
    ((h.phase.small h.unit s n).mono (by tune [M_size ((R.vertex i).plane y)]))
    (h.phase.value h.unit s n)
  have k : ‖panelPlane (R.vertex i)‖ ≲[subp] 1 :=
    op_bound fun v p => by
      change ‖(R.vertex i).plane v‖ ≲[subp] 1
      tune [h.resident.plane v,p]
  exact (AllJetAt.after (.of_clm k) e).congr (h.pitch.mono fun j =>
    .of_forall fun x => by dsimp only; rw [j,← plane_pitch]; rfl)

end Chime

namespace Terminal

variable (h : Terminal n R T f a)
include h

lemma global : Ev T.cut.Global := h.tip.mono (·.chart)

lemma rule_gate (i : Ev (T.site = none)) : Ev (label T r = ⇑(rule T R.L)) :=
  filter_all _ => funext fun y => by rw [rule_eq]; exact (¡(h.tip)).gate ¡i y

lemma transverse : Ev (∀ y, (label T r y).2 = T.T y) := by
  rcases h.chime with k | ⟨_,_,k⟩
  · exact (h.rule_gate k).mono fun e y => by rw [e,rule_eq]; rfl
  · exact k.tuning.mono fun e y => congrArg Prod.snd (e y)

lemma marking : Rule T R.L := h.frame h.tip

lemma label_error (hy : Reach y) :
    AllJetAt subp (Real.sqrt b) (fun w => label T r w - rule T R.L w) y := by
  rcases h.chime with k | ⟨i,m,k⟩
  · exact (AllJetAt.const (c := 0) (by simp; tune [])).congr
      ((h.rule_gate k).mono fun e => by rw [e]; exact .of_forall fun _ => sub_self _)
  have s : R.L⁻¹ ≲[subp] 1 := by tune [h.scale]
  refine ((((k.plane_error hy).const_smul s).mono (by tune [])).prodMk
    (.const (c := 0) (by simp; tune []))).congr ?_
  filter_upwards [k.tuning] with _ t
  exact .of_forall fun x => by
    dsimp only [label,spot,Function.comp_apply]
    rw [t,rule_eq]
    exact Prod.ext (by simp [Tip.linear,div_eq_inv_mul,mul_sub]) (sub_self _)

lemma register (hy : Reach y) : AllOsc subp 1 (label T r) y :=
  (((h.label_error hy).osc.mono (by tune [])).add
    (.of_clm (h.marking.norm.mono mac_subp))).congr
      (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma label_rate (hy : Reach y) :
    ‖fderiv ℝ (label T r) y - rule T R.L‖ ≲[subp] Real.sqrt b := by
  have e : Ev (fderiv ℝ (fun w => label T r w - rule T R.L w) y =
      fderiv ℝ (label T r) y - rule T R.L) :=
    ((h.register hy 1).cd).mono fun k =>
      ((k.differentiableAt (by simp)).hasFDerivAt.sub (rule T R.L).hasFDerivAt).fderiv
  vgrow [e,(h.label_error hy).osc.deriv_value]

lemma label_unit (hy : Reach y) : UnitOn subp (fderiv ℝ (label T r) y) :=
  (unit_raise h.marking.span mac_subp).perturb (by tune [h.label_rate hy])

lemma reach_label (hy : Reach y) : Reach (label T r y) := by
  have i : ‖label T r y - rule T R.L y‖ ≲[subp] Real.sqrt b := (h.label_error hy).val
  unfold Reach at *
  vgrow! [mac_subp,subp_poly,b_tick,hy,i,h.marking.norm]

lemma site_id : Ev (∀ x, label T r (site T r x) = x) :=
  filter_all _ => label_site (¡r_pos).ne' ¡(h.global)

variable {x : Hy Pos}

lemma locate (hx : Reach x) : Reach (site T r x) := by
  let l : Hy (V 3 → Pos) := fun y => label T r y - x
  have p : Reach (l 0) := by
    have k := h.reach_label (y := 0) (by unfold Reach; simp; tune [])
    unfold Reach l at *
    vgrow [hx,k]
  obtain ⟨y,e,j,-⟩ := (unit_raise h.marking.span mac_subp).solve (f := l) (y := 0)
    (f' := fderiv ℝ (label T r)) .rfl (fun z i =>
      have hz : Reach z := by
        unfold Reach at *; simp only [sub_zero] at i; tune [i,p]
      ⟨(h.register hz 1).cd.mono (fun k =>
          (k.differentiableAt (by simp)).hasFDerivAt.sub_const _),
        by tune [h.label_rate hz]⟩)
  have eq : Ev (site T r x = y) :=
    filter_all _ => by
      rw [← (sub_eq_zero.mp ¡e)]
      exact site_label (¡r_pos).ne' ¡(h.global) y
  simp only [sub_zero] at j
  unfold Reach at *
  vtempo [eq,j,p]

lemma siteOsc (hx : Reach x) : AllOsc subp 1 (site T r) x :=
  let p := h.locate hx
  AllOsc.id.lift (h.register p) (by simpa using h.label_unit p)
    (h.global.mono fun k => (placeD _).continuousAt.comp (k.there x).space.continuousAt)
    (h.site_id.mono fun i => .of_forall i)

end Terminal

/-- Scaled endpoint position. -/
abbrev port (R : Hy Race) (T : Hy Tip) (q : Hy Ends) : Hy (V 3) :=
  place T r (boat R q (T.x 0)).1

namespace Terminal

variable (h : Terminal n R T f a) (p : Reach q)
include h p

lemma reach_port : Reach (port R T q) := by
  unfold Reach port place; vtempo [h.gap p]

lemma measured_dot (v : Hy (V 3)) (hv : Reach v) :
    (boat R q (T.x 0)).2 ⬝ᵥ v -
      a * R.L * (fderiv ℝ (label T r) (port R T q) v).1 ≺[poly] 1 := by
  obtain ⟨w,k,d⟩ : ∃ w : Hy (V 3), ‖(boat R q (T.x 0)).2 - w‖ ≺[poly] 1 ∧
      Ev (w ⬝ᵥ v = a * R.L * (fderiv ℝ (label T r) (port R T q) v).1) := by
    rcases h.chime with k|⟨i,m,k⟩
    · refine ⟨_,h.mom_gate p k,?_⟩
      filter_upwards [h.rule_gate k,h.scale.1] with _ e u
      rw [smul_dotProduct,e,(rule T R.L).fderiv,rule_eq]
      change a * _ = a * R.L * (_/R.L)
      field_simp
    · have j : Inner T f (wake R q (T.x 0)) :=
        ⟨h.wake_end p,.of_forall (by intro; simp [wake])⟩
      exact ⟨_,k.voice_mom p,filter_all _ =>
        voice_sound (¡r_pos).ne' (¡(h.scale.1)).ne' ¡(h.global) ¡(k.point)
          (fun y => congrArg Prod.fst ((¡(k.tuning)) y)) _ _
          ((¡((k.note j).waveCd 1)).differentiableAt (by simp))⟩
  have e : Ev ((boat R q (T.x 0)).2 ⬝ᵥ v -
      a * R.L * (fderiv ℝ (label T r) (port R T q) v).1 =
        ((boat R q (T.x 0)).2 - w) ⬝ᵥ v) :=
    d.mono fun i => by rw [sub_dotProduct,i]
  unfold Reach at hv
  ugrow [k,hv,e,dot_bound ((boat R q (T.x 0)).2 - w) v]

lemma valid : Ev (T.cut.Valid (boat R q (T.x 0))) := by
  let e : Hy Phase := boat R q (T.x 0)
  let v : Hy (V 3) := r⁻¹ • (fderiv ℝ T.cut.space (T.cut.coord e.1) (1,0))
  have k : Ev (fderiv ℝ (label T r) (port R T q) v = (1,0)) :=
    filter_all _ => label_right (¡r_pos).ne' ¡(h.global) _ _
  have i : e.2 ⬝ᵥ v - a*R.L*(fderiv ℝ (label T r) (port R T q) v).1 ≺[poly] 1 :=
    h.measured_dot p v (by
      unfold Reach; vtempo [measured (h.label_unit (h.reach_port p)) v,k])
  have m : Ev (e.2 ⬝ᵥ v = r⁻¹ * T.cut.omega e) := .of_forall (dotProduct_smul ..)
  have l : Ev ((fderiv ℝ (label T r) (port R T q) v).1 = 1) :=
    k.mono (congrArg Prod.fst)
  have s : Ev (0 < T.cut.omega e) := by tune [m,l,i,h.scale,h.freq.pos,h.freq.size]
  exact filter_all _ => ⟨(¡(h.global)).here _,¡s⟩

end Terminal

end

/-!
# Ticket — End datum and ticket analysis
-/

section

open SmoothBranching.Bichar.Cut (Pos)
open SmoothBranching.Hb (Ends)

/-- Conversion from the two cubic ends' coordinates to linear-joint data. -/
def Race.ticket (R : Race) (r : ℝ) (q : Ends) : Ends :=
  (R.rowL (site R.row r q.1), q.2)

def Race.data (R : Race) (x : ℝ → Phase) : Ends :=
  (R.row.cut.coord (x R.s).1,(R.col.cut.coord (x R.t).1).2)

/-- The ticket matches the linear reading. -/
lemma Race.read_iff {R : Race} {r : ℝ} (hr : r ≠ 0) (rg : R.row.cut.Global)
    (ru : R.rowL.IsInvertible)
    (ct : ∀ y, (label R.col r y).2 = R.col.T y)
    (x : ℝ → Phase) (q : Ends) :
    R.read x = r • R.ticket r q ↔ R.data x = q := by
  rw [← inv_smul_eq_iff₀ hr]
  have s : r⁻¹ • R.read x =
      (R.rowL (place R.row r (x R.s).1),R.col.T (place R.col r (x R.t).1)) := by
    simp [read,place]
  rw [s,ticket,data,← ct,label_place hr,← label_place (T := R.row) hr,
    Prod.mk.injEq, Prod.ext_iff (y := q)]
  exact and_congr_left fun _ => by
    rw [ru.injective.eq_iff]
    change _ ↔ label _ _ _ = q.1
    exact ⟨fun e => by rw [e,label_site hr rg],
      fun e => by rw [← e,site_label hr rg]⟩

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout

set_option linter.unusedSectionVars false

variable {n : ℕ} {R : Hy Race} {P : Hy Show}

def input (R : Hy Race) : Hy (Ends → Phase) :=
  fun q => R.aim (finalShow R) r (R.ticket r q)

def meet (R : Hy Race) : Hy (Ends → Phase) :=
  fun q => R.launch (finalShow R) (input R q)

def track (R : Hy Race) : Hy (ℝ → Ends → Phase) :=
  fun t q => ray R.k.actual R.m (meet R q) t

/-- End coordinates resulting from the ticket solution. -/
def report (R : Hy Race) (T : Hy Tip) : Hy (Ends → Pos) :=
  fun q => T.cut.coord (track R (T.x 0) q).1

def answer (R : Hy Race) : Hy (Ends → ℝ) :=
  fun q => (report R R.col q).1

variable {q : Hy Ends}

lemma Racer.read_iff (g : Racer n R) :
    Ev (∀ x q, R.read x = r • R.ticket r q ↔ R.data x = q) :=
  filter_all _ => Race.read_iff (¡r_pos).ne' ¡(g.left.global)
    ¡(g.left.marking.span.isInvertible) ¡(g.right.transverse)

structure Ticket (n : ℕ) (R : Hy Race) (q : Hy Ends) : Prop extends Racer n R where
  reach : Reach q

lemma strict_eq {x y z : Hy ℝ} {β : Budget}
    (h : x ≺[β] z) (e : Ev (y = x)) : y ≺[β] z := by ugrow [e,h]

lemma strict_share {x y z a : Hy ℝ} {β : Budget}
    (h : x-y ≺[β] a) (k : x-z ≺[β] a) : y-z ≺[β] a := by
  have p : Ev (y-z = (x-z)-(x-y)) := .of_forall (by intro; ring)
  ugrow [p,h,k]

namespace Ticket

variable (h : Ticket n R q)
include h

lemma first : Reach q.1 := by
  have k := h.reach; unfold Reach at *; vgrow [k]

lemma error :
    AllJetAt subp (Real.sqrt b) (fun w => w - R.ticket r w) q := by
  have k := AllJetAt.after (AllOsc.id.fst.thenOsc (h.left.siteOsc h.first))
    (h.left.label_error (h.left.locate h.first))
  exact (k.prodMk (.const (c := 0) (by simp; tune []))).congr
    (h.left.site_id.mono fun e => .of_forall fun w => by
      dsimp only
      rw [e]
      exact Prod.ext rfl (sub_self _))

lemma data_reach : Reach (R.ticket r q) :=
  h.reach.move ((show ‖q - R.ticket r q‖ ≲[subp] Real.sqrt b from h.error.val).vsymm
    |>.mono subp_poly |>.trans (by tune []))

lemma osc : AllOsc subp 1 (R.ticket r) q :=
  (AllOsc.id.sub (h.error.osc.mono (by tune []))).congr
    (.of_forall (.of_forall fun _ => (sub_sub_cancel ..).symm))

lemma speed : ‖fderiv ℝ (R.ticket r) q - ContinuousLinearMap.id ℝ Ends‖ ≲[subp]
    Real.sqrt b := by
  have k : Ev (ContinuousLinearMap.id ℝ Ends - fderiv ℝ (R.ticket r) q =
      fderiv ℝ (fun w => w - R.ticket r w) q) :=
    (h.osc 1).cd.mono fun i =>
      ((hasFDerivAt_id (𝕜 := ℝ) (q : Ends)).sub (i.differentiableAt (by simp)).hasFDerivAt).fderiv.symm
  simp only [norm_sub_rev _ (ContinuousLinearMap.id ℝ Ends)]
  vgrow [k,h.error.osc.deriv_value]

lemma germ {F : Hy (Ends → Prop)}
    (w : ∀ z : Hy Ends, Ticket n R z → Ev (F z)) :
    Ev (∀ᶠ z in 𝓝 q, F z) :=
  h.reach.germ fun z i => w z ⟨h.toRacer,i⟩

lemma shot : Shot n R (finalShow R) (R.ticket r q) :=
  h.final.shoot h.data_reach

lemma lap : Lap n R (finalShow R) (input R q) := h.shot.lap

lemma data :
    Ev (report R R.row q = q.1 ∧ (report R R.col q).2 = q.2) :=
  filter_all _ => Prod.ext_iff.mp (((¡(h.toRacer.read_iff)) _ _).mp ¡(h.shot.pilot))

lemma row_eq : Ev (report R R.row =ᶠ[𝓝 q] Prod.fst) :=
  h.germ fun _ i => i.data.left

lemma wind : AllOsc subp r (input R) q :=
  h.osc.thenOsc h.shot.aim

lemma meet_cd (j : ℕ) : Ev (ContDiffAt ℝ j (meet R) q) :=
  filter_all _ => (¡(h.lap.launch_cd j)).comp q ¡((h.wind j).cd)

variable {t : Hy ℝ}

lemma track_cd (ht : Over R t) (j : ℕ) : Ev (ContDiffAt ℝ j (track R t) q) :=
  filter_all _ => (¡(h.lap.cd ht j)).comp q ¡((h.wind j).cd)

lemma trip_to (ht : Over R t) :
    Trip R.k.d.cap R.k.actual R.m (meet R q) t :=
  h.lap.travel ht

lemma track_walk (ht : Over R t) : AllOsc subp r (fun w => (track R t w).1) q :=
  h.osc.thenOsc (h.shot.walk ht)

lemma contact (ht : Over R t) (v : Hy Ends) :
    Ev ((track R t q).2 ⬝ᵥ (fderiv ℝ (track R t) q v).1 =
      (meet R q).2 ⬝ᵥ (fderiv ℝ (meet R) q v).1) := by
  filter_upwards [(h.trip_to ht).lives,h.meet_cd 1] with _ l d
  have k : fderiv ℝ (track R t) q v = phaseD (ray R.k.actual) R.m (meet R q) t
      (fderiv ℝ (meet R) q v) :=
    DFunLike.congr_fun ((phaseD_deriv l.cd1).comp q (f := meet R) (d.differentiableAt (by simp)).hasFDerivAt).fderiv v
  rw [k]
  exact l.taut_ray _

end Ticket

def offsetter (R : Hy Race) (T : Hy Tip) : Hy (Ends → V 3) :=
  fun q => place T r (track R (T.x 0) q).1

namespace Ticket

variable {T : Hy Tip} {f : Half} {a : Hy ℝ} (h : Ticket n R q)

lemma report_eq : Ev (report R T = (label T r) ∘ (offsetter R T)) :=
  r_pos.mono fun rp => funext fun _ => (label_place rp.ne' _).symm

include h

variable (p : Terminal n R T f a)
include p

lemma reach_off : Reach (offsetter R T q) := p.reach_port h.data_reach

lemma off : AllOsc subp 1 (offsetter R T) q :=
  (((h.track_walk p.over).sub (.const (sp T.x))).const_smul (.refl r⁻¹)).mono (by tune [])

lemma reporting : AllOsc subp 1 (report R T) q :=
  ((h.off p).thenOsc (p.register (h.reach_off p))).congr
    ((report_eq (R := R) (T := T)).mono fun e => .of_forall (congrFun e))

lemma calibrate (v : Hy Ends) (hv : Reach v) :
    r⁻¹ * ((meet R q).2 ⬝ᵥ (fderiv ℝ (meet R) q v).1) -
      a * R.L * (fderiv ℝ (report R T) q v).1 ≺[poly] 1 := by
  let w : Hy (V 3) := fderiv ℝ (offsetter R T) q v
  have c : Ev ((track R (T.x 0) q).2 ⬝ᵥ w =
      r⁻¹ * ((meet R q).2 ⬝ᵥ (fderiv ℝ (meet R) q v).1)) := by
    filter_upwards [h.track_cd p.over 1,h.contact p.over v] with _ d k
    have e : w = r⁻¹ • (fderiv ℝ (track R (T.x 0)) q v).1 :=
      DFunLike.congr_fun (((placeD (T := T) (r := r) _).comp q
        (d.differentiableAt (by simp)).hasFDerivAt.fst).fderiv) v
    rw [e,dotProduct_smul,k,smul_eq_mul]
  have d := p.register (h.reach_off p)
  have k : Ev ((fderiv ℝ (report R T) q v).1 =
      (fderiv ℝ (label T r) (offsetter R T q) w).1) := by
    filter_upwards [(d 1).cd, (h.off p 1).cd,report_eq (R := R) (T := T)] with _ i j e
    rw [e,fderiv_comp q (i.differentiableAt (by simp)) (j.differentiableAt (by simp))]
    rfl
  have l : (track R (T.x 0) q).2 ⬝ᵥ w -
      a * R.L * (fderiv ℝ (label T r) (offsetter R T q) w).1 ≺[poly] 1 :=
    p.measured_dot h.data_reach w (by unfold Reach w at *; vtempo [(h.off p).deriv_value,hv])
  exact strict_eq l (filter_all _ => by rw [¡c,¡k])

omit p

lemma result : AllOsc subp 1 (answer R) q :=
  (h.reporting h.right).fst

lemma residue (v : Hy Ends) (hv : Reach v) :
    fderiv ℝ (answer R) q v - R.gain * v.1.1 ≺[poly] 1 := by
  have s := strict_share (h.calibrate h.right v hv) (h.calibrate h.left v hv)
  have k : R.gain⁻¹ * R.L * (fderiv ℝ (answer R) q v - R.gain * v.1.1) ≺[poly] 1 := by
    apply strict_eq s
    filter_upwards [(h.reporting h.right 1).cd,h.row_eq,h.gain.1] with _ d e g
    have x : fderiv ℝ (answer R) q v = (fderiv ℝ (report R R.col) q v).1 :=
      DFunLike.congr_fun (d.differentiableAt (by simp)).hasFDerivAt.fst.fderiv v
    rw [x,e.fderiv_eq, fderiv_fst,ContinuousLinearMap.coe_fst']
    field_simp
  tune [k,h.gain,h.scale]

end Ticket

/-! ### Negligible residue jets -/

lemma reach_zero {E : Type} [NormedAddCommGroup E] : Reach (0 : Hy E) := by
  unfold Reach; simp; tune []

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {x y : Hy E}

lemma zero_low (h : ∀ z : Hy E, Reach z →
      Ev (DifferentiableAt ℝ f z) ∧
      ∀ v : Hy E, Reach v → ‖fderiv ℝ f z v‖ ≺[poly] 1)
    (hx : Reach x) (hy : Reach y) :
    ‖f x-f y‖ ≺[poly] 1 := by
  apply tiny_test
  intro A _ a
  have l : 1 + ‖x-y‖ ≐[poly] 1 := by unfold Reach at *; vgrow [hx,hy]
  exact (lip_seg (A := A/(1+‖x-y‖)) (β := subp) (fun z hz =>
    let j := h z (seg_norm hx hy hz)
    ⟨j.1,op_bound fun v hv => by tune [j.2 v (hv.mono subp_poly),l,a]⟩)).trans
      (by tune [])

lemma short_diff (h : ∀ z : Hy E, Reach z →
      AllOsc subp 1 f z ∧ ‖f z‖ ≺[poly] 1) (hy : Reach y)
    {A : Hy ℝ} (a : A ≐[poly] 1) (p : ‖x-y‖ ≲[subp] A) :
    ‖fderiv ℝ f y (x-y)‖ ≲[subp] A^2 := by
  have hx := hy.move (p.mono subp_poly |>.trans a.1)
  have i (z : Hy E) (hz : Ev (z ∈ segment ℝ x y)) :
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z - fderiv ℝ f y‖ ≲[subp] A := by
    have k : Ev (‖z-y‖ ≤ ‖x-y‖) := hz.mono fun h => by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact convex_closedBall y (dist x y) |>.segment_subset
        (Metric.mem_closedBall.mpr le_rfl) (Metric.mem_closedBall_self dist_nonneg) h
    have q := seg_norm hx hy hz
    exact ⟨((h z q).1 1).cd.mono (·.differentiableAt (by simp)),
      (lip_seg (fun _ w =>
         let j := (h _ (seg_norm q hy w)).1.fder.osc
         ⟨(j 1).cd.mono (·.differentiableAt (by simp)),j.deriv_value⟩)).trans
        (by tune [k,p])⟩
  vgrow! [rate_segment i,p,a,(h _ hx).2,(h _ hy).2,subp_poly]

lemma zero_deriv (h : ∀ z : Hy E, Reach z →
      AllOsc subp 1 f z ∧ ‖f z‖ ≺[poly] 1) (hy : Reach y) :
    ‖fderiv ℝ f y‖ ≺[poly] 1 := by
  apply tiny_test
  intro A aa a
  apply op_bound
  intro v hv
  have i := short_diff h hy a (x := y + A • v) (by simp only [add_sub_cancel_left]; vgrow [hv])
  simp only [add_sub_cancel_left,map_smul,norm_smul,Real.norm_eq_abs] at i
  ugrow [i,aa]

lemma zero_jet (h : ∀ z : Hy E, Reach z →
      AllOsc subp 1 f z ∧ ‖f z‖ ≺[poly] 1) (hy : Reach y) (j : ℕ) :
    jnorm j f y ≺[poly] 1 := by
  induction j generalizing F with
  | zero => simpa only [jnorm_zero] using (h y hy).2
  | succ j ih =>
    have k := ih (fun z hz => ⟨(h z hz).1.fder.osc,zero_deriv h hz⟩)
    simp only [jnorm_succ']
    rcases ev_or.mp (show Ev (‖f y‖ ≤ jnorm j (fderiv ℝ f) y ∨
        jnorm j (fderiv ℝ f) y ≤ ‖f y‖) from .of_forall (le_total ..)) with e|e
    · exact strict_eq k (e.mono (max_eq_right ·))
    · exact strict_eq (h y hy).2 (e.mono (max_eq_left ·))

end

def scrap (R : Hy Race) : Hy (Ends → ℝ) :=
  fun w => answer R w - answer R 0 - R.gain * w.1.1

namespace Ticket

variable (h : Ticket n R q)
include h

lemma scrap_osc : AllOsc subp 1 (scrap R) q :=
  (h.result.sub (.const _)).sub
    ((AllOsc.id.fst.fst.const_smul (h.gain.2.1.mono mac_subp)).mono (by tune []))

lemma scrap_rate (v : Hy Ends) (hv : Reach v) :
    ‖fderiv ℝ (scrap R) q v‖ ≺[poly] 1 := by
  have k : Ev (fderiv ℝ (scrap R) q v = fderiv ℝ (answer R) q v - R.gain * v.1.1) :=
    (h.result 1).cd.mono fun i => DFunLike.congr_fun
      ((((i.differentiableAt (by simp)).hasFDerivAt.sub_const (answer R 0)).sub
        ((hasFDerivAt_id (𝕜 := ℝ) (q : Ends)).fst.fst.const_smul R.gain)).fderiv) v
  simp only [Real.norm_eq_abs]
  ugrow [k,h.residue v hv]

lemma tiny : ‖scrap R q‖ ≺[poly] 1 := by
  have k := zero_low (f := scrap R) (fun _ p =>
    let i : Ticket _ _ _ := ⟨h.toRacer,p⟩
    ⟨(i.scrap_osc 1).cd.mono (·.differentiableAt (by simp)),i.scrap_rate⟩) h.reach reach_zero
  simpa [scrap] using k

lemma jet (j : ℕ) : Ev (jnorm j (scrap R) q ≤ b ^ 1000000) := by
  have k := zero_jet (fun _ p =>
    let i : Ticket _ _ _ := ⟨h.toRacer,p⟩
    ⟨i.scrap_osc,i.tiny⟩) h.reach j
  tune [k]

end Ticket

lemma Race.offset_joint (R : Race) (r : ℝ) :
    R.offset R.k.model r =
      (R.colL (place R.col r (R.path R.t).1)).1 - R.gain * (R.joint r).1.1 := by
  have e : R.path R.s = R.e := ray_self ..
  simp only [place,joint,read,rowL,colL,Leg.offset,e,map_smul,Prod.smul_fst,rule_eq,
    path,smul_eq_mul,div_eq_mul_inv]
  ring

namespace Racer

variable (g : Racer n R)
include g

lemma baseline : Ticket n R (R.joint r) := ⟨g,g.joint⟩

lemma newlag :
    ‖(track R R.t (R.joint r)).1 - (R.path R.t).1‖ ≲[subp] latency := by
  have i := lip_seg (f := R.lag (finalShow R) r) (x := R.joint r) (y := R.ticket r (R.joint r))
    (fun _ h =>
      let k := (g.final.shoot (seg_norm g.joint g.baseline.data_reach h)).walk stop_right
      ⟨(k 1).cd.mono (·.differentiableAt (by simp)),k.deriv_value⟩)
  exact (i.vsymm.trans (show _ ≲[subp] latency by
      have k : ‖R.joint r - R.ticket r (R.joint r)‖ ≲[subp] Real.sqrt b :=
        g.baseline.error.val
      unfold latency; tune [k])).vtrans g.lag

lemma stamp :
    ‖report R R.col (R.joint r) - R.colL (place R.col r (R.path R.t).1)‖ ≲[subp]
      (b^(1.1:ℝ))⁻¹ := by
  let y : Hy (V 3) := offsetter R R.col (R.joint r)
  let x : Hy (V 3) := place R.col r (R.path R.t).1
  have k : ‖label R.col r y - R.colL y‖ ≲[subp] (b^(1.1:ℝ))⁻¹ :=
    (g.right.label_error (g.baseline.reach_off g.right)).val.trans (by tune [])
  refine (k.vleft (Ticket.report_eq.mono (congrFun · (R.joint r)))).vtrans ?_
  have i : Ev (R.colL y - R.colL x =
      R.colL (r⁻¹ • ((track R R.t (R.joint r)).1 - (R.path R.t).1))) :=
    .of_forall (by
      intro
      rw [← map_sub]
      unfold y x offsetter place
      rw [← smul_sub,sub_sub_sub_cancel_right]; rfl)
  have l := g.newlag
  unfold latency at l
  have d : ‖R.colL‖ ≲[mac] 1 := g.right.marking.norm
  change ‖R.colL y - R.colL x‖ ≲[subp] _
  vtempo [d,i,l]

lemma delay : Ev (|answer R 0 - R.offset R.k.model r| ≤ 1/b^2) := by
  let j : Hy ℝ := answer R (R.joint r) - (R.colL (place R.col r (R.path R.t).1)).1
  have k : ‖j‖ ≲[subp] (b^(1.1:ℝ))⁻¹ := g.stamp.vfst
  have e : Ev (answer R 0 - R.offset R.k.model r = j - scrap R (R.joint r)) :=
    .of_forall (by intro; rw [Race.offset_joint]; unfold j scrap; ring)
  have t := g.baseline.tiny
  simp only [Real.norm_eq_abs] at k t
  tune [e,k,t]

end Racer

end

/-!
# Capsize — Completing the strong leg analysis
-/

section

open SmoothBranching.Hb (Ends)

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout

set_option linter.unusedSectionVars false

variable {n : ℕ} {R : Hy Race} {P : Hy Show}

def manifest (R : Hy Race) : Hy (Ends → Hb.Phase) :=
  fun q => R.row.cut.chart (track R R.s q)

abbrev boarding (R : Hy Race) : Hy (Ends → Hb.Phase) :=
  Hb.launch (answer R)

abbrev deck (R : Hy Race) : Hy (Ends → Phase) :=
  fun q => R.row.cut.ofChart (boarding R q)

abbrev state (R : Hy Race) : Hy (ℝ → Ends → Phase) :=
  R.state R.k.actual (answer R)

abbrev Race.jetty (R : Race) :=
  Cut.flight R.k.actual R.s R.t R.row.cut R.col.cut

namespace Ticket

variable {q : Hy Ends} (h : Ticket n R q) {u : Hy ℝ}
include h

lemma link_track (hu : Over R u) :
    Ev (ray R.k.actual R.s (track R R.s q) u = track R u q) :=
  (h.trip_to stop_left).comp (h.trip_to hu).toTrail

lemma pass : Ev (Through R.k.actual X R.s (track R R.s q) R.t) :=
  filter_all _ => (¡((h.trip_to stop_left).through)).changeStart ¡((h.trip_to stop_right).through)

lemma valid : Ev (R.row.cut.Valid (track R R.s q)) :=
  h.left.valid h.data_reach

lemma flies : Ev (Cut.Flies R.k.actual R.s R.t R.row.cut R.col.cut (manifest R q)) :=
  filter_all _ => (¡(h.valid)).flies_iff.mpr ⟨(¡(h.pass)).lives, by
    rw [¡(h.link_track stop_right)]
    exact ¡(h.right.valid h.data_reach)⟩

lemma jetty : Ev ((R.jetty (manifest R q)).1 = (answer R q,q.2)) := by
  filter_upwards [h.valid,h.link_track stop_right,h.data] with _ v l d
  unfold Race.jetty manifest
  rw [v.flight_eq,l]
  exact Prod.ext rfl d.2

lemma boarding_spec :
    Ev (Hb.LegAt R.jetty (answer R) q ∧ boarding R q = manifest R q) := by
  have first : Ev (∀ᶠ z in 𝓝 q, (manifest R z).1 = z.1) := h.row_eq
  have second : Ev (∀ᶠ z in 𝓝 q, (R.jetty (manifest R z)).1 = (answer R z,z.2)) :=
    h.germ fun _ k => k.jetty
  have hc : Ev (∀ᶠ z in 𝓝 q, Hb.ContactAt R.jetty (manifest R z)) :=
    h.germ fun _ k => k.flies.mono (·.contactAt)
  have cd : Ev (ContDiffAt ℝ 1 (manifest R) q) := by
    filter_upwards [h.track_cd stop_left 1,h.valid] with _ d v
    exact v.cd_chart.comp q d
  filter_upwards [first,second,hc,cd,h.flies] with _ a b c d f
  have k := Hb.legAt_of_section d f.cd1 c a b
  exact ⟨k.1,k.2.eq_of_nhds⟩

lemma carries : Ev (Cut.Flies R.k.actual R.s R.t R.row.cut R.col.cut (boarding R q)) :=
  filter_all _ => by rw [(¡(h.boarding_spec)).2]; exact ¡(h.flies)

lemma aboard : Ev (∃ c > 0, deck R q = rescale c (track R R.s q)) :=
  filter_all _ => by
    unfold deck
    rw [(¡(h.boarding_spec)).2]
    exact ⟨_,inv_pos.mpr (¡(h.valid)).pos,(¡(h.valid)).ofChart⟩

lemma through : Ev (Through R.k.actual X R.s (deck R q) R.t) := by
  filter_upwards [h.pass,h.aboard] with _ p ⟨c,cp,e⟩
  rw [e,through_rescale cp]
  exact p

lemma state_eq (hu : Over R u) :
    Ev (state R u q = normed (track R u q)) := by
  filter_upwards [h.aboard,h.link_track hu] with _ ⟨c,cp,e⟩ l
  change pRay _ _ (deck ..) _ = _
  rw [e,pRay_rescale cp,pRay,l]

lemma lip (hu : Over R u) :
    ‖state R u q - normed (R.path u)‖ ≲[mac] ‖track R u q - R.path u‖ := by
  have k : ‖track R u q - R.path u‖ ≺[mac] 1 := by
    have j : ‖track R u q - R.path u‖ ≲[subp] b^(0.4:ℝ) := h.lap.close hu
    tune [j]
  exact ((h.trip.mark hu).resetLip k true).vleft (h.state_eq hu)

lemma position (hu : Over R u) :
    Ev (dist (state R u q).1 (R.path u).1 ≤ b ^ 1000000) := by
  have k : ‖(state R u q).1 - (R.path u).1‖ ≺[poly] 1 :=
    (h.shot.position hu).vleft ((h.state_eq hu).mono (congrArg Prod.fst))
  simp only [dist_eq_norm]
  tune [k]

lemma near (hu : Over R u) :
    Ev (dist (state R u q) (normed (R.path u)) ≤ b^(0.1:ℝ)) := by
  simp only [dist_eq_norm]
  tune [((h.lip hu).mono mac_subp).trans (h.lap.close hu)]

lemma close (hu : Ev (u ∈ R.middle R.B ∨ (u = R.s ∧ R.row.site = none) ∨
    (u = R.t ∧ R.col.site = none))) :
    Ev (dist (state R u q) (normed (R.path u)) ≤ b^1000000) := by
  have k : Over R u ∧ Distant R u := by
    rcases ev_or.mp hu with i|j
    · exact ⟨(h.interior i).over,(h.interior i).distant⟩
    rcases ev_or.mp j with i|i
    · have e : Ev (R.d = -(u-R.t)) := i.left.mono fun eq => by rw [eq,neg_sub]; rfl
      exact ⟨i.left.mono (fun e => by dsimp only; rw [e]; exact left_mem_uIcc),
        .inl i.right,.inr (by ugrow [e])⟩
    · have e : Ev (R.d = u-R.s) := i.left.mono fun eq => by rw [eq]; rfl
      exact ⟨i.left.mono (fun e => by dsimp only; rw [e]; exact right_mem_uIcc),
        .inr (by ugrow [e]),.inl i.right⟩
  have a : ‖track R u q - R.path u‖ ≺[poly] 1 := h.shot.away k.1 k.2
  simp only [dist_eq_norm]
  tune [h.lip k.1,a]

end Ticket

/-! ### Uniqueness by recutting at an interior point -/

lemma swing {G : Met} {s t u m : ℝ} {e : Phase} (l : Lives G s e t)
    (hu : u ∈ uIcc s t) (hm : m ∈ uIcc s t) {d : ℝ} (hd : 0 < d) :
    ∃ c > 0, ∀ z ∈ uIcc s t,
      ray G m (ray G u (rescale d (pRay G s e u)) m) z = rescale c (ray G s e z) := by
  obtain ⟨a,ha,w⟩ := exists_rescale (ray G s e u)
  refine ⟨d*a,mul_pos hd ha,fun z hz => ?_⟩
  rw [pRay,w,← rescale_mul,ray_rescale (mul_pos hd ha),ray_rescale (mul_pos hd ha),
    (l.sub hu).comp (l.sub hm),(l.sub hm).comp (l.sub hz)]

lemma raised {w z : Hy Phase} (s : Solid z.2) {A : Hy ℝ}
    (h : Ev (dist w (normed z) ≤ A)) :
    ‖rescale (rad z.2) w-z‖ ≲[mac] A := by
  simp only [dist_eq_norm] at h
  have a : ‖w-normed z‖ ≲[mac] A := by ugrow [h]
  apply Budget.Bound.vright _ (.of_forall (rescale_normed z))
  apply Budget.Bound.vpair
  · exact a.vfst
  simp only [rescale_snd,← smul_sub]
  vgrow [a.vsnd,s.radius]

namespace Ticket

variable {q : Hy Ends} (h : Ticket n R q) {u : Hy ℝ}
include h

lemma unique {e : Hy Phase} (l : Ev (Lives R.k.actual R.s e R.t))
    (w : Ev (R.row.cut.coord e.1 = q.1))
    (x : Ev ((R.col.cut.coord (ray R.k.actual R.s e R.t).1).2 = q.2))
    (i : Inside R u)
    (p : Ev (dist (pRay R.k.actual R.s e u) (normed (R.path u)) ≤ b^10000)) :
    Ev (normed e = normed (deck R q)) := by
  let y : Hy Phase := ray R.k.actual u
    (rescale (rad (R.path u).2) (pRay R.k.actual R.s e u)) R.m
  have s : Solid (R.path u).2 := h.trip.solid i.over
  have k : ‖y-R.z‖ ≲[mac] b^3000 :=
    (h.final.transfer i (raised s p) h.midpoint).trans (by tune [])
  have v : Ev (∃ c > 0, ray R.k.actual R.m y R.s = rescale c e ∧
      ray R.k.actual R.m y R.t = rescale c (ray R.k.actual R.s e R.t)) := by
    filter_upwards [l,i.over,h.midpoint.over,s.nz] with _ l a b m
    obtain ⟨c,cp,g⟩ := swing l a b (rad_pos_iff.mpr m)
    have q := g R.s left_mem_uIcc
    rw [ray_self] at q
    exact ⟨c,cp,q,g _ right_mem_uIcc⟩
  have rute : Ev (R.Route R.k.actual r (R.ticket r q) y) := by
    filter_upwards [v,w,x,h.toRacer.read_iff] with _ ⟨c,_,a,b⟩ f g j
    apply (j _ _).mpr
    rw [Race.data,a,b]
    exact Prod.ext f g
  have link : Ev (normed (ray R.k.actual R.m y R.s) = normed (track R R.s q)) :=
    (h.shot.project k rute).mono (· R.s)
  filter_upwards [link,v,h.aboard] with _ z ⟨c,cp,a,_⟩ ⟨d,dp,e⟩
  rw [e,normed_rescale dp,← z,a,normed_rescale cp]

/-! ### Observation of linearized states -/

lemma sail (hu : Over R u) :
    Ev (state R u =ᶠ[𝓝 q] (R.screen (finalShow R) u) ∘ (input R)) :=
  h.germ fun _ i => filter_all _ => (¡(i.state_eq hu)).trans (¡(i.lap.watch hu)).symm

end Ticket

abbrev load (R : Hy Race) : Hy (Ends → Ends → Phase) :=
  fun q w => r⁻¹ • fderiv ℝ (input R) q w

abbrev shift (R : Hy Race) : Hy (ℝ → Ends → Ends → Phase) :=
  fun u q w => r⁻¹ • fderiv ℝ (state R u) q w

namespace Ticket

variable {q : Hy Ends} (h : Ticket n R q) {u : Hy ℝ}
include h

lemma view (hu : Over R u) (w : Hy Ends) :
    Ev (shift R u q w = fderiv ℝ (R.screen (finalShow R) u) (input R q) (load R q w)) := by
  filter_upwards [h.sail hu,h.lap.screen_cd hu 1,(h.wind 1).cd] with _ e d f
  unfold shift load
  rw [e.fderiv_eq,fderiv_comp q (d.differentiableAt (by simp))
    (f.differentiableAt (by simp)),map_smul]
  rfl

lemma rate (w : Hy Ends) :
    Ev (fderiv ℝ (R.shoot (finalShow R)) (input R q) (load R q w) =
      (fderiv ℝ (R.ticket r) q w,0)) := by
  have k : Ev (R.shoot (finalShow R) ∘ input R =ᶠ[𝓝 q] fun z => (r • R.ticket r z,0)) :=
    h.germ fun _ i => i.shot.hit
  filter_upwards [k,h.lap.diffShot,(h.wind 1).cd,(h.osc 1).cd,r_pos] with _ e d j t p
  have a : fderiv ℝ (R.shoot (finalShow R)) (input R q) (fderiv ℝ (input R) q w) =
      (r • fderiv ℝ (R.ticket r) q w,0) :=
    DFunLike.congr_fun ((fderiv_comp q d (j.differentiableAt (by simp))).symm.trans
      (e.fderiv_eq.trans (((t.differentiableAt (by simp)).hasFDerivAt.const_smul r).prodMk
        (hasFDerivAt_const ..)).fderiv)) w
  simp [load,a,inv_smul_smul₀ p.ne']

lemma bound (w : Hy Ends) : ‖load R q w‖ ≲[subp] ‖w‖ := by
  unfold load; vtempo [h.wind.deriv_value]

lemma error_load {w : Hy Ends} {y : Hy Phase} (p : Ev (R.dial y = (w,0))) :
    ‖load R q w-y‖ ≲[subp] b^(0.4:ℝ)*‖w‖ := by
  have e : Ev (R.dial (load R q w-y) =
      ((fderiv ℝ (R.ticket r) q - ContinuousLinearMap.id ℝ Ends) w,(0 : ℝ)) -
        (fderiv ℝ (R.shoot (finalShow R)) (input R q) - R.dial) (load R q w)) := by
    filter_upwards [p,h.rate w] with _ i j
    rw [map_sub,i,sub_apply,sub_apply,
      ContinuousLinearMap.id_apply,j]
    have l (p q : Ends) : ((p-q,0) : Data) = (p,0) - (q,0) :=
      Prod.ext rfl (sub_self 0).symm
    rw [l]; abel
  exact (measured (unit_raise h.unit mac_subp) _).trans
    (by vtempo [e,h.lap.rate,h.bound w,h.speed])

lemma diff (hu : Over R u) (v : Hy Phase) :
    Ev (let w := R.entrance v
        let dz := shift R u q w
        let dz₀ := R.view u v
        dist dz.1 dz₀.1 ≤ b^(0.1:ℝ)*‖w‖ ∧
          (u ∈ R.middle R.B → dz.1 = 0 → R.d * dist dz.2 dz₀.2 ≤ b^(0.1:ℝ)*‖w‖)) := by
  let w : Hy Ends := R.entrance v
  obtain ⟨y,hy,view,_⟩ := h.seat_for v 0
  have e := h.error_load hy
  let z : Hy Phase := load R q w
  change ‖z-y‖ ≲[subp] b^(0.4:ℝ)*‖w‖ at e
  obtain ⟨a,c⟩ := h.toRacer.array hu (z-y)
  simp only [map_sub,Prod.fst_sub,Prod.snd_sub] at a c
  obtain ⟨d,f⟩ := h.lap.array hu z
  have g : ‖z‖ ≲[subp] ‖w‖ := h.bound w
  have link := h.view hu w
  simp only [dist_eq_norm]
  apply Ev.and
  · have k : ‖(shift R u q w).1 - (R.view u v).1‖ ≲[subp] b^(0.4:ℝ)*‖w‖ :=
      ((d.trans (by tune [g])).vleft (link.mono (congrArg Prod.fst))).vtrans
        (((a.mono mac_subp).trans e).vright ((view u hu).mono (congrArg Prod.fst)))
    unfold w at k
    tune [k]
  · apply ev_imp.mpr; intro m
    apply ev_imp.mpr; intro n
    have s := f (h.interior m).distant
      (filter_all _ => (congrArg Prod.fst (¡link).symm).trans ¡n)
    have k : ‖(shift R u q w).2 - (R.view u v).2‖ ≲[subp] b^(0.4:ℝ)*‖w‖/R.d :=
      ((s.trans (by tune [g])).vleft (link.mono (congrArg Prod.snd))).vtrans
        (((c.mono mac_subp).trans (by tune [e])).vright ((view u hu).mono (congrArg Prod.snd)))
    unfold w at k
    tune [k]

/-! ### Conclusion -/

lemma solAt (J : ℕ) :
    Ev (R.SolAt J R.B b r R.k.model R.k.actual (answer R) q) := by
  have pos : Ev (∀ u ∈ Icc R.s R.t, dist (state R u q).1 (R.path u).1 ≤ b^1000000) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun i => h.position (h.over_iff.mpr i)
  have near : Ev (∀ u ∈ Icc R.s R.t,
      dist (state R u q) (normed (R.path u)) ≤ b^(0.1:ℝ)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun i => h.near (h.over_iff.mpr i)
  have close : Ev (∀ u, u ∈ R.middle R.B ∨ (u = R.s ∧ R.row.site = none) ∨
      (u = R.t ∧ R.col.site = none) →
      dist (state R u q) (normed (R.path u)) ≤ b^1000000) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.close
  have diff : Ev (∀ u ∈ Icc R.s R.t, ∀ v,
      let w := R.entrance v
      let dz := shift R u q w
      let dz₀ := R.view u v
      dist dz.1 dz₀.1 ≤ b^(0.1:ℝ)*‖w‖ ∧
        (u ∈ R.middle R.B → dz.1 = 0 → R.d * dist dz.2 dz₀.2 ≤ b^(0.1:ℝ)*‖w‖)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun i => ev_forall.mpr (h.diff (h.over_iff.mpr i))
  have unique : Ev (∀ e, Lives R.k.actual R.s e R.t →
      R.row.cut.coord e.1 = q.1 →
      (R.col.cut.coord (ray R.k.actual R.s e R.t).1).2 = q.2 →
      ∀ u ∈ R.middle R.B, dist (pRay R.k.actual R.s e u) (normed (R.path u)) ≤ b^10000 →
        normed e = normed (deck R q)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun l => ev_imp.mpr fun w => ev_imp.mpr fun x =>
      ev_forall.mpr fun _ => ev_imp.mpr fun m => ev_imp.mpr (h.unique l w x (h.interior m))
  exact filter_all _ =>
    ⟨(¡(h.boarding_spec)).1,¡(h.carries),¡(h.through),¡((h.result J).cd),
      ¡(h.jet J),¡pos,¡near,¡close,¡diff,¡unique⟩

end Ticket

lemma Racer.sol (g : Racer n R) (J : ℕ) :
    Ev (R.Sol J R.B b r R.k.model R.k.actual (answer R)) := by
  have all : Ev (∀ q, ‖q‖ < 1/b^100000000 →
      R.SolAt J R.B b r R.k.model R.k.actual (answer R) q) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun k => Ticket.solAt ⟨g,by unfold Reach; tune [k]⟩ J
  exact filter_all _ => ⟨¡(g.delay),¡all⟩

theorem Basis.full [CurvatureAPI] {s : Hy Stock} (h : Basis n s) {B : Hy ℝ}
    (w : Width B) (J : ℕ) :
    Ev (Power J n B b r s.d (s.G+s.p) (s.F+s.p) s.H) :=
  h.power w J fun l p =>
    let g : Racer n ⟨l,s,B⟩ := ⟨h,w,p⟩
    (g.sol J).mono fun k => ⟨_,k⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong
