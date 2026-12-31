module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Bow

/-!
# Full flight: stability and fixed aperture

The last ingredient for the reel flight: a trial path with small
kicks which remains nearby must track accurately. As for the partial
flight, we consider first the data read at a pair of seams; these
determine the recovered data at the cuts (and conversely).
Then we move all results from halos to patches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
open scoped Quick
open Bichar
open CPU.Pass
open scoped Matrix

namespace Join
open scoped Ultra.Grow

variable [Scale] [Rig] [Room] [Span] (h : Join)

/-! ## Stability -/

section

variable [CellAPI] [Cabin] {w : Hy Aim} (e : w ≈₀ 0) {f : Hy Track} {v a : Hy ℝ}
include e

lemma stability (m : Train h.p.i (h.bow.l w) (h.bow.r w) a f)
    (hv : v ≈₀ 0)
    (near : ∀ t : Hy ℝ, Ev (t ∈ h.bow.times w) →
      f.dir t ≈₀ normed (h.bow.path w t))
    (l : Gap (loss a) (f (h.bow.l w)).1 (h.bow.inPos w v))
    (u : Gap (loss a) (h.bow.cot w v (f (h.bow.l w)).2 0) 1)
    (g : Gap (loss a) (f (h.bow.r w)).1 (h.bow.outPos w)) :
    Gap (loss a) v (h.bow.u w) ∧
      ∀ t : Hy ℝ, Ev (t ∈ h.bow.times w) → Gap (loss a) (f t) (h.bow.path w t) := by
  have k := h.launch e
  have y := (h.journey e).ride m.tiny
  obtain ⟨r,c⟩ := m.halo k fun i hi =>
    (near _ (m.strip.mem hi.stop)).via (y.sample hi)
  let x : Hy (ℕ → BP) := samples h.p.i f
  let s : Hy Stage := ((w.1 0,w.2 0), (x 0).1, (x n).2)
  have launch : s ≈₀ h.anchor :=
    (Gap.refl.pair (((c 0 .zero).fst.via k.left).pair
      ((c n .last).snd.via k.right))).trans (h.mark_plot.halo e)
  have q := h.berth.launch launch.snd
  have shadow {i : Hy ℕ} (hi : Ix i) : Gap (loss a) (x i) (X i s.2) :=
    r.shadow q .refl hi
  have p₀ := (Gap.refl.pair (c _ .zero)).trans (h.here e)
  have p₁ := (Gap.refl.pair (c _ .last)).trans (h.there e)
  have read := h.p.reading p₀ (r.beat (m.strip.first first_stop)) (.of_forall rfl)
    (r.seat first_stop)
  have end_read := h.q.reading p₁ (r.beat (m.strip.last h.grid.last)) (.of_forall rfl)
    (r.seat h.grid.last)
  have z := hv.tx0 e.fst.sp
  have q₀ := e.fst.head.pair (h.berth.entry.plot.halo launch.snd)
  have q₁ := e.snd.head.pair (h.exit_model.plot.halo launch.snd)
  have left : Gap (loss a) (tx v (sp w.1)) (h.L s) :=
    (read.matchZ z l).symm.trans (h.p.Z_plot.gap p₀ q₀ (.pair .refl (shadow .zero)))
  have right : Gap (loss a) (sp w.2) (h.R s) :=
    (end_read.matchZ e.snd.sp g).symm.trans (h.q.Z_plot.gap p₁ q₁ (.pair .refl (shadow .last)))
  have aim : Gap (loss a) (showAt w) (h.mix s) := by
    have a := (Gap.self (w.1 0)).tx left.sp
    simp only [sp_tx,tx_sp] at a
    exact (a.pair .refl).pair right
  have exactHalo := h.mark_plot.halo e
  have solve := h.chart.reflect launch exactHalo ((Gap.eq (h.hit e)).trans aim).symm
  have label := (left.trans (h.left.plot.gap launch exactHalo solve)).head
  simp only [tx_zero] at label
  have entry := r.shadow k solve.snd (.zero)
  have src := (read.phase z l u).trans (h.p.K_plot.gap p₀ (h.here e) (.pair .refl entry))
  have start : Ev (h.bow.path w (h.bow.l w) = h.bow.start w) :=
    .of_forall (ray_self ..)
  exact ⟨label, fun _ t => r.gap y (solve.snd.trans (Gap.eq k.send_start).symm)
    ((h.bright e).halo (.eq start)) (src.trans (Gap.eq start).symm) t⟩

end

/-! ## Patch

With halos we had stability for a very small kick budget (smaller
than any inverse polynomial of the number of periods), with a
polynomial loss. Both bounds can be internalized by overspill.
This explains the auxiliary finite kick scale in the middle of the
proof; the public claims are with subpower losses.
-/

def unitFade : Hy ℝ := hh ^ (Param.t * r.rate)
def accuracy : Hy ℝ := hh ^ (1 + overshoot)
def multiplier : Hy (ℝ → ℝ) := fun k => Real.exp (logn*k)

/-- Two-sided comparison factor. -/
def factor (k x y : ℝ) : Prop := |x| ≤ k * |y| ∧ |y| ≤ k * |x|

def fee : Hy (Aim → Track → ℝ → ℝ) := fun w f v =>
  ‖(f (h.bow.l w)).1 - h.bow.inPos w v‖ +
  |h.bow.cot w v (f (h.bow.l w)).2 0 - 1| +
  ‖(f (h.bow.r w)).1 - h.bow.outPos w‖

/-- Test constraints. -/
structure Test [UIdx] (k : ℝ) (w : Aim) (a : ℝ) (f : Track) (v : ℝ) : Prop where
  ok : ∀ t ∈ h.bow.times w, f.Ok t
  near : ∀ t ∈ h.bow.times w, h.bow.rayGap w f t ≤ k⁻¹
  source : |v - h.bow.u w| ≤ k⁻¹
  small : |a| ≤ (multiplier k)⁻¹
  cost : h.fee w f v ≤ |a|
  kick : ∀ s ∈ h.bow.times w, ∀ t ∈ h.bow.times w, |t-s| ≤ k → |f.err r.clamp s t| ≤ |a|

def steady [UIdx] (k : ℝ) (w : Aim) : Prop :=
  ∀ a f v, h.Test k w a f v →
    |v - h.bow.u w| ≤ multiplier k * |a| ∧
    ∀ t ∈ h.bow.times w, ‖f t - h.bow.path w t‖ ≤ multiplier k * |a|

def laws [UIdx] (k : ℝ) (w : Aim) : Prop :=
  Through h.bow.g core (h.bow.l w) (h.bow.start w) (h.bow.r w) ∧
  ((h.bow.start w).1 = h.bow.inPos w (h.bow.u w) ∧
   h.bow.cot w (h.bow.u w) (h.bow.start w).2 0 = 1 ∧
   (h.bow.finish w).1 = h.bow.outPos w) ∧
  (DifferentiableAt ℝ h.bow.start w ∧ DifferentiableAt ℝ h.bow.u w) ∧
  (|h.labelErr w| ≤ accuracy ∧ ‖h.leftErr w‖ ≤ accuracy ∧ ‖h.rightErr w‖ ≤ accuracy) ∧
  factor k (h.bow.jac w) (unitFade^2) ∧
  (∀ t ∈ h.bow.times w, factor (multiplier k) ‖(h.bow.path w t).2‖ 1) ∧
  h.steady k w

variable {w : Hy Aim} {k : Hy ℝ}

section
omit [Scale] [Rig] [Room]

lemma mpos : Ev (0 < multiplier k) := .of_forall (Real.exp_pos _)
lemma mcost (hk : Clear k) : multiplier k ≲[poly] 1 :=
  exp_below (by ugrow [hk.unit])

lemma mbig (kp : Ev (0 < k)) (hk : 1 ≺[Y] k) : 1 ≺[poly] multiplier k := by
  refine long.strict_poly_iff.mpr fun d hd => ?_
  have g : Ev (d < k) := by ugrow [kp,hk,hd.level_bound]
  filter_upwards [g,long.pos,logn_pos,mpos (k := k)] with _ g p l m
  rw [abs_one,mul_one,Real.rpow_def_of_pos p,abs_of_pos m]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left g l)

omit [Span]
variable {b : Budget} {x y : Hy ℝ}

lemma scaled (kp : Ev (0 < k)) (hk : 1 ≺[b] k) (t : x ≲[b] y) :
    Ev (|x| ≤ k * |y|) := by ugrow [kp,hk,t]

lemma factor_high (kp : Ev (0 < k)) (hk : 1 ≺[b] k) (t : x ≐[b] y) : Ev (factor k x y) :=
  (scaled kp hk t.1).and (scaled kp hk t.2)

lemma factor_use (hk : k ≲[b] 1) (t : Ev (factor k x y)) : x ≐[b] y := by
  unfold factor at t
  ugrow [hk,t.left,t.right]

end

section
open scoped FilterAll
variable [CellAPI] [Cabin]
variable (kp : Ev (0 < k)) (hk : 1 ≺[Y] k) (e : w ≈₀ 0)
include kp hk e

lemma halo_steady : Ev (h.steady k w) := by
  unfold steady
  rw [ev_forall]; intro a
  rw [ev_forall]; intro f
  rw [ev_forall]; intro v
  rw [ev_imp]; intro t
  have m := mbig kp hk
  have runs : Train h.p.i (h.bow.l w) (h.bow.r w) a f := by
    refine ⟨h.strip e, (h.strip e).le.and (t.mono Test.ok), by ugrow [m,t.mono Test.small], ?_⟩
    unfold rolls
    rw [ev_forall]; intro s
    rw [ev_forall]; intro u
    rw [ev_imp]; intro adj
    have d : u - s ≲[Y] 1 := (h.strip e).short adj
    have b : Ev (|u-s| ≤ k) := by ugrow [kp,hk,d]
    exact filter_all _ => (¡t).kick _ (¡adj).1 _ (¡adj).2.1 ¡b
  have hv : v ≈₀ 0 := by
    refine Gap.trans ?_ (h.label_plot.halo e)
    change ‖_‖ ≺[Y] _
    ugrow [hk,t.mono Test.source]
  have near (u : Hy ℝ) (j : Ev (u ∈ h.bow.times w)) :
      f.dir u ≈₀ normed (h.bow.path w u) := by
    have b : Ev (‖f.dir u - normed (h.bow.path w u)‖ ≤ k⁻¹) :=
      filter_all _ => (¡t).near _ ¡j
    change ‖_‖ ≺[Y] _
    ugrow [hk,b]
  have cost := t.mono Test.cost
  unfold fee at cost
  obtain ⟨g,q⟩ := h.stability e runs hv near (by change _ ≲[poly] _; ugrow [cost])
    (by change _ ≲[poly] _; ugrow [cost]) (by change _ ≲[poly] _; ugrow [cost])
  refine ev_and.mpr ⟨scaled mpos m (by ugrow [g.bound]), ?_⟩
  rw [ev_forall]; intro u; rw [ev_imp]; intro hu
  exact (scaled mpos m (q u hu).bound).mono fun t => by rwa [abs_norm] at t

lemma halo_laws : Ev (h.laws k w) := by
  have p : Ev (0 < accuracy) := raw.ok.rpow_pos _
  have absorb {z : Hy ℝ} (hz : z ≲[poly] S) : Ev (z ≤ accuracy) := by
    have a : S ≺[sub] accuracy := h.duration.S_size
    ugrow [p,a,hz.mono h.duration.timed.pay]
  unfold laws
  have j := h.journey e
  refine j.through.and (((h.atLeft e).and ((h.unit e).and (h.atRight e))).and ?_)
  refine ((h.start_plot.dif e).and (h.label_plot.dif e)).and ?_
  refine ((absorb ((h.label_err.jet e).val)).and
    ((absorb (h.left_err.jet e).val).and (absorb (h.right_jet e).val))).and ?_
  refine (factor_high kp hk (h.jac e)).and (ev_and.mpr ⟨?_,h.halo_steady kp hk e⟩)
  rw [ev_forall]; intro t; rw [ev_imp]; intro ht
  exact factor_high mpos (mbig kp hk) (j.freq (h.bright e) ht)
end

lemma stable (hk : Clear k) (q : Ev (h.steady k w)) :
    Stability h.bow w k⁻¹ true := by
  intro ε f0 v s tube
  let f : Hy Track := f0
  obtain ⟨C,c,cp,b⟩ := sub.uniform
    (fun z : ℝ × ℝ => z.1 ∈ h.bow.times w ∧ z.2 ∈ h.bow.times w ∧ |z.2-z.1| ≤ k)
    (fun z => f.err r.clamp z.1 z.2) (fun _ => ε)
    (fun z t => by
      simpa only [Track.err,phaseErr,norm_sub_rev] using!
        s.kick _ _ t.left t.right.left (by ugrow [t.right.right,hk.unit]))
  let a : Hy ℝ := |h.fee w f v| + C * |ε|
  have cost : a ≲[sub] ε := by
    have j : h.fee w f v ≲[sub] ε := by
      unfold fee f
      ugrow [s.atLeft,s.unit,s.atRight]
    unfold a
    ugrow [j,c]
  have m := (mcost hk).mono h.duration.timed.pay
  have small : Ev (|a| ≤ (multiplier k)⁻¹) := by ugrow [cost,m,mpos (k := k),s.tiny]
  have t : Ev (h.Test k w a f v) := by
    filter_upwards [s.through,tube rfl,s.label,small,cp,b] with _ ok nr lab sm pos b
    refine ⟨fun x hx => ⟨(ok x hx).2,(ok x hx).1⟩,nr,lab,sm,
      (le_abs_self _).trans ((le_add_of_nonneg_right (mul_nonneg pos.le (abs_nonneg ε))).trans
        (le_abs_self _)),?_⟩
    exact fun x hx y hy e => (b (x,y) ⟨hx,hy,e⟩).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _))
  unfold steady at q
  have u := (ev_forall.mp (ev_forall.mp (ev_forall.mp q a) f) v)
  obtain ⟨l,r⟩ := ev_and.mp (ev_imp.mp u t)
  refine ⟨by ugrow [l,cost,m],fun t g => ?_⟩
  unfold f at r
  ugrow [cost,m,ev_imp.mp (ev_forall.mp r t) g]

lemma works (hk : Clear k) (law : Ev (h.laws k w)) :
    OnTarget h.bow h.δ unitFade w ∧ Stability h.bow w k⁻¹ true := by
  simp only [laws,ev_and] at law
  obtain ⟨t,⟨a,b,c⟩,⟨d,e⟩,⟨x,y,z⟩,j,f,s⟩ := law
  have x' : h.labelErr w ≲[sub] accuracy := by ugrow [x]
  have y' : ‖h.leftErr w‖ ≲[sub] accuracy := by ugrow [y]
  have z' : ‖h.rightErr w‖ ≲[sub] accuracy := by ugrow [z]
  exact ⟨⟨t.mono Through.lives,
    fun t ht => factor_use ((mcost hk).mono h.duration.timed.pay)
      (ev_imp.mp (ev_forall.mp f t) ht),
    a,b,c,d,e,x',y',z',factor_use hk.unit.1 j⟩, h.stable hk s⟩

lemma patch [CellAPI] [Cabin] :
    LocalBVP h.bow h.δ unitFade ∧ Bow.Inner h.bow 0.1289 := by
  obtain ⟨d,sd,pd,u⟩ := OnPatch.of_ev (k := YY) (x := 0)
    (p := fun d => 0 < d → ∀ w, ‖w‖ ≤ d → h.laws d⁻¹ w)
    (fun d hd => by
      rw [ev_imp]; intro p
      rw [ev_forall]; intro w
      rw [ev_imp]; intro g
      simp only [sub_zero] at hd
      exact h.halo_laws (p.mono inv_pos.mpr) (by ugrow [hd,p])
        (.of_tiny (by ugrow [hd,g])))
  have l := ev_imp.mp (u d (pd.mono (fun p => by
    rw [sub_zero,Real.norm_eq_abs,abs_of_pos p]))) pd
  refine ⟨⟨d,sd,pd,fun w g => ?_⟩,d,sd,pd.and ?_⟩
  · simpa only [inv_inv] using
      h.works (Clear.std sd pd).inv (ev_imp.mp (ev_forall.mp l w) g)
  · filter_upwards [l] with _ l
    intro w g t e
    apply le_of_lt
    simpa only [core,tube,mem_ofPred,sp_tx] using!
      (l w g).1.mem _ (Icc_subset_uIcc e)

end Join

lemma makeReelAPI [CellAPI] : ReelAPI where
  box {_ r} h := by
    let : Rig := ⟨r,h⟩
    obtain ⟨_,_⟩ := cabin
    exact ⟨ρ,std_ρ,ρ_pos,BVP.box⟩
  flight {_ r x y} h g := by
    let : Rig := ⟨r,h⟩
    obtain ⟨_,_⟩ := cabin
    obtain ⟨p,rfl⟩ := port g.left
    obtain ⟨q,rfl⟩ := port g.right
    let l : Link := ⟨p,q,g.delta⟩
    obtain ⟨_,grid⟩ := l.span
    let j : Join := ⟨l,grid⟩
    exact ⟨j.bow,.of_forall ⟨rfl,rfl,rfl⟩, j.patch⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.BVP.makeReelAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
