module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Echo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Advanced

/-!
# Appointed cuts: uniqueness, ripple

A supplied full BVP at appointed cuts already coincides at germ
level with our designed solution: both sets of endpoint data are
infinitely close to the appointed ones, so stability, applied with
zero kicks, suffices.

For the ripple law (variation of one transverse coordinate
at one end), first we see exponentially small influence at
the other end, from differentiable control of the error terms.
Then apply the transmission estimate. We work with finite differences,
passing to derivatives at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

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

lemma Gap.le {E : Type} [NormedAddCommGroup E] {x y : Hy E} {a : Hy ℝ}
    (g : x ≈₀ y) (p : Clear a) : Ev (‖x-y‖ ≤ a) := by ugrow [g.tiny,p.unit,p.pos]
lemma Gap.ball {E : Type} [NormedAddCommGroup E] {x : Hy E} {a : Hy ℝ}
    (g : x ≈₀ 0) (p : Clear a) : Ev (‖x‖ ≤ a) := by simpa only [sub_zero] using g.le p

/-! ## Endpoints and uniqueness -/

section
variable [Scale] [Rig] [Room]

def Port.tip {s : End} (p : Port s) : Hy Phase := (p.W,p.cov (0,p.W))

lemma Port.tip_bright {s : End} (p : Port s) : Bright p.tip :=
  Bright.of_norm (p.cov_unit .refl)

namespace Join
open scoped Ultra.UPar
variable [Span] (h : Join) {b : Hy Bow} {w : Hy Aim}

structure Seated (w : Hy Aim) (b : Hy Bow) : Prop where
  label : b.u w ≈₀ 0
  left : b.start w ≈₀ h.p.tip
  right : b.finish w ≈₀ h.q.tip

lemma seat {d : Hy ℝ} (t : OnTarget b d unitFade w) (m : d ≈₀ 0) (e : w ≈₀ 0)
    (l : Ev (b.src = h.p.face)) (r : Ev (b.dst = h.q.face)) : h.Seated w b := by
  have a : hh ^ (1 + overshoot) ≺[sub] 1 := raw.ok.strict_rpow (by upar) (by upar)
  have p := pay.trans h.duration.timed.pay
  have u : b.u w ≈₀ 0 := by
    have g : b.u w ≈₀ (sp w.2 0 + d) := Gap.halo (g := p) t.label.abs a
    refine g.trans ?_
    simpa only [add_zero] using! e.snd.sp.head.add m
  have x : (b.start w).1 ≈₀ h.p.W := by
    refine Gap.trans (.eq ?_) (h.p.pos_plot.halo (e.fst.head.pair (u.tx0 e.fst.sp)))
    exact filter_all _ => by rw [¡t.atLeft,Bow.inPos,¡l]; rfl
  have y : (b.finish w).1 ≈₀ h.q.W := by
    refine Gap.trans (.eq ?_) (h.q.pos_plot.halo (e.snd.head.pair e.snd.sp))
    exact filter_all _ => by rw [¡t.atRight,Bow.outPos,¡r]; rfl
  refine ⟨u,x.pair ?_,y.pair ?_⟩
  · refine ((Gap.halo (g := p) t.left a).via ?_).trans
      (h.p.cov_plot.halo (e.fst.head.pair x))
    exact filter_all _ => by rw [Bow.l,¡l]; rfl
  · refine ((Gap.halo (g := p) t.right a).via ?_).trans
      (h.q.cov_plot.halo (e.snd.head.pair y))
    exact filter_all _ => by rw [Bow.r,¡r]; rfl

abbrev Appointed (b : Hy Bow) := CenteredBow r b h.p.x h.q.x

lemma l_eq (g : h.Appointed b) (w : Hy Aim) : Ev (b.l w = h.bow.l w) :=
  g.src.mono fun e => by rw [Bow.l,e]; rfl

lemma r_eq (g : h.Appointed b) (w : Hy Aim) : Ev (b.r w = h.bow.r w) :=
  g.dst.mono fun e => by rw [Bow.r,e]; rfl

lemma times_eq (g : h.Appointed b) (w : Hy Aim) : Ev (b.times w = h.bow.times w) :=
  filter_all _ => by rw [Bow.times,¡(h.l_eq g w),¡(h.r_eq g w)]; rfl

omit [Scale] [Rig] [Room] [Span] in
lemma near_dir {x y z : Hy Phase} (u : x ≈₀ z) (v : y ≈₀ z) (p : Bright z) :
    normed x ≈₀ normed y :=
  (u.trans v.symm).normed (p.halo u) (p.halo v)

omit [Scale] [Rig] [Room] [Span] in
lemma path_self (b : Hy Bow) (w : Hy Aim) : Ev (b.path w (b.l w) = b.start w) :=
  .of_forall (ray_self ..)

variable [CellAPI] [Cabin]

lemma seated (e : w ≈₀ 0) : h.Seated w h.bow :=
  let ⟨_,s,a,v⟩ := h.patch.1
  h.seat (v _ (e.ball (.std s a))).1 h.tiny e (.of_forall rfl) (.of_forall rfl)

lemma test {θ : Hy ℝ} (g : h.Appointed b) (e : w ≈₀ 0)
    (v : h.Seated w b) (p : Clear θ) :
    Sighting b w θ 0 (h.bow.path w) (h.bow.u w) := by
  have u := h.seated e
  have l := h.l_eq g w
  have r := h.r_eq g w
  have t := h.times_eq g w
  have j := h.journey e
  have self : Ev (h.bow.path w (b.l w) = h.bow.start w) :=
    filter_all _ => by rw [¡l,¡(path_self ..)]
  have z {x : Hy ℝ} (q : Ev (x = 0)) : x ≲[sub] 0 := by ugrow [q]
  constructor
  · ugrow []
  · filter_upwards [t,j.inner,j.through] with _ t a d
    rw [t]
    intro s m
    exact ⟨(a s m).le.trans (by norm_num), (d.lives.sub (Icc_subset_uIcc m)).finish.2⟩
  · intro s v m n _
    apply z
    filter_upwards [t,j.through,m,n,g.metric] with _ t d m n a
    rw [t] at m n
    have f : ray b.g s (h.bow.path w s) v = h.bow.path w v := by
      rw [a]
      exact (d.lives.sub (Icc_subset_uIcc m)).comp (d.lives.sub (Icc_subset_uIcc n))
    simp only [f,sub_self,norm_zero,zero_div,add_zero]
  · exact (u.label.trans v.label.symm).le p
  · filter_upwards [self,path_self b w,(near_dir u.left v.left h.p.tip_bright).le p] with _ a b g
    rwa [Bow.rayGap,a,b]
  · have eq : Ev (h.bow.path w (b.r w) = h.bow.finish w) :=
      r.mono fun a => by rw [a]; rfl
    filter_upwards [eq,(near_dir u.right v.right h.q.tip_bright).le p] with _ a g
    rwa [Bow.rayGap,a]
  · exact z (filter_all _ => by
      rw [¡self,Bow.inPos,¡g.src]; exact norm_eq_zero.mpr (sub_eq_zero.mpr ¡(h.atLeft e)))
  · exact z (filter_all _ => by rw [¡self,Bow.cot,¡g.src]; exact sub_eq_zero.mpr ¡(h.unit e))
  · exact z (filter_all _ => by
      rw [¡r,Bow.outPos,¡g.dst]; exact norm_eq_zero.mpr (sub_eq_zero.mpr ¡(h.atRight e)))

structure Match (f g : Bow) (w : Aim) : Prop where
  src : f.src = g.src
  dst : f.dst = g.dst
  label : f.u w = g.u w
  left : f.l w = g.l w
  right : f.r w = g.r w
  start : f.start w = g.start w
  path : f.path w = g.path w
  finish : f.finish w = g.finish w

lemma agree (g : h.Appointed b) (e : w ≈₀ 0) : Ev (Match b h.bow w) := by
  obtain ⟨θ,s,p,t⟩ := g.full
  have c := Clear.std s p
  obtain ⟨m,stab⟩ := t w (e.ball c)
  obtain ⟨l,r⟩ := stab _ _ _ (h.test g e (h.seat m .refl e g.src g.dst) c) (by simp)
  have u : Ev (h.bow.u w = b.u w) := by ugrow [l]
  have a := h.l_eq g w
  have start := r (b.l w)
    (filter_all _ => by rw [¡(h.times_eq g w),¡a]; exact ¡(h.strip e).left)
  have j := Gap.exact_of_zero (g := pay.trans h.duration.timed.pay) start
  filter_upwards [u,a,j,h.r_eq g w,g.src,g.dst,g.metric] with _ u a j d s t g
  rw [Bow.path,Bow.path,ray_self,a,ray_self] at j
  have k : b.path w = h.bow.path w := by rw [Bow.path,g,a,←j]; rfl
  exact ⟨s,t,u.symm,a,d,j.symm,k,by rw [Bow.finish,k,d]; rfl⟩

omit [Cabin] in
lemma left_bright : Bright (h.bow.path 0 (h.bow.l 0)) :=
  (h.bright .refl).halo (.eq (path_self ..))

lemma right_bright : Bright (h.bow.path 0 (h.bow.r 0)) :=
  h.q.tip_bright.halo (h.seated .refl).right

lemma ratio (g : h.Appointed b) {u v : Hy ℝ}
    (m : Ev (u ∈ h.bow.times 0)) (n : Ev (v ∈ h.bow.times 0))
    (src : Bright (h.bow.path 0 u)) :
    ‖(h.bow.path 0 v).2‖ ≲[Y] Real.exp |v-u| := by
  obtain ⟨_,s,p,c⟩ := g.ratio
  have time := h.times_eq g 0
  have k := c 0 (Gap.refl.ball (.std s p)) u v (filter_all _ => by rw [¡time]; exact ¡m)
    (filter_all _ => by rw [¡time]; exact ¡n)
  have eq (z : Hy ℝ) : Ev (‖(b.path 0 z).2‖ = ‖(h.bow.path 0 z).2‖) :=
    filter_all _ => by rw [(¡(h.agree g .refl)).path]
  ugrow [k,eq u,eq v,src.norm]

lemma cost (g : h.Appointed b) (s : End) {v : Hy ℝ} (m : Ev (v ∈ h.bow.times 0)) :
    ‖(h.bow.path 0 v).2‖ ≲[Y] Real.exp (distance s (h.bow.l 0) (h.bow.r 0) v) := by
  cases s
  · have eq : Ev (Real.exp |v - h.bow.l 0| = Real.exp (v - h.bow.l 0)) :=
      m.mono fun e => by rw [abs_of_nonneg (sub_nonneg.mpr e.1)]
    exact (h.ratio g (h.strip .refl).left m h.left_bright).trans (by unfold distance; ugrow [eq])
  · have eq : Ev (Real.exp |v - h.bow.r 0| = Real.exp (h.bow.r 0 - v)) :=
      m.mono fun e => by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e.2)]
    exact (h.ratio g (h.strip .refl).right m h.right_bright).trans (by unfold distance; ugrow [eq])

end Join
end

/-! ## Variations -/

def input (s : End) : ℝ → Aim :=
  match s with
  | .stable => Ripple.left
  | .unstable => Ripple.right

variable {x : Hy ℝ}

lemma input_zero (s : End) : input s 0 = 0 := by
  cases s <;> simp [input,Ripple.left,Ripple.right]
lemma input_left (s : End) (x : ℝ) : (input s x).1 0 = 0 := by cases s <;> rfl
lemma input_right (s : End) (x : ℝ) : (input s x).2 0 = 0 := by cases s <;> rfl
lemma input_label (s : End) (x : ℝ) : sp (input s x).2 0 = 0 := by cases s <;> rfl

lemma input_gap (s : End) : Gap (toll x) (input s x) 0 := by
  have a : Gap (toll x) (x • (Pi.single 0 1 : V 2)) 0 := by
    change _ ≲[Y] _
    simp only [sub_zero,norm_smul]
    ugrow [(Lim.const (Pi.single 0 1 : V 2)).bound]
  cases s
  · exact (Gap.refl.tx0 a).pair .refl
  · exact Gap.refl.pair (Gap.refl.tx0 (Gap.refl.tx0 a))

lemma input_halo (s : End) (hx : x ≈₀ 0) : input s x ≈₀ 0 :=
  (input_gap s).halo (by ugrow [hx.tiny_zero])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma response (s : End) (f : Hy (Aim → E)) {g : Hy (ℝ → E)} {d : Hy ℝ}
    (eq : ∀ x : Hy ℝ, x ≈₀ 0 → Ev (g x = f (input s x)))
    (h : ∀ x : Hy ℝ, x ≈₀ 0 → Gap (toll (d*x)) (f (input s x)) (f 0)) :
    ‖deriv g 0‖ ≲[Y] d := by
  have z := eq 0 .refl
  simp only [input_zero] at z
  obtain ⟨c,p,a,b⟩ := bound_germ (fun x => ‖g x - g 0‖) (fun x => d*x) fun x hx =>
    (((Gap.eq (eq x hx)).trans (h x hx)).trans (Gap.eq z).symm).bound
  have e : Ev (‖deriv g 0‖ ≤ c * |d|) := by
    filter_upwards [a,b] with _ a b
    by_cases m : DifferentiableAt ℝ g 0
    · apply le_of_tendsto m.hasDerivAt.tendsto_slope.norm
      filter_upwards [b.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x k xne
      have p := abs_pos.mpr (show x ≠ 0 from xne)
      rw [slope_def_module,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ p]
      rw [abs_norm,abs_mul] at k
      rarith [k]
    · rw [deriv_zero_of_not_differentiableAt m,norm_zero]
      exact mul_nonneg a.le (abs_nonneg _)
  ugrow [e,p]

namespace Join

variable [Scale] [Rig] [Room] [Span] (h : Join) (s : End)

local notation "l₀" => h.bow.l 0
local notation "r₀" => h.bow.r 0

def endTone : Hy ℝ := tail (r₀-l₀)

lemma faint : h.endTone ≺[Y] 1 := (h.strip .refl).faint

lemma error_signal [CompleteSpace E] {f : Hy (Aim → E)} {k : ℕ}
    (j : ∀ w : Hy Aim, w ≈₀ 0 → JetAt poly (k+1) S f w)
    (e : x ≈₀ 0) :
    Gap (toll (h.endTone * x)) (f (input s x)) (f 0) := by
  have overtone : S ≺[poly] h.endTone := (h.strip .refl).overtone
  refine (segment_cost (r := h.endTone) ?_).trans (by ugrow [(input_gap (x := x) s).bound])
  intro w z
  apply absorb overtone
  exact (j w ((input_halo s e).segment .refl z)).of_le (.of_forall (by intro; omega))

omit [NormedSpace ℝ E] in
lemma audible {v : Hy ℝ} (m : Ev (v ∈ h.bow.times 0)) {a b : Hy E}
    (g : Gap (toll (h.endTone * x)) a b) : Gap (note s l₀ r₀ x v) a b :=
  g.bound.trans (by unfold endTone; ugrow [tone_lower s m])

variable [CellAPI] [Cabin] (e : x ≈₀ 0)
include e

omit [Cabin] in
lemma label_signal :
    Gap (toll (h.endTone * x)) (h.bow.u (input s x)) (h.bow.u 0) := by
  have b := (h.error_signal s (fun _ m => h.label_err.jet m) e).bound
  have eq : Ev (h.labelErr (input s x) - h.labelErr 0 =
      h.bow.u (input s x) - h.bow.u 0) :=
    .of_forall (by intro; rw [labelErr,input_label]; exact sub_sub_sub_cancel_right ..)
  unfold Gap
  change _ ≲[Y] _
  ugrow [eq,b]

omit [Cabin] in
lemma left_error :
    Gap (toll (h.endTone * x)) (h.leftErr (input s x)) (h.leftErr 0) :=
  h.error_signal s (fun _ m => h.left_err.jet m) e

lemma right_error :
    Gap (toll (h.endTone * x)) (h.rightErr (input s x)) (h.rightErr 0) :=
  h.error_signal s (fun _ m => h.right_jet m) e

omit e [Span] [CellAPI] [Cabin] in
lemma heard {s : End} (p : Port s) {c : Cut} {u v : Hy (ℝ × V 3)} {a b : Hy Phase}
    (hu : u ≈₀ 0) (hv : v ≈₀ 0) (m : Gap c u v)
    (left : Ev (a.1 = p.pos u)) (right : Ev (b.1 = p.pos v))
    (err : Gap c (a.2 - p.cov (u.1,a.1)) (b.2 - p.cov (v.1,b.1))) :
    Gap c a b := by
  have d := ((Gap.eq left).trans (p.pos_plot.gap hu hv m)).trans (Gap.eq right).symm
  have q := err.add (p.cov_plot.gap (hu.fst.pair ((Gap.eq left).trans (p.pos_plot.halo hu)))
    (hv.fst.pair ((Gap.eq right).trans (p.pos_plot.halo hv))) (m.fst.pair d))
  simp only [sub_add_cancel] at q
  exact d.pair q

omit [Cabin] in
lemma source_signal :
    Gap (note s l₀ r₀ x l₀) (h.bow.start (input s x)) (h.bow.start 0) := by
  have m : Gap (note s l₀ r₀ x l₀) (input s x).1 0 := by
    cases s
    · exact (input_gap _).fst.bound.trans (by ugrow [tone_left (l := l₀) (t := r₀)])
    · exact .refl
  have v {w : Hy Aim} (u : w ≈₀ 0) : (w.1 0, tx (h.bow.u w) (sp w.1)) ≈₀ 0 :=
    u.fst.head.pair ((h.label_plot.halo u).tx0 u.fst.sp)
  have a := (h.strip .refl).left
  have j := input_halo s e
  exact heard h.p (v j) (v .refl)
    (m.head.pair ((h.audible s a (h.label_signal s e)).tx m.sp))
    (h.atLeft j) (h.atLeft .refl) (h.audible s a (h.left_error s e))

lemma target_signal :
    Gap (note s l₀ r₀ x r₀) (h.bow.finish (input s x)) (h.bow.finish 0) := by
  have m : Gap (note s l₀ r₀ x r₀) (input s x).2 0 := by
    cases s
    · exact .refl
    · exact (input_gap _).snd.bound.trans (by ugrow [tone_right (l := l₀) (t := r₀)])
  have j := input_halo s e
  exact heard h.q (j.snd.head.pair j.snd.sp) .refl (m.head.pair m.sp)
    (h.atRight j) (h.atRight .refl) (h.audible s (h.strip .refl).right (h.right_error s e))

lemma twins :
    Twins h.p.i s l₀ r₀ x (h.bow.path (input s x)) (h.bow.path 0)
      (fun k => X k (h.key (input s x))) (fun k => X k (h.key 0)) where
  tiny := e
  fwd := by
    have r := (h.journey (input_halo s e)).zero
    cases s <;> exact r
  ctr := (h.journey .refl).zero
  left := by
    apply flags h.left_bright _ (note_tiny s (h.strip .refl).left e)
    have g := ((Gap.eq (path_self ..)).trans (h.source_signal s e)).trans
      (Gap.eq (path_self ..)).symm
    cases s <;> exact g
  right := by
    apply flags h.right_bright _ (note_tiny s (h.strip .refl).right e)
    have g := h.target_signal s e
    cases s <;> exact g

omit e

variable {b : Hy Bow} (g : h.Appointed b)
include g

lemma signal {v : Hy ℝ} (m : Ev (v ∈ b.times 0)) :
    ‖deriv (fun x => b.path (input s x) v) 0‖ ≲[Y]
      echo (distance s (b.l 0) (b.r 0) v) := by
  have n : Ev (v ∈ h.bow.times 0) :=
    filter_all _ => by rw [← ¡(h.times_eq g 0)]; exact ¡m
  refine (response s (fun w => h.bow.path w v) ?_
    (fun _ e => (h.twins s e).absolute n (h.cost g s n))).trans ?_
  · intro x e
    exact (h.agree g (input_halo s e)).mono fun k => congrFun k.path v
  · have eq : Ev (echo (distance s l₀ r₀ v) = echo (distance s (b.l 0) (b.r 0) v)) :=
      filter_all _ => by dsimp only [echo]; rw [¡(h.l_eq g 0),¡(h.r_eq g 0)]
    ugrow [eq]

lemma ripples : Ripple b where
  path_left _ := h.signal .stable g
  path_right _ := h.signal .unstable g
  label := by
    have p := response .stable h.bow.u (g := fun x => b.u (Ripple.left x))
      (fun x e => (h.agree g (input_halo .stable e)).mono Match.label)
      (fun _ e => h.label_signal .stable e)
    ugrow [p,h.faint]
  momentum_left := by
    intro c
    refine h.faint (c.trans (response .stable h.leftErr ?_ (fun _ e => h.left_error .stable e)))
    intro x e
    have a := h.agree g (input_halo .stable e)
    unfold input at *
    filter_upwards [a,h.l_eq g 0] with _ j l
    rw [j.start,l,j.src]; rfl
  momentum_right := by
    intro c
    refine h.faint (c.trans (response .unstable h.rightErr ?_ (fun _ e => h.right_error .unstable e)))
    intro x e
    have a := h.agree g (input_halo .unstable e)
    unfold input at *
    filter_upwards [a,h.r_eq g 0] with _ j l
    rw [j.finish,l,j.dst]; rfl

end Join

lemma ripples [CellAPI] [Scale] [Rig] {x y : Hy Sash} {b : Hy Bow}
    (g : CenteredBow r b x y) : Ripple b := by
  obtain ⟨_,_⟩ := cabin
  obtain ⟨p,rfl⟩ := port g.cross.left
  obtain ⟨q,rfl⟩ := port g.cross.right
  let l : Link := ⟨p,q,g.cross.delta⟩
  obtain ⟨_,grid⟩ := l.span
  let h : Join := ⟨l,grid⟩
  exact h.ripples g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
