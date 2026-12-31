module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Weak.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Passage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Weak

open scoped Names

open_stabilization_methods

/-!
# Weak placement II: kick (Mt1–2).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar Branching.Billing SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra _root_.Filter _root_.Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
# Pod — Weak lens estimates: a test and its desired kick
-/

section

open _root_.Matrix

def potentials (s : Seed) : Potentials := fun i => Profile.phi (s.d.profile i)

structure Pod where
  s : Seed
  B : ℝ
  i : Lift
  h : Half
  a : ℝ
  n : V 3
  q : ℝ
  l : ℝ
  t : ℝ
  e : Phase

namespace Pod

variable (P : Pod)
abbrev v := P.s.d.vertex P.i

abbrev L := P.v.L
abbrev panel := Optic.panel P.v
abbrev φ := potentials P.s P.i.1
abbrev k := P.s.k P.i.1
abbrev H := P.s.H P.i.1
def gap := P.e.1 - sp P.v.x
abbrev amp := P.s.d.amp P.i.1
def strength (r : ℝ) := (P.s.d.weakAmp r P.i.1)^2

/-- Momentum impulse from chart Jacobian and argument, at given frequency. -/
def pollen (r f : ℝ) (m : V 3) (F : Mat 4 4) (z : V 4) :=
  (-P.h.sign * f / P.L * P.strength r) • sp (Fᵀ *ᵥ grad (P.φ m) z)

abbrev index (r : ℝ) (y : Phase) :=
  P.v.plane (r⁻¹ • P.gap + y.1)

def impulse (r : ℝ) (y : Phase) :=
  r • kick (potentials P.s) P.s.d P.i P.h P.a P.n (r⁻¹ • P.gap + y.1)

end Pod

lemma sign_bound (h : Hy Half) : h.sign ≐ 1 := by
  have i : Ev (|h.sign| = 1) := .of_forall (by intro; cases h <;> simp)
  ugrow [i]

lemma grad_scale {n : ℕ} (f : V n → ℝ) (c : ℝ) (z : V n) :
    grad (c • f) z = c • grad f z := by
  funext i
  rw [Pi.smul_apply]
  unfold grad pd
  rw [fderiv_const_smul_field]
  rfl

lemma plane_chain (v : Vertex) (f : V 4 → ℝ) (y : V 3)
    (d : DifferentiableAt ℝ f (v.plane y)) :
    grad (f ∘ v.plane) y = v.L⁻¹ • sp ((v.E⁻¹)ᵀ *ᵥ grad f (v.plane y)) := by
  let A := ruler v ∘L (txCLE 3).toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ ℝ (V 3)
  have e (w : V 3) : grad (f ∘ v.plane) y ⬝ᵥ w = fderiv ℝ f (v.plane y) (A w) := by
    rw [grad_dot]
    exact DFunLike.congr_fun (d.hasFDerivAt.comp y A.hasFDerivAt).fderiv w
  have k (w : V 3) : grad (f ∘ v.plane) y ⬝ᵥ w =
      (v.L⁻¹ • sp ((v.E⁻¹)ᵀ *ᵥ grad f (v.plane y))) ⬝ᵥ w := by
    rw [e,smul_dotProduct,← dot_tx_zero,mulVec_transpose,←dotProduct_mulVec,←dotProduct_smul,grad_dot]
    rfl
  funext i
  simpa using k (Pi.single i 1)

variable [Zoom] [Depth] [Early] [Slow] [Deep]

-- Fixed throughout.

set_option linter.unusedSectionVars false

structure Ripe (P : Hy Pod) : Prop extends Garden P.s where
  width : Width P.B
  test : Ev (KickTest P.B P.s.d P.i P.h P.a P.n P.q P.l P.t P.e)

namespace Ripe

variable {P : Hy Pod} (g : Ripe P)
include g

lemma freq : Plus P.a :=
  let h := g.width.range (g.test.mono (·.frequency))
  Plus.make h.1 h.2

lemma big : Ev (P.s.d.big P.i) := g.test.mono (·.vertex)

lemma has : Ev (P.s.d.has P.i) := g.big.mono (·.1)
lemma unit : Ev (rad P.n = 1) := g.test.mono (·.unit)
lemma time : Ev (P.q = P.v.x 0) := g.test.mono (·.at_time)
lemma pitch : Ev (P.e.2 = P.a • P.v.pitch P.n) := g.test.mono (·.pitch)

lemma site : Stage P.s.d.cap P.v.x :=
  .of_window g.width (g.test.mono (·.site))

lemma square : Frame P.s.model P.v :=
  g.frame_at g.has g.site.solid

lemma entrance : Solid P.e.2 :=
  (g.pitchSolid g.has g.site.solid g.unit g.freq).congr (g.pitch.mono Eq.symm)

lemma score : Phase.Weak (P.s.d.profile P.i.1) (P.s.d.weakAmp r P.i.1) P.k P.H :=
  g.phase P.i g.big

lemma coeff : P.amp ≲[poly] 1 := g.amp P.i g.big

lemma strength_eq : Ev (P.strength r = r*P.amp^2) :=
  filter_all _ => by
    simp [Pod.strength,Kit.weakAmp,(¡(g.big)).2,mul_pow,Real.sq_sqrt (¡r_pos).le,Pod.amp]

lemma strength : P.strength r ≲[poly] r := by tune [g.strength_eq,g.coeff]

variable {m : Hy (V 3)}

lemma wave_cd (hm : Ev (rad m = 1)) (h : Hy Half) (j : ℕ) :
    Ev (ContDiff ℝ j (P.H h m)) :=
  filter_all _ => (¡(g.score.cd j)) h m ¡hm

lemma jump (hm : Ev (rad m = 1)) :
    Ev (P.H .future m-P.H .past m = P.strength r • P.φ m) :=
  filter_all _ => (¡(g.score.jump)) m ¡hm

lemma diff (hm : Ev (rad m = 1)) :
    Ev (Differentiable ℝ (P.strength r • P.φ m)) := by
  filter_upwards [g.jump hm,g.wave_cd hm .future 1,g.wave_cd hm .past 1] with _ e f p
  rw [← e]
  exact (f.sub p).differentiable (by simp)

lemma formula :
    Ev (∀ y, P.impulse r y = P.pollen r P.a P.n P.v.E⁻¹ (P.index r y)) := by
  filter_upwards [g.diff g.unit,g.strength_eq] with _ d k y
  let w := r⁻¹ • P.gap + y.1
  have i := plane_chain P.v _ w (d _)
  change grad (P.strength r • (P.φ P.n ∘ P.v.plane)) w = _ at i
  rw [grad_scale,grad_scale,mulVec_smul,sp_smul] at i
  change r • ((-P.h.sign * P.a * P.amp^2) • grad (P.φ P.n ∘ P.v.plane) w) = _
  rw [smul_smul,mul_left_comm r,← k,← smul_smul,i,smul_smul,smul_smul]
  rw [Pod.pollen,div_eq_mul_inv]

lemma pollen {f : Hy ℝ} (hf : Plus f) (hm : Ev (rad m = 1))
    {F : Hy (Mat 4 4)} (bF : ‖F‖ ≲[poly] 1)
    {z : Hy (V 4)} (side : ∀ h : Hy Half, Phase.Side h z) :
    AllJetAt poly (r/Phase.M z^(0.99:ℝ))
      (Function.uncurry (P.pollen r f m)) (F,z) := by
  have i := AllOsc.id (x := (F,z)) (β := poly)
  have v := ((g.score.decay hm (side .future) (side .past)).mono_budget subp_poly).after i.snd
  have j := ((((i.fst.jet bF).map transposeL).bilinear mulVecB v).map
    (txCLE 3).symm.toContinuousLinearMap).snd
  have c : -P.h.sign * f / P.L * P.strength r ≲[poly] r := by
    have k : P.L ≐[mac] 1 := g.square.length.size
    tune [k,hf.size,sign_bound P.h,g.strength]
  exact (j.const_smul c).mono (by tune [])

lemma plane_side (y : Hy (V 3)) (h : Hy Half) : Phase.Side h (P.v.plane y) := by
  have i := g.square.side (R := 1) (.of_forall one_pos)
    (z := P.v.x+ (1:ℝ) • tx 0 y) (f := h) (.of_forall (by simp))
  simpa only [panel_arg one_ne_zero] using i

lemma index : AllOsc poly 1 (P.index r) 0 := by
  have i := AllOsc.id (x := (0 : Hy Phase)) (β := poly)
  exact (((AllOsc.const (0 : Hy ℝ)).prodMk
    ((AllOsc.const (r⁻¹ • P.gap)).add i.fst)).map (txCLE 3).toContinuousLinearMap).thenOsc
      (.of_clm (g.square.bound.mono mb))

lemma impulseJet :
    AllJetAt poly (r/Phase.M (P.index r 0)^(0.99:ℝ)) (P.impulse r) 0 :=
  ((g.pollen g.freq g.unit (g.square.basis.inv_bound.mono mb) (g.plane_side _)).after
    ((AllOsc.const _).prodMk g.index)).congr (g.formula.mono fun i => .of_forall i)

lemma impulse :
    AllJetAt poly r (P.impulse r) 0 :=
  g.impulseJet.mono (by tune [M_size (P.index r 0)])

end Ripe

/-- Miss small enough to use the test sky in center comparison. -/
def Hit (P : Hy Pod) := ‖P.gap‖ ≲[poly] r^(0.70:ℝ)

lemma Ripe.missed {P : Hy Pod} (g : Ripe P) (m : ¬Hit P) :
    AllJetAt poly dust (P.impulse r) 0 := by
  have k : ‖P.index r 0‖ ≐[mac] r⁻¹*‖P.gap‖ := by
    simp only [Pod.index,Prod.fst_zero,add_zero]
    have i := g.square.plane (r⁻¹ • P.gap)
    simp only [norm_smul, Real.norm_eq_abs] at i
    tune [i]
  unfold Hit at m
  exact g.impulseJet.mono (by sprout [m,k,M_size (P.index r 0)])

end

/-!
# Thistle — Weak lens estimates: conjugated passage
-/

section

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout.

set_option linter.unusedSectionVars false

lemma petal_return {g : Hy Met} {cap a t : Hy ℝ} {p q : Hy Pattern}
    (h : Station cap g) (i : Petal p) (k : Trip cap g a (p 0) t)
    (m : Matches q (unfoldPlot g a p t)) :
    Trip cap g t (q 0) a ∧ Matches (unfoldPlot g t q a) p := by
  have d : ‖q 0 - unfoldPlot g a p t 0‖ ≺[mac] 1 := by sprout [m.distance]
  refine ⟨(h.nearby k.rev d).1,Matches.trans (q := unfoldPlot g t (unfoldPlot g a p t) a)
    ?_ (match_of_germ ?_)⟩
  · have b := (bud h k i).petal stop_right
    exact (m.comp_sub_centered (f := q) (g := unfoldPlot g a p t) (h := fun v => ray g t v a)
      ((m.petal b).center.mono (by tune [])) (b.center.mono (by tune []))
      (fun z j => (h.runSegment k.rev d false z j).mono_budget mb)).mono (by tune [])
  · filter_upwards [k.lives,(i 0).cd] with _ l c
    exact (((continuousAt_const.prodMk (c.continuousAt.prodMk continuousAt_const))).eventually
      l.eventually).mono fun _ j => j.back

abbrev Across (P : Hy Pod) := Stop P.l P.t

abbrev root (P : Hy Pod) : Hy Pattern := sprig r P.e

def fruit (P : Hy Pod) : Hy Pattern :=
  fun y => root P y + (0,P.impulse r y)

abbrev branchRef (P : Hy Pod) (p : Hy Pattern) : Hy TrailMap :=
  unfoldPlot P.s.model P.q p

abbrev enter (P : Hy Pod) : Hy Pattern := branchRef P (root P) P.l

abbrev branch (P : Hy Pod) : Hy TrailMap :=
  unfoldPlot P.s.actual P.l (enter P)

abbrev MatchAt (P : Hy Pod) (p : Hy Pattern) (u : Hy ℝ) :=
  Matches (branch P u) (branchRef P p u)

abbrev path (P : Hy Pod) : Hy (ℝ → Phase) :=
  ray P.s.model P.q P.e

abbrev pathX (P : Hy Pod) : Hy (ℝ → V 4) :=
  event P.s.model P.q P.e

/-- Enters central comparison case. -/
abbrev Heart (P : Hy Pod) := ‖P.gap‖ ≲[poly] radius

structure Kernel (P : Hy Pod) (p : Hy Pattern) : Prop extends Ripe P where
  petal : Petal p
  small : ‖p 0 - P.e‖ ≲[poly] r

variable {P : Hy Pod} {p : Hy Pattern} {u v : Hy ℝ}

namespace Ripe

variable (g : Ripe P)
include g

lemma seam : Across P P.q := by
  filter_upwards [g.test,g.width.pos] with _ i j
  have l := (inv_pos.mpr j).le.trans i.left
  have t := (inv_pos.mpr j).le.trans i.right
  cases he : P.h <;> rw [he] at l t <;> simp at l t
  · exact mem_uIcc_of_ge t l
  · exact mem_uIcc_of_le l t

lemma window_trip (i : Across P u) :
    Ev (Through P.s.model (window P.s.d P.B) P.q P.e u) := by
  filter_upwards [g.test,i] with _ h k
  rcases uIcc_subset_uIcc_union_uIcc (b := P.q) k with w|w
  · exact h.before.sub (by rwa [uIcc_comm])
  · exact h.after.sub w

lemma path_trip (i : Across P u) : Trip P.s.d.cap P.s.model P.q P.e u :=
  g.station.trip (.of_window g.width (g.window_trip i)) g.entrance

lemma germinate : Kernel P (root P) :=
  ⟨g,sprig_petal _, by simp [root,sprig]; tune []⟩

lemma shoot : Kernel P (fruit P) where
  toRipe := g
  petal := g.germinate.petal.add ((AllOsc.const _).prodMk g.impulse.osc)
  small := by
    simp only [fruit,root,sprig,smul_zero,add_zero,add_sub_cancel_left]
    exact (AllJetAt.zero.prodMk g.impulse).val

lemma drop_miss (m : ¬ Hit P) : Matches (fruit P) (root P) :=
  (AllJetAt.zero.prodMk (g.missed m)).congr (.of_forall (.of_forall (fun _ => add_sub_cancel_left ..)))

lemma spine : Trip P.s.d.cap P.s.model P.l (enter P 0) P.t := by
  have k := g.station.trip (.of_window g.width
    (g.test.mono (fun i => i.before.changeStart i.after)))
    (g.path_trip stop_left).terminal.solid
  simpa [enter,branchRef,root,unfoldPlot,sprig]

lemma raw : Flower P.s.d.cap P.s.actual P.l P.t (branch P) := by
  apply flower g.day (g.rain.journey g.spine).1
  exact (bud g.station (by simpa [root,sprig] using g.path_trip stop_left)
    g.germinate.petal).petal stop_right

lemma trunk (i : Across P u) :
    ‖branch P u 0 - path P u‖ ≲[poly] mist := by
  refine ((g.rain.journey g.spine).2 u i).vright ?_
  simp only [enter,branchRef,unfoldPlot,root,sprig,smul_zero,add_zero]
  exact (g.path_trip stop_left).comp (g.path_trip i).toTrail

lemma launch : MatchAt P (root P) P.l :=
  unfold_self _ _ _

lemma distance (i : Across P u) :
    ‖pathX P u - P.v.x‖ ≐[mac] (|u-P.q|+‖P.gap‖) := by
  have x : Ev (‖pathX P P.q - P.v.x‖ = ‖P.gap‖) := by
    filter_upwards [g.time] with _ e
    have z : tx P.q (sp P.v.x) = P.v.x := by rw [e]; simp
    rw [pathX,event,ray_self]
    nth_rw 1 [← z]
    rw [tx_dif]
    rfl
  have l : ‖pathX P u - pathX P P.q‖ ≲[mac] u-P.q :=
    ((g.path_trip i).voyage g.station.arena).lip stop_left stop_right
  have e : u-P.q ≲[mac] ‖pathX P u - P.v.x‖ := by
    have k : Ev (u-P.q = pathX P u 0 - P.v.x 0) := g.time.mono (fun i => by rw [i]; rfl)
    tune [k,time_sub (pathX P u) P.v.x]
  have m : Ev (‖pathX P u - P.v.x‖ ≤ ‖pathX P u-pathX P P.q‖ + ‖pathX P P.q-P.v.x‖ ∧
      ‖pathX P P.q-P.v.x‖ ≤ ‖pathX P u-pathX P P.q‖ + ‖pathX P u-P.v.x‖) :=
    .of_forall ⟨norm_sub_le_norm_sub_add_norm_sub ..,
      by rw [norm_sub_rev (pathX P u) (pathX P P.q)]; exact norm_sub_le_norm_sub_add_norm_sub ..⟩
  ugrow [x,l,e,m]

lemma away (i : Across P u)
    (k : radius ≲[poly] (|u-P.q|+‖P.gap‖)) :
    Outer P.s (pathX P u) := by
  refine rel_lower mb ((g.path_trip i).finish.solid) (by sprout []) ?_
  intro j b
  change radius ≲[poly] r+‖pathX P u-(P.s.d.vertex j).x‖
  by_cases e : Ev (P.i = j)
  · have m : Ev (‖pathX P u-(P.s.d.vertex j).x‖ = ‖pathX P u-P.v.x‖) :=
      e.mono fun m => by rw [← m]
    tune [k,m,g.distance i]
  · have m : Ev (P.B⁻¹ ≤ ‖pathX P u-(P.s.d.vertex j).x‖) :=
      filter_all _ => (¡(g.test)).clear u ¡i j ¡b ¡(ev_not.mpr e)
    sprout [m,g.width.size,g.width.one]

lemma outer_all (o : ¬Heart P) (i : Across P u) : Outer P.s (pathX P u) :=
  g.away i (by unfold Heart at o; tune [o])

end Ripe

namespace Kernel

variable (k : Kernel P p)
include k

lemma flowering (i : Across P u) :
    Trip P.s.d.cap P.s.model P.q (p 0) u ∧
      ‖branchRef P p u 0 - path P u‖ ≲[poly] r :=
  let j := k.station.nearby (k.path_trip i) (p := p 0) (by tune [k.small])
  ⟨j.1,(j.2.mono mb).trans k.small⟩

lemma graft (i : Across P u) :
    Graft P.s P.s.model P.s.actual P.q u (branchRef P p) (branch P) :=
  ⟨k.toGarden,bud k.station (k.flowering i).1 k.petal,k.raw.part k.seam i,fun j =>
    let m := stop_part k.seam i j
    (k.trunk m).vtrans ((k.flowering m).2.vsymm.trans (by sprout []))⟩

lemma outside (i : Across P u) (o : Outer P.s (pathX P u)) :
    Outer P.s (core (branchRef P p) u) := by
  refine o.move ((k.path_trip i).finish.solid) ?_
  unfold pathX event core
  simp only [tx_dif]
  exact (k.flowering i).2.vfst.trans (by sprout [])

end Kernel

def Pod.Kicks (P : Pod) (j : ℕ) (b r : ℝ) : Prop :=
  Crosses P.s.model P.s.actual P.q P.l P.t P.e ∧
  jnorm j (fun w => cross P.s.model P.s.actual P.q P.l P.t (P.e+r • w) -
    (P.e+r • w) - (0,P.impulse r w)) 0 ≤ r*b

abbrev Goal (P : Hy Pod) := MatchAt P (fruit P) P.t

lemma Ripe.kick (g : Ripe P) (k : Goal P) (j : ℕ) : Ev (P.Kicks j b r) := by
  obtain ⟨last,m⟩ := petal_return g.station g.shoot.petal (g.shoot.flowering stop_right).1 k
  have mid := (g.rain.journey g.spine).1.through
  filter_upwards [(g.path_trip stop_left).through,mid,last.through,m.jet j] with _ a c d e
  simp only [branch,unfoldPlot,enter,branchRef,root,sprig,smul_zero,add_zero] at c d
  refine ⟨⟨a,c,d⟩,?_⟩
  simp only [sub_sub]
  exact e

lemma Ripe.dry (g : Ripe P) (o : ¬Heart P) : Goal P := by
  have i : MatchAt P (root P) P.q := by
    refine ((g.germinate.graft stop_left).part stop_right stop_left).carry ?_ g.launch
    intro u h
    have j := stop_part (a := P.l) stop_left g.seam h
    exact g.germinate.outside j (g.outer_all o j)
  have k := g.drop_miss (fun d => o (d.trans (by sprout [])))
  refine (g.shoot.graft stop_right).carry ?_ (i.trans ?_)
  · intro u h
    have j := stop_part g.seam stop_right h
    exact g.shoot.outside j (g.outer_all o j)
  · exact (unfold_self _ _ _).trans (k.symm.trans (unfold_self _ _ _).symm)

/-! ### Reduction to a central passage -/

structure Wet (P : Hy Pod) : Prop extends Ripe P where
  heart : Heart P

def rim (P : Hy Pod) (h : Hy Half) : Hy ℝ :=
  P.q + h.sign*radius

abbrev Inner (P : Hy Pod) (h : Hy Half) := Stop P.q (rim P h)

abbrev InRim (P : Hy Pod) : Hy ℝ := rim P P.h.op
abbrev OutRim (P : Hy Pod) : Hy ℝ := rim P P.h

abbrev Central (P : Hy Pod) :=
  MatchAt P (root P) (InRim P) → MatchAt P (fruit P) (OutRim P)

variable {h : Hy Half}

lemma plus_span (j : Inner P h u) :
    Ev (0 ≤ h.sign*(u-P.q) ∧ |u-P.q| ≤ radius) := by
  filter_upwards [j,show Ev (0 < radius) by sprout []] with _ i p
  dsimp only [rim] at i
  rw [abs_le]
  cases e : h <;> simp only [Half.sign_future,Half.sign_past,mem_uIcc,e] at * <;>
    rcases i with i | i <;> refine ⟨?_,?_,?_⟩ <;> linarith

lemma rim_span (P : Hy Pod) (h : Hy Half) :
    Ev (|rim P h-P.q| = radius) :=
  (show Ev (0 < radius) by sprout []).mono fun p => by
    unfold rim
    cases e : h <;> simp [e,abs_of_pos p]

namespace Ripe

variable (g : Ripe P)
include g

lemma rims :
    Ev (InRim P ∈ uIcc P.q P.l ∧ OutRim P ∈ uIcc P.q P.t) := by
  have i : Ev (0 < radius ∧ radius ≤ P.B⁻¹) := by sprout [g.width.one,g.width.size]
  filter_upwards [g.test,i] with _ k i
  have l := k.left
  have r := k.right
  cases e : P.h <;> simp only [InRim,OutRim,rim,Half.sign_op,e,Half.sign_past,Half.sign_future]
    at l r ⊢
  · exact ⟨mem_uIcc_of_le (by linarith) (by linarith),mem_uIcc_of_ge (by linarith) (by linarith)⟩
  · exact ⟨mem_uIcc_of_ge (by linarith) (by linarith),mem_uIcc_of_le (by linarith) (by linarith)⟩

lemma depth (h : Hy Half) : Across P (rim P h) := by
  have l := stop_part g.seam stop_left g.rims.left
  have t := stop_part g.seam stop_right g.rims.right
  filter_upwards [l,t] with _ l t
  dsimp only [InRim,OutRim,rim] at l t ⊢
  revert l t
  cases h <;> cases P.h <;> rintro l t <;> first | exact l | exact t

lemma across (j : Inner P h u) : Across P u :=
  stop_part g.seam (g.depth h) j

lemma band (h : Hy Half) (i : Across P u) (l : Stop P.q v (rim P h))
    (m : Stop (rim P h) v u) : Outer P.s (pathX P u) := by
  have d : Ev (|rim P h-P.q| ≤ |u-P.q|) := by
    filter_upwards [l,m] with _ d f
    simp only [mem_uIcc] at d f
    rcases d with d|d <;> rcases f with f|f <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (u-P.q),neg_le_abs (u-P.q)]
  exact g.away i (by tune [d,rim_span P h])

lemma close (j : Central P) : Goal P := by
  have x : MatchAt P (root P) (InRim P) := by
    refine ((g.germinate.graft stop_left).part stop_right g.rims.left).carry ?_ g.launch
    intro u i
    have k := stop_part (show Across P P.l from stop_left) (g.depth P.h.op) i
    exact g.germinate.outside k (g.band P.h.op k g.rims.left (i.mono (fun d => by rw [uIcc_comm]; exact d)))
  refine ((g.shoot.graft stop_right).part g.rims.right stop_right).carry ?_ (j x)
  intro u i
  have k := stop_part (g.depth P.h) stop_right i
  exact g.shoot.outside k (g.band P.h k g.rims.right i)

end Ripe

end

/-!
# Calyx — Weak lens estimates: curved frame in central window
-/

section

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout.

set_option linter.unusedSectionVars false

open _root_.Matrix

lemma tilt {t x y : Hy (V 4)} {h : Hy Half}
    (i : Halo 2 {t | rad (sp t) < t 0} t)
    (k : Ev (0 ≤ h.sign * (t ⬝ᵥ x)))
    (d : ‖y-x‖ ≺[mac] 1+‖y‖) : Phase.Side h y := by
  let D : Hy ℝ := 1+rad y ^ 2
  let e : Hy ℝ := t ⬝ᵥ (y-x)
  have m : D ≐ (1+‖y‖)^2 := by unfold D; ugrow [rad_norm y]
  have p : e ≺[mac] (1+‖y‖) := by
    change dotProductB t (y-x) ≺[mac] (1+‖y‖)
    vgrow [d,i.bound]
  refine ⟨t-(e/D) • y, temporal_of_halo (i.perturb_norm ?_), ?_⟩
  · simp only [sub_sub_cancel_left, norm_neg,norm_smul, Real.norm_eq_abs]
    ugrow [p,m]
  · have w : Ev ((t-(e/D) • y) ⬝ᵥ y = t ⬝ᵥ x + e/D) := by
      refine .of_forall (by
        intro
        rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,← rad_sq]
        dsimp only [D,e]; rw [dotProduct_sub]
        field_simp; ring)
    have l : Ev (-h.sign * ((t-(e/D) • y) ⬝ᵥ y) ≤ -h.sign * (e/D)) := by
      filter_upwards [k,w] with _ k w
      rw [w]; linarith
    have q : Ev (0 ≤ max 0 (-h.sign * ((t-(e/D) • y) ⬝ᵥ y)) ∧
        max 0 (-h.sign * ((t-(e/D) • y) ⬝ᵥ y)) ≤ |-h.sign * (e/D)|) :=
      l.mono fun l => ⟨le_max_left ..,max_le (abs_nonneg _) (l.trans (le_abs_self _))⟩
    tune [q,p,m,sign_bound h]

variable {P : Hy Pod} {z : Hy (V 4)} {h : Hy Half} {u : Hy ℝ}

abbrev Pool (P : Hy Pod) (z : Hy (V 4)) := ‖z-P.v.x‖ ≲[poly] radius

abbrev Pond (P : Hy Pod) (h : Hy Half) (z : Hy (V 4)) :=
  Pool P z ∧ Ev (0 ≤ h.sign * (z 0-P.v.x 0))

abbrev δ (P : Hy Pod) (z : Hy (V 4)) : Hy ℝ := r + ‖z-P.v.x‖

lemma bounds (i : Pool P z) :
    Ev (0 < δ P z) ∧ r ≲ δ P z ∧ δ P z ≲[poly] radius := by
  unfold δ; unfold Pool at i; sprout [i]

lemma δne : Ev (δ P z ≠ 0) := by unfold δ; tune []

lemma Ripe.stage (g : Ripe P) (i : Pool P z) : Stage P.s.d.cap z :=
  g.site.perturb (by unfold Pool at i; sprout [i])

abbrev spot (P : Hy Pod) (u : Hy ℝ) : Hy (V 4) := core (branch P) u

lemma Wet.path_pool (g : Wet P) (j : Inner P h u) :
    Pool P (pathX P u) := by
  have p := g.heart; unfold Heart at p; unfold Pool
  tune [g.distance (g.across j),p,plus_span j]

lemma Wet.water (g : Wet P) (j : Inner P h u) :
    Pond P h (spot P u) := by
  refine ⟨?_, ?_⟩
  · have i : ‖spot P u - pathX P u‖ ≲[poly] mist := by
      simp only [spot,core,pathX,event,tx_dif]
      exact (g.trunk (g.across j)).vfst
    exact (i.trans (by sprout [])).vtrans (g.path_pool j)
  · filter_upwards [g.time,plus_span j] with _ e k
    rw [← e]; exact k.1

abbrev Atlas := V 4 → V 4

abbrev leaf (P : Pod) (Z : Atlas) : Sheet := ⟨Z,P.L⟩

structure Bloom (P : Hy Pod) (Z : Hy Atlas) : Prop extends Wet P where
  chart {z : Hy (V 4)} : Pool P z →
    Flattened P.s.d.g P.s.shell P.v P.k Z z (δ P z)

lemma Wet.blooms (g : Wet P) : ∃ Z, Bloom P Z :=
  let ⟨Z,k⟩ := g.shell.inner P.i g.big g.site.solid.radius
  ⟨Z,g,k _⟩

variable {Z : Hy Atlas}
namespace Bloom

variable (g : Bloom P Z) (i : Pool P z)
include g i

lemma chartJet : BJet poly ((δ P z)^2) (δ P z) (Z-P.panel.Z) z :=
  (g.chart i).chart.boost mb (g.stage i).solid δne

lemma baseJet : BJet poly ((δ P z)^2) (δ P z) (P.s.model - (leaf P Z).flat) z := by
  refine (((g.chart i).base.boost mb (g.stage i).solid δne).map mat).congr ?_
  exact .of_forall (.of_forall (fun y => by simp only [probe]; rw [map_sub,Pulse.mat_bg]; rfl))

lemma shard : BJet poly (r^(1.79:ℝ)) r (met P.s.shell-(leaf P Z).variant r P.k) z := by
  have b := ((g.chart i).incr.boost mb (g.stage i).solid (by tune [])).map mat
  refine (b.mono (by sprout [bounds i])).congr ?_
  exact .of_forall (.of_forall (fun y => by simp only [probe]; rw [map_sub,Pulse.mat_action]; rfl))

lemma cd (j : ℕ) : Ev (ContDiffAt ℝ j Z z) := by
  filter_upwards [(g.chartJet i).regular δne j] with _ k
  rw [← sub_add_cancel Z P.panel.Z]
  exact k.add ((panel_cd _ _).contDiffAt)

lemma unfoldF :
    BJet poly (δ P z) (δ P z) (fun y => (leaf P Z).F y - P.v.E⁻¹) z := by
  have j := (((g.chartJet i).fder δne).map (matCL 4 4).symm.toContinuousLinearMap).const_smul
    (g.square.length.size.1.mono mb)
  refine BJet.congr_f (f := fun y => P.v.L •
    (matCL 4 4).symm (fderiv ℝ (Z-P.panel.Z) y)) (j.mono (by tune [])) ?_
  filter_upwards [g.cd i 1,g.square.F] with _ k l
  filter_upwards [around_diff (k := 0) k] with y d
  rw [← l y,fderiv_sub d (panel_der _ _).differentiableAt,← matCL_jacmat,← matCL_jacmat,
    map_sub,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply, smul_sub]
  rfl

lemma staff :
    Sheet.Staff poly (δ P z) (leaf P Z) z := by
  have j := g.unfoldF i
  exact ⟨mb,δne,g.square.length,g.cd i,
    g.square.basis.upright.halo.perturb_norm (by sprout [j.value,bounds i]),
    (AllJetAt.const (g.square.basis.inv_bound.mono mb)).change_by
      (j.mono (by sprout [bounds i]))⟩

lemma short : Sheet.Staff poly r (leaf P Z) z :=
  (g.staff i).restrict (by tune []) (by tune [bounds i])

lemma unfoldArg :
    BJet poly ((δ P z)^2/r) r ((leaf P Z).arg r-P.panel.arg r) z :=
  ((((g.chartJet i).restrict δne (by tune [bounds i])).const_smul
    (c := r⁻¹) .rfl).mono (by tune [])).congr
    (.of_forall (.of_forall (fun _ => (smul_sub ..).symm)))

lemma distortion : ‖(leaf P Z).arg r z - P.panel.arg r z‖ ≺[mac] (δ P z)/r := by
  have j := (g.unfoldArg i).value
  simp only [Pi.sub_apply] at j
  sprout [j,bounds i]

lemma size : (1 + ‖(leaf P Z).arg r z‖) ≐[mac] δ P z/r := by
  have j : Ev (|‖(leaf P Z).arg r z‖ - ‖P.panel.arg r z‖| ≤
      ‖(leaf P Z).arg r z - P.panel.arg r z‖) :=
    .of_forall (abs_norm_sub_norm_le ..)
  have k : Phase.M (P.panel.arg r z) ≐[mac] δ P z/r := g.square.M r_pos z
  tune [j,k,M_size (P.panel.arg r z),g.distortion i]

lemma M : Phase.M ((leaf P Z).arg r z) ≐[mac] δ P z/r := by
  tune [g.size i,M_size ((leaf P Z).arg r z)]

omit i in
lemma side (j : Pond P h z) : Phase.Side h ((leaf P Z).arg r z) :=
  tilt g.square.basis.time (g.square.direction r_pos j.2) (by tune [g.distortion j.1,g.size j.1])

end Bloom

structure Floret where
  Z : Atlas
  a : ℝ
  n : V 3

variable {F : Hy Floret}

section
variable (P : Pod) (F : Floret)

abbrev folio := leaf P F.Z
abbrev plane := (folio P F).plane F.a F.n
abbrev waveAt (r : ℝ) (h : Half) := (folio P F).wave r F.a (P.H h F.n)
abbrev carrier := (folio P F).carrier F.a F.n
abbrev noteP (z : V 4) := sp (carrier P F z)

end

structure Botanic (P : Hy Pod) (F : Hy Floret) : Prop extends Bloom P F.Z where
  octave : Plus F.a
  sky : Ev (rad F.n = 1)
  plays : Hit P → Ev (F.a=P.a ∧ F.n=P.n)
  alt : ¬ Hit P → Ev (P.e.2 = noteP P F (pathX P P.q))

lemma Wet.seam_pool (g : Wet P) : Pool P (pathX P P.q) :=
  g.path_pool (h := .future) stop_left

lemma Wet.music (g : Wet P) : ∃ F, Botanic P F := by
  obtain ⟨Z,h⟩ := g.blooms
  by_cases m : Hit P
  · exact ⟨⟨Z,P.a,P.n⟩,h,g.freq,g.unit,fun _ => .of_forall ⟨rfl,rfl⟩,fun i => (i m).elim⟩
  · obtain ⟨a,n,i,j,k⟩ := (h.staff g.seam_pool).span g.entrance
    exact ⟨⟨Z,a,n⟩,h,i,j,fun l => (m l).elim,fun _ => k.mono Eq.symm⟩

namespace Botanic

variable (g : Botanic P F) (i : Pool P z)
include g i

lemma fixedJet :
    BJet poly (δ P z) (δ P z) (fun y => noteP P F y - F.a • P.v.pitch F.n) z := by
  have hs : ‖seed F.n‖ ≲[poly] 1 :=
    ((sphere_halo g.sky).map (f := seed)
      (fun _ _ => continuousAt_const.tx continuousAt_id.neg) (mapsTo_univ _ _)).bound.mono mb
  have j := ((((g.unfoldF i).map transposeL).bilinear mulVecB (.const hs)).const_smul
    ((g.octave.div g.square.length).size.1.mono mb)).map (spCLM 3)
  refine (j.mono (by tune [])).congr ?_
  refine .of_forall (.of_forall (fun y => ?_))
  simp only [probe,← readout_pitch,map_sub]
  rw [_root_.sub_apply,smul_sub,map_sub]; rfl

lemma noteJet : BJet poly 1 (δ P z) (noteP P F) z :=
  ((g.staff i).carrierJet g.octave g.sky).map (spCLM 3)

lemma noteSolid : Solid (noteP P F z) := (g.staff i).solid g.octave g.sky

lemma noteD : BJet poly 1 (δ P z) (fderiv ℝ (noteP P F)) z := by
  simpa only [fder_shift] using ((g.fixedJet i).fder δne).mono
    (show _ ≲[poly] 1 by tune [])

lemma noteOsc : AllOsc poly r (probe r (noteP P F) z) 0 :=
  (((g.noteD i).restrict δne (by tune [bounds i])).oscillate_of_fder
    ((g.noteJet i).regular δne)).mono (by tune [])

lemma spat_note : Ev (spat (plane P F) =ᶠ[𝓝 z] noteP P F) :=
  ((g.staff i).planeGrad F.a F.n).mono fun j => j.mono fun _ k => congrArg sp k

lemma lip {y : Hy (V 4)} (k : Pool P y) :
    ‖noteP P F z-noteP P F y‖ ≲[poly] ‖z-y‖ := by
  refine (lip_seg (A := 1) ?_).trans (by tune [])
  intro w hw
  have l : Pool P w := (segment_bound hw (i.vtrans k.vsymm)).vtrans k
  exact ⟨((g.noteJet l).regular δne 1).mono (fun j => j.differentiableAt (by simp)),
    (g.noteD l).value⟩

lemma residual :
    BJet poly ((δ P z)^2) (δ P z) (defect P.s.model (plane P F)) z := by
  have s := g.staff i
  have e := s.planeGrad F.a F.n
  have d : Halo 2 waveSet ((folio P F).flat z,grad (plane P F) z) :=
    (s.waveHalo g.octave g.sky).congr (e.mono fun k => by rw [k.eq_of_nhds])
  have j := defect_perturb d mb s.flatJet
    ((s.carrierJet g.octave g.sky).congr_f e) (g.baseJet i) (by sprout [bounds i])
  exact j.congr_f ((s.plane_eq g.octave g.sky).mono fun k =>
    k.mono fun _ l => by rw [Pi.sub_apply,l]; exact (sub_zero _).symm)

lemma follows : Score poly poly P.s.model (plane P F) z 1 radius where
  cd := (g.staff i).planeCd _ _ 2
  solid := (g.noteSolid i).congr ((g.spat_note i).mono fun k => k.eq_of_nhds.symm)
  bend := by
    tune [ (g.spat_note i).mono (fun k => congrArg (norm (E := V 4 →L[ℝ] V 3)) k.fderiv_eq),(g.noteD i).value]
  background := (g.station.jet (g.stage i)).osc.deriv_value.mono mb
  resid := ((g.residual i).fder δne).value.trans (by tune [bounds i])

omit i

lemma pitch_start :
    ‖P.e.2-noteP P F (pathX P P.q)‖ ≲[poly] radius^2 := by
  by_cases m : Hit P
  · have e : Ev (P.e.2=F.a • P.v.pitch F.n) := by
      filter_upwards [g.plays m,g.pitch] with _ l k
      rw [l.1,l.2]; exact k
    refine (((g.fixedJet g.seam_pool).value.vsymm).vleft e).trans ?_
    unfold δ; unfold Hit at m
    sprout [m,g.distance g.seam]
  · tune [(g.alt m).mono (fun k => show ‖P.e.2-noteP P F (pathX P P.q)‖ = 0 by simp [k])]

lemma pitch_path (j : Inner P h u) :
    ‖(path P u).2 - noteP P F (pathX P u)‖ ≲[poly] radius^2 := by
  have w : Coeff poly poly P.q (rim P h) (fun _ => 1) := by
    refine ⟨.of_forall (Rate.const _ _ zero_le_one), fun C _ c => ?_⟩
    simp only [charge_const,mul_one]
    have k : Ev (C*|rim P h-P.q| ≤ 1) := by sprout [rim_span P h,c]
    ugrow [k.mono (fun k => And.intro (Real.exp_pos (C*|rim P h-P.q|)) (Real.exp_le_exp.mpr k))]
  refine (tracking g.station.arena mb (fun _ k => g.path_trip (g.across k)) w
    (Bill.const (by sprout []) (by sprout [rim_span P h]))
    (fun _ k => g.follows (g.path_pool k)) ?_ j).vright
    ((g.spat_note (g.path_pool j)).mono fun k => k.eq_of_nhds)
  simp only [ray_self]
  exact g.pitch_start.vright ((g.spat_note g.seam_pool).mono fun k => k.eq_of_nhds.symm)

lemma hears (j : Inner P h u) {e : Hy Phase} (i : Pool P (tx u e.1))
    {A : Hy ℝ} (l : radius^2 ≲[poly] A) (m : ‖e-path P u‖ ≲[poly] A) :
    ‖e.2-noteP P F (tx u e.1)‖ ≲[poly] A := by
  refine (m.vsnd.vtrans ((g.pitch_path j).trans l)).vtrans
    ((g.lip i (g.path_pool j)).trans ?_).vsymm
  simp only [pathX,event,tx_dif]
  exact m.vfst

end Botanic

/-- Price of the pulse gradient away from vertex. -/
abbrev scent (P : Hy Pod) (z : Hy (V 4)) : Hy ℝ := r^(1.49:ℝ)/δ P z

lemma scent_size (i : Pool P z) :
    Ev (0 < scent P z) ∧ scent P z ≲[poly] r^(0.49:ℝ) := by
  unfold scent; tune [bounds i]

abbrev variant (P : Hy Pod) (F : Hy Floret) : Hy Met := (folio P F).variant r P.k

abbrev sash (P : Hy Pod) (F : Hy Floret) (h : Hy Half) : Hy (V 4 → ℝ) :=
  waveAt P F r h - plane P F

namespace Botanic

variable (g : Botanic P F) (j : Pond P h z)
include g j

lemma note :
    Sheet.Note poly (scent P z) r (folio P F) F.a F.n P.k (P.H h F.n) z :=
  let k : Real.sqrt r / Phase.M ((folio P F).arg r z)^(0.99:ℝ) ≲[poly] scent P z := by
    unfold scent; sprout [g.M j.1,bounds j.1,M_size ((folio P F).arg r z)]
  ⟨g.short j.1,by tune [scent_size j.1],g.octave,g.sky,
    ((g.score.size _).mono_budget subp_poly).mono k,
    ((g.score.small g.sky (g.side j)).mono_budget subp_poly).mono k,
    fun n => (g.wave_cd g.sky h n).mono fun d => d.contDiffAt⟩

lemma sashCd (n : ℕ) : Ev (ContDiffAt ℝ n (sash P F h) z) :=
  filter_all _ => (¡((g.note j).waveCd n)).sub ¡((g.note j).planeCd F.a F.n n)

lemma sash_eq : Ev (grad (sash P F h) =ᶠ[𝓝 z] grad (waveAt P F r h) - carrier P F) := by
  have n := g.note j
  filter_upwards [n.waveCd 1,n.planeCd F.a F.n 1,n.planeGrad F.a F.n] with _ a b c
  filter_upwards [around_diff (k := 0) a,around_diff (k := 0) b,c] with y a b c
  rw [Pi.sub_apply]
  change _ = _ - (folio P F).carrier _ _ _
  rw [← c]
  funext i
  unfold grad pd sash
  rw [fderiv_sub a b]; rfl

lemma sashJet : BJet poly (scent P z) r (grad (sash P F h)) z :=
  (g.note j).bendJet.congr_f (g.sash_eq j)

/-- The formal shifted Hamiltonian with both momentum and metric in their frame
versions. -/
lemma eik :
    BJet poly (r * scent P z) r (fun y => grad (sash P F h) y 0 +
      (ham ((folio P F).flat y + variant P F y) (noteP P F y + spat (sash P F h) y) -
       ham ((folio P F).flat y) (noteP P F y))) z := by
  have k := ((g.note j).transfer ((g.score.error g.sky (g.side j)).mono_budget subp_poly))
  have d : r ^ (1.5 : ℝ) / Phase.M ((folio P F).arg r z)^(0.99:ℝ) ≲[poly] r*scent P z := by
    unfold scent; sprout [g.M j.1,bounds j.1,M_size ((folio P F).arg r z)]
  refine BJet.congr_f (k.mono d) ?_

  filter_upwards [g.sash_eq j,(g.note j).plane_zero g.octave g.sky] with _ a b
  filter_upwards [a,b] with y a b
  change carrier P F y 0 + ham ((folio P F).flat y) (noteP P F y) = 0 at b
  rw [spat,a,Pi.sub_apply,Pi.sub_apply,sp_sub]
  have e : sp (carrier P F y) = noteP P F y := rfl
  rw [e,add_sub_cancel,eq_neg_of_add_eq_zero_left b]
  rw [sub_neg_eq_add,add_assoc,add_sub_cancel]
  rfl

end Botanic

end

/-!
# Frond — Weak central passage: canonical transformation and pricing
-/

section

abbrev Form := V 4 → ℝ

def lower (S : Form) (p : State) : Phase :=
  (p.2.1,p.2.2-spat S (scene p))

def raise (S : Form) (p : State) : State :=
  (p.1,p.2.1,p.2.2+spat S (scene p))

def bend (g : Met) (S : Form) (p : State) : ℝ :=
  grad S (scene p) 0 + symbol g (raise S p)

def swing (g : Met) (S : Form) : Drift := fun u p =>
  canonical (fderiv ℝ (bend g S) (u,p))

lemma raise_lower (S : Form) (p : State) : raise S (p.1,lower S p) = p :=
  Prod.ext rfl (Prod.ext rfl (sub_add_cancel ..))

lemma symbol_diff {g : Met} {p : State} (hp : p ∈ domain g) :
    DifferentiableAt ℝ (symbol g) p :=
  (cd_ham (n := 1) hp.1.sliced hp.2).differentiableAt (by simp) |>.comp p
    (((hp.1.cd.differentiableAt (by simp)).comp p scene.differentiableAt).prodMk
      differentiableAt_snd.snd)

lemma swing_lower {g : Met} {S : Form} {p : State} (hp : p ∈ domain g)
    (gs : ContDiffAt ℝ 2 S (scene p)) :
    swing g S p.1 (lower S p) = fderiv ℝ (lower S) p (1,field g p) := by
  let B := fderiv ℝ (grad S) (scene p)
  have d : HasFDerivAt (grad S) B (scene p) :=
    ((gs.grad (k := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  let q := (p.1,lower S p)
  have i := hasFDerivAt_id (𝕜 := ℝ) p
  have j := hasFDerivAt_id (𝕜 := ℝ) q
  have lo : HasFDerivAt (lower S) _ p :=
    i.snd.fst.prodMk (i.snd.snd.sub
      (((spCLM 3).hasFDerivAt.comp _ d).comp p scene.hasFDerivAt))
  have dg : HasFDerivAt (grad S ∘ scene) _ q := (show HasFDerivAt _ _ (scene q) from d).comp q scene.hasFDerivAt
  have hi : HasFDerivAt (raise S) _ q :=
    j.fst.prodMk (j.snd.fst.prodMk (j.snd.snd.add
      ((spCLM 3).hasFDerivAt.comp q dg)))
  have de : HasFDerivAt (symbol g) (fderiv ℝ (symbol g) p) (raise S q) := by
    rw [raise_lower]
    exact (symbol_diff hp).hasFDerivAt
  have mid : HasFDerivAt (bend g S) _ q :=
    ((ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp q dg).add
      (de.comp q hi)
  rw [swing,lo.fderiv,mid.fderiv]
  refine (canonical_eq (fun x v => ?_)).symm
  change B (tx 0 x) 0 + fderiv ℝ (symbol g) p (0,x,v+sp (B (tx 0 x))) =
    v ⬝ᵥ (field g p).1 - ((field g p).2-sp (B (tx 1 (field g p).1))) ⬝ᵥ x
  rw [horizontal hp,add_dotProduct,sub_dotProduct]
  have e := grad_symm gs (tx 0 x) (tx 1 (field g p).1)
  rw [dot_tx,dot_tx] at e
  dsimp only [B]
  linarith

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout.

set_option linter.unusedSectionVars false

open scoped _root_.ContDiff

@[elab_without_expected_type]
lemma mixed {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set E} {x : Hy X} {V U J K : Hy (X → E)}
    {k : ℕ} {A B C : Hy ℝ}
    (H : E → ℝ) (h : Halo 2 s (V x))
    (cd : ∀ y ∈ s, ContDiffAt ℝ ∞ H y)
    (v : AllJetAt poly 1 V x)
    (a : AllJetAt poly A (fun y => U y-V y) x)
    (b : AllJetAt poly B K x)
    (d : AllJetAt poly A (fun y => J y-K y) x)
    (p : JetAt poly k C (fun y => J y-K y) x)
    (ha : A ≺[poly] 1) (hb : B ≺[poly] 1) (hc : A*B ≲[poly] C) :
    JetAt poly k C (fun y =>
      (H (U y + J y) - H (U y)) - (H (V y+K y)-H (V y))) x := by
  let t := (fun z : E => (z,z)) '' s
  have i : Halo 2 t (V x+K x,V x) := by
    refine (h.map (fun _ _ => continuousAt_id.prodMk continuousAt_id) (mapsTo_image _ _)).perturb_norm
      (.vpair ?_ (by simp; tune []))
    simp; tune [b.val,hb]
  have reg : ∀ y ∈ t, ContDiffAt ℝ ∞ (chord H) y := by
    rintro _ ⟨z,l,rfl⟩
    exact contDiffAt_chord (by simpa using cd z l) (by simp)
  let f : Hy (X → E × E) := fun y => (U y+J y,U y)
  let g : Hy (X → E × E) := fun y => (V y+K y,V y)
  have good : AllJetAt poly 1 g x := (v.add (b.mono (by tune [hb]))).prodMk v
  have diff : AllJetAt poly A (fun y => f y-g y) x :=
    ((a.add d).congr (.of_forall (.of_forall (fun _ => add_sub_add_comm ..)))).sub_pair a
  have jump := i.diff_jet (g := g) mb (chord H) reg good diff ha
  have total : AllJetAt poly 1 f x := good.change_by (diff.mono (by tune [ha]))
  have both : Halo 2 t (f x) := i.perturb_norm (by tune [diff.val,ha])
  have left := ((both.allJetAt reg).mono_budget mb).after total.osc
  have eq (l : Hy (X → E × E)) (w : Halo 2 t (l x)) (j : AllJetAt poly 1 l x) :
      Ev (∀ᶠ y in 𝓝 x, chord H (l y) ((l y).1 - (l y).2) = H (l y).1 - H (l y).2) := by
    have m : Ev (∀ᶠ y in 𝓝 (l x), chord H y (y.1-y.2) = H y.1-H y.2) := by
      refine w.ev (p := fun u => ∀ᶠ y in 𝓝 u, chord H y (y.1-y.2)= H y.1-H y.2) ?_
      rintro _ ⟨z,n,rfl⟩
      exact eventually_eventually_nhds.mpr
        (eventually_chord_apply_sub (by simpa using (cd z n).of_le (m := 1) (by simp)))
    exact filter_all _ => (¡((j 0).cd)).continuousAt.eventually ¡m
  refine ((((jump.clm_apply b).mono hc) k).add (((left k).clm_apply p ?_).mono (by tune []))).congr ?_
  · exact .const ..
  · filter_upwards [eq f both total,eq g i good] with _ m n
    filter_upwards [m,n] with y m n
    simp only [f,g,add_sub_cancel_left] at m n ⊢
    rw [←m,←n,_root_.sub_apply,map_sub]
    abel

variable {P : Hy Pod} {F : Hy Floret} {h : Hy Half}
  {z : Hy (V 4)} {x : Hy State} {A C : Hy ℝ} {k : ℕ}

lemma Botanic.distill (g : Botanic P F) (i : Pool P z)
    (lo : r^(1.79:ℝ) ≲[poly] C)
    (j : PJet poly k C r (met P.s.w) z) :
    PJet poly k C r ((P.s.actual-P.s.model)-variant P F) z := by
  have s := (g.stage i).solid
  have e : Ev ((P.s.actual-P.s.model)-variant P F =ᶠ[𝓝 z]
      ((met P.s.shell-variant P F) + P.s.π) + met P.s.w) := by
    filter_upwards [g.waves s] with _ a
    filter_upwards [a] with y b
    simp only [Pi.sub_apply,Pi.add_apply,Seed.K] at b ⊢
    have m : P.s.actual y = met P.s.G y + P.s.π y := map_add mat _ _
    rw [m]
    grind
  apply PJet.congr_f _ e
  exact ((((g.shard i).mono lo).add ((g.tiny s).slack (by tune [lo]))) k).add j

@[elab_without_expected_type]
lemma sniff {m : Hy Met}
    (w : PJet poly k C r m (scene x)) :
    PJet poly k C r (fun y => (m (scene y), (0 : V 3))) x :=
  (PJet.plot nz ((AllOsc.affine x r).map scene k)
    (w.congr_center (.of_forall (by simp)))).prodMk .zero

structure Whiff (P : Hy Pod) (F : Hy Floret) (h : Hy Half) (x : Hy State) (A : Hy ℝ) : Prop
    extends Botanic P F where
  low : radius^2 ≲[poly] A
  small : A ≺[poly] 1
  pond : Pond P h (scene x)
  close : ‖x.2.2-noteP P F (scene x)‖ ≲[poly] A

namespace Whiff

abbrev start (P : Pod) (x : State) := (P.s.model (scene x), x.2.2)

abbrev ideal (P : Pod) (F : Floret) (x : State) :=
  ((folio P F).flat (scene x),noteP P F (scene x))

abbrev step (m : Met) (S : Form) (x : State) := (m (scene x), spat S (scene x))

variable (g : Whiff P F h x A)
include g

lemma mark : Mark P.s.d.cap x.1 x.2 :=
  ⟨g.stage g.pond.1,(g.noteSolid g.pond.1).perturb (by tune [g.close,g.small])⟩

lemma mismatch :
    BJet poly A r (fun y => start P y - ideal P F y) x := by
  have i := g.pond.1
  have u : AllOsc poly r (probe r (fun y => noteP P F (scene y)) x) 0 := by
    refine ((AllOsc.affine x r).map scene).probe_after ?_ nz
    simpa only [smul_zero,add_zero] using g.noteOsc i
  have k := boost_pull scene (x := x) (R := r) ((g.baseJet i).restrict δne (by tune [bounds i]))
  exact (k.mono (by sprout [bounds i,g.low])).prodMk
    ((((AllOsc.affine x r).snd.snd.sub u).mono (by sprout [g.low])).jet
      (by simpa only [probe_zero,smul_zero,add_zero] using g.close))

lemma loss (lo : r^(1.79:ℝ) ≲[poly] C)
    (j : PJet poly k C r (met P.s.w) (scene x)) :
    PJet poly k C r
      (step (P.s.actual-P.s.model) (sash P F h) - step (variant P F) (sash P F h)) x :=
  (sniff (x := x) (g.distill g.pond.1 lo j)).congr (.of_forall (.of_forall fun _ =>
    Prod.ext rfl (sub_self _)))

lemma scent_symbol (lo : r^(1.79:ℝ) ≲[poly] C)
    (hc : A*scent P (scene x) ≲[poly] C)
    (j : PJet poly k C r (met P.s.w) (scene x)) :
    PJet poly k C r (bend P.s.actual (sash P F h)-symbol P.s.model) x := by
  have n := g.note g.pond
  have i := g.pond.1
  have v : BJet poly 1 r (ideal P F) x :=
    (boost_pull scene (x := x) n.flatJet).prodMk
      ((boost_pull scene (x := x) n.crJet).map (spCLM 3))
  have b : BJet poly (scent P (scene x)) r (step (variant P F) (sash P F h)) x :=
    (boost_pull scene (x := x) n.variantJet).prodMk
      ((boost_pull scene (x := x) (g.sashJet g.pond)).map (spCLM 3))
  have a := mixed (x := 0) (A := A) (V := probe r (ideal P F) x) (U := probe r (start P) x)
    (K := probe r (step (variant P F) (sash P F h)) x)
    (J := probe r (step (P.s.actual-P.s.model) (sash P F h)) x)
    (fun y => ham y.1 y.2)
    ((n.sound.halo.prod (g.noteSolid i).halo).congr (.of_forall (by intro; simp only [probe_zero])))
    (fun _ m => cd_ham m.1 m.2) v g.mismatch b
    (fun t => g.loss (by sprout [g.low]) (((g.wJet (g.stage i).solid).mono (by sprout [g.low])) t))
    (g.loss lo j) g.small (by tune [scent_size i]) hc
  refine (((boost_pull scene (x := x) (g.eik g.pond)).mono (by sprout [hc,g.low]) k).add a).congr ?_
  refine .of_forall (.of_forall (fun y => ?_))
  have m (z : State) : scene (raise (sash P F h) z) = scene z := rfl
  simp only [probe,step,start,Prod.fst_add,Prod.snd_add,bend,symbol,Pi.sub_apply,m,
    add_sub_cancel,ideal,Function.comp_apply]
  simp only [raise,Prod.snd_add]
  abel

lemma force (lo : r^(1.79:ℝ) ≲[poly] C)
    (hc : A*scent P (scene x) ≲[poly] C)
    (j : PJet poly (k+1) C r (met P.s.w) (scene x)) :
    PJet poly k (r⁻¹*C) r (Function.uncurry (swing P.s.actual (sash P F h)) -
      field P.s.model) x := by
  have a := g.scent_symbol lo hc j
  refine PJet.congr_f (f := fun y => canonical (fderiv ℝ
    (bend P.s.actual (sash P F h)-symbol P.s.model) y)) ((a.fder nz).map canonical) ?_
  filter_upwards [a.regular nz,(g.mark.domain g.station.arena)] with _ c d
  filter_upwards [around_diff c,(isOpen_domain _).mem_nhds d] with y c d
  have i := symbol_diff d
  have l : DifferentiableAt ℝ (bend P.s.actual (sash P F h)) y := by simpa using c.add i
  rw [Pi.sub_apply,(field_symbol d).eq_of_nhds,fderiv_sub l i,map_sub]
  rfl

lemma swing_cd (j : ℕ) :
    Ev (ContDiffAt ℝ j (Function.uncurry (swing P.s.actual (sash P F h))) x) := by
  have t := (g.force (k := j) (C := 1) (by tune [])
    (by tune [g.small,scent_size g.pond.1])
    (((g.wJet (g.stage g.pond.1).solid).mono (by tune [])) _)).regular nz
  filter_upwards [t,(g.station.easy g.mark false j).cd] with _ c d
  change ContDiffAt ℝ j (field P.s.model) x at d
  simpa using c.add d

end Whiff

abbrev knit (P : Hy Pod) (F : Hy Floret) (h : Hy Half) : Hy Drift :=
  Function.curry (lower (sash P F h))

abbrev danced (P : Hy Pod) (F : Hy Floret) (h : Hy Half) : Hy Drift :=
  swing P.s.actual (sash P F h)

abbrev garland (P : Hy Pod) (F : Hy Floret) (h : Hy Half) : Hy TrailMap :=
  don (knit P F h) (branch P)

abbrev knot (P : Hy Pod) (F : Hy Floret) (h : Hy Half) (u : Hy ℝ) : Hy State :=
  (u,garland P F h u 0)

namespace Botanic
open SmoothBranching.Rig.Optic.Extensions

variable {u : Hy ℝ}
variable (g : Botanic P F)
include g

lemma damp (i : Inner P h u) :
    ‖garland P F h u 0 - path P u‖ ≲[poly] mist := by
  have w := g.water i
  have c : ‖spat (sash P F h) (spot P u)‖ ≲[poly] mist :=
    BJet.value (f := spat (sash P F h)) (s := r)
      (((g.sashJet w).map (spCLM 3)).mono (by sprout [scent_size w.1]))
  refine .vtrans (.vpair (by change ‖(branch P u 0).1 - (branch P u 0).1‖ ≲[poly] mist; simp; tune []) ?_)
    (g.trunk (g.across i))
  change ‖_ - spat _ (spot P u) - _‖ ≲[poly] mist
  simpa

lemma must (i : Inner P h u) : Whiff P F h (knot P F h u) mist :=
  ⟨g,by sprout [],by sprout [],g.water i,
    g.hears (e := garland P F h u 0) i (g.water i).1 (by sprout []) (g.damp i)⟩

lemma transform (i : Inner P h u) :
    PetalMap P.s.actual (danced P F h) (knit P F h) u (branch P u 0) where
  field := (g.must i).swing_cd
  map j := by
    filter_upwards [(g.sashJet (g.water i)).regular nz j] with _ d
    exact contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.sub
      (scene.contDiff.contDiffAt.opticThen d.sp))
  carries := by
    filter_upwards [g.sashCd (g.water i) 2,(g.raw.mark (g.across i)).domain g.day] with _ c d
    filter_upwards [scene.continuous.continuousAt.eventually (c.eventually (by simp)),
      (isOpen_domain _).mem_nhds d] with y c d
    exact swing_lower d c

lemma peel (h : Hy Half) :
    Rejoin (garland P F h (rim P h)) (branch P (rim P h)) := by
  let u : Hy ℝ := rim P h
  have i := g.water (h := h) stop_right
  have d : radius ≲ δ P (spot P u) := by
    have m : Ev (spot P u 0 - P.v.x 0 = rim P h-P.q) :=
      g.time.mono fun k => by rw [← k]; rfl
    unfold δ; tune [m,time_sub (spot P u) P.v.x,rim_span P h]
  have v : scent P (spot P u) ≲[poly] dust := by unfold scent; sprout [d]
  refine Rejoin.of_inverse (f := knit P F h u) ?_ (.of_forall .rfl) ?_
  · filter_upwards [g.raw.routes.cd (g.depth h) 0] with _ c
    exact c.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  · have a := ((AllOsc.const u).prodMk
      (AllOsc.affine (branch P u 0) r)).map scene (β := poly) (x := 0)
    have j := BJet.plot nz a (((g.sashJet i).congr_center (.of_forall (by intro; rw [smul_zero,add_zero]; rfl))).mono v)
    refine (AllJetAt.zero.prodMk (j.map (spCLM 3)).neg).congr (.of_forall (.of_forall fun _ =>
      Prod.ext (sub_self _) (sub_sub_cancel_left _ _)))

end Botanic

/-! ### Paying on either half -/

variable {a t u : Hy ℝ} {p : Hy Pattern}

abbrev wreath (P : Hy Pod) (F : Hy Floret) (h : Hy Half) : Hy (State → Phase) :=
  Function.uncurry (danced P F h)-field P.s.model

structure Spray (P : Hy Pod) (F : Hy Floret) (h : Hy Half) (a t : Hy ℝ) : Prop
    extends Botanic P F where
  l : Inner P h a
  rgt : Inner P h t

namespace Spray

variable (g : Spray P F h a t)
include g

lemma part (i : Stop a t u) : Inner P h u := stop_part g.l g.rgt i

lemma span : t-a ≲ radius := by tune [span_bound g.l g.rgt,rim_span P h]

lemma flower : Flower P.s.d.cap P.s.actual a t (branch P) :=
  g.raw.part (g.across g.l) (g.across g.rgt)

lemma compare (j : Kernel P p) :
    Compare P.s.d.cap P.s.model (danced P F h) a t (branchRef P p) (garland P F h) :=
  ⟨((j.graft (j.depth h)).bud).part g.l g.rgt,
    g.flower.don (fun _ i => g.transform (g.part i)),
    fun i =>
      (g.damp (g.part i) |>.trans (by sprout [])).vtrans
        ((j.flowering (g.across (g.part i))).2.vsymm.trans (by sprout []))⟩

variable {B : Hy ℝ}
variable (n : ∀ u : Hy ℝ, Stop a t u → Whiff P F h (knot P F h u) A)
variable (l : A*r^(0.49:ℝ) ≲[poly] B)
include n l

lemma bill (k : ℕ) :
    ∃ q : Hy (ℝ → ℝ), Bill poly B a t q ∧
      ∀ u : Hy ℝ, Stop a t u →
        PJet poly k (q u) r (wreath P F h) (knot P F h u) := by
  have v := g.flower.voyage
  obtain ⟨q,p,w⟩ := g.remainder.quick mb v (by sprout [g.span]) (k+1)
  have c := (((g.toWeakBase.inv_rel v).mono_budget subp_poly).scale (A*r^(1.49:ℝ))
    (A := r*B) (by tune [l])).add (p.mono (by sprout [l,(n _ stop_left).low,g.span]))
  refine ⟨_,(c.mul (x := r⁻¹) (by tune [])).mono (by tune []),?_⟩
  intro u i
  let z : Hy (V 4) := spot P u
  have j := n u i
  have d : Pool P z := j.pond.1
  let C : Hy ℝ := |A*r^(1.49:ℝ)| * (P.s.d.rel r z)⁻¹ + q u
  have e := rel_tick P.s.d z
  have m := p.nn i
  have k : A*scent P z ≲[poly] C := by
    have r' : P.s.d.rel r z ≲[mac] δ P z := rel_at (g.stage d).solid g.big
    unfold scent C
    tune [r',e,m,bounds d]
  have low : r^(1.79:ℝ) ≲[poly] C := by
    unfold scent at k
    sprout [j.low,k,bounds d]
  exact j.force (C := C) low k
    ((((w u z i (by simp [z,spot]; tune []) (.of_forall rfl)).map mat).mono_budget mb).mono
      (by unfold C; tune [e,m]))

lemma bill_cost :
    Settles poly B a t (cost P.s.model (danced P F h) (garland P F h)) :=
  let ⟨_,p,w⟩ := g.bill n l 0
  fun v => p.of_bound v (fun u i => price_one.mpr (w u i).value)

lemma bill_tax (k : ℕ) :
    Settles poly B a t (tax P.s.model (danced P F h) (garland P F h) r k) := by
  obtain ⟨q,p,w⟩ := g.bill n l k
  refine fun v => p.of_bound v (fun u i => tariff_one ?_)
  exact (PJet.plot nz (((AllOsc.const u).prodMk (AllOsc.affine (garland P F h u 0) r)) k)
    ((w u i).congr_center (.of_forall (by intro; rw [smul_zero,add_zero])))).osc

omit n l

lemma carry (j : Kernel P p) (m : Matches (garland P F h a) (branchRef P p a)) :
    Matches (garland P F h t) (branchRef P p t) := by
  have c := g.compare j
  have n (u : Hy ℝ) (i : Stop a t u) :
      Whiff P F h (knot P F h u) (radius^2) := by
    have b := g.bill_cost (fun _ i => g.must (g.part i)) (B := radius^2) (by sprout [])
    have w := c.hike b (m.distance.trans (by sprout [])) i
    have s := g.water (g.part i)
    exact ⟨g.toBotanic,.rfl,by sprout [],s,
      g.hears (e := garland P F h u 0) (g.part i) s.1 .rfl
        (w.vtrans ((j.flowering (g.across (g.part i))).2.trans (by sprout [])))⟩
  have l : radius^2*r^(0.49:ℝ) ≲[poly] dust := by sprout []
  exact c.carry (g.bill_cost n l) (g.bill_tax n l) m stop_right

end Spray

abbrev Unfurl (P : Hy Pod) (F : Hy Floret) :=
  Matches (garland P F P.h.op P.q) (root P) →
  Matches (garland P F P.h P.q) (fruit P)

lemma Botanic.center (g : Botanic P F) (k : Unfurl P F) : Central P := by
  intro m
  have h : Spray P F P.h.op (InRim P) P.q := ⟨g,stop_right,stop_left⟩
  have j := h.carry g.germinate ((g.peel _).symm.link
    ((h.compare g.germinate).bud.petal stop_left) m)
  have l : Spray P F P.h P.q (OutRim P) := ⟨g,stop_left,stop_right⟩
  exact (g.peel _).link ((l.compare g.shoot).bud.petal stop_right)
    (l.carry g.shoot ((k (j.trans (unfold_self _ _ _))).trans (unfold_self _ _ _).symm))

end

/-!
# Seedling — Weak lens estimates: seam crossing
-/

section

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout.

set_option linter.unusedSectionVars false

open _root_.Matrix

variable {P : Hy Pod} {F : Hy Floret}

lemma jump_grad (h : Half) {H : Half → V 4 → ℝ} {w : ℝ} {φ : V 4 → ℝ}
    (d : Differentiable ℝ (H .future)) (p : Differentiable ℝ (H .past))
    (e : H .future - H .past = w • φ) (z : V 4) :
    grad (H h.op) z - grad (H h) z = (-h.sign*w) • grad φ z := by
  have k : grad (H .future) z - grad (H .past) z = w • grad φ z := by
    rw [←grad_scale,←e]
    funext i
    unfold grad pd
    rw [fderiv_sub (d z) (p z)]; rfl
  cases h
  · simpa [Half.op] using k
  · simpa [Half.op] using congrArg Neg.neg k

abbrev stop (P : Hy Pod) : Hy (V 4) := spot P P.q

abbrev castX (P : Hy Pod) : Hy (Phase → V 4) :=
  fun y => tx P.q (branch P P.q y).1

abbrev touch (P : Hy Pod) (F : Hy Floret) : Hy (Phase → Mat 4 4 × V 4) :=
  fun y => ((folio P F).F (castX P y),(folio P F).arg r (castX P y))

abbrev seedFn (P : Hy Pod) (F : Hy Floret) : Hy (Mat 4 4 × V 4 → V 3) :=
  Function.uncurry (P.pollen r F.a F.n)

abbrev scatter (P : Hy Pod) (F : Hy Floret) : Hy (Phase → V 3) :=
  seedFn P F ∘ touch P F

namespace Botanic

variable (g : Botanic P F)
include g

lemma stop_pond (h : Hy Half) : Pond P h (stop P) :=
  g.water stop_left

lemma stop_pool : Pool P (stop P) := (g.stop_pond .future).1

lemma cut : Ev (∀ᶠ z in 𝓝 (stop P),
    spat (sash P F P.h.op) z - spat (sash P F P.h) z =
      seedFn P F ((folio P F).F z,(folio P F).arg r z)) := by
  have i := g.stop_pond P.h.op
  have l := g.stop_pond P.h
  filter_upwards [g.sash_eq i,g.sash_eq l,(g.note i).waveGrad,(g.note l).waveGrad,
    g.jump g.sky,g.wave_cd g.sky .future 1,g.wave_cd g.sky .past 1]
    with _ a b c d e f p
  filter_upwards [a,b,c,d] with z a b c d
  rw [spat,spat,a,b,Pi.sub_apply,Pi.sub_apply,←sp_sub,sub_sub_sub_cancel_right,c,d,
    ←smul_sub,←mulVec_sub,
    jump_grad P.h (H := fun h => P.H h F.n) (f.differentiable (by simp)) (p.differentiable (by simp)) e,
    mulVec_smul,smul_smul,sp_smul]
  simp only [seedFn,Function.uncurry,Pod.pollen]
  congr 1
  change F.a / P.L * _ = _
  ring

lemma rise (hc : Ev (ContinuousAt (castX P) 0)) :
    Ev (garland P F P.h P.q =ᶠ[𝓝 0] fun y =>
      garland P F P.h.op P.q y + (0,scatter P F y)) := by
  filter_upwards [hc,g.cut] with _ c d
  filter_upwards [c.eventually d] with y e
  refine Prod.ext (add_zero _).symm ?_
  change (branch P P.q y).2 - spat _ (castX P y) =
    ((branch P P.q y).2 - spat _ (castX P y)) + seedFn P F _
  rw [← e,sub_add_sub_cancel]

end Botanic

structure Pluck (P : Hy Pod) (F : Hy Floret) : Prop extends Botanic P F where
  caught : Matches (garland P F P.h.op P.q) (root P)

abbrev settle (P : Hy Pod) : Hy (Phase → V 4) :=
  fun y => tx P.q (root P y).1

abbrev slot (P : Hy Pod) : Hy (Phase → Mat 4 4 × V 4) :=
  fun y => (P.v.E⁻¹,P.index r y)

namespace Pluck

variable (g : Pluck P F)
include g

lemma germ_pos : AllOsc poly r (castX P) 0 :=
  ((AllOsc.const P.q).prodMk (g.caught.petal g.germinate.petal).fst).map (txCLE 3).toContinuousLinearMap

lemma same_pos : AllJetAt poly dust (castX P-settle P) 0 :=
  ((AllJetAt.zero.prodMk g.caught.fst).map (txCLE 3).toContinuousLinearMap).congr
    (.of_forall (.of_forall fun _ => by
      simp only [castX,settle,Pi.sub_apply,←tx_sub,sub_self]; rfl))

lemma depth_gap : δ P (stop P) ≐[poly] r + ‖P.gap‖ := by
  have d := g.same_pos.val
  have e : Ev (settle P 0 = pathX P P.q) :=
    .of_forall (by simp [settle,pathX,event,root,sprig])
  have k : ‖stop P - pathX P P.q‖ ≲[poly] dust :=
    (show ‖stop P - settle P 0‖ ≲[poly] dust from d).vright e
  have m : Ev (‖stop P-P.v.x‖ ≤ ‖stop P-pathX P P.q‖ + ‖pathX P P.q-P.v.x‖ ∧
      ‖pathX P P.q-P.v.x‖ ≤ ‖stop P-pathX P P.q‖ + ‖stop P-P.v.x‖) :=
    .of_forall ⟨norm_sub_le_norm_sub_add_norm_sub ..,
      by rw [norm_sub_rev (stop P) (pathX P P.q)]; exact norm_sub_le_norm_sub_add_norm_sub ..⟩
  unfold δ
  sprout [k,m,g.distance g.seam]

lemma follows_touch : AllOsc poly 1 (touch P F) 0 :=
  let i := g.short g.stop_pool
  (BJet.plot nz g.germ_pos i.jet).osc.prodMk (g.germ_pos.probe_after i.argOsc nz)

lemma follows_slot : AllOsc poly 1 (slot P) 0 :=
  (AllOsc.const _).prodMk g.index

lemma steady :
    AllJetAt poly drop (fun y => P.panel.arg r (castX P y)-P.index r y) 0 := by
  have e : Ev (∀ y, settle P y = P.v.x + r • tx 0 (r⁻¹ • P.gap + y.1)) := by
    filter_upwards [g.time,nz] with _ i n y
    simp only [settle,root,sprig,Pod.gap,Prod.fst_add,Prod.smul_fst]
    conv => rhs; lhs; rw [← tx_sp P.v.x]
    rw [←tx_smul,←tx_add,i,smul_add,smul_inv_smul₀ n,← add_assoc,
      add_sub_cancel,mul_zero,add_zero]
  have w := g.square.bound.mono mb
  have j := ((AllJetAt.const w).clm_apply g.same_pos).const_smul (c := r⁻¹) .rfl
  refine (j.mono (by sprout [])).congr ?_
  filter_upwards [nz,e] with _ n e
  exact .of_forall fun y => by
    have l : P.panel.arg r (settle P y) = P.index r y := by rw [e,panel_arg n]
    dsimp only
    rw [←l]
    simp only [Sheet.arg,Pod.panel,panel,← smul_sub,← map_sub,sub_sub_sub_cancel_right,Pi.sub_apply]

lemma turn (m : Hit P) : AllJetAt poly drop (touch P F-slot P) 0 := by
  unfold Hit at m
  have j := g.stop_pool
  have i := (g.unfoldF j).restrict δne (t := r) (by tune [bounds j])
  have a : AllJetAt poly drop
      (fun y => (folio P F).arg r (castX P y)-P.index r y) 0 :=
    (((BJet.plot nz g.germ_pos (g.unfoldArg j)).mono (by sprout [g.depth_gap,m])).add g.steady).congr
      (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))
  exact ((BJet.plot nz g.germ_pos i).mono (by sprout [bounds j])).prodMk a

lemma between_slots (m : Hit P) {x : Hy (Mat 4 4 × V 4)}
    (i : Ev (x ∈ segment ℝ (touch P F 0) (slot P 0))) :
    AllJetAt poly r (seedFn P F) x := by
  have k := segment_bound i (show ‖touch P F 0-slot P 0‖ ≲[poly] drop from (g.turn m).val)
  have p : ‖x.1‖ ≲[poly] 1 := by
    have d : ‖x.1-P.v.E⁻¹‖ ≲[poly] 1 := k.vfst.trans (by sprout [])
    vgrow! [d,g.square.basis.inv_bound.mono mb]
  have s (h : Hy Half) : Phase.Side h x.2 := by
    have d : ‖x.2-P.index r 0‖ ≲[poly] drop := k.vsnd
    refine tilt (x := P.index r 0) g.square.basis.time ?_ (by sprout [d])
    let y : Hy (V 3) := r⁻¹ • P.gap + (0 : Phase).1
    simpa only [panel_arg one_ne_zero] using g.square.direction (.of_forall one_pos)
      (z := P.v.x+ (1:ℝ) • tx 0 y) (f := h) (.of_forall (by simp))
  exact (g.pollen g.octave g.sky p s).mono (by tune [M_size x.2])

lemma change_seed : AllJetAt poly dust (scatter P F-P.impulse r) 0 := by
  by_cases m : Hit P
  · have k := (g.turn m).comp_sub_centered (f := touch P F) (g := slot P) (h := seedFn P F)
      g.follows_touch.center g.follows_slot.center (fun _ => g.between_slots m)
    refine (k.mono (by sprout [])).congr ?_
    filter_upwards [g.formula,g.plays m] with _ j p
    exact .of_forall fun y => by simp only [Pi.sub_apply,j,scatter,Function.comp_apply,
      seedFn,Function.uncurry,p.1,p.2]
  · refine AllJetAt.sub (f := scatter P F) ?_ (g.missed m)
    have p := g.pollen g.octave g.sky (g.staff g.stop_pool).jet.value
      (fun h => g.side (g.stop_pond h))
    unfold Hit at m
    exact (p.after g.follows_touch).mono
      (by sprout [g.depth_gap,m,g.M g.stop_pool,M_size ((folio P F).arg r (stop P))])

lemma flowers : Matches (garland P F P.h P.q) (fruit P) := by
  have c := g.rise ((g.germ_pos 0).cd.mono fun k => k.continuousAt)
  refine (g.caught.add (AllJetAt.zero.prodMk g.change_seed)).congr ?_
  filter_upwards [c] with _ k
  filter_upwards [k] with y i
  rw [Pi.sub_apply,i,fruit,add_sub_add_comm]
  have k : ((0 : V 3),scatter P F y)-(0,P.impulse r y) =
      (0,scatter P F y - P.impulse r y) := Prod.ext (sub_self _) rfl
  rw [k]; rfl

end Pluck

lemma Wet.central (g : Wet P) : Central P :=
  let ⟨_,p⟩ := g.music
  p.center fun k => Pluck.flowers ⟨p,k⟩

lemma Ripe.finish (g : Ripe P) : Goal P :=
  Classical.byCases (fun h => g.close (Wet.central ⟨g,h⟩)) g.dry

private lemma lodge {p q : Hy Prop} (h : Ev (p → q)) (j : Ev p) : Ev q :=
  filter_all _ => (¡h) ¡j

lemma outer_of_clear {s : Hy Seed} {B : Hy ℝ} (w : Width B)
    {x : Hy (V 4)} (i : Solid x) (j : Ev (clear s.d B⁻¹ x)) : Outer s x := by
  refine rel_lower mb i (by sprout []) ?_
  intro k m
  have d : Ev (B⁻¹ ≤ ‖x-(s.d.vertex k).x‖) :=
    filter_all _ => (¡j) k ¡m
  sprout [d,w.one,w.size]

theorem Garden.full {s : Hy Seed} (g : Garden s) {B : Hy ℝ} (w : Width B) (J : ℕ) :
    Ev (LensOps J B b r s.d (s.G+s.p) (s.F+s.p) (potentials s)) := by
  have code := Ev.of_forall (fun [UIdx] => @LensOps.mk J B b r s.d (s.G+s.p) (s.F+s.p) (potentials s))
  refine lodge (lodge (lodge (lodge (lodge (lodge (lodge code ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact ev_forall.mpr fun _ => ev_imp.mpr (g.fake_metric)
  · exact ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun i => ev_imp.mpr fun j => g.fake_ray (g.mock.of_window w i j)
  · exact ev_forall.mpr fun _ => ev_imp.mpr g.metric
  · exact ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun i => ev_imp.mpr fun j => g.motion (g.station.of_window w i j)
  · exact ev_forall.mpr fun _ => ev_imp.mpr fun i => ev_imp.mpr fun j =>
      let m := (Stage.of_window w i).solid
      g.away_metric m (outer_of_clear w m j) J
  · exact ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun i => ev_imp.mpr fun j => ev_imp.mpr fun k =>
      let l := g.station.of_window w i j
      g.away_ray l (fun u v => outer_of_clear w (l.stage v).solid (filter_all _ => (¡k) u ¡v)) J
  · exact ev_forall.mpr fun i => ev_forall.mpr fun h => ev_forall.mpr fun a =>
      ev_forall.mpr fun n => ev_forall.mpr fun q => ev_forall.mpr fun l =>
      ev_forall.mpr fun t => ev_forall.mpr fun e => ev_imp.mpr fun p =>
        let y : Ripe ⟨s,B,i,h,a,n,q,l,t,e⟩ := ⟨g,w,p⟩
        y.kick y.finish J

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Weak
