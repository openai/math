module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport

/-!
# Spin through appointed cuts

Spin is multiplied seam to seam, in the gauge of the box. Two
key points:

* In this gauge, either wing gives exactly the axial reading.
  The actual passage is extremely close to one or other wing
  at every step and its axial coordinate is extremely close
  to a scalar trajectory determined by the cut label, so the
  individual readings and also the product are determined up
  to infinitesimals.
* The required Lipschitz control of the rotation factor
  (not its logarithm) follows from transport *itself*, on
  short legs. No such regularity assumption on the raw
  turn representative need be carried through.

This completes the additional flight estimates.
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

open Spin (Pos Pair moved ratio rot)

section
open scoped FilterAll Ultra.Grow
variable [Scale] [Rig]

/-! ## Seam frames -/

def pane : Hy (BP → Pair) := r.cell.seamFrame r.g 0
def project : Hy (ℝ × BP → Pair) := fun x => moved r.g 0 (Dn x.2) x.1 (pane x.2)
def glass : Hy (ℝ × BP → Mat 4 4) := fun x => r.g (tx x.1 (fly x).1)

variable {i : Hy ℤ} {t v : Hy ℝ} {u : Hy BP}

lemma project_shift (e : Ev (t + r.seam i = v)) :
    Ev (moved r.g (r.seam i) (Dn u) v (pane u) = project (t,u)) :=
  filter_all _ => by
    have h := Spin.moved_shift r.g 0 (Dn u) t (r.seam i)
    rw [¡(shift_seam i), zero_add, ¡e] at h
    exact congrFun h.symm _

lemma pane_metric (e : Ev (t + r.seam i = v)) (x : Hy (V 3)) :
    Ev (r.g (tx v x) = r.g (tx t x)) :=
  filter_all _ => by
    have h := congrFun ¡(shift_seam i) (tx t x)
    rwa [Bichar.shift, ←tx_add,add_zero, ¡e] at h

lemma pane_seam (e : Ev (r.seam i = v)) :
    Ev (r.cell.seamFrame r.g v u = pane u) :=
  filter_all _ => by
    unfold pane Cell.seamFrame
    rw [¡(pane_metric (t := 0) (by simpa only [zero_add] using e) (r.cell.dir u).1)]

def movedAt (g : Met) (x : (ℝ × Phase × ℝ) × Pair) : Pair :=
  inputs (moved g) x.1 x.2

lemma Route.frame {p : Hy (ℝ × Phase × ℝ)} (h : Route p) {x : Hy Pair} (std : Std YY x) :
    Plot 11 (p,x) (movedAt r.g) (movedAt r.ref (p,x)) := by
  refine .fiber (by ustd [std,h.std]) (raw.std_ref.map movedAt) ?_
  filter_upwards [h.ref, core_metric, core_regular] with i h m g
  change Through _ _ _ _ _ at h
  exact Spin.tends_moved h.lives (by decide) (by decide)
    (fun _ e => m _ (h.mem _ e)) (fun _ e => g _ (h.mem _ e)) _

lemma core_plot {x : Hy (V 4)} (std : Std YY x) (mem : Ev (x ∈ core)) :
    Plot 1 x r.g (r.ref x) := by
  have p : Plot 12 x r.g (r.ref x) :=
    .fiber std raw.std_ref (filter_all _ => (¡core_metric) x ¡mem)
  exact p.lower 1

section
variable [Room] [CellAPI] [Cabin]

omit [CellAPI] [Cabin] in
lemma gauge_plot (h : In 2 u) (a : Std YY u) :
    Plot 8 u r.cell.chart.gauge (r.base.chart.gauge u) :=
  .fiber a (raw.std_base.map fun c => c.chart.gauge)
    (filter_all _ => (¡convergence).gauge u
      ((¡(h.base (by norm_num))).trans (¡raw.pinned).valid.chart.larger.le))

def framed (k : Fin 3) (x : (Mat 4 4 × V 3) × ℝ) :=
  rot (Spin.std k x.1.1 x.1.2) (Spin.cis x.2)

omit [Scale] [Rig] [Room] [CellAPI] [Cabin] in
lemma framed_cd {k : Fin 3} {G : Mat 4 4} {p : V 3} (h : Sliced G) (hp : p k ≠ 0) (a) :
    ContDiffAt ℝ 1 (framed k) ((G,p),a) :=
  Spin.contDiff_rot.contDiffAt.comp _
    (((Spin.contDiffAt_std h hp).comp (f := Prod.fst) ((G,p),a) contDiffAt_fst).prodMk
      (Spin.contDiff_cis.contDiffAt.comp _ contDiffAt_snd))

lemma base_pane (h : In 2 u) (a : Std YY u) :
    Plot 1 u pane (r.base.seamFrame r.ref 0 u) := by
  let x : Hy (V 4) := tx 0 (r.base.dir u).1
  have std : Std YY x := by unfold x; ustd [raw.std_base,a]
  have mem : Ev (x ∈ core) :=
    filter_all _ => by
      have q := ((¡Cabin.roof) u ¡h.ev).mem 0 left_mem_uIcc
      rwa [ray_self] at q
  let w : Hy ((Mat 4 4 × V 3) × ℝ) := ((r.ref x,(r.base.dir u).2),r.base.chart.gauge u)
  have q : Plot 1 w (framed r.base.face.1) (r.base.seamFrame r.ref 0 u) :=
    Plot.std (by unfold w; ustd [raw.std_base,a,raw.std_ref,std])
      (raw.std_base.map fun c => framed c.face.1)
      (filter_all _ => framed_cd ((¡raw.regular_ref) x (core_sub ¡mem)).sliced
        ((¡base_info).axis_ne u) _)
  have d := (plot_base_dir h a).lower 1
  have m := ((Plot.zero (k := 1)).tx d.fst).andThen (core_plot std mem)
  refine (((m.pair d.snd).pair ((gauge_plot h a).lower 1)).andThen q).congr fun _ _ => ?_
  filter_upwards [raw.fixed] with _ e
  rw [←e.2]
  rfl

lemma pane_plot (h : In 2 u) : Plot 1 u pane (pane u) :=
  let ⟨_,a,j,g⟩ := h.shadow
  ((base_pane j a).source g).image

lemma Perch.optics (h : Perch t u) :
    Plot 1 (t,u) project (project (t,u)) ∧ Plot 1 (t,u) glass (glass (t,u)) := by
  obtain ⟨s,v,a,b,c,d,g,e⟩ := h
  have r₀ := perching a b d
  have j := (Plot.id ((Lim.std a).pair (.std b)) 1).source (g.pair e)
  have m := (Plot.zero (k := 1) (E := ℝ × BP) (F := ℝ) (a := (t,u))).pair
    ((j.snd.andThen ((plot_base_dir c b).lower 1)).pair j.fst)
  constructor
  · have z : Std YY (r.base.seamFrame r.ref 0 v) := by
      ustd [b,raw.std_base,raw.std_ref]
    exact ((m.pair (j.snd.andThen (base_pane c b))).andThen ((r₀.frame z).lower 1)).image
  · have f := j.fst.tx (m.andThen (r₀.plot.lower 1)).fst
    have z : Std YY (tx s (Bichar.ray r.ref 0 (r.base.dir v) s).1) := by
      ustd [a,b,raw.std_base,raw.std_ref]
    exact (f.andThen (core_plot z (d.mono fun d => d.mem _ right_mem_uIcc))).image

end

/-! ## Multiplicative law -/
section
variable [UIdx]

def lit (t : ℝ) (d : Phase) (x : Pair) := Pos (r.g (tx t d.1)) d.2 x

structure Latch (s : ℝ) (e : Phase) (x : Pair)
    (t : ℝ) (d : Phase) (y : Pair) (z : ℂ) : Prop where
  hop : Hop s e t d
  read : moved r.g s e t x = rot y z

variable {s t u : ℝ} {d e f : Phase} {x y w : Pair} {z z' : ℂ}

lemma lit_normed (n : e.2 ≠ 0) : lit s (normed e) x ↔ lit s e x := by
  have p := rad_pos_iff.mpr n
  unfold lit
  constructor
  · intro h; rw [←rescale_normed e]; exact h.rescale p
  · exact fun h => h.rescale (inv_pos.mpr p)

namespace Hop

lemma move_eq (h : Hop s e t d) :
    moved r.g t d u = moved r.g t (ray r.g s e t) u := by
  rw [← Spin.moved_normed, ← h.endpt, pRay, Spin.moved_normed]

variable [CurvatureAPI]

lemma lit_end (h : Hop s e t d) (g : lit s e x) : lit t d (moved r.g s e t x) := by
  rw [← lit_normed h.rev.through.lives.start.2, ← h.endpt, pRay,
    lit_normed h.through.lives.finish.2]
  exact Spin.moved_pos h.through.lives g

lemma move_comp (h : Hop s e t d) (g : Hop t d u f) (x : Pair) :
    moved r.g t d u (moved r.g s e t x) = moved r.g s e u x := by
  rw [h.move_eq]
  exact Spin.moved_comp h.through.lives (h.trans g).through.lives x

end Hop

namespace Latch

lemma one (h : Hop s e t d) (g : moved r.g s e t x = y) :
    Latch s e x t d y 1 := ⟨h,by rw [g,Spin.rot_one]⟩

variable [CurvatureAPI]

lemma trans (h : Latch s e x t d y z) (q : Latch t d y u f w z') :
    Latch s e x u f w (z*z') where
  hop := h.hop.trans q.hop
  read := by
    rw [← h.hop.move_comp q.hop, h.read, Spin.moved_rot, q.read, Spin.rot_rot, mul_comm]

lemma inverse_one (h : Hop s e t d) (p : lit s e x) (g : moved r.g s e t x = y) :
    Latch t d y s e x 1 :=
  .one h.rev (by rw [← g,h.move_comp h.rev,Spin.moved_self p])

end Latch
end

/-! ## A single step -/

def Spins := Ev (r.cell.Spins r.P r.g)

def twist : Hy (BP → ℂ) := fun u =>
  Spin.cis (r.cell.chart.spin (r.cell.datum r.P r.g) u)

lemma twist_norm : Ev (‖twist u‖ = 1) := .of_forall (Spin.norm_cis _)

variable [Room]

lemma twist_wing (s : End) {a : Hy ℝ} {x : Hy Side} (w : In 2 (wing s a x)) :
    Ev (twist (wing s a x) = twist (axis a)) :=
  filter_all _ => congrArg Spin.cis ((¡valid).wings.spin ¡(w.fits (by norm_num)))

omit [Room] in
lemma seam_period : Ev (r.seam 1 = r.P) := .of_forall (by simp [Reel.seam])

lemma twist_step (spin : Spins) (h : In 2 u) :
    Ev (project (r.P,u) = rot (pane (F u)) (twist u)) := by
  unfold Spins at spin
  filter_upwards [spin,h.fits (by norm_num),pane_seam (u := F u) seam_period] with _ s m p
  rw [← p]
  exact s u m

variable [CellAPI] [Cabin]

lemma twist_ratio (spin : Spins) (h : In 2 u) :
    Ev (ratio (glass (r.P,u)) (pane (F u)) (project (r.P,u)) = twist u) := by
  filter_upwards [twist_step spin h,step_dir h,(perch h).leg.through,
    pane_seam (u := F u) seam_period,info] with _ e p g f k
  have a : (fly (r.P,u)).1 = (Dn (F u)).1 := by rw [←p];rfl
  have m : Bichar.Regular r.g (tx r.P (Dn (F u)).1) := by
    rw [← a]; exact g.lives.finish.1
  rw [e,glass,a,← f]
  exact (k.seamFrame_pos m).ratio_rot _

lemma twist_plot (spin : Spins) (h : In 1 u) (step : In 2 (F u)) :
    Plot 1 u twist (twist u) := by
  have opt := (perch (h.widen 2)).optics
  have i := (Plot.const period.lim).pair (Plot.id h.lim 1)
  have p := ((plot_F h).lower 1).andThen (pane_plot step)
  have q := (i.andThen opt.2).pair (p.pair (i.andThen opt.1))
  exact ((q.andThen (q.lim.plot 1 Spin.contDiff_ratio)).congr
    (g := twist) (fun _ e => (twist_ratio spin (h.halo 2 e)).mono Eq.symm)).image

lemma step_latch (spin : Spins) (h : In 2 u) (e : Ev (r.P + r.seam i = t)) :
    Ev (Latch (r.seam i) (Dn u) (pane u) t (Dn (F u)) (pane (F u)) (twist u)) := by
  filter_upwards [(perch h).hop e,project_shift (u := u) e,
    twist_step spin h,step_dir h,Dn_unit (F u)] with _ q a b d n
  exact ⟨q.land (d.trans (normed_eq n).symm), a.trans b⟩

/-! ## End frames -/

structure Trace (t : Hy ℝ) (d : Hy Phase) (x y : Hy Pair) : Prop where
  pos : Ev (lit t d y)
  halo : y ≈₀ x
  lim : Lim y
  metric : Lim (r.g (tx t d.1))

namespace Port

variable {s : End} (p : Port s)

def screen : Hy Pair := r.screen s p.a
def view : Hy (BP → Pair) := fun u => project (p.rel 0,u)

omit [CellAPI] [Cabin] in
lemma screen_view : Ev (p.screen = p.view p.u) := by
  have t : Ev (p.rel 0 + r.seam p.i = p.a.x.1) := filter_all _ => by
    rw [¡p.time_rel,time,add_zero,¡p.time_coord]
  have f := pane_seam (u := p.u) (i := p.i) (.of_forall rfl)
  filter_upwards [project_shift (u := p.u) t,f] with _ h f
  rw [view,←h,←f,u,End.embed_apply]
  rfl

variable {e : Hy Phase}

omit [CellAPI] [Cabin] in
lemma view_moved :
    Ev (moved r.g p.seam (Dn u) (p.time 0) (pane u) = p.view u) :=
  project_shift p.time_rel

variable (w : Ev (Hop p.seam (Dn u) (p.time 0) e))
include w

omit [Cabin] in
lemma lit_seam : Ev (lit p.seam (Dn u) (pane u)) := by
  filter_upwards [w,pane_seam (u := u) (i := p.i) (.of_forall rfl),info] with _ g h a
  rw [←h]
  exact a.seamFrame_pos g.through.lives.start.1

omit [CellAPI] [Cabin] in
lemma latch :
    Ev (Latch p.seam (Dn u) (pane u) (p.time 0) e (p.view u) 1) :=
  filter_all _ => .one ¡w ¡p.view_moved

variable [CurvatureAPI]

omit [Cabin] in
lemma rev_latch :
    Ev (Latch (p.time 0) e (p.view u) p.seam (Dn u) (pane u) 1) :=
  filter_all _ => .inverse_one ¡w ¡(p.lit_seam w) ¡p.view_moved

lemma view_trace (h : u ≈₀ p.u) :
    Trace (p.time 0) e p.screen (p.view u) where
  pos := filter_all _ => by rw [← ¡p.view_moved]; exact (¡w).lit_end ¡(p.lit_seam w)
  halo := (p.perch.optics.1.halo (.pair .refl h)).trans (Gap.eq p.screen_view).symm
  lim := ((p.perch.optics.1.source (.pair .refl h)).image).lim
  metric := by
    have g := ((p.perch.optics.2.source (.pair .refl h)).image).lim
    refine Gap.lim (.eq ?_) g
    filter_upwards [w,seam_ray (e := Dn u) _ (p.time_rel (t := 0)),
      pane_metric (p.time_rel (t := 0)) e.1] with _ w a b
    have d : e.1 = (fly (p.rel 0,u)).1 :=
      calc
        _ = (normed e).1 := rfl
        _ = _ := by rw [←w.endpt,pRay]; exact (congrArg Prod.fst a : (ray ..).1 = _)
    rw [b,d]
    rfl

end Port

omit [Room] [CellAPI] [Cabin] in
lemma Trace.pos_ratio {d : Hy Phase} {x y z : Hy Pair} (q : Trace t d x y) (h : z ≈₀ x) :
    ratio (r.g (tx t d.1)) y z ≈₀ 1 :=
  let p := (q.metric.pair (q.lim.pair q.lim)).plot 1 Spin.contDiff_ratio
  (p.halo (.pair .refl (.pair .refl (h.trans q.halo.symm)))).via
    (q.pos.mono fun h => Spin.Screen.ratio_self (p := d.2) h.toScreen)

omit [Room] [CellAPI] [Cabin] in
lemma read_latch {d e : Hy Phase} {x y a b : Hy Pair} {z : Hy ℂ}
    (p : Trace t d x a) (q : Trace v e y b) (l : Ev (Latch t d a v e b z))
    (lz : Lim z) {a' b' : Hy Pair} (ha : a' ≈₀ x) (hb : b' ≈₀ y)
    (pa : Ev (lit t d a')) :
    ratio (r.g (tx v e.1)) b' (moved r.g t d v a') ≈₀ z := by
  let c : Hy ℂ := ratio (r.g (tx t d.1)) a a'
  have eq : Ev (moved r.g t d v a' = rot b (z*c)) := by
    filter_upwards [pa,l,p.pos] with _ pa l p
    have g : rot a c = a' := Pos.rot_ratio p pa
    exact (congrArg _ g.symm).trans (by rw [Spin.moved_rot,l.read,Spin.rot_rot])
  have mul : z*c ≈₀ z :=
    have : ContDiff ℝ 1 (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
    (((lz.pair (.const (1 : ℂ))).plot 1 this).halo (x := (z,c))
      (.pair .refl (p.pos_ratio ha))).via (.of_forall (mul_one _))
  have j := (q.lim.pair lz).plot 1 Spin.contDiff_rot
  have m := (q.metric.pair (q.lim.pair j.lim)).plot 1 Spin.contDiff_ratio
  have k := (Gap.eq eq).trans (j.halo (x := (b,z*c)) (.pair .refl mul))
  exact (m.halo (x := (r.g (tx v e.1), b', moved r.g t d v a'))
    (.pair .refl (.pair (hb.trans q.halo.symm) k))).via
    (q.pos.mono fun h => h.toScreen.ratio_rot _)

/-! ## The product -/

open Finset
variable [Span]

def score : Hy ((ℕ → BP) → ℕ → ℂ) :=
  fun x k => ∏ j ∈ range k, twist (x j)

variable {x y : Hy (ℕ → BP)}

omit [Span] [Room] [CellAPI] [Cabin] in
lemma score_norm (k : Hy ℕ) : Ev (‖score x k‖ = 1) :=
  .of_forall (by simp [score,twist,norm_prod])

section
omit [Room] [CellAPI] [Cabin]
omit [Span] in
lemma score_step (k : Hy ℕ) :
    Ev (score x (k+1) = score x k * twist (x k)) :=
  .of_forall (prod_range_succ _ _)

lemma score_gap (h : ∀ j : Hy ℕ, Pre j → Gap fog (twist (x j)) (twist (y j))) :
    Gap fog (score x n) (score y n) := by
  let e : Hy (ℕ → ℝ) := fun j => ‖twist (x j)-twist (y j)‖
  obtain ⟨j,hj,m⟩ := Pre.max e
  have c : Ev (‖score x n - score y n‖ ≤ n * e j) := by
    refine Ix.last.induct (fun k => ‖score x k-score y k‖ ≤ k * e j)
      (.of_forall (by simp [score])) ?_
    intro k hk ih
    exact filter_all _ => by
      rw [¡(score_step k),¡(score_step k),Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (score y k * twist (x k)) _).trans
      rw [←sub_mul,←mul_sub,norm_mul,norm_mul,¡twist_norm,¡(score_norm k),one_mul,mul_one]
      exact add_le_add ¡ih ((¡m) k ¡hk.ev)
  unfold e at c
  change _ ≺[poly] _
  ugrow [c,(h j hj).tiny,n_poly]
end

/-! Every step reads like the axis -/
variable {a : Hy ℝ}

lemma stay_score (spin : Spins) (h : Stay x) (w : Anchored a)
    (ini : Gap fog (θ .stable (x 0).1.1) (θ .stable a)) :
    Gap fog (score x n) (score (fun j => axis (A j a)) n) := by
  apply score_gap
  intro j hj
  have i := hj.here
  have g := h.anchored
  have c : Gap fog (x j).1.1 (A j a) :=
    (h.close i).symm.trans (θ_reflect .stable (g i) (w i)
      (((Gap.eq (g.clock i .stable)).trans (ini.sub .refl)).trans
        (Gap.eq (w.clock i .stable)).symm))
  obtain ⟨s,b,m⟩ : ∃ (s : End) (b : Hy Side), Gap fog (x j) (wing s (A j a) b) := by
    by_cases q : Gap fog (x j).2 0
    · exact ⟨.stable,(x j).1.2,(c.pair .refl).pair q⟩
    · have p : Gap fog (x j).1.2 0 := by
        change _ ≺[poly] _
        change ¬ _ ≺[poly] _ at q
        simp only [sub_zero] at *
        ugrow [q,h.product i]
      exact ⟨.unstable,(x j).2,(c.pair p).pair .refl⟩
  have v := h.bounds i
  have p := twist_plot spin v ((h.bounds hj.next).halo 2 (h.kick hj).symm.light)
  exact (p.gap .refl m.symm.light m).via (twist_wing s (v.halo 2 m.symm.light))

namespace Join

variable (h : Join) {b : Hy Bow}

def line : Hy (ℕ → BP) := fun j => X j (h.key 0)
def tune : Hy (ℝ → ℂ) := fun a => score (fun j => axis (A j a)) n

omit [CellAPI] [Cabin] in
lemma α_label (g : h.Appointed b) : Ev (h.p.φ h.p.α = 0) :=
  filter_all _ => (¡h.p.mark).trans ¡g.zero_src

omit [Cabin] in
lemma initial (g : h.Appointed b) :
    Gap fog (θ .stable (h.line 0).1.1) (θ .stable h.p.α) := by
  have left : Gap (loss S) (h.bow.u 0) (sp (0:V 4) 0 + h.δ) :=
    (h.label_err.jet .refl).val
  have right : Gap (loss S) (h.bow.u 0) (h.L₀ (h.mark 0) 0) :=
    (h.left.head.err.jet h.mark_plot.base).val
  have w : Ev (h.L₀ (h.mark 0) 0 = h.p.φ (h.line 0).1.1) := by
    have z : Ev ((h.line 0).1 = (h.key 0).1) := (h.launch .refl).left
    exact filter_all _ => by rw [¡z]; exact ¡(h.p.wing_label .refl h.key_plot.base.fst)
  have d : Ev (sp (0:V 4) 0 + h.δ = h.p.φ h.p.α) :=
    filter_all _ => by unfold Link.δ; rw [¡g.delta,¡(h.α_label g),add_zero]; rfl
  exact (((right.via w).symm.trans (left.via d)).fog S_tiny).smaller
    (by ugrow [h.p.φ_sub (h.line 0).1.1 h.p.α,speed.unit,period.unit])

omit [Room] [CellAPI] [Cabin] in
lemma tune_norm (a : Hy ℝ) : Ev (‖tune a‖ = 1) := score_norm n

lemma reading (spin : Spins) (g : h.Appointed b) :
    score h.line n ≈₀ tune h.p.α :=
  (stay_score spin (h.launch .refl).stay (h.board.anchored .refl) (h.initial g)).light

def leftView : Hy Pair := h.p.view (h.line 0)
def rightView : Hy Pair := h.q.view (h.line n)

omit [Cabin] in
lemma inbound :
    Ev (Hop h.p.seam (Dn (h.line 0)) (h.bow.l 0) (h.bow.start 0)) :=
  h.p.hop (y := h.src 0) (h.here .refl)

lemma outbound :
    Ev (Hop h.q.seam (Dn (h.line n)) (h.bow.r 0) (h.bow.finish 0)) :=
  filter_all _ => (¡(h.q.hop (y := h.dst 0) (h.there .refl))).land (¡(h.journey .refl).endpt).symm

variable [CurvatureAPI]

lemma left_trace :
    Trace (h.bow.l 0) (h.bow.start 0) h.p.screen h.leftView :=
  h.p.view_trace h.inbound (h.here .refl).snd

lemma right_trace :
    Trace (h.bow.r 0) (h.bow.finish 0) h.q.screen h.rightView :=
  h.q.view_trace h.outbound (h.there .refl).snd

lemma latched (spin : Spins) :
    Ev (Latch (h.bow.l 0) (h.bow.start 0) h.leftView
      (h.bow.r 0) (h.bow.finish 0) h.rightView (score h.line n)) := by
  let p : Hy (ℕ → Prop) := fun j => Latch (h.bow.l 0) (h.bow.start 0) h.leftView
    (slot h.p.i j) (Dn (h.line j)) (pane (h.line j)) (score h.line j)
  have m : Ev (p n) := by
    refine Ix.last.induct p ?_ ?_
    · exact filter_all _ => by
        unfold p; rw [¡first_stop.time,score,range_zero,Finset.prod_empty]
        exact ¡(h.p.rev_latch h.inbound)
    · intro k hk here
      have size : In 2 (h.line k) := ((h.launch .refl).bounds hk.here).widen 2
      have s := step_latch spin size (slot_next (k := k) (i := h.p.i))
      have e : Ev (h.line (k+1) = F (h.line k)) := X_step ..
      filter_upwards [here,s,e,score_step (x := h.line) k] with _ a b d q
      unfold p; rw [d,q]
      exact Latch.trans a b
  filter_upwards [m,h.q.latch h.outbound,h.grid.last.time] with _ m e t
  unfold p at m; rw [t] at m
  simpa only [mul_one] using! m.trans e

lemma capture (spin : Spins) (g : h.Appointed b) {z : Hy ℂ} (eq : Ev (tune h.p.α = z)) :
    Captured b r.g h.p.screen h.q.screen z := by
  intro a d ha hd pa _
  have j := h.agree g .refl
  have p : Ev (lit (h.bow.l 0) (h.bow.start 0) a) := filter_all _ => by
    rw [←(¡j).start,←(¡j).left]
    exact ¡pa
  have cost : Lim (score h.line n) := by unfold Lim; ugrow [score_norm (x := h.line) n]
  have k := read_latch h.left_trace h.right_trace (h.latched spin) cost
    (a' := a) (b' := d) ha hd p
  change _ ≈₀ z
  refine (Gap.eq ?_).trans ((k.trans (h.reading spin g)).via eq)
  exact j.mono fun j => by rw [j.left,j.right,j.start,j.finish]

omit [CellAPI] [Cabin] [CurvatureAPI] in
lemma same_origin {b' : Hy Bow} (g : h.Appointed b) {j : Join} (g' : j.Appointed b')
    (v : Ev (h.p.x.val = j.p.x.val)) (i : Ev (h.p.i = j.p.i)) :
    Ev (h.p.α = j.p.α) := by
  have e : Ev (h.p.φ h.p.α = h.p.φ j.p.α) :=
    filter_all _ => by
      rw [¡(h.α_label g),←¡(j.α_label g'),Port.φ,Port.φ,¡v,¡i]
  exact Gap.exact_of_zero (g := le_refl Y)
    (h.p.φ_reflect (h.p.α_in.widen 2) (j.p.α_in.widen 2) (.eq e))

end Join

omit [Room] [CellAPI] [Cabin] [Scale] [Rig] in
lemma Grid.congr {i j i' j' : Hy ℤ} (g : Grid i j) (p : Ev (i = i')) (q : Ev (j = j')) :
    Grid i' j' :=
  filter_all _ => by change i' + (n:ℤ) = j'; rw [← ¡p,← ¡q,¡g.eq]

end

lemma makeAdvancedAPI [CellAPI] [CurvatureAPI] : AdvancedAPI where
  ripple {_ r _ _ _} h g :=
    letI : Rig := ⟨r,h⟩
    ripples g
  spin {_ r _ _ _ _ _ _} h spin g g' v _ := by
    let : Rig := ⟨r,h⟩
    obtain ⟨_,_⟩ := cabin
    refine ⟨1 / 8 * R,Room.std.map (1 / 8 * ·),(R_clear_mul (1/8)).pos,?_⟩
    intro _ _ _ _ p q
    let l : Link := ⟨⟨_,_,p.fst,p.size_fst⟩,⟨_,_,q.fst,q.size_fst⟩,g.cross.delta⟩
    let l' : Link := ⟨⟨_,_,p.snd,p.size_snd⟩,⟨_,_,q.snd,q.size_snd⟩,g'.cross.delta⟩
    obtain ⟨_,w⟩ := l.span
    let j : Join := ⟨l,w⟩
    let j' : Join := ⟨l',w.congr p.seam q.seam⟩
    have e := j.same_origin g (j := j') g' v p.seam
    exact ⟨_,Join.tune_norm _,j.capture spin g (.of_forall rfl),
      j'.capture spin g' (e.mono fun e => by rw [e])⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.BVP.makeAdvancedAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
