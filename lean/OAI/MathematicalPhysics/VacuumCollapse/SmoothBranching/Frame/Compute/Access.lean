module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Compute.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabFrameZoomGeometry

/-!
# Computing red coordinates

Completes `RedExecAPI`. Same three layers (`Valid`, `Fit`, `Job`) as
in `Exec.Seam`.

* Use the compressed flow of `Zoom`. Compressed time u is nonnegative
  and YY limited (`Clocked`); phase near center (`Central`). We have
  classical convergence and transfer it.
* Compute compressed H at separated u (possibly very negative physical
  time). Then by closure at general u; thus also field; thus also flow.
* Hence compute the spatial sheet value near zero.
* Residual search to invert the sheet prescription.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Compute

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Ultra Feas CPU
open Param (YY ReaderLvl TicketLvl)
open Ultra.Budget (level)

open Zoom

def fee (a : ℕ) : ℕ := 32 * a + 16

namespace Spec

variable (b : Spec) (i : World)

def M := fee b.a / (b.P * (b.r i).κ)
def D := scene b.P i.g (b.r i) (b.s i) (b.M i)
abbrev N := (b.D i).N
abbrev knob := (b.D i).knob
abbrev time := (b.D i).time

lemma deep (p : 0 < b.P) (v : (b.r i).Valid b.a) : Deep 1 b.a b.P (b.r i) (b.M i) := by
  have k := v.κ_pos
  have c := common_pos b.a
  unfold M fee
  refine ⟨by positivity, b.P * (1/4 * common b.a * (b.r i).κ), ?_, ?_⟩
  · unfold bill
    gcongr _ * (?_ * _ * _)
    norm_num
  · unfold common
    push_cast
    field_simp
    ring_nf
    linarith [(show (0 : ℝ) ≤ b.a by positivity)]

end Spec

namespace Valid
variable {σ : Scene} (h : Valid σ)
include h
variable [ReadingAPI]

lemma zoom : ZoomPlot 1 σ.l (fun _ _ => σ.P) (fun i _ => i.g) (fun i _ => σ.r i)
    (fun i _ => σ.s i) (fun _ => σ.P) (fun _ => σ.o.g) (fun _ => σ.r σ.o) (fun _ => σ.s σ.o)
    (0 : ℝ) :=
  h.follow.zoomPlot le_rfl (by unfold Spec.m; omega) (tendsCAt_const σ.d) h.norm

lemma valid : (σ.r σ.o).Valid σ.a := h.aligned.1.valid

lemma d : Deep 1 σ.a σ.P (σ.r σ.o) (σ.M σ.o) := σ.deep σ.o h.base.pos h.valid

lemma M : Tendsto σ.M σ.l (𝓝 (σ.M σ.o)) :=
  tendsto_const_nhds.div (h.rates.fst_nhds.const_mul _) (mul_pos h.base.pos h.valid.κ_pos).ne'

lemma Npos : 0 < σ.N σ.o := mul_pos h.base.pos h.d.pos

lemma N : Tendsto σ.N σ.l (𝓝 (σ.N σ.o)) := h.M.const_mul _

lemma knob (t) : Tendsto (fun z => σ.knob z.1 z.2) (σ.l ×ˢ 𝓝 t) (𝓝 (σ.knob σ.o t)) :=
  ((tendsto_snd.sub_const 0).div (h.N.comp tendsto_fst) h.Npos.ne').rexp

variable [InstantAPI] [ComoveAPI]

lemma strip {u : ℝ} (hu : 0 ≤ u) :
    Stage.Strip 1 σ.l (fun i _ => σ.D i) (fun _ => σ.D σ.o) (0 : ℝ) 0 (plain 0) u (plain 0) := by
  have step t : Stage.Strip 1 σ.l (fun i _ => σ.D i) (fun _ => σ.D σ.o) (0 : ℝ) 0 (plain 0)
      (σ.knob σ.o t) (plain 0) := by
    have z := (Window.strip h.zoom le_rfl (label_center h.aligned.1 t)
      (fun v _ => Window.center_plot h.zoom t v) h.M h.d).rev
    rw [center_comove (h.aligned.1.ok t)] at z
    exact z
  rcases hu.lt_or_eq with w|rfl
  · rw [← Stage.knob_time h.Npos w]
    exact step _
  have e := step 0
  refine ⟨(σ.D σ.o).good.uIcc_life e.lives left_mem_uIcc, Evolution.flow_self .., fun w hw => ?_⟩
  have : w = 0 := by simpa using hw
  subst w
  exact e.slide _ left_mem_uIcc

variable {u : ℝ} (hu : 0 ≤ u)
include hu

lemma slide : Stage.Slide 1 σ.l (fun i _ => σ.D i) (fun _ => σ.D σ.o) (0 : ℝ) u (plain 0) := by
  have s := h.strip hu
  rw [← s.end_eq]
  exact s.slide _ right_mem_uIcc

lemma H : TendsCAt 2 σ.l (fun i => (σ.D i).H) (σ.D σ.o).H (u, plain 0) :=
  (tendsCAt_fixed.prodMk tendsCAt_id).andThen (h.slide hu).ham

lemma vect : TendsCAt 1 σ.l (fun i => (σ.D i).Vect) (σ.D σ.o).Vect (u, plain 0) :=
  (tendsCAt_fixed.prodMk tendsCAt_id).andThen (h.slide hu).vect

lemma trail :
    Tendsto (fun y : World × ℝ × Phase => (σ.D y.1).odeZ.flow 0 y.2.2 y.2.1)
      (σ.l ×ˢ 𝓝 (u, plain 0)) (𝓝 (plain 0)) ∧
    ∀ᶠ y in σ.l ×ˢ 𝓝 (u, plain 0), (σ.D y.1).odeZ.Lives 0 y.2.2 y.2.1 := by
  have s := h.strip hu
  obtain ⟨a, b, _⟩ := s.tends le_rfl
  have g : Tendsto (fun y => (y.1, (0 : ℝ), (0 : ℝ), y.2.2, y.2.1))
      (σ.l ×ˢ 𝓝 (u, plain 0)) (σ.l ×ˢ 𝓝 (0, 0, plain 0, u)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_snd.snd_nhds.prodMk_nhds tendsto_snd.fst_nhds)))
  have k := a.tendsto.comp g
  exact ⟨k.mono_right (le_of_eq (congrArg nhds s.end_eq)), g.eventually b⟩

end Valid

local notation "Y" => level YY

/-- Compression clock at a YY finite instant u. -/
structure Clocked (u : Hy ℝ) : Prop where
  nonneg : Ev (0 ≤ u)
  finite : ∃ u₀ : Hy ℝ, Ev (0 ≤ u₀) ∧ NearStd YY u₀ u

abbrev Central (l : Hy Phase) := NearStd YY (plain 0) l

namespace Clocked

variable {u : Hy ℝ} (h : Clocked u)
include h

lemma sub {v : Hy ℝ} (s : Ev (v∈uIcc 0 u)) : Clocked v := by
  obtain ⟨_, a, n⟩ := h.finite
  obtain ⟨_, p, m⟩ := NearStd.of_between (.const 0) n s
  refine ⟨filter_all _ => ((uIcc_of_le ¡h.nonneg) ▸ ¡s).1, _,
    filter_all _ => ((uIcc_of_le ¡a) ▸ ¡p).1, m⟩

lemma add {d : Hy ℝ} (s : Ev (0 < d)) (e : Ev (d ≤ 1)) : Clocked (u + d) := by
  obtain ⟨_, a, n⟩ := h.finite
  have k : Clocked 1 := ⟨filter_all _ => zero_le_one, _, filter_all _ => zero_le_one, .const 1⟩
  obtain ⟨_, r, m⟩ := (k.sub (v := d) (filter_all _ => Icc_subset_uIcc ⟨(¡s).le, ¡e⟩)).finite
  exact ⟨filter_all _ => add_nonneg ¡h.nonneg (¡s).le, _, filter_all _ => add_nonneg ¡a ¡r,
    (n.prod m).map (.const (fun z => z.1 + z.2)) (filter_all _ => continuousAt_fst.add continuousAt_snd)⟩

end Clocked

namespace Fit
variable {σ : Hy Scene} {i : Hy World} (h : Fit σ i)
include h

variable [ReadingAPI]

lemma N : NearStd YY (σ.N σ.o) (σ.N i) :=
  h.tr.near (fun σ => σ.N) (fun σ => σ.N σ.o) (filter_all _ => (¡h.valid).N)

lemma setup : Ev ((σ.D i).SetUp σ.P) := filter_all _ => by
  have a := (¡h.aligned).1
  exact ⟨mul_pos a.pos (σ.deep i a.pos a.valid).pos, a⟩

lemma clock {t₀ t : Hy ℝ} (n : NearStd YY t₀ t) : Clocked (σ.knob i t) :=
  ⟨filter_all _ => ((σ.D i).knob_pos t).le, _, filter_all _ => ((σ.D σ.o).knob_pos t₀).le,
   (h.tr.extra n).near (fun x y => x.1.knob y.1 y.2) (fun x => x.1.knob x.1.o x.2)
     (filter_all _ => (¡h.valid).knob _)⟩

variable [InstantAPI] [ComoveAPI]
variable {u : Hy ℝ} {l : Hy Phase} (c : Clocked u) (a : Central l)
include c a

lemma vect : JetAt Y 1 1 (σ.D i).Vect (u, l) :=
  let ⟨_, p, n⟩ := c.finite
  (h.tr.jet (fun _ => 1) (fun σ i => (σ.D i).Vect) (fun σ => (σ.D σ.o).Vect)
    (n.prod a) (filter_all _ => (¡h.valid).vect ¡p)).jet

lemma trail :
    Central ((σ.D i).odeZ.flow 0 l u) ∧ Ev ((σ.D i).odeZ.Lives 0 l u) :=
  let ⟨_, p, n⟩ := c.finite
  let k := h.tr.extra (n.prod a)
  ⟨k.near (fun x y => (x.1.D y.1).odeZ.flow 0 y.2.2 y.2.1) (fun _ => plain 0)
    (filter_all _ => ((¡h.valid).trail ¡p).1),
   k.ev (fun x y => (x.1.D y.1).odeZ.Lives 0 y.2.2 y.2.1)
    (filter_all _ => ((¡h.valid).trail ¡p).2)⟩

lemma phase_H : Around 2 (fun v => (σ.D i).H (u, v)) l := by
  obtain ⟨w, p, n⟩ := c.finite
  intro δ e
  refine ((h.tr.extra n).jet (fun _ => 2) (fun x y v => (x.1.D y.1).H (y.2, v))
    (fun x v => (x.1.D x.1.o).H (x.2, v)) (inc a e) ?_).jet
  exact filter_all _ => ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
    (((¡h.valid).H ¡p).reindex tendsto_fst)

lemma sensitivity {d : Hy ℝ} (e : d ≺[Y] 1) :
    (σ.D i).H (u, l) - (σ.D i).H (u + d, l) ≲[Y] d := by
  obtain ⟨_, p, n⟩ := c.finite
  have r : Ev (‖(u + d, l) - (u, l)‖ = ‖d‖) := filter_all _ => by simp [Prod.norm_def, abs_nonneg]
  have k : ‖(u + d, l) - (u, l)‖ ≺[Y] 1 := by ugrow [e, r]
  have b := lip_of_halo_jet (f := (σ.D i).H) (fun z hz =>
    ((h.tr.jet (fun _ => 2) (fun σ i => (σ.D i).H) (fun σ => (σ.D σ.o).H)
      ((n.prod a).of_close (by simpa only [dist_eq_norm])) (filter_all _ => (¡h.valid).H ¡p)).jet.of_le
        (filter_all _ => by decide))) k
  have q : Ev (‖(σ.D i).H (u, l) - (σ.D i).H (u + d, l)‖ = ‖(σ.D i).H (u + d, l) - (σ.D i).H (u, l)‖) :=
    filter_all _ => norm_sub_rev ..
  ugrow [q, r, b]

end Fit

/-! The time compression was chosen with small power costs, so inverse
dilation remains polynomial at separated u, even at low precision. -/

lemma exp_bound {r : Rates} {a : ℕ} (h : r.Valid a) (t : ℝ) (j : Fin 3) :
    Real.exp (t * r.speed j) ≤ 1 + Real.exp (t * r.κ) := by
  rcases le_total t 0 with n|n
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg n (h.speed_pos j).le)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  have w : r.weight j ≤ 1 := by
    refine Fin.cases le_rfl (fun i => (h.α_small i).le.trans (by norm_num)) j
  refine le_add_of_nonneg_of_le zero_le_one (Real.exp_le_exp.mpr ?_)
  rw [←h.κ_mul_weight]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h.κ_pos.le w) n

lemma power {b : Spec} {i : World} (p : 0 < b.P) (v : (b.r i).Valid b.a) {u : ℝ} (g : 0 < u) :
    Real.exp (b.time i u * (b.r i).κ) = u ^ fee b.a := by
  rw [show b.time i u * (b.r i).κ = fee b.a * Real.log u from ?_, Real.exp_nat_mul, Real.exp_log g]
  rw [Spec.time, Spec.D, scene_time, Spec.M]
  have := v.κ_pos
  field_simp

namespace Fit
variable {σ : Hy Scene} {i : Hy World} (h : Fit σ i)
include h

variable [ReadingAPI] {u : Hy ℝ} (p : Ev (0 < u))
include p

lemma factor (c : Clocked u) : ‖(σ.r i).dil (σ.time i u)‖ ≲[Y] 1 := by
  obtain ⟨_, _, n⟩ := c.finite
  have m := (n.map (h.tr.std.map (fun σ u => u ^ fee σ.a))
    (filter_all _ => continuousAt_id.pow _)).bound
  have e : Ev (‖(σ.r i).dil (σ.time i u)‖ ≤ 1 + u ^ fee σ.a) := filter_all _ => by
    have a := (¡h.aligned).1
    rw [←power a.pos a.valid ¡p, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Rates.dil, Real.norm_eq_abs, Real.abs_exp]
    exact exp_bound a.valid _ j
  have k : Ev (0 ≤ ‖(σ.r i).dil (σ.time i u)‖) := filter_all _ => norm_nonneg _
  ugrow [k, e, m]

lemma tiny (c : Clocked u) {l : Hy Phase} (a : Central l) :
    NearStd YY 0 ((σ.r i).dil (σ.time i u) * l.1) := by
  apply (NearStd.const 0).of_close
  have e : ‖l.1‖ ≺[Y] 1 := by simpa [plain] using a.fst.close
  let x : Hy (V 3) := (σ.r i).dil (σ.time i u)
  simp only [dist_zero_right]
  have m : ‖x‖ ≲[Y] 1 := h.factor p c
  have g : Ev (0≤‖x * l.1‖ ∧ ‖x * l.1‖ ≤ ‖x‖*‖l.1‖) := filter_all _ => ⟨norm_nonneg _, norm_mul_le ..⟩
  change ‖x * l.1‖ ≺[Y] 1
  ugrow [m, e, g.left, g.right]

lemma component (c : Clocked u) (j : Fin 3) : ((σ.r i).dil (σ.time i u)) j ≲[Y] 1 := by
  let x : Hy (V 3) := (σ.r i).dil (σ.time i u)
  change x j ≲[Y] 1
  have m : ‖x‖ ≲[Y] 1 := h.factor p c
  have g : Ev (‖x j‖ ≤ ‖x‖) := filter_all _ => norm_le_pi_norm ..
  ugrow [m, g]

lemma sep {B : Budget} (e : (u⁻¹) ^ fee σ.a ≲[B] 1) (j : Fin 3) :
    (((σ.r i).dil (σ.time i u)) j)⁻¹ ≲[B] 1 := by
  let x : Hy ℝ := (((σ.r i).dil (σ.time i u)) j)⁻¹
  have g : Ev (0 ≤ x ∧ x ≤ 1 + (u⁻¹) ^ fee σ.a) := filter_all _ => by
    have a := (¡h.aligned).1
    rw [inv_pow, ← power a.pos a.valid ¡p]
    exact ⟨by unfold x Rates.dil; positivity,
      by simpa [x, Rates.dil, neg_mul, Real.exp_neg] using exp_bound a.valid (-σ.time i u) j⟩
  change x ≲[B] 1
  ugrow [g.left, g.right, e]

end Fit

namespace Spec

variable (b : Spec) (i : World)

def loc (p : ℝ × V 3) := tx p.1 ((b.s i p.1).X p.2)
def met (p : ℝ × V 3) := (b.s i p.1).metric (b.field i p.1) i.g p.1 p.2

end Spec

namespace Valid
variable {σ : Scene} (h : Valid σ) [ReadingAPI]
include h

lemma loc (t) : TendsCAt 4 σ.l σ.loc (σ.loc σ.o) (t, 0) := by
  have i := tendsCAt_id (l := σ.l) (n := 4) (x := (t, (0 : V 3)))
  exact (i.fst.prodMk (((i.fst.andThen (h.slot t)).prodMk i.snd).andThen
    (Slot.cd_X contDiffAt_fst contDiffAt_snd).tendsCAt)).andThen
      (contDiffAt_fst.tx contDiffAt_snd).tendsCAt

lemma met [InstantAPI] (t) : TendsCAt 2 σ.l σ.met (σ.met σ.o) (t, 0) := by
  have i := tendsCAt_id (l := σ.l) (n := 2) (x := (t, (0 : V 3)))
  have v : TendsCAt 2 σ.l σ.field (σ.field σ.o) t :=
    (tendsCAt_fixed.prodMk tendsCAt_id).andThen (Window.velocity h.zoom t)
  have z := tends_metric (gi := fun i (_ : ℝ) => i.g) (g := fun _ => σ.o.g)
    (i.fst.andThen ((h.slot t).of_le (by decide))) i.fst (i.fst.andThen v)
    i.snd (tendsCAt_fixed (c := (0 : ℝ)))
    ((h.plot (0 : ℝ) t).tends.of_le (by exact_mod_cast σ.two))
  exact z

lemma slice (t) : Sliced (σ.met σ.o (t, 0)) :=
  sliced_metric (h.aligned.1.ok t) (h.aligned.1.good t).reg.sliced

end Valid

namespace Fit
variable {σ : Hy Scene} {i : Hy World} (h : Fit σ i)
include h

variable [ReadingAPI] {t : Hy ℝ} {x : Hy (V 3)}
    (s : Short σ.toSpec t) (a : NearStd YY 0 x)
include s a

lemma loc : Site σ i (σ.loc i (t, x)) := by
  obtain ⟨_, w, n⟩ := s
  refine ⟨h, _, ?_, (h.tr.jet (fun _ => 4) (fun σ => σ.loc) (fun σ => σ.loc σ.o) (n.prod a)
    (filter_all _ => (¡h.valid).loc _)).value⟩
  exact filter_all _ => by
    have m := (¡h.valid).mem ¡w
    rw [← (¡h.valid).pt] at m
    exact m

lemma shadow [InstantAPI] : Spin.ShadowYY Sliced (σ.met i (t, x)) := by
  obtain ⟨_, _, n⟩ := s
  exact ⟨_, filter_all _ => (¡h.valid).slice _,
    (h.tr.jet (fun _ => 2) (fun σ => σ.met) (fun σ => σ.met σ.o) (n.prod a)
      (filter_all _ => (¡h.valid).met _)).value⟩

end Fit

lemma Echo.same {b : Spec} {i : World} {t u : ℝ} (h : Echo b i t u) (x) :
    b.met i (t, x) = b.met i (u, x) := by
  simp only [Spec.met, Slot.metric, h.slot, h.field, h.met]

namespace Job
variable [Session] {p : Precision} {W : Work} {b : Hy Spec} {i : Var World}

local notation "C" => Comp (plan p) W
local notation "On" => Feas.Active W

variable (j : Job p W b i)
include j

variable [ReadingAPI] [InstantAPI] [SlotExecAPI]

lemma ham_short {t : Var ℝ} (c : C t) (s : ∀ [Point], On → Short b t)
    {x q : Var (V 3)} (cx : C x) (cq : C q)
    (a : ∀ [Point], On → NearStd YY 0 x) :
    C (ham (b.met i (t, x)) q) := by
  have slot := comp_slot j.req.degree (j.slot c)
  have g : C (i.g (b.loc i (t, x))) := j.metric (c_tx c (slot.X cx))
    (fun o => let ⟨_, _, h⟩ := j.fit o; ⟨_, _, h.loc (s o) (a o)⟩)
  have d := slot.Xjet (j.field c) cx
  have r : C (((b.s i t).Xjet (b.field i t) x)ᵀ) := .matrix_fixed fun i j => d.entry j i
  have m : C (b.met i (t, x)) := (r.mat_mul g).mat_mul d
  exact Spin.comp_ham m cq fun o => let ⟨_, _, h⟩ := j.fit o; h.shadow (s o) (a o)

lemma ham_long {t : Var ℝ} (c : C t) {x q : Var (V 3)} (cx : C x) (cq : C q)
    (a : ∀ [Point], On → NearStd YY 0 x) :
    C (ham (b.met i (t, x)) q) := by
  obtain ⟨u, d, s, e⟩ := j.wrap c
  exact (j.ham_short d s cx cq a).congr (here_all by dsimp only; rw [(¿e).same])

lemma speed : C (b.r i).speed := c_tx j.shot.snd.fst j.shot.snd.snd.fst

lemma cost : C (b.N i) := by
  refine j.req.period.mul ((Comp.nat_std ((j.req.degree.map fee).mono (r_le p))).div
    (j.req.period.mul j.shot.snd.fst) ?_)
  intro _ o
  obtain ⟨_, _, h⟩ := j.fit o
  have a := ((NearStd.refl j.req.period₀).order_one
    (filter_all _ => (¡j.req.present).pos.ne')).2
  have d : 1 ≲[Y] (b.r i).κ :=
    (h.rates.fst.order_one (filter_all _ => (¡h.valid).valid.κ_pos.ne')).2
  exact (by ugrow [a, d] : 1 ≲[Y] b.P * (b.r i).κ).mono (poly p)

lemma dil {t : Var ℝ} (c : C t)
    (h : ∀ [Point], On → ∀ j : Fin 3, (b.r i).dil t j ≲[Y] 1) :
    C ((b.r i).dil t) :=
  .pi_fixed fun j' => (c.mul (j.speed.app j')).exp (fun o => (h o j').mono (poly p))

omit [ReadingAPI] [InstantAPI] [SlotExecAPI] j in
lemma c_mul {x y : Var (V 3)} (cx : C x) (cy : C y) : C (x * y) :=
  .pi_fixed fun j => (cx.app j).mul (cy.app j)

lemma separated {u : Var ℝ} (cu : C u) (g : Here W (0 < u)) (k : ∀ [Point], On → Clocked u)
    (s : ∀ [Point], On → 1 ≲[(plan p).poly] u)
    {l : Var Phase} (cl : C l) (a : ∀ [Point], On → Central l) :
    C ((b.D i).H (u, l)) := by
  have t : C (b.time i u) := Comp.zero.add (j.cost.mul (cu.log s))
  have d := j.dil t (fun o => let ⟨_, _, h⟩ := j.fit o; h.component (g.ev o) (k o))
  have r : C (((b.r i).dil (b.time i u))⁻¹) := by
    refine .pi_fixed fun j' => (d.app j').inv (fun o => ?_)
    obtain ⟨_, _, h⟩ := j.fit o
    have w := (plan p).powers ((j.req.degree.map fee).mono p.min)
      ((cu.inv s).modest.bound o)
    have n := h.sep (g.ev o) w j'
    let x : Hy ℝ := (b.r i).dil (b.time i u) j'
    have e : Ev (0 < x) := filter_all _ => Real.exp_pos _
    change x⁻¹ ≲[(plan p).poly] 1 at n
    change 1 ≲[(plan p).poly] x
    ugrow [e, n]
  have b₁ := j.ham_long t (c_mul d cl.fst) (c_mul r cl.snd)
    (fun o => let ⟨_, _, h⟩ := j.fit o; h.tiny (g.ev o) (k o) (a o))
  have b₂ := cl.snd.dot (c_mul j.speed cl.fst)
  exact ((j.cost.div cu s).mul (b₁.sub b₂)).congr (here_all (ite_eq_left ¿g).symm)

variable [ComoveAPI]

lemma H {u : Var ℝ} (cu : C u) (k : ∀ [Point], On → Clocked u)
    {l : Var Phase} (cl : C l) (a : ∀ [Point], On → Central l) :
    C ((b.D i).H (u, l)) := by
  refine Comp.lim (fun m => (b.D i).H (u + ((plan p).base ^ m : ℝ)⁻¹, l)) ?_ ?_
  · intro m hm
    have s := (plan p).step_pos m
    apply j.separated (cu.add (.step hm)) (.of fun o => filter_all _=>
      add_pos_of_nonneg_of_pos ¡(k o).nonneg ¡s.ev)
      (fun o => (k o).add s.ev ((plan p).step_le_one m).ev) _ cl a
    intro _ o
    have w : Ev ((plan p).step m ≤ u + (plan p).step m) :=
      filter_all _ => le_add_of_nonneg_left ¡(k o).nonneg
    exact ((plan p).same_step hm).2.trans (.of_le (s.ev.mono le_of_lt) w)
  · intro m _ hn _ o
    obtain ⟨_, _, h⟩ := j.fit o
    have e := (plan p).neglig_step hn
    have d := (h.sensitivity (k o) (a o) (d := (plan p).step m)
      (fun r => e (r.mono (poly p)))).mono (poly p)
    change (b.D i).H (u, l) - (b.D i).H (u + (plan p).step m, l) ≲[(plan p).poly] (plan p).step m at d
    change ‖(b.D i).H (u, l) - (b.D i).H (u + (plan p).step m, l)‖ ≺[(plan p).poly] 1
    ugrow [d, e]

lemma vect {u : Var ℝ} (cu : C u) (k : ∀ [Point], On → Clocked u)
    {l : Var Phase} (cl : C l) (a : ∀ [Point], On → Central l) :
    C ((b.D i).Vect (u, l)) := by
  have d {v : Var Phase} (cv : C v) := c_fderiv (x := l) (fun x => (b.D i).H (u, x)) cv
    (fun o => let ⟨_, _, h⟩ := j.fit o; h.phase_H (k o) (a o))
    (fun _ c e => j.H cu k (cl.add c) (fun o => inc (a o) (e o)))
  exact Comp.prod
    (.pi_fixed fun i => d (v := (0, Pi.single i 1)) (.prod .zero (Spin.comp_single i .one)))
    (.pi_fixed fun i => (d (v := (Pi.single i 1, 0)) (.prod (Spin.comp_single i .one) .zero)).neg)

lemma flow {u : Var ℝ} (cu : C u) (k : ∀ [Point], On → Clocked u)
    {l : Var Phase} (cl : C l) (a : ∀ [Point], On → Central l) :
    C ((b.D i).odeZ.flow 0 l u) := by
  refine Comp.ode_jet (plan p) Param.YY_le_TicketLvl ((b.D i).odeZ.flow 0 l) (b.D i).Vect
    (s := 0) (by simpa only [Evolution.flow_self]) (cu.sub .zero) ?_ (.of ?_) ?_ ?_
  · intro _ o
    obtain ⟨_, _, n⟩ := (k o).finite
    simpa using n.bound
  · intro _ o
    obtain ⟨_, _, h⟩ := j.fit o
    rw [ev_forall]
    intro v
    rw [ev_imp]
    intro e
    have q := (h.trail ((k o).sub e) (a o)).2
    exact filter_all _ => ((b.D i).good.hasDerivAt ¡q).hasDerivWithinAt
  · intro _ o v x e m
    obtain ⟨_, _, h⟩ := j.fit o
    have c := (k o).sub e
    exact h.vect c ((h.trail c (a o)).1.of_close (by simpa only [dist_eq_norm]))
  · intro U r v x cv cx e m
    simp only [sub_zero] at cv
    apply (j.mono r).vect cv (fun o => (k (o.up r)).sub (e.ev o)) cx
    intro _ o
    obtain ⟨_, _, h⟩ := j.fit (o.up r)
    exact (h.trail ((k (o.up r)).sub (e.ev o)) (a (o.up r))).1.of_close
      (by simpa only [dist_eq_norm] using m o)

end Job

def FiniteTime (t : Hy ℝ) := ∃ t₀ : Hy ℝ, NearStd YY t₀ t

namespace Fit
variable {σ : Hy Scene} {i : Hy World} (h : Fit σ i)
include h

variable [ReadingAPI] {t : Hy ℝ} (f : FiniteTime t)
include f

lemma finite_dil (j : Fin 3) : (σ.r i).dil t j ≲[Y] 1 := by
  obtain ⟨_, n⟩ := f
  have m := (h.rates.prod n).map (.const (fun z => z.1.dil z.2 j)) (filter_all _ => by
    exact (continuousAt_snd.mul ((continuous_apply j).continuousAt.comp
      ((Rates.contDiff_speed (k := 1)).continuous.continuousAt.comp continuousAt_fst))).rexp)
  exact m.bound

lemma knob : Clocked (σ.knob i t) := let ⟨_, n⟩ := f; h.clock n

end Fit

lemma plain_near {x : Hy (V 3)} (n : NearStd YY 0 x) : Central (plain x) :=
  n.map (.const plain) (filter_all _ => (plain_cd (n := 1)).continuous.continuousAt)

namespace Job
variable [Session] {p : Precision} {W : Work} {b : Hy Spec} {i : Var World}

local notation "C" => Comp (plan p) W
local notation "On" => Feas.Active W

variable (j : Job p W b i)
include j

variable [ReadingAPI] [InstantAPI] [SlotExecAPI]

variable {t : Var ℝ} (ct : Comp (plan p) W t) (f : ∀ [Point], Feas.Active W → FiniteTime t)
include ct f

lemma knob : C (b.knob i t) := by
  refine ((ct.sub .zero).div j.cost ?_).exp ?_
  · intro _ o
    obtain ⟨_, _, h⟩ := j.fit o
    exact (h.N.order_one (filter_all _ => (¡h.valid).Npos.ne')).2.mono (poly p)
  · intro _ o
    obtain ⟨_, _, h⟩ := j.fit o
    obtain ⟨_, _, n⟩ := (h.knob (f o)).finite
    exact n.bound.mono (poly p)

lemma page [ComoveAPI] {x : Var (V 3)} (c : C x) (a : ∀ [Point], On → NearStd YY 0 x) :
    C (sheet i.g (b.r i) (b.s i) t x).1 := by
  have d := j.dil ct (fun o => let ⟨_, _, h⟩ := j.fit o; h.finite_dil (f o))
  have l : C (plain x) := .prod c (c_tx .one .zero)
  have e := j.flow (j.knob ct f) (fun o => let ⟨_, _, h⟩ := j.fit o; h.knob (f o))
    l (fun o => plain_near (a o))
  refine (c_X j.req.degree (j.slot ct) (c_mul d e.fst)).congr (.of ?_)
  intro _ o
  obtain ⟨_, _, h⟩ := j.fit o
  have v := (h.trail (h.knob (f o)) (plain_near (a o))).2
  exact filter_all _ => congrArg Prod.fst ((¡h.setup).reached ¡v).2.symm

end Job

/-! ## Residual solve in the coordinate chart -/

def Spec.w (b : Spec) (i : World) := coords i.g (b.r i) (b.s i)
def Spec.eqn (b : Spec) (i : World) := Zoom.residual i.g (b.r i) (b.s i)

namespace Valid
variable {σ : Scene} (h : Valid σ)
include h
variable [ReadingAPI] [InstantAPI] [ComoveAPI]

lemma chart (t) :
    Tendsto (fun y => σ.w y.1 y.2) (σ.l ×ˢ 𝓝 (σ.point t)) (𝓝 0) ∧
    ∀ᶠ y in σ.l ×ˢ 𝓝 (σ.point t), σ.eqn y.1 y.2 (σ.w y.1 y.2) = 0 := by
  rw [← h.pt]
  let z := (σ.s σ.o t).pt t
  obtain ⟨a, c, _⟩ := Window.local_branch h.zoom le_rfl t
  have m : Tendsto (fun y => (y.1, (0 : ℝ), y.2)) (σ.l ×ˢ 𝓝 z) (σ.l ×ˢ 𝓝 (0, z)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  constructor
  · rw [← coords_zero (Window.base h.zoom) t]
    have g := a.tendsto.comp m
    exact g
  · have r := (tendsto_fst (g := 𝓝 z) |>.prodMk tendsto_const_nhds).eventually h.zoom.eventually_ready
    exact (r.and (m.eventually c)).mono fun y e=>
      ((projects_iff e.1).mp ⟨_, e.2.writes⟩).2

lemma chart_eqn (t) :
    TendsCAt 1 (σ.l ×ˢ 𝓝 (σ.point t)) (fun y => σ.eqn y.1 y.2)
      (σ.eqn σ.o (σ.point t)) 0 := by
  have z : Tendsto Prod.snd (σ.l ×ˢ 𝓝 (σ.point t)) (𝓝 (σ.point t)) := tendsto_snd
  have w : Tendsto (fun y => y.2 0) (σ.l ×ˢ 𝓝 (σ.point t)) (𝓝 t) :=
    (continuous_apply 0).continuousAt.tendsto.comp z
  have a := (Window.centered h.zoom le_rfl t).tends_ofLabel.reindex
    (tendsto_fst (g := 𝓝 (σ.point t)))
  have r := ((tendsCAt_fixed (c := (0 : ℝ))).prodMk ((tendsCAt_const w).prodMk
    (plain_cd.contDiffAt (x := 0)).tendsCAt)).andThen a
  exact r.fst.sub (tendsCAt_const (continuous_sp.continuousAt.tendsto.comp z))

lemma invertible_eqn (t) :
    (fderiv ℝ (σ.eqn σ.o (σ.point t)) 0).IsInvertible := by
  unfold Spec.eqn Zoom.residual
  rw [fderiv_sub_const]
  exact sheet_invertible (Window.base h.zoom) t

end Valid

namespace Fit
variable {σ : Hy Scene} {i : Hy World} (h : Fit σ i)
include h

variable {t : Hy ℝ} {z : Hy (V 4)} (s : Std YY t) (n : NearStd YY (σ.point t) z)
include s n

lemma z_track :
    Track (σ, t) (fun y : Scene × ℝ => y.1.l ×ˢ 𝓝 (y.1.point y.2)) (i, z) :=
  (h.tr.lift s).prod (.fixed _ (h.tr.lift s).std n.halo)

variable [ReadingAPI] [InstantAPI] [ComoveAPI]

lemma branch : NearStd YY 0 (σ.w i z) :=
  (h.z_track s n).near (fun x y => x.1.w y.1 y.2) (fun _ => 0)
    (filter_all _ => ((¡h.valid).chart t).1)

lemma viable {x : Hy (V 3)} (e : ‖x - 0‖ ≺[Y] 1) {B : Budget} (b : Y ≤ B) :
    ‖x - σ.w i z‖ ≺[B] 1 ↔ ‖σ.eqn i z x‖ ≺[B] 1 := by
  refine ((h.z_track s n).pair (E := fun _ => V 3) (y := x) (fun _ => 0) e).negligible
    (fun x y => y.2 - x.1.w y.1.1 y.1.2) (fun x y => x.1.eqn y.1.1 y.1.2 y.2) b ?_
  exact filter_all _ => by
    obtain ⟨a, c⟩ := (¡h.valid).chart t
    exact compare_zero (((¡h.valid).chart_eqn t).reindex tendsto_fst)
      ((¡h.valid).invertible_eqn t) (a.comp tendsto_fst) tendsto_snd
      (tendsto_fst.eventually c)

end Fit

variable [ReadingAPI] [InstantAPI] [ComoveAPI] [SlotExecAPI]

namespace Job
variable [Session] {p : Precision} {W : Work} {b : Hy Spec} {i : Var World}

local notation "C" => Comp (plan p) W
local notation "On" => Feas.Active W

variable (j : Job p W b i)
include j

lemma chart {z : Var (V 4)} (c : C z)
    (h : ∀ [Point], On → ∃ t : Hy ℝ, Std YY t ∧ NearStd YY (b.point t) z) :
    C (b.w i z) := by
  refine Comp.of_halo_residual (plan p) (k := YY) (z := 0) (show YY < TicketLvl by decide)
    .fixed .fixed (b.eqn i z) ((NearStd.const 0).bound_norm) ?_ ?_ ?_
  · intro _ o
    obtain ⟨_, s, n⟩ := h o
    obtain ⟨_, _, f⟩ := j.fit o
    simpa only [dist_eq_norm] using (f.branch s n).close
  · intro U r y cy e
    refine ((j.mono r).page ((c.app 0).mono r) ?_ cy
      (fun o => (NearStd.const 0).of_close (by simpa only [dist_eq_norm] using e o))).sub
        (c_sp (c.mono r))
    intro _ o
    obtain ⟨_, _, n⟩ := h (o.up r)
    exact ⟨_, n.map (.const (fun z => z 0)) (filter_all _ => (continuous_apply _).continuousAt)⟩
  · intro _ o y e
    obtain ⟨_, s, n⟩ := h o
    obtain ⟨_, _, f⟩ := j.fit o
    exact f.viable s n e (poly p)

end Job

theorem provider_access : RedExecAPI where
  dilation_unit := unitReq
  compute := by
    intro _ p W a P g₀ U e₀ g e r
    let b : Hy Spec := ⟨a, P, U, g₀, e₀⟩
    have j {d : Var Rates} (hd : DilationRequest p W d) : Job p W b (g, e, d) := ⟨r, hd⟩
    have k := j (unitReq ..)
    exact ⟨k.phase, k.shot.snd, fun hd _ => (j hd).slot, fun hd _ => (j hd).field,
      fun hd _ => (j hd).chart⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.Compute.provider_access

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Compute
