module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Flare

/-!
# The full mixed problem

Now join two cuts. The two-ended label relation gives the timing
criterion, and conversely is read off exactly on the models. This
makes the map from primitive mixed data to prescribed cut variables
an isomorphism at model order. All exponentially good approximations
then pass readily through actual inversion.

The final momentum emerges naturally by contact: it differentiates
the recovered left label. The sharp Jacobian follows by a determinant
diagram reducing the exact computation to seam coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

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

abbrev Stage := (ℝ × ℝ) × BP
abbrev Display := (V 3 × ℝ) × V 3

def showAt (w : Aim) : Display := ((w.1,w.2 0),sp w.2)
def targetAt (z : Display) : Aim := (z.1.1, tx z.1.2 z.2)

lemma show_plot : Plot 4 0 showAt 0 :=
  let q := Plot.id (Lim.zero (E := Aim)) 4
  (q.fst.pair q.snd.head).pair q.snd.sp

lemma target_plot : Plot 4 0 targetAt 0 :=
  let q := Plot.id (Lim.zero (E := Display)) 4
  q.fst.fst.pair (q.fst.snd.tx0 q.snd)

lemma show_target (z : Display) : showAt (targetAt z) = z := by
  simp only [showAt,targetAt,tx_zero,sp_tx]

lemma target_show (w : Aim) : targetAt (showAt w) = w := by
  simp only [showAt,targetAt,tx_sp]

variable [Scale] [Rig] [Room]

/-! ## Timing -/

structure Link where
  p : Port .stable
  q : Port .unstable
  close : p.x.delta q.x r ≺[Y] 1

namespace Link
variable (h : Link)

def diff : Hy ℝ := h.q.i - (h.p.i:ℝ)
def δ : Hy ℝ := h.p.x.delta h.q.x r

lemma tiny : h.δ ≈₀ 0 := .of_tiny (by unfold δ; ugrow [h.close])

lemma identity (x y : Hy ℝ) :
    Ev (h.p.φ x - (h.q.φ y + h.δ) = r.μ*r.P *
      (θ .stable x - θ .unstable y - (h.diff - r.N) +
        r.offset .stable - r.offset .unstable)) :=
  .of_forall (by intro; unfold diff θ Port.φ Reel.tag δ Sash.delta; rarith)

lemma length : FarTime h.diff := by
  apply FarTime.match
  have a := (plot_θ h.p.α_in h.p.far).lim
  have b := (plot_θ h.q.α_in h.q.far).lim
  refine Lim.of_real ?_
  ugrow [h.identity h.p.α h.q.α,speed.unit,period.unit,
    h.p.tiny.tiny_zero,h.q.tiny.tiny_zero,h.tiny.tiny_zero,a.real,b.real,
    raw.offset .stable,raw.offset .unstable]

lemma span : ∃ _ : Span, Grid h.p.i h.q.i :=
  grid_of_long h.length.long

end Link

variable [Span]

structure Join extends Link where
  grid : Grid p.i q.i

namespace Join
variable (h : Join)

include h in
lemma duration : FullTime :=
  Lim.of_real (by
    have g : Ev (n*r.P - Param.t * L = h.diff*r.P - Param.t * L) :=
      h.grid.count.mono fun e => by rw [← e]; rfl
    ugrow [g,h.length.bound])

lemma timing (x : Hy ℝ) {y : Hy ℝ} (hy : In 2 y) :
    Ev (h.p.φ x - (h.q.φ y + h.δ) = r.μ*r.P * ((θ .stable x - n) - θ .stable y)) := by
  have d : Ev (h.diff = n) := h.grid.count
  filter_upwards [h.identity x y, θ_slip hy, d, raw.slip] with _ e a b c
  rw [e,b,c]
  congr 1
  rarith [a]

lemma board : Board h.p.α h.q.α where
  left := h.p.α_in.widen _
  right := h.q.α_in.widen _
  far := h.p.far
  timing := by
    change ‖_ - _‖ ≺[Y] 1
    ugrow [h.timing h.p.α (h.q.α_in.widen 2),h.p.tiny.tiny_zero,h.q.tiny.tiny_zero,
      h.tiny.tiny_zero,speed.unit,period.unit]

lemma label {x : Hy ℝ} (e : x ≈₀ h.p.α) :
    Ev (h.p.φ x = h.q.φ (A n x) + h.δ) := by
  have b := h.board.anchored e
  filter_upwards [h.timing x (b .last), b.clock .last .stable] with _ a g
  rwa [g,sub_self,mul_zero,sub_eq_zero] at a

/-! ## Full chart -/

def dock : Hy BP := BVP.dock h.p h.q.w.2
def anchor : Hy Stage := (0,h.dock)

lemma berth : Berth h.p h.q.w.2 :=
  ⟨⟨_,h.board⟩, h.q.w_in.snd.widen _⟩

lemma exit_model : Model h.dock (X n) outgoing h.q.u where
  ideal :=
    let j := Plot.id h.berth.inBox.lim 4
    ((j.fst.fst.andThen ((h.board.plot h.q.far).lower 4)).pair (.zero)).pair j.snd
  err _ e := (h.berth.launch e).jet_exit.of_le (.of_forall (by intro; decide))

def L : Hy (Stage → V 3) := fun x => h.p.Z (x.1.1,X 0 x.2)
def R : Hy (Stage → V 3) := fun x => h.q.Z (x.1.2,X n x.2)
def L₀ : Hy (Stage → V 3) := fun x => h.p.Z (x.1.1,incoming x.2)
def R₀ : Hy (Stage → V 3) := fun x => h.q.Z (x.1.2,outgoing x.2)

def mix : Hy (Stage → Display) := fun x =>
  ((tx x.1.1 (sp (h.L x)), x.1.2), h.R x)

def ideal : Hy (Stage → Display) := fun x =>
  ((tx x.1.1 (sp (h.L₀ x)), x.1.2), h.R₀ x)

lemma stage : Plot 4 h.anchor (fun x => x) h.anchor :=
  Plot.id (.pair .zero h.berth.inBox.lim) 4

variable {x : Hy Stage} [CellAPI]

lemma left : Model h.anchor h.L h.L₀ 0 :=
  (h.stage.fst.fst.exact.pair (h.berth.entry.pre h.stage.snd)).andThen h.p.Z_plot

lemma right : Model h.anchor h.R h.R₀ 0 :=
  (h.stage.fst.snd.exact.pair (h.exit_model.pre h.stage.snd)).andThen h.q.Z_plot

lemma model : Model h.anchor h.mix h.ideal 0 :=
  ((h.stage.fst.fst.exact.tx0 h.left.sp).pair h.stage.fst.snd.exact).pair h.right

omit [CellAPI] in
lemma out_ideal (e : x ≈₀ h.anchor) :
    (A n x.2.1.1,x.2.2) ≈₀ h.q.w :=
  (h.board.arrive e.snd.fst.fst).pair e.snd.snd

lemma match_ideal (e : x ≈₀ h.anchor) : Ev (h.L₀ x 0 = h.R₀ x 0 + h.δ) := by
  filter_upwards [h.label e.snd.fst.fst, h.p.wing_label e.fst.fst e.snd.fst,
    h.q.wing_label e.fst.snd (h.out_ideal e)] with _ l a b
  exact a.trans (l.trans (congrArg (· + h.δ) b.symm))

lemma chart : Chart 4 h.anchor h.mix 0 := by
  refine h.model.chart ⟨h.model.ideal, by decide, h.stage.lim,
    by simp [Stage, BP, Side, Display, V], ?_⟩
  intro x y c u v g
  have a := g.fst.fst.head
  have l := g.fst.fst.sp
  simp only [ideal,tx_zero,sp_tx] at a l
  have d := (Gap.eq (h.match_ideal u)).trans
    ((g.snd.head.add .refl).trans (Gap.eq (h.match_ideal v)).symm)
  exact (a.pair g.fst.snd).pair
    ((h.p.wing_reflect u.fst.fst u.snd.fst v.fst.fst v.snd.fst a (d.split l)).pair
      (h.q.wing_reflect u.fst.snd (h.out_ideal u) v.fst.snd (h.out_ideal v)
        g.fst.snd g.snd).snd)

def key : Hy (Aim → BP) := fun w => (back h.anchor h.mix (showAt w)).2
def mark : Hy (Aim → Stage) := fun w => ((w.1 0,w.2 0), h.key w)
def src : Hy (Aim → ℝ × BP) := fun w => (w.1 0,X 0 (h.key w))
def dst : Hy (Aim → ℝ × BP) := fun w => (w.2 0,X n (h.key w))

def bow : Hy Bow := {
  g := r.clamp
  src := h.p.face
  dst := h.q.face
  u w := h.p.Z (h.src w) 0
  start w := h.p.K (h.src w)
}

lemma key_plot : Plot 4 0 h.key h.dock :=
  (show_plot.andThen h.chart.inverse.toPlot).snd

lemma mark_plot : Plot 4 0 h.mark h.anchor :=
  let j := Plot.id (Lim.zero (E := Aim)) 4
  (j.fst.head.pair j.snd.head).pair h.key_plot

lemma src_model :
    Model 0 h.src (fun w => (w.1 0,incoming (h.key w))) h.p.origin :=
  h.mark_plot.fst.fst.exact.pair (h.berth.entry.pre h.key_plot)

lemma dst_plot : Plot 4 0 h.dst h.q.origin :=
  h.mark_plot.fst.snd.pair (h.key_plot.andThen h.exit_model.plot)

variable {w : Hy Aim}

lemma launch (e : w ≈₀ 0) : Launch (h.key w) := h.berth.launch (h.key_plot.halo e)
lemma here (e : w ≈₀ 0) : h.src w ≈₀ h.p.origin := h.src_model.plot.halo e
lemma there (e : w ≈₀ 0) : h.dst w ≈₀ h.q.origin := h.dst_plot.halo e

lemma hit (e : w ≈₀ 0) : Ev (h.mix (h.mark w) = showAt w) := by
  filter_upwards [h.chart.right (show_plot.halo e)] with _ g
  have t := congrArg (fun z : Display => (z.1.1 0,z.1.2)) g
  simp only [mix,tx_zero] at t
  change _ = (w.1 0,w.2 0) at t
  rw [mark, ←t]
  exact g

lemma source (e : w ≈₀ 0) :
    Ev (tx (h.bow.u w) (sp w.1) = h.p.Z (h.src w)) := by
  filter_upwards [h.hit e] with _ g
  have t := congrArg (fun z => sp z.1.1) g
  simp only [mix,showAt,sp_tx] at t
  rw [← t]
  exact tx_sp (h.p.Z (h.src w))

lemma target (e : w ≈₀ 0) : Ev (h.q.Z (h.dst w) = sp w.2) :=
  (h.hit e).mono fun g => congrArg Prod.snd g

omit [CellAPI] in
lemma strip (e : w ≈₀ 0) : Strip h.p.i (h.bow.l w) (h.bow.r w) :=
  h.grid.strip (h.p.earlier e.fst.head) (h.q.later e.snd.head)
    (h.p.short e.fst.head).symm (h.q.short e.snd.head)

lemma journey [Cabin] (e : w ≈₀ 0) :
    Journey h.p.i (h.key w) (h.bow.l w) (h.bow.start w)
      (h.bow.r w) (h.q.K (h.dst w)) :=
  (h.launch e).journey h.grid (h.strip e)
    (h.p.hop (y := h.src w) (h.here e)) (h.q.hop (y := h.dst w) (h.there e))

lemma bright (e : w ≈₀ 0) : Bright (h.bow.start w) := h.p.K_bright (h.here e)

lemma atLeft (e : w ≈₀ 0) : Ev ((h.bow.start w).1 = h.bow.inPos w (h.bow.u w)) := by
  filter_upwards [h.source e,h.p.Zpos (h.here e)] with _ g b
  rw [Bow.inPos,g]
  exact b.symm

lemma cot (e : w ≈₀ 0) :
    Ev (h.bow.cot w (h.bow.u w) (h.bow.start w).2 = tx 1 (h.p.d (h.src w))) := by
  filter_upwards [h.source e,h.p.cot (h.here e)] with _ g b
  rw [Bow.cot,g]
  exact b

lemma unit (e : w ≈₀ 0) : Ev (h.bow.cot w (h.bow.u w) (h.bow.start w).2 0 = 1) :=
  (h.cot e).mono fun g => by rw [g,tx_zero]

lemma atRight [Cabin] (e : w ≈₀ 0) : Ev ((h.bow.finish w).1 = h.bow.outPos w) := by
  filter_upwards [(h.journey e).endpt,h.target e,h.q.Zpos (h.there e)] with _ k g b
  rw [Bow.outPos,← g]
  exact (congrArg Prod.fst k).trans b.symm

lemma label_plot : Plot 4 0 h.bow.u 0 :=
  (h.src_model.andThen h.p.Z_plot).head.plot

lemma start_plot : Plot 4 0 h.bow.start (h.p.K h.p.origin) :=
  (h.src_model.andThen h.p.K_plot).plot

lemma ingress_plot : Plot 4 0 h.bow.ingress 0 :=
  (h.label_plot.tx0 (h.src_model.andThen h.p.d_plot).plot).congr fun _ e =>
    (h.cot e).mono fun g => by rw [Bow.ingress,g,sp_tx]

def labelErr : Hy (Aim → ℝ) := fun w => h.bow.u w - (sp w.2 0 + h.δ)
def leftErr : Hy (Aim → V 3) := fun w =>
  (h.bow.start w).2 - covGrad h.bow.src (h.bow.l w) (h.bow.start w).1
def rightErr : Hy (Aim → V 3) := fun w =>
  (h.bow.finish w).2 - covGrad h.bow.dst (h.bow.r w) (h.bow.finish w).1

lemma label_err : Error 0 h.labelErr := by
  refine ((h.left.head.err.sub h.right.head.err).pre h.mark_plot).congr ?_
  intro w e
  filter_upwards [h.match_ideal (h.mark_plot.halo e), h.target e] with _ g t
  change h.bow.u w - (sp w.2 0 + h.δ) =
    h.bow.u w - _ - (h.q.Z (h.dst w) 0 - _)
  rw [g,t]
  rarith

lemma left_err : Error 0 h.leftErr := by
  let m := h.p
  have a := (Plot.id m.lim 6).fst.pair m.foot_plot
  have d := m.K_plot.snd.sub (a.andThen m.cov_plot)
  refine (h.src_model.andThen d).null (fun w e => ?_)
  exact (m.wing_cov e.fst.head (h.key_plot.halo e).fst).mono sub_eq_zero.mpr

/-! ## Jacobian diagram

Change of variables for ingress, extending by identities (determinant
unchanged). First route: primitive inputs → displayed cut coordinates →
ingress. Second: primitive inputs → seam point → left cut position
and angle, rearranged. Both cross-arrows (`mix` and `peel`) are
well-conditioned.
-/

def readback : Hy (Display → Display) :=
  fun z => (z.1,h.bow.ingress (targetAt z))

def extract : Hy (Stage → Stage) := fun x => (x.1,X 0 x.2)

def peel : Hy (Stage → Display) := fun x =>
  let y := (x.1.1,x.2)
  ((tx y.1 (sp (h.p.Z y)),x.1.2), tx (h.p.Z y 0) (h.p.d y))

lemma peel_chart : Chart 6 (0,h.p.u) h.peel 0 := by
  have j := Plot.id ((Lim.zero (E := ℝ × ℝ)).pair h.p.u_in.lim) 6
  have i := j.fst.fst.pair j.snd
  have z := i.andThen h.p.Z_plot
  have d := i.andThen h.p.d_plot
  refine ⟨((i.fst.tx0 z.sp).pair j.fst.snd).pair (z.head.tx0 d),
    by decide,j.lim,h.chart.dim,?_⟩
  intro a b c u v g
  have t := g.fst.fst.head
  have s := g.fst.fst.sp
  have l := g.snd.head
  have w := g.snd.sp
  simp only [peel,tx_zero,sp_tx] at t s l w
  have q := h.p.reflect (i.halo u) (i.halo v) t (l.split s) w
  exact (t.pair g.fst.snd).pair q.snd

lemma read_plot : Plot 4 0 h.readback 0 :=
  (Plot.id .zero 4).fst.pair (target_plot.andThen h.ingress_plot)

omit [CellAPI] in
lemma extract_plot : Plot 4 h.anchor extract (0,h.p.u) :=
  h.stage.fst.pair (h.stage.snd.andThen h.berth.entry.plot)

lemma diagram (e : x ≈₀ h.anchor) :
    Ev (h.readback (h.mix x) = h.peel (extract x)) := by
  let w : Hy Aim := targetAt (h.mix x)
  have t : Ev (h.mark w = x) := by
    have hw := target_plot.halo (h.chart.halo e)
    apply h.chart.inj (h.mark_plot.halo hw) e
    exact (h.hit hw).mono fun g => g.trans (show_target _)
  filter_upwards [t,h.cot (target_plot.halo (h.chart.halo e))] with _ k c
  rw [readback,Bow.ingress,c,sp_tx]
  refine Prod.ext rfl ?_
  have b : h.src w = (x.1.1,X 0 x.2) := congrArg (fun y => (y.1.1,X 0 y.2)) k
  change tx (h.p.Z (h.src w) 0) (h.p.d (h.src w)) = _
  rw [b]
  rfl

lemma read_det (e : x ≈₀ h.anchor) : (fderiv ℝ h.readback (h.mix x)).det ≐[Y] fade^2 := by
  have d := h.extract_plot.dif e
  have q := det_diagram h.chart h.peel_chart e (h.extract_plot.halo e) d
    (h.read_plot.dif (h.chart.halo e))
    (Gap.germ fun _ g => h.diagram (g.trans e))
  have et : Ev ((fderiv ℝ extract x).det = (fderiv ℝ (X 0) x.2).det) :=
    d.mono fun d => det_slice d (.of_forall fun _ => rfl)
  have w := e.snd.fst.fst
  have v := (h.berth.launch e.snd).jac (h.p.far.halo w).unit
    (h.q.far.halo (h.board.arrive w)).unit
  ugrow [q,et,v]

lemma jac (e : w ≈₀ 0) : h.bow.jac w ≐[Y] (hh ^ (Param.t * r.rate)) ^ 2 := by
  have t := h.read_det (h.mark_plot.halo e)
  have g : Ev ((fderiv ℝ h.readback (h.mix (h.mark w))).det = h.bow.jac w) := by
    filter_upwards [h.hit e,h.read_plot.dif (show_plot.halo e)] with _ k d
    rw [k,det_slice d (.of_forall fun _ => rfl),Bow.jac,← FaceJac.fderiv_det_eq]
    rfl
  ugrow [g,t,h.duration.size]

end Join

/-! ## Final momentum by contact -/

omit [Scale] [Rig] [Room] [Span] in
private lemma endpoint_grad
    {x : V 3} {e : V 3 → Phase} {u : V 3 → ℝ} {pos : V 3 → V 3} {z : V 2}
    {g : Met} {s t : ℝ}
    (de : DifferentiableAt ℝ e x) (du : DifferentiableAt ℝ u x)
    (dp : DifferentiableAt ℝ pos (tx (u x) z))
    (init : ∀ᶠ y in 𝓝 x, (e y).1 = pos (tx (u y) z))
    (out : ∀ᶠ y in 𝓝 x, (ray g s (e y) t).1 = y)
    (unit : ((e x).2 ᵥ* jacmat pos (tx (u x) z)) 0 = 1)
    (lives : Lives g s (e x) t) :
    (ray g s (e x) t).2 = grad u x := by
  have de := de.hasFDerivAt
  have dm := (txCLE 2).toContinuousLinearMap.hasFDerivAt.comp x
    (du.hasFDerivAt.prodMk (hasFDerivAt_const z x))
  have e₀ := de.fst.unique ((dp.hasFDerivAt.comp x dm).congr_of_eventuallyEq init)
  have e₁ := (((phaseD_deriv lives.cd1).comp x de).fst).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq out)
  funext i
  let v : V 3 := Pi.single i 1
  have a : (pd i e x).1 = (fderiv ℝ pos (tx (u x) z)) (tx (pd i u x) 0) :=
    DFunLike.congr_fun e₀ v
  have b : ((phaseD (ray g) s (e x) t) (pd i e x)).1 = v :=
    DFunLike.congr_fun e₁ v
  have k : (tx (pd i u x) 0 : V 3) = (pd i u x) • Pi.single 0 1 := by
    funext j; cases j using Fin.cases <;> simp
  have c := lives.taut_ray (pd i e x)
  unfold taut at c
  rw [a,k,map_smul,b,dotProduct_smul] at c
  have q : (e x).2 ⬝ᵥ fderiv ℝ pos (tx (u x) z) (Pi.single 0 1) = 1 := by
    simpa only [Matrix.vecMul, jacmat_apply] using! unit
  rw [q] at c
  simpa [v] using! c

def lastGrad : ((Aim × V 3) →L[ℝ] ℝ) →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d i => d (0,Pi.single i 1)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

omit [Scale] [Rig] [Room] [Span] in
private lemma moment_err {f : CPU.Face} {t δ : ℝ}
    {w : Aim} {x : V 3} {u : V 3 → ℝ} {g : Aim × V 3 → ℝ}
    (du : DifferentiableAt ℝ u x)
    (dg : DifferentiableAt ℝ g (w,x))
    (eq : ∀ y, g (w,y) = u y - (f.phase (tx t y) + δ)) :
    grad u x - covGrad f t x = lastGrad (fderiv ℝ g (w,x)) := by
  have a := dg.hasFDerivAt.comp x ((hasFDerivAt_const w x).prodMk (hasFDerivAt_id x))
  have d := (du.hasFDerivAt.sub a).sub_const δ
  have e : (fun y => f.phase (tx t y)) =ᶠ[𝓝 x] (fun y => u y - g (w,y) - δ) :=
    .of_forall fun _ => by dsimp only; rw [eq]; ring
  funext i
  have j : covGrad f t x i = grad u x i - lastGrad (fderiv ℝ g (w,x)) i :=
    DFunLike.congr_fun (d.congr_of_eventuallyEq e).fderiv (Pi.single i 1)
  rw [Pi.sub_apply,j,sub_sub_cancel]

namespace Join
variable (h : Join) {w : Hy Aim} {z : Hy (V 3)}

def vary : Hy (Aim × V 3 → Aim) := fun x =>
  (x.1.1, tx (x.1.2 0) (h.q.uv (x.1.2 0,x.2)))

lemma vary_plot : Plot 4 (0,h.q.W) h.vary 0 :=
  let j := Plot.id ((Lim.zero (E := Aim)).pair h.q.Wlim) 4
  let t := j.fst.snd.head
  j.fst.fst.pair (t.tx0 ((t.pair j.snd).andThen (h.q.uv_plot.lower 4)))

lemma vary_halo (e : w ≈₀ 0) (g : z ≈₀ h.q.W) : h.vary (w,z) ≈₀ 0 :=
  h.vary_plot.halo (e.pair g)

lemma vary_time : Ev (h.bow.r (h.vary (w,z)) = h.bow.r w) :=
  .of_forall (by intro; simp only [Bow.r,vary,tx_zero])

lemma vary_self (e : w ≈₀ 0) : Ev (h.vary (w,h.bow.outPos w) = w) := by
  filter_upwards [h.q.right (e.snd.head.pair e.snd.sp)] with _ g
  change (_, tx _ (h.q.uv (_,h.q.pos (w.2 0,sp w.2)))) = _
  rw [g,tx_sp]

lemma out_plot : Plot 4 0 h.bow.outPos h.q.W :=
  let j := (Plot.id (Lim.zero (E := Aim)) 4).snd
  (j.head.pair j.sp).andThen (h.q.pos_plot.lower 4)

lemma pos_dif (e : w ≈₀ 0) (g : z ≈₀ 0) :
    Ev (DifferentiableAt ℝ (h.bow.src.pos (w.1 0)) z) :=
  (h.p.pos_plot.dif (e.fst.head.pair g)).mono fun d =>
    d.comp z ((differentiableAt_const _).prodMk differentiableAt_id)

variable [CellAPI] [Cabin]

lemma varies (e : w ≈₀ 0) (g : z ≈₀ h.q.W) :
    Ev ((ray h.bow.g (h.bow.l w) (h.bow.start (h.vary (w,z))) (h.bow.r w)).1 = z) := by
  filter_upwards [h.atRight (h.vary_halo e g),h.vary_time (w := w) (z := z),
    h.q.left (e.snd.head.pair g)] with _ a t b
  rw [← t]
  refine a.trans ?_
  simp only [Bow.outPos,vary,tx_zero,sp_tx]
  exact b

def var_err : Hy (Aim × V 3 → ℝ) := fun y => h.labelErr (h.vary y)
def variation : Hy (Aim → V 3) := fun w =>
  lastGrad (fderiv ℝ h.var_err (w,h.bow.outPos w))

omit [Cabin] in
lemma error : Error (0,h.q.W) h.var_err := h.label_err.pre h.vary_plot

lemma momentum (e : w ≈₀ 0) : Ev (h.rightErr w = h.variation w) := by
  let x : Hy (V 3) := h.bow.outPos w
  have g : x ≈₀ h.q.W := h.out_plot.halo e
  let v : Hy (V 3 → Aim) := fun y => h.vary (w,y)
  have ve : Ev (v x = w) := h.vary_self e
  have dv : Ev (DifferentiableAt ℝ v x) :=
    (h.vary_plot.dif (e.pair g)).mono fun d =>
      d.comp x ((differentiableAt_const _).prodMk differentiableAt_id)
  have init : Ev (∀ᶠ y in 𝓝 x, (h.bow.start (v y)).1 = h.bow.inPos w (h.bow.u (v y))) :=
    Gap.nhds (p := fun y => (h.bow.start (v y)).1 = h.bow.inPos w (h.bow.u (v y)))
      fun _ u => h.atLeft (h.vary_halo e (u.trans g))
  have out := Gap.nhds (p := fun y =>
    (ray h.bow.g (h.bow.l w) (h.bow.start (v y)) (h.bow.r w)).1 = y)
    fun _ u => h.varies e (u.trans g)
  have b := h.vary_halo e g
  filter_upwards [init,out,ve,dv,h.start_plot.dif b,h.label_plot.dif b,h.unit b,
    h.pos_dif e ((h.label_plot.halo b).tx0 e.fst.sp), (h.journey e).through, h.atRight e,
    (h.error.jet (e.pair g)).cd] with _ init out ve dv ds du m pos lives f dg
  have l : Lives h.bow.g (h.bow.l w) (h.bow.start (v x)) (h.bow.r w) := by
    rw [ve]; exact lives.lives
  have q := endpoint_grad (ds.comp x dv) (du.comp x dv) pos init out m l
  simp only [Function.comp_apply,ve] at q
  rw [rightErr,f,Bow.finish,Bow.path,q]
  apply moment_err (δ := h.δ) (du.comp x dv) (dg.differentiableAt (by simp))
  intro y
  simp only [var_err,labelErr,vary,sp_tx,Port.uv,CPU.Face.fst_uv]
  rfl

lemma right_jet (e : w ≈₀ 0) : JetAt poly 3 S h.rightErr w := by
  have p := ((Plot.id (Lim.zero (E := Aim)) 4).pair h.out_plot).lower 3
  have y : JetAt poly 3 S h.variation w :=
    ((p.jet e).mono_budget pay).comp_left
      ((h.error.jet (p.halo e)).fderiv.map lastGrad) (.const _)
  exact y.congr (Gap.germ fun _ g => h.momentum (g.trans e))

end Join

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
