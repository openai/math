module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Theorem
public import OAI.MathematicalPhysics.NewtonianGravity.PowerBound
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Fields
import OAI.MathematicalPhysics.NewtonianGravity.Three.VForm
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Carries

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.ND

open scoped FastNormed FastBox FastBoxCLM FastCoord FastCore
set_option maxSynthPendingDepth 3
open CJ Filter Topology Set

/-! ## Single-scale hypotheses for digital realization -/

/-- The parameters of a single processor problem and implementation. -/
structure Desk (D : Dim) where
  setup : Setup D
  k : Knobs
  n : ℕ
  j : ℝ
  s : Setting D
  K : D.Env
  C : ℝ
  ch : D.Charts
  c : Rev.Circuit
  count : ℕ
  w : List (VGate D.d)
  cut : ℕ → ℕ
  unit : D.NB → ℝ
  m : Model D.d D.NB
  T : Train D
  wt : D.Weights

namespace Desk

variable {D : Dim} (X : Desk D)

abbrev L := scaleL X.n
abbrev R (a : ℝ) := X.L ^ a
abbrev lam := X.L⁻¹
abbrev H := X.R X.k.sch
abbrev slack := 0.01 * X.k.sch
abbrev small := X.R X.slack
abbrev bin := X.R (-X.k.hi 6500)
abbrev digit := X.R (-X.k.hi 7500)
abbrev tube := X.R (-X.k.hi 9000)
abbrev err := X.R (-X.k.hi 9500)

abbrev tol := X.R (-X.k.PI)
abbrev loss := X.R (-X.k.PM)
abbrev budget := X.R (1000 * X.k.A)

abbrev B := board X.setup.sidePow X.k X.n X.count
abbrev g := X.B.grid
def cap : ℝ := 2 ^ X.B.side

abbrev inp (e : ℝ) := D.physical X.n X.wt e
abbrev nb := X.setup.nb X.j X.k X.n X.s
abbrev coupling := X.k.qPhys X.n
abbrev par (e : ℝ) : D.NBPar := (X.coupling, X.wt, e)
def P (e : ℝ) := X.nb.pack (X.par e)
def U := X.nb.base
def Pz (e : ℝ) (x : D.Box) : D.NPhase := (X.P e x.1, x.2)
def Uz (x : D.NPhase) : D.Box := (X.U x.1, x.2)

def O (e : ℝ) (a : ℕ) := X.m.obs a ∘ X.P e
def bus (e : ℝ) := X.B.bus X.m ∘ X.P e
abbrev S := X.ch.S X.wt

abbrev region := X.setup.region X.k X.j X.K X.C X.wt X.n
def wide (e : ℝ) := Metric.thickening (10 * X.lam ^ 2) (X.region e)
def bases : Set D.NB := {p | ∃ e, ∃ b ∈ X.wide e, dist p (X.P e b) ≤ X.H⁻¹}

abbrev J := D.J X.lam
def radial (_ : Desk D) (b : D.Base) : D.Base := (0, b.2)
abbrev spin (e : ℝ) := (X.inp e).j X.setup.idx
abbrev ω (e : ℝ) := D.vform X.lam (X.S e)
abbrev flux (e : ℝ) := D.flux X.lam (X.S e)

def q : Digital.Goal D where
  grid := X.g
  circuit := X.c
  bus := X.bus
  region := X.region
  lam := X.lam
  tolerance := X.tol
  loss := X.loss
  S := X.S
  ω := X.ω
  flux := X.flux
  budget := X.budget
  leg e cost a x b y := D.Pass X.setup.idx (X.wt.mass X.setup.idx) X.lam cost true
    (X.ch.stop a X.wt e x) (X.ch.stop b X.wt e y)

/-- The central shifts in ordinary coordinates. -/
def shift (e t : ℝ) (b : D.Base) := X.U (X.m.C t (X.P e b))

def cp (i : ℕ) := X.T.mark (X.cut i)

/-- Passage up to a circuit index. -/
def upto (i : ℕ) (e : ℝ) : D.Box → D.Box :=
  X.Uz ∘ run X.T.act (X.cut i) ∘ X.Pz e

/-- The realized processor; success in cell coordinates. -/
def proc : Processor D where
  shift := X.shift
  passage := X.upto X.c.length
  success e := {x | x ∈ X.q.cylinder e ∧
    Margins X.B X.m X.bin X.digit (X.P e x.1) (X.g.offset x.2)}

structure Scales : Prop where
  pow : PowBase X.L X.slack
  cap_le : X.cap ≤ X.small
  pairs_le : ‖pairsForm D.d‖ ≤ X.small
  valid : X.g.Valid
  box {z} : z ∈ X.g.box → ‖z‖ ≤ X.cap
  mesh : X.g.mesh ≤ X.R (-X.k.grid)
  count_le : (X.count : ℝ) ≤ X.L

/-- Properties used at ordinary bases in the widened region. -/
structure Ordinary (e : ℝ) (b : D.Base) : Prop where
  good : (X.inp e).Good X.setup.idx b
  size : ‖b‖ ≤ X.R 0.01
  weight : |X.S e b| ≤ X.L
  pack : ABound (X.R (-0.01)) (X.P e) b (X.R 0.01)

/-- Additional size and rank estimates. -/
structure Angular (e : ℝ) (b : D.Base) : Prop where
  spin : X.R (-0.01) ≤ X.spin e b
  bound : ABound (X.R (-0.01)) X.J b (X.R 2)
  radial : ‖fderiv ℝ X.J b (X.radial b)‖ ≤ X.R 0.01
  right : ∃ A : Biv D.d →L[ℝ] D.Base, ‖A‖ ≤ X.R (-0.9) ∧
    ∀ t, fderiv ℝ X.J b (A t) = t

/-- Properties needed at a packed center. -/
structure Center (p : D.NB) : Prop where
  regular : X.m.Regular X.H X.count p
  accurate : X.m.Accurate X.H (X.R (-X.k.gate)) p X.w X.T.act
  unpack : ABound (2 * X.H⁻¹) X.U p (X.R 0.01)
  slope : ∀ a < X.count, X.nb.ell ≤
    |fderiv ℝ (X.m.obs a) p (spinDirection D)|

/-- Properties needed across the pad. -/
structure Local (p : D.NB) : Prop where
  good : X.nb.Good p
  laws : Laws X.nb X.unit X.m X.H X.count p

def chartRange : Set ((D.Weights × ℝ) × D.Box) :=
  {x | x.1.1 = X.wt ∧ x.2.1 ∈ X.wide x.1.2 ∧ ‖x.2.2‖ ≤ X.cap}

/-- Single-scale hypotheses. For realization also use separation conditions on k
and fixed-dimensional volume estimates. -/
structure Good : Prop extends X.Scales where
  geometry : Geometry
  cuts : Cuts D.NB X.B (bounds X.k X.n) X.c X.w X.cut
  chart : X.ch.SpecOn (fun w => w.mass X.setup.idx) X.lam X.chartRange
  ord {e b} : b ∈ X.wide e → X.Ordinary e b
  angular {e b} : b ∈ X.wide e → X.Angular e b
  center {e b} : b ∈ X.wide e → X.Center (X.P e b)
  base {p} : p ∈ X.bases → X.Local p
  twin {p p'} : p ∈ X.bases → p' ∈ X.bases → Twin X.m X.H X.count p p'
  route : Train.Route X.k X.n X.nb X.unit X.ch X.w.length X.T
  trip {a} : a < X.w.length →
    ∀ x y : D.NPhase,
      x.1 ∈ X.bases → y.1 ∈ X.bases → ‖x.2‖ ≤ X.H → ‖y.2‖ ≤ X.H →
      Mech.Trip (X.nb.bench X.coupling) true X.T.cost
        (X.T.port a) (X.T.port (a + 1))
        (x, y) (X.T.act a x, X.T.act a y)

end Desk

/-! ## Basic estimates -/

open Metric

-- Use uniform single-scale hypotheses on helper lemmas.
set_option linter.unusedSectionVars false

variable {D : Dim}

/-- Cauchy estimate at half radius. -/
lemma lip_half {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r M : ℝ} {f : E → F} {x y z : E} (hf : ABound r f x M)
    (hr : 0 < r) (hy : dist y x ≤ r / 2) (hz : dist z x ≤ r / 2) :
    dist (f y) (f z) ≤ M / (r / 2) * dist y z := by
  simpa only [sub_half] using hf.lip (half_lt_self hr) hy hz

namespace Desk

variable (X : Desk D)

lemma L_pos : 0 < X.L := scaleL.pos _
lemma R_pos (a : ℝ) : 0 < X.R a := Real.rpow_pos_of_pos X.L_pos _
lemma lam_pos : 0 < X.lam := inv_pos.mpr X.L_pos
lemma cap_pos : 0 < X.cap := pow_pos zero_lt_two _
lemma mesh_pos : 0 < X.g.mesh := Grid.mesh_pos _

lemma nb_pos : X.nb.Pos := Setup.nb_pos ..
lemma phys_par (e) : X.nb.phys (X.par e) = X.inp e := Setup.nb_phys ..

/-- With radius larger than that of the pad. -/
private abbrev inner (e : ℝ) := thickening (3 * X.lam ^ 2) (X.region e)

private lemma inner_open (e) : IsOpen (X.inner e) := isOpen_thickening
lemma wide_open (e) : IsOpen (X.wide e) := isOpen_thickening

lemma core_pad {e} : X.q.core e ⊆ X.q.pad e :=
  thickening_mono (le_mul_of_one_le_left (sq_nonneg _) one_le_two) _

private lemma pad_inner {e} : X.q.pad e ⊆ X.inner e :=
  thickening_mono (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) (sq_nonneg _)) _

private lemma inner_wide {e} : X.inner e ⊆ X.wide e :=
  thickening_mono (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 10) (sq_nonneg _)) _

lemma pad_wide {e} : X.q.pad e ⊆ X.wide e :=
  X.pad_inner.trans X.inner_wide

private lemma inner_move {e b b'} (hb : b ∈ X.inner e) (hd : dist b' b ≤ X.lam ^ 2) :
    b' ∈ X.wide e := by
  obtain ⟨c, hc, h⟩ := mem_thickening_iff.mp hb
  refine mem_thickening_iff.mpr ⟨_, hc, (dist_triangle _ b _).trans_lt ?_⟩
  est [hd, h]

lemma seed {e b} (hb : b ∈ X.wide e) : X.P e b ∈ X.bases :=
  ⟨_, _, hb, by rw [dist_self]; exact (inv_pos.mpr (X.R_pos _)).le⟩

-- Local shorthands for positivity and power estimates.
-- `pay h [upper bounds] [lower bounds]` composes bounds in powers of L and
-- proves the resulting inequalities on exponents from Knobs.Strong via `cost`.
scoped macro &"rates_pos" : tactic => `(tactic|
  with_reducible
    solve
      | repeat' first
        | exact R_pos _ _
        | exact L_pos _
        | exact mesh_pos _
        | exact cap_pos _
        | exact dist_nonneg
        | apply le_of_lt
        | apply mul_pos
        | apply inv_pos.mpr
        | apply pow_pos
        | apply div_pos
        | exact zero_lt_two)

scoped syntax &"pay" term:max (" [" term,* "]")? (" [" term,* "]")? : tactic

scoped macro_rules
  | `(tactic| pay $h $[[$ups,*]]? $[[$los,*]]?) =>
    `(tactic| (power_bound ($h).pow $[[$ups,*]]? $[[$los,*]]? <;> first | cost | try rates_pos))

namespace Good

variable {X} [X.k.Strong] (h : X.Good)
include h

lemma cap_lt : X.cap < X.H := by pay h [h.cap_le]

lemma gap_half : X.q.gap < X.lam ^ 2 / 2 := by
  change X.g.mesh / X.lam ^ 10 < _
  pay h [h.mesh]

private lemma gap_lt : X.q.gap < X.lam ^ 2 :=
  h.gap_half.trans (half_lt_self (by rates_pos))

lemma center_cap (i) : ‖X.g.center i‖ ≤ X.cap :=
  h.box (X.g.center_mem_box h.valid i)

variable {e : ℝ} {b : D.Base} {p : D.NB}

lemma regular (hb : b ∈ X.wide e) : X.m.Regular X.H X.count (X.P e b) :=
  (h.center hb).regular

private lemma input_good (hb : b ∈ X.wide e) :
    (X.nb.phys (X.par e)).Good X.nb.idx b := by
  rw [X.phys_par]; exact (h.ord hb).good

lemma par_P (hb : b ∈ X.wide e) : X.nb.par (X.P e b) = X.par e :=
  X.nb_pos.par_pack (h.input_good hb)

lemma U_P (hb : b ∈ X.wide e) : X.U (X.P e b) = b :=
  X.nb_pos.base_pack (h.input_good hb)

lemma P_U (hp : p ∈ X.bases) (he : X.nb.par p = X.par e) : X.P e (X.U p) = p := by
  unfold P
  rw [← he]
  exact (h.base hp).good.pack_base X.nb_pos

lemma P_symm (hb : b ∈ X.wide e) {g : D.Symmetry} (hg : g.Diag) :
    X.P (g.energy * e) (g.base b) = g.nb (X.P e b) :=
  NBScale.pack_nb (h.input_good hb) hg

private lemma P_analytic (hb : b ∈ X.wide e) : AnalyticAt ℝ (X.P e) b :=
  (h.ord hb).pack.analyticAt (X.R_pos _)

private lemma U_analytic (hp : p ∈ X.bases) : AnalyticAt ℝ X.U p :=
  (h.base hp).good.analytic_base

lemma U_lip (hb : b ∈ X.wide e) {p q : D.NB}
    (hp : dist p (X.P e b) ≤ X.H⁻¹) (hq : dist q (X.P e b) ≤ X.H⁻¹) :
    dist (X.U p) (X.U q) ≤ X.R 0.02 * dist p q :=
  ((h.center hb).unpack.lip (lt_two_mul_self (by rates_pos)) hp hq).trans
    (mul_le_mul_of_nonneg_right (by rw [two_mul, add_sub_cancel_right]; pay h) dist_nonneg)

private lemma U_move (hb : b ∈ X.wide e) (hp : dist p (X.P e b) ≤ X.H⁻¹) :
    dist (X.U p) b ≤ X.R 0.02 * dist p (X.P e b) := by
  simpa only [h.U_P hb] using h.U_lip hb hp (q := X.P e b) (by rw [dist_self]; rates_pos)

lemma chartAt (c) {x : D.Box} (hb : x.1 ∈ X.wide e) (hz : ‖x.2‖ ≤ X.cap) :
    Dim.ChartAt X.lam (X.wt.mass X.setup.idx) e (X.S e) (X.ch.stop c X.wt e) x :=
  h.chart.chartAt c ⟨rfl, hb, hz⟩

lemma S_pos (hb : b ∈ X.wide e) : 0 < X.S e b :=
  (h.chartAt (.hatch false) (x := (b, 0)) hb (by simpa using X.cap_pos.le)).pos

private lemma S_analytic (hb : b ∈ X.wide e) : AnalyticAt ℝ (X.S e) b :=
  (h.chartAt (.hatch false) (x := (b, 0)) hb (by simpa using X.cap_pos.le)).analytic_S

private lemma S_symm (hb : b ∈ X.wide e) {g : D.Symmetry} (hg : g.Diag)
    (hb' : g.base b ∈ X.wide (g.energy * e)) :
    X.S (g.energy * e) (g.base b) = g.action * X.S e b := by
  have hz : ‖(0 : D.Z)‖ ≤ X.cap := by simpa using X.cap_pos.le
  exact (h.chart.equivariant g hg (.hatch false) (x := (b, 0)) ⟨rfl, hb, hz⟩ ⟨rfl, hb', hz⟩).2

end Good

/-!
## Central shifts (§CJ)

Pack, run a tiny central shift, and unpack. This models the Hamiltonian flow
of the action unit on the ordinary base.
-/

open Symp

abbrev time := X.L * X.g.mesh

/-- Base vector field for the Hamiltonian S. -/
private def field (e : ℝ) := ham (fun _ => D.baseForm X.lam) (X.S e)

namespace Good

variable {X} [X.k.Strong] (h : X.Good)
include h

variable {e : ℝ} {b : D.Base} {t : ℝ}

private lemma time_half : X.time ≤ X.H⁻¹ / 2 := by pay h [h.mesh]

private lemma time_inv : X.time ≤ X.H⁻¹ := by pay h [h.mesh]

private lemma time_H : X.time ≤ X.H := by pay h [h.mesh]

private lemma C_zero (hb : b ∈ X.wide e) : X.m.C 0 (X.P e b) = X.P e b :=
  (h.base (X.seed hb)).laws.C_zero

private lemma C_bound (hb : b ∈ X.wide e) (ht : |t| ≤ X.H) :
    ABound X.H⁻¹ (fun y => X.m.C y.1 y.2 - y.2) (t, X.P e b) (X.H ^ 10)⁻¹ :=
  (h.regular hb).C_est (by rw [dist_self]; rates_pos) ht

private lemma C_analytic (hb : b ∈ X.wide e) (ht : |t| ≤ X.H) :
    AnalyticAt ℝ (fun y => X.m.C y.1 y.2) (t, X.P e b) := by
  simpa using ((h.C_bound hb ht).analyticAt (by rates_pos)).fun_add analyticAt_snd

private lemma C_move (hb : b ∈ X.wide e) (ht : |t| ≤ X.time) :
    dist (X.m.C t (X.P e b)) (X.P e b) ≤ X.time := by
  have hd : dist (t, X.P e b) ((0 : ℝ), X.P e b) = |t| := by simp [Prod.dist_eq]
  have g := lip_half (h.C_bound hb (t := 0) (by rw [abs_zero]; rates_pos))
    (by rates_pos) (hd.le.trans (ht.trans h.time_half))
    ((dist_self _).le.trans (by rates_pos))
  simp only [hd, h.C_zero hb, dist_sub_right] at g
  exact g.trans ((mul_le_of_le_one_left (abs_nonneg _) (by pay h)).trans ht)

private lemma C_mem (hb : b ∈ X.wide e) (ht : |t| ≤ X.time) :
    X.m.C t (X.P e b) ∈ X.bases :=
  ⟨_, _, hb, (h.C_move hb ht).trans h.time_inv⟩

omit h in
private lemma path_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {r : ℝ} (ht : |t| ≤ r) (hf : ∀ u, |u| ≤ r → HasDerivAt f 0 u) :
    f t = f 0 := by
  have hz : (0 : ℝ) ∈ Set.Icc (-r) r :=
    abs_le.mp ((abs_zero).le.trans ((abs_nonneg _).trans ht))
  simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (fun u hu => (hf u (abs_le.mpr hu)).hasDerivWithinAt)
    (fun _ _ => norm_zero.le) (convex_Icc _ _) hz (abs_le.mp ht)

private lemma C_deriv (hb : b ∈ X.wide e) (ht : |t| ≤ X.time) :
    HasDerivAt (fun r => X.m.C r (X.P e b))
      (Sharp.ham X.nb.tensor X.unit (X.m.C t (X.P e b))) t :=
  (h.base (X.seed hb)).laws.C_ode (ht.trans h.time_H)

private lemma C_par (hb : b ∈ X.wide e) (ht : |t| ≤ X.time) :
    X.nb.par (X.m.C t (X.P e b)) = X.par e := by
  apply (path_const (f := X.nb.par ∘ fun u => X.m.C u (X.P e b)) ht _).trans
  · rw [Function.comp_apply, h.C_zero hb, h.par_P hb]
  · intro u hu
    have g := (h.base (h.C_mem hb hu)).good
    have d := g.analytic_par.differentiableAt.hasFDerivAt.comp_hasDerivAt u (h.C_deriv hb hu)
    rwa [Sharp.ham, g.tensor_par X.nb_pos] at d

private lemma P_shift (hb : b ∈ X.wide e) (ht : |t| ≤ X.time) :
    X.P e (X.shift e t b) = X.m.C t (X.P e b) :=
  h.P_U (h.C_mem hb ht) (h.C_par hb ht)

private lemma shift_zero (hb : b ∈ X.wide e) : X.shift e 0 b = b := by
  change X.U (X.m.C 0 (X.P e b)) = _
  rw [h.C_zero hb, h.U_P hb]

private lemma shift_inverse (hb : b ∈ X.wide e) (ht : |t| ≤ X.time) :
    X.shift e (-t) (X.shift e t b) = b := by
  have tH := ht.trans h.time_H
  change X.U (X.m.C (-t) (X.P e (X.shift e t b))) = _
  rw [h.P_shift hb ht, (h.base (X.seed hb)).laws.C_add ((abs_neg t).le.trans tH) tH
    (by rw [neg_add_cancel, abs_zero]; rates_pos), neg_add_cancel, h.C_zero hb, h.U_P hb]

private lemma shift_move (hb : b ∈ X.wide e) (ht : |t| ≤ X.time) :
    dist (X.shift e t b) b ≤ X.q.gap := by
  have d := h.C_move hb ht
  apply (h.U_move hb (d.trans h.time_inv)).trans
  apply (mul_le_mul_of_nonneg_left d (X.R_pos _).le).trans
  change X.R _ * (X.L * X.g.mesh) ≤ X.g.mesh / X.lam ^ 10
  rw [← mul_assoc, div_eq_mul_inv, mul_comm X.g.mesh]
  exact mul_le_mul_of_nonneg_right (by pay h) X.mesh_pos.le

private lemma shift_wide (hb : b ∈ X.inner e) (ht : |t| ≤ X.time) :
    X.shift e t b ∈ X.wide e :=
  X.inner_move hb ((h.shift_move (X.inner_wide hb) ht).trans h.gap_lt.le)

private lemma shift_symm (hb : b ∈ X.wide e) (ht : |t| ≤ X.time) {g : D.Symmetry}
    (hg : g.Diag) (hb' : g.base b ∈ X.wide (g.energy * e)) :
    X.shift (g.energy * e) t (g.base b) = g.base (X.shift e t b) := by
  change X.U (X.m.C t (X.P _ _)) = _
  rw [(h.twin (X.seed hb) (X.seed hb')).C g hg (h.P_symm hb hg) _ (ht.trans h.time_H)]
  exact (h.base (h.C_mem hb ht)).good.base_nb hg

private lemma shift_analytic (hb : b ∈ X.wide e) (ht : |t| ≤ X.time) :
    AnalyticAt ℝ (fun y => X.shift e y.1 y.2) (t, b) := by
  have a : AnalyticAt ℝ (fun y => X.m.C y.1 (X.P e y.2)) (t, b) :=
    (h.C_analytic hb (ht.trans h.time_H)).comp_of_eq
      (analyticAt_fst.prod ((h.P_analytic hb).comp_of_eq analyticAt_snd rfl)) rfl
  exact (h.U_analytic (h.C_mem hb ht)).comp_of_eq a rfl

/-- Packing intertwines the two vector fields on the physical leaf. -/
private lemma pack_field (hb : b ∈ X.wide e) :
    Sharp.ham X.nb.tensor X.unit (X.P e b) = fderiv ℝ (X.P e) b (X.field e b) := by
  have du := (h.base (X.seed hb)).laws.analytic.differentiableAt
  have dp := (h.P_analytic hb).differentiableAt
  have eqn : X.S e = X.unit ∘ X.P e := h.route.unit ..
  have hl : X.nb.lam (X.P e b) = X.lam :=
    congrArg (fun u => u.1.1) (X.phys_par e)
  have hu : X.nb.base (X.P e b) = b := h.U_P hb
  rw [Sharp.ham, NBScale.tensor, hl, h.par_P hb, hu, Dim.baseTensor_eq X.lam_pos.ne',
    field, ham, eqn, fderiv_comp b du dp]
  rfl

private lemma dU_dP (hb : b ∈ X.wide e) (v) :
    fderiv ℝ X.U (X.P e b) (fderiv ℝ (X.P e) b v) = v := by
  have eqn : X.U ∘ X.P e =ᶠ[𝓝 b] id := by
    filter_upwards [(X.wide_open e).mem_nhds hb] with b hb using h.U_P hb
  have d := eqn.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (h.U_analytic (X.seed hb)).differentiableAt
    (h.P_analytic hb).differentiableAt, fderiv_id] at d
  exact DFunLike.congr_fun d v

private lemma shift_deriv (hb : b ∈ X.inner e) (ht : |t| ≤ X.time) :
    HasDerivAt (fun t => X.shift e t b) (X.field e (X.shift e t b)) t := by
  have w := X.inner_wide hb
  have w' := h.shift_wide hb ht
  have u := (h.U_analytic (h.C_mem w ht)).differentiableAt.hasFDerivAt
  have d := u.comp_hasDerivAt t (h.C_deriv w ht)
  rwa [← h.P_shift w ht, h.pack_field w', h.dU_dP w'] at d

private lemma form_field (b : D.Base) :
    D.baseForm X.lam (X.field e b) = fderiv ℝ (X.S e) b :=
  (D.baseForm_isSymp X.lam_pos.ne').apply_inverse _

private lemma field_tangent (hb : b ∈ X.wide e) :
    fderiv ℝ X.J b (X.field e b) = 0 := by
  apply Dim.fderiv_J_eq_zero (H := X.S e)
  · rw [h.form_field]
    exact (h.S_analytic hb).differentiableAt.hasFDerivAt
  filter_upwards [(X.wide_open e).mem_nhds hb] with b' hb' g hg hf hb''
  subst b'
  have he : g.energy * e = e := by
    simp [Dim.Symmetry.energy, Dim.Symmetry.length, Dim.Symmetry.action, hf]
  simpa only [he, Dim.Symmetry.action, hf, one_pow, one_mul] using
    h.S_symm hb hg (by rw [he]; exact hb')

private lemma shift_angular (hb : b ∈ X.inner e) (ht : |t| ≤ X.time) :
    X.J (X.shift e t b) = X.J b := by
  apply (path_const (f := X.J ∘ fun u => X.shift e u b) ht _).trans
  · rw [Function.comp_apply, h.shift_zero (X.inner_wide hb)]
  · intro u hu
    have j : AnalyticAt ℝ X.J (X.shift e u b) := D.analyticAt_J ..
    have d := j.differentiableAt.hasFDerivAt.comp_hasDerivAt u (h.shift_deriv hb hu)
    rwa [h.field_tangent (h.shift_wide hb hu)] at d

end Good

/-!
## Lifting translations (§CJ)

Central shift through half the pair-form plus translation gives a
Hamiltonian path for the virtual form.
-/

-- Use shift via its API from here on (also avoids expensive unfolding).
attribute [local irreducible] shift

abbrev lift := X.proc.lift

abbrev κ {d} (v z : Pairs d ℝ) := pairsForm d v z / 2

private lemma lift_def (e v x) :
    X.lift e v x = (X.shift e (κ v x.2) x.1, v + x.2) := rfl

private lemma κ_neg {d} (v z : Pairs d ℝ) : κ (-v) z = -κ v z := by simp [κ, neg_div]

private lemma κ_add_self {d} (v z : Pairs d ℝ) : κ v (v + z) = κ v z := by
  simp [κ, (pairsForm_isSymp _).skew.self]

def Tiny (v z : D.Z) : Prop := |κ v z| < X.time

lemma Tiny.neg {X : Desk D} {v z} (h : X.Tiny v z) : X.Tiny (-v) z := by
  unfold Tiny; rwa [κ_neg, abs_neg]

lemma Tiny.le {X : Desk D} {v z} (h : X.Tiny v z) : |κ v z| ≤ X.time :=
  le_of_lt h

private def path (e : ℝ) (v : D.Z) (t : ℝ) := X.lift e (t • v)
private def velocity (e : ℝ) (v : D.Z) (x : D.Box) : D.Box := (κ v x.2 • X.field e x.1, v)
private def gen (e : ℝ) (v : D.Z) (x : D.Box) := X.S e x.1 * pairsForm D.d v x.2

private lemma path_eq (e v t x) :
    X.path e v t x = (X.shift e (t * κ v x.2) x.1, t • v + x.2) := by
  simp [path, lift_def, κ, mul_div_assoc]

namespace Good

variable {X} [X.k.Strong] (h : X.Good)
include h

variable {e : ℝ} {x : D.Box} {v : D.Z}

/-- Contraction against the virtual form. -/
private lemma contraction (hx : x.1 ∈ X.wide e) (v : D.Z) :
    HasFDerivAt (X.gen e v) (X.ω e x (X.velocity e v x)) x := by
  have s := (h.S_analytic hx).differentiableAt
  have de := s.hasFDerivAt.comp x hasFDerivAt_fst
  apply (de.mul ((pairsForm _ v).hasFDerivAt.comp x hasFDerivAt_snd)).congr_fderiv
  have zero : fderiv ℝ (X.S e) x.1 (X.field e x.1) = 0 := by
    rw [← h.form_field]; exact (D.baseForm_isSymp X.lam_pos.ne').skew.self _
  refine DFunLike.ext _ _ fun u => ?_
  rw [ω, Dim.vform_apply _ (h.S_pos hx) s]
  simp [velocity, κ, h.form_field, zero]
  ring

private lemma ham_eq (hx : x.1 ∈ X.wide e) (v : D.Z) :
    X.q.ham e v x = X.velocity e v x := by
  have form := h.geometry.isSymp (x := x) X.lam_pos.ne' (h.S_pos hx)
    (h.S_analytic hx).differentiableAt
  exact Symp.ham_eq form (h.contraction hx v)

variable {t : ℝ}

omit h in
private lemma small_time (hv : X.Tiny v x.2) (ht : t ∈ Icc 0 1) :
    |t * κ v x.2| ≤ X.time := by
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hv.le

private lemma path_zero (hx : x.1 ∈ X.inner e) (v : D.Z) :
    X.path e v 0 x = x := by
  rw [X.path_eq, zero_mul, h.shift_zero (X.inner_wide hx), zero_smul, zero_add]

private lemma path_wide (hx : x.1 ∈ X.inner e) (hv : X.Tiny v x.2) (ht : t ∈ Icc 0 1) :
    (X.path e v t x).1 ∈ X.wide e := by
  rw [X.path_eq]; exact h.shift_wide hx (small_time hv ht)

private lemma path_deriv (hx : x.1 ∈ X.inner e) (hv : X.Tiny v x.2) (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun u => X.path e v u x) (X.velocity e v (X.path e v t x)) t := by
  have d : HasDerivAt (fun u => u * κ v x.2) (κ v x.2) t := by
    simpa using (hasDerivAt_id' t).mul_const (κ v x.2)
  have dt := (h.shift_deriv hx (small_time hv ht)).scomp t d
  have dz : HasDerivAt (fun u : ℝ => u • v + x.2) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).add_const x.2
  simp only [X.path_eq, velocity]
  have eq : κ v (t • v + x.2) = κ v x.2 := by
    simp [κ, (pairsForm_isSymp _).skew.self]
  rw [eq]
  exact dt.prodMk dz

private lemma κ_an (v z : D.Z) : AnalyticAt ℝ (κ v) z :=
  ((pairsForm _ v).analyticAt z).div analyticAt_const (by norm_num)

private lemma lift_analytic (hx : x.1 ∈ X.wide e) (hv : X.Tiny v x.2) :
    AnalyticAt ℝ (X.lift e v) x :=
  ((h.shift_analytic hx hv.le).comp_of_eq
    (((h.κ_an v x.2).comp_of_eq analyticAt_snd rfl).prod analyticAt_fst) rfl).prod
    (analyticAt_const.add analyticAt_snd)

private lemma path_an (hx : x.1 ∈ X.inner e) (hv : X.Tiny v x.2) (ht : t ∈ Icc 0 1) :
    AnalyticAt ℝ (Function.uncurry (X.path e v)) (t, x) := by
  have a := h.shift_analytic (X.inner_wide hx) (small_time hv ht)
  have p : AnalyticAt ℝ (fun y => y.2.1) (t, x) :=
    analyticAt_fst.comp_of_eq analyticAt_snd rfl
  have q : AnalyticAt ℝ (fun y => y.2.2) (t, x) :=
    analyticAt_snd.comp_of_eq analyticAt_snd rfl
  have k : AnalyticAt ℝ (fun y => y.1 * κ v y.2.2) (t, x) :=
    analyticAt_fst.mul ((h.κ_an v x.2).comp_of_eq q rfl)
  have f : AnalyticAt ℝ (fun y => y.1 • v + y.2.2) (t, x) :=
    (analyticAt_fst.smul analyticAt_const).add q
  have g := (a.comp_of_eq (k.prod p) rfl).prod f
  exact g.congr (Eventually.of_forall fun y => (X.path_eq _ _ _ _).symm)

private lemma lift_dom (hx : x.1 ∈ X.inner e) (hv : X.Tiny v x.2) :
    ∀ᶠ y in 𝓝 x, y.1 ∈ X.inner e ∧ X.Tiny v y.2 := by
  apply (continuousAt_fst.eventually ((X.inner_open e).eventually_mem hx)).and
  have c := (h.κ_an v x.2).continuousAt.abs
  exact continuousAt_snd.eventually (c.eventually (gt_mem_nhds hv))

private lemma lift_wide (hx : x.1 ∈ X.inner e) (hv : X.Tiny v x.2) :
    (X.lift e v x).1 ∈ X.wide e := h.shift_wide hx hv.le

private lemma lift_angular (hx : x.1 ∈ X.inner e) (hv : X.Tiny v x.2) :
    X.J (X.lift e v x).1 = X.J x.1 := h.shift_angular hx hv.le

private lemma lift_flow (hx : x.1 ∈ X.inner e) (hv : X.Tiny v x.2) :
    Digital.LiftFlow X.q X.proc e v x := by
  refine ⟨h.path_zero hx v, ?_⟩
  intro t ht
  change HasDerivAt _ (X.q.ham e v (X.path e v t x)) _
  rw [h.ham_eq (h.path_wide hx hv ht)]
  exact h.path_deriv hx hv ht

private lemma closed_form (hx : x.1 ∈ X.wide e) : IsClosedAt (X.ω e) x :=
  D.isClosedAt_vform _ (h.S_pos hx) (h.S_analytic hx).contDiffAt

private lemma lift_section (hx : x.1 ∈ X.inner e) (hv : X.Tiny v x.2) :
    Dim.IsSectionAt X.lam (X.S e) (X.lift e v) x := by
  have i := X.inner_wide hx
  have o := h.lift_wide hx hv
  have d := h.lift_dom hx hv
  refine ⟨(h.lift_analytic i hv).contDiffAt, h.S_pos i, h.S_pos o,
    (h.S_analytic i).contDiffAt, (h.S_analytic o).contDiffAt, ?_, ?_⟩
  · filter_upwards [d] with y hy using h.lift_angular hy.1 hy.2
  have m {t : ℝ} : t ∈ uIcc 0 1 → t ∈ Icc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact id
  rw [show X.lift e v = X.path e v 1 by rw [path, one_smul]]
  apply preserves_of_hamilton (H := fun _ => X.gen e v) (a := 0)
  · exact fun _ ht => h.closed_form (h.path_wide hx hv (m ht))
  · exact fun _ ht => (h.path_an hx hv (m ht)).contDiffAt
  · intro t ht
    filter_upwards [d] with y hy
    rw [vel, (h.path_deriv hy.1 hy.2 (m ht)).deriv]
    exact h.contraction (h.path_wide hy.1 hy.2 (m ht)) v
  · filter_upwards [d] with y hy using h.path_zero hy.1 v

private lemma lift_pull (hx : x.1 ∈ X.inner e) (hv : X.Tiny v x.2) :
    pull2 (X.ω e) (X.lift e v) x = X.ω e x :=
  (h.lift_section hx hv).preserves.pull_eq

private lemma lift_inverse (hx : x.1 ∈ X.wide e) (hv : X.Tiny v x.2) :
    X.lift e (-v) (X.lift e v x) = x := by
  rw [X.lift_def, X.lift_def]
  dsimp only
  rw [κ_neg, κ_add_self, h.shift_inverse hx hv.le, neg_add_cancel_left]

private lemma lift_carries {s : Set D.Box} (ms : MeasurableSet s)
    (hs : ∀ x ∈ s, x.1 ∈ X.inner e ∧ X.Tiny v x.2) (j) :
    Carries (X.flux e j) (X.flux e j) (X.lift e v) s := by
  have hi : LeftInvOn (X.lift e (-v)) (X.lift e v) s :=
    fun x hx => h.lift_inverse (X.inner_wide (hs x hx).1) (hs x hx).2
  exact h.geometry.carries_flux X.lam_pos ms hi.injOn
    (fun x hx => h.lift_section (hs x hx).1 (hs x hx).2) j

lemma P_lift (hx : x.1 ∈ X.wide e) (hv : X.Tiny v x.2) :
    X.Pz e (X.lift e v x) = X.m.lift v (X.Pz e x) :=
  Prod.ext (h.P_shift hx hv.le) rfl

private lemma tiny_mesh (hv : ‖v‖ ≤ X.cap) {z} (hz : ‖z‖ ≤ X.g.mesh) :
    X.Tiny v z := by
  have a : ‖pairsForm D.d v‖ < X.L := by pay h [hv, h.pairs_le, h.cap_le]
  calc
    |κ v z| ≤ ‖pairsForm D.d v‖ * ‖z‖ := by
      rw [κ, abs_div, abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two)]
      exact (half_le_self (abs_nonneg _)).trans ((pairsForm D.d v).le_opNorm z)
    _ ≤ ‖pairsForm D.d v‖ * X.g.mesh := by gcongr
    _ < X.time := mul_lt_mul_of_pos_right a X.mesh_pos

end Good

/-!
## From cell to ordinary coordinates (§CJ)

Central shifts of either sign, selected by cell.
-/

open MeasureTheory

/-- Pure translation in virtual pairs. -/
def translate {d : ℕ} {α : Type} (v : Pairs d ℝ) (x : α × Pairs d ℝ) :=
  (x.1, v + x.2)

private lemma carries_translate {d : ℕ} {α : Type} [MeasurableSpace α] (μ : Measure α)
    (v : Pairs d ℝ) :
    Carries (μ.prod volume) (μ.prod volume) (translate v) univ := by
  let f : α × Pairs d ℝ ≃ᵐ α × Pairs d ℝ :=
    { toFun := translate v
      invFun := translate (-v)
      left_inv x := Prod.ext rfl (neg_add_cancel_left ..)
      right_inv x := Prod.ext rfl (add_neg_cancel_left ..)
      measurable_toFun := measurable_fst.prodMk (measurable_const.add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_const.add measurable_snd) }
  refine ⟨MeasurableSet.univ, f.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe MeasurableSet.univ), ?_⟩
  intro s _ hs
  change (μ.prod volume) (f '' s) = _
  rw [f.image_eq_preimage_symm, Measure.prod_apply (hs.preimage f.symm.measurable),
    Measure.prod_apply hs]
  exact lintegral_congr fun a => measure_preimage_add volume (-v) (Prod.mk a ⁻¹' s)

abbrev ord := X.proc.ordinary X.g
abbrev cell := X.proc.cell X.g

private def jump (s : Bool) (z : D.Z) :=
  if s then X.g.center (X.g.index z) else -X.g.center (X.g.index z)
private def shear (s : Bool) (e : ℝ) (x : D.Box) :=
  (X.shift e (κ (X.jump s x.2) x.2) x.1, x.2)

private lemma jump_not (s z) : X.jump (!s) z = -X.jump s z := by cases s <;> simp [jump]

private lemma ord_eq : X.ord = X.shear true := by
  funext e x
  refine Prod.ext ?_ rfl
  let v := X.g.center (X.g.index x.2)
  have h := κ_add_self v (X.g.offset x.2)
  rw [show v + X.g.offset x.2 = _ from X.g.center_index_add_offset _] at h
  change X.shift e (κ v (X.g.offset x.2)) x.1 = X.shift e (κ v x.2) x.1
  rw [h]

private lemma cell_eq : X.cell = X.shear false := rfl

private lemma shear_eq (s e x v) (hv : X.jump s x.2 = v) :
    X.shear s e x = translate (-v) (X.lift e v x) := by
  subst v; simp [X.lift_def, shear, translate]

namespace Good

variable {X} [X.k.Strong] (h : X.Good)
include h

variable {z : D.Z} {e : ℝ} {x : D.Box}

lemma norm_offset (hz : z ∈ X.g.offsets) : ‖z‖ ≤ X.g.mesh :=
  (X.g.norm_le_of_mem_offsets hz).trans (half_le_self X.mesh_pos.le)

lemma tiny_center (hz : z ∈ X.g.offsets) (i) : X.Tiny (X.g.center i) z :=
  h.tiny_mesh (h.center_cap i) (h.norm_offset hz)

lemma tiny_index (hz : z ∈ X.g.box) : X.Tiny (X.g.center (X.g.index z)) z := by
  have k := κ_add_self (X.g.center (X.g.index z)) (X.g.offset z)
  rw [X.g.center_index_add_offset] at k
  unfold Tiny
  rw [k]
  exact h.tiny_center (X.g.offset_mem h.valid hz) _

private lemma tiny_jump (hz : z ∈ X.g.box) (s) : X.Tiny (X.jump s z) z := by
  cases s
  · exact (h.tiny_index hz).neg
  · exact h.tiny_index hz

private lemma shear_inverse (hb : x.1 ∈ X.wide e) (hz : x.2 ∈ X.g.box) (s) :
    X.shear (!s) e (X.shear s e x) = x := by
  simp only [shear, X.jump_not, κ_neg, h.shift_inverse hb (h.tiny_jump hz s).le]

private lemma shear_carries (s e j) :
    Carries (X.flux e j) (X.flux e j) (X.shear s e) (X.q.buffer e) := by
  have hi : InjOn (X.shear s e) (X.q.buffer e) :=
    LeftInvOn.injOn fun _ hx => h.shear_inverse (X.pad_wide hx.1) hx.2 s
  let A (i : X.g.Idx) := X.q.buffer e ∩ {x | X.g.index x.2 = i}
  have cover : X.q.buffer e = ⋃ i, A i :=
    Subset.antisymm (fun _ hx => mem_iUnion.mpr ⟨_, hx, rfl⟩)
      (iUnion_subset fun _ => inter_subset_left)
  rw [cover] at hi ⊢
  refine Carries.iUnion (fun i => ?_) hi
  have ma : MeasurableSet (A i) :=
    (X.q.measurableSet_buffer e).inter ((measurableSet_singleton i).preimage
      (X.g.measurable_index.comp measurable_snd))
  let v := if s then X.g.center i else -X.g.center i
  have hj (x) (hx : x ∈ A i) : X.jump s x.2 = v := by
    rw [jump, show X.g.index _ = _ from hx.2]
  have dom (x) (hx : x ∈ A i) : x.1 ∈ X.inner e ∧ X.Tiny v x.2 :=
    ⟨X.pad_inner hx.1.1, hj x hx ▸ h.tiny_jump hx.1.2 s⟩
  have t : Carries (X.flux e j) (X.flux e j) (translate (-v)) univ := carries_translate _ _
  exact (t.comp (h.lift_carries ma dom j) (mapsTo_univ ..)).congr
    fun x hx => (X.shear_eq s e x _ (hj x hx)).symm

private lemma change_shear (s) :
    Digital.Change X.q (X.shear s) (X.shear (!s)) where
  inverse _ _ hx := h.shear_inverse (X.pad_wide hx.1) hx.2 s
  close _ _ hx := by
    rw [shear, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact h.shift_move (X.pad_wide hx.1) (h.tiny_jump hx.2 s).le
  angular _ _ hx := h.shift_angular (X.pad_inner hx.1) (h.tiny_jump hx.2 s).le
  carries := h.shear_carries s
  equivariant _ hg _ _ hx hy := Prod.ext
    (h.shift_symm (X.pad_wide hx.1) (h.tiny_jump hx.2 s).le hg (X.pad_wide hy.1)) rfl

lemma cells : Digital.Cells X.q X.proc where
  lam_pos := X.lam_pos
  valid := h.valid
  gap_lt := h.gap_lt
  ordinary := by
    change Digital.Change X.q X.ord X.cell
    rw [X.ord_eq, X.cell_eq]
    exact h.change_shear true
  cell := by
    change Digital.Change X.q X.cell X.ord
    rw [X.ord_eq, X.cell_eq]
    exact h.change_shear false
  lift e j x hx :=
    have pi := X.pad_inner hx.1
    have v := h.tiny_center hx.2 j
    ⟨h.lift_flow pi v, h.lift_analytic (X.inner_wide pi) v, h.lift_pull pi v⟩

lemma cell_wide (hy : x ∈ X.q.buffer e) : (X.cell e x).1 ∈ X.wide e :=
  h.shift_wide (X.pad_inner hy.1) (h.tiny_index hy.2).neg.le

/-- Local analyticity on cells. -/
lemma analytic_change (hb : x.1 ∈ X.wide e) (hz : x.2 ∈ X.g.box)
    (hi : ∀ᶠ y in 𝓝 x, X.g.index y.2 = X.g.index x.2) :
    AnalyticAt ℝ (X.ord e) x ∧ AnalyticAt ℝ (X.cell e) x := by
  suffices w : ∀ s, AnalyticAt ℝ (X.shear s e) x by
    rw [X.ord_eq, X.cell_eq]; exact ⟨w true, w false⟩
  intro s
  let v := X.jump s x.2
  have a : AnalyticAt ℝ (translate (-v)) (X.lift e v x) :=
    analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)
  refine (a.comp (h.lift_analytic hb (h.tiny_jump hz s))).congr ?_
  filter_upwards [hi] with y hy using (X.shear_eq _ _ _ _ (by rw [jump, hy]; rfl)).symm

end Good

/-!
## The success predicate (§CJ)

Openness and equivariance. Post-sensor readings in this predicate use the
whole padded grid, at lifted inputs.
-/

section

abbrev core := X.q.core
abbrev cylinder := X.q.cylinder
abbrev buffer := X.q.buffer
abbrev domain := X.proc.domain X.g
abbrev success := X.proc.success

/-- Belongs stably to a public cell. -/
def Inside (z : D.Z) : Prop :=
  ∀ᶠ y in 𝓝 z, y ∈ X.g.box ∧ X.g.index y = X.g.index z

lemma Inside.label {X : Desk D} {x : D.Box} (hz : X.Inside x.2) :
    ∀ᶠ y in 𝓝 x, X.g.index y.2 = X.g.index x.2 :=
  continuousAt_snd.eventually (hz.mono fun _ hy => hy.2)

/-- Post-sensor map to virtual pairs. The second component is at input an offset. -/
def post (a : ℕ) (v : D.Z) (x : D.NPhase) :=
  (X.m.M a true (X.m.lift v x)).2

def label (x : D.Box) := X.g.index x.2

/-- Normalized seed to be lifted to various cells. -/
def raw (e : ℝ) (x : D.Box) : D.NPhase := (X.P e x.1, X.g.offset x.2)

variable {e : ℝ} {x : D.Box}

lemma success_buffer (hx : x ∈ X.success e) : x ∈ X.buffer e :=
  X.q.cylinder_subset e hx.1

lemma success_wide (hx : x ∈ X.success e) : x.1 ∈ X.wide e :=
  X.pad_wide (X.success_buffer hx).1

lemma offset_lt (hx : x ∈ X.success e) :
    ‖X.g.offset x.2‖ < X.g.mesh / 2 - X.digit := hx.2.offset

lemma at_core {b} (hb : b ∈ X.core e) : ∀ᶠ c in 𝓝 b, c ∈ X.core e :=
  Metric.isOpen_thickening.mem_nhds hb

end

namespace Good

variable {X} [X.k.Strong] (h : X.Good)
include h

variable {e : ℝ} {x : D.Box} {z : D.Z}

lemma inside_of_sub {i} (hz : ‖z - X.g.center i‖ < X.g.mesh / 2) :
    z ∈ X.g.box ∧ X.g.index z = i ∧ X.Inside z := by
  have ev : ∀ᶠ y in 𝓝 z, y ∈ X.g.box ∧ X.g.index y = i := by
    filter_upwards [(continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds hz)]
      with y hy
    have m := (X.g.center_add_mem_cell i).mpr (X.g.mem_offsets_of_norm_lt hy)
    simp only [Pi.sub_apply, id_eq, add_sub_cancel] at m
    exact ⟨X.g.cell_subset_box h.valid _ m, X.g.index_eq_of_mem_cell m⟩
  exact ⟨ev.self_of_nhds.1, ev.self_of_nhds.2,
    ev.mono fun y hy => ⟨hy.1, hy.2.trans ev.self_of_nhds.2.symm⟩⟩

lemma success_inside (hx : x ∈ X.success e) : X.Inside x.2 :=
  (h.inside_of_sub ((X.offset_lt hx).trans
    (sub_lt_self _ (X.R_pos _)))).2.2

lemma success_offset (hx : x ∈ X.success e) : X.g.offset x.2 ∈ X.g.offsets :=
  X.g.offset_mem h.valid hx.1.2

private lemma raw_cont (hx : x ∈ X.success e) : ContinuousAt (X.raw e) x := by
  have h0 : ContinuousAt (fun y : D.Box => X.g.offset y.2) x := by
    apply (continuousAt_snd.sub (continuousAt_const (y := X.g.center (X.g.index x.2)))).congr
    filter_upwards [(h.success_inside hx).label] with y hy
    rw [Grid.offset, hy]; rfl
  exact ((h.P_analytic (X.success_wide hx)).continuousAt.comp continuousAt_fst).prodMk h0

/-! ### Observation bus -/

attribute [local irreducible] Bus.encode Bus.concat

variable {b : D.Base} {a : ℕ}

lemma O_cont (hb : b ∈ X.wide e) (ha : a < X.count) : ContinuousAt (X.O e a) b :=
  ((h.regular hb).obs_est ha |>.analyticAt (by rates_pos)).continuousAt.comp
    (h.P_analytic hb).continuousAt

lemma measurable_bus (e) : Measurable ((X.q.pad e).domRestrict (X.bus e)) := by
  have m (i : Fin X.count) : Measurable ((X.q.pad e).domRestrict (X.O e i)) := by
    apply Continuous.measurable
    exact continuousOn_iff_continuous_domRestrict.mp
      (fun _ hb => (h.O_cont (X.pad_wide hb) i.isLt).continuousWithinAt)
  exact (Bus.measurable_encode X.B.binDepth X.count).comp
    (Measurable.of_eval (f := fun b : X.q.pad e => fun i : Fin X.count => X.O e i b) m)

lemma bus_eq (hx : x ∈ X.success e) (hd : dist (X.P e b) (X.P e x.1) ≤ X.tube) :
    X.bus e b = X.bus e x.1 := by
  unfold Desk.bus
  simp only [Function.comp_apply, Board.bus, Bus.encode]
  apply congrArg (Bus.concat X.B.binDepth)
  funext i
  apply (hx.2.obs i i.isLt).bin_eq
  have op := (h.regular (X.success_wide hx)).obs_est i.isLt
  have h₁ : X.tube ≤ X.H⁻¹ / 2 := by pay h
  exact (lip_half op (by rates_pos) (hd.trans h₁)
    ((dist_self _).le.trans (by rates_pos))).trans (by pay h [hd])

lemma stable (hx : x ∈ X.success e) : ∀ᶠ y in 𝓝 x,
    X.label y = X.label x ∧ X.bus e y.1 = X.bus e x.1 := by
  filter_upwards [(h.success_inside hx).label,
    (h.raw_cont hx).fst.eventually (Metric.closedBall_mem_nhds _ (show 0 < X.tube by rates_pos))]
    with y hy hd using ⟨hy, h.bus_eq hx hd⟩

/-! ### Readings after lifting and sensor application -/

lemma padded_cap (j) : ‖X.B.padded.center j‖ ≤ X.cap :=
  (X.B.norm_padded_center (padSide_pos _) j).trans (half_le_self X.cap_pos.le)

variable {v : D.Z}

lemma model_lift_pad (hb : b ∈ X.wide e) (hv : ‖v‖ ≤ X.cap) (hz : ‖z‖ ≤ X.g.mesh) :
    X.m.lift v (X.P e b, z) ∈ pad X.H (X.P e b) := by
  refine ⟨(h.C_move hb (h.tiny_mesh hv hz).le).trans h.time_inv, ?_⟩
  change ‖v + z‖ ≤ _
  pay h [hv, h.cap_le, hz, h.mesh]

private lemma post_cont (hb : b ∈ X.wide e) (ha : a < X.count)
    (hv : ‖v‖ ≤ X.cap) (hz : ‖z‖ ≤ X.g.mesh) :
    ContinuousAt (X.post a v) (X.P e b, z) := by
  have m := ((h.regular hb).sensor_est ha (h.model_lift_pad hb hv hz)).analyticAt (by rates_pos)
  have s : ContinuousAt (X.m.M a true) (X.m.lift v (X.P e b, z)) := by
    simpa using m.continuousAt.add continuousAt_id
  have ca := (h.C_analytic hb ((h.tiny_mesh hv hz).le.trans h.time_H)).continuousAt
  have k : Continuous (fun p : D.NPhase => (κ v p.2, p.1)) :=
    ((((pairsForm D.d v).continuous.comp continuous_snd).div_const _).prodMk continuous_fst)
  have l :=
    ContinuousAt.comp (f := fun p : D.NPhase => (κ v p.2, p.1)) (x := (X.P e b, z)) ca k.continuousAt
  have l' : ContinuousAt (X.m.lift v) (X.P e b, z) :=
    l.prodMk ((continuousAt_const (y := v)).add continuousAt_snd)
  exact (s.comp l').snd

lemma success_open (e) : IsOpen (X.success e) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have w := X.success_wide hx
  have m := h.norm_offset (h.success_offset hx)
  have r := h.raw_cont hx
  have obs : ∀ᶠ y in 𝓝 x, ∀ a : Fin X.count,
      Away X.B.binDepth X.bin (X.O e a y.1) := by
    refine eventually_all.mpr fun a => ?_
    exact continuousAt_fst.eventually ((h.O_cont w a.isLt).eventually
      ((Away.isOpen _ _).mem_nhds (hx.2.obs a a.isLt)))
  have post : ∀ᶠ y in 𝓝 x, ∀ (a : Fin X.count) j i, i.pair = 0 →
      Away X.g.depth X.digit (X.post a (X.B.padded.center j) (X.raw e y) i) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun j =>
      eventually_all.mpr fun i => eventually_all.mpr fun hi => ?_
    have c := ContinuousAt.comp (f := X.raw e) (x := x)
      (h.post_cont w a.isLt (h.padded_cap j) m) r
    exact c.eventually ((continuous_apply i : Continuous fun z : D.Z => z i).continuousAt.eventually
      ((Away.isOpen _ _).mem_nhds (hx.2.post a a.isLt j i hi)))
  filter_upwards [continuousAt_fst.eventually (X.at_core hx.1.1),
    continuousAt_snd.eventually (h.success_inside hx), obs, post,
    r.snd.norm.eventually (gt_mem_nhds (X.offset_lt hx))]
    with y cy zy oy py fy using
      ⟨⟨cy, zy.1⟩, (fun a ha => oy ⟨a, ha⟩), fy, (fun a ha => py ⟨a, ha⟩)⟩

variable {g : D.Symmetry}

private lemma obs_symm (hg : g.Diag) (hb : b ∈ X.wide e)
    (hb' : g.base b ∈ X.wide (g.energy * e)) (ha : a < X.count) :
    X.m.obs a (X.P (g.energy * e) (g.base b)) = X.m.obs a (X.P e b) :=
  (h.twin (X.seed hb) (X.seed hb')).obs g hg (h.P_symm hb hg) a ha

lemma bus_symm (hg : g.Diag) (hb : b ∈ X.wide e)
    (hb' : g.base b ∈ X.wide (g.energy * e)) :
    X.bus (g.energy * e) (g.base b) = X.bus e b := by
  simp only [bus, Function.comp_apply, Board.bus]
  apply congrArg (Bus.encode _)
  exact funext fun a => h.obs_symm hg hb hb' a.isLt

private lemma post_symm (hg : g.Diag) (hb : b ∈ X.wide e)
    (hb' : g.base b ∈ X.wide (g.energy * e)) (ha : a < X.count)
    (hv : ‖v‖ ≤ X.cap) (hz : ‖z‖ ≤ X.g.mesh) :
    (X.m.M a true (X.m.lift v (X.P (g.energy * e) (g.base b), z))).2 =
      (X.m.M a true (X.m.lift v (X.P e b, z))).2 := by
  have ht := (h.tiny_mesh hv hz).le
  have hC := (h.twin (X.seed hb) (X.seed hb')).C g hg (h.P_symm hb hg) _ (ht.trans h.time_H)
  exact (h.twin (h.C_mem hb ht) (h.C_mem hb' ht)).virtual g hg hC a ha (v + z)
    (h.model_lift_pad hb hv hz).2

lemma success_equivariant (hg : g.Diag) (hx : x ∈ X.success e)
    (hx' : g.vbox x ∈ X.cylinder (g.energy * e)) :
    g.vbox x ∈ X.success (g.energy * e) := by
  have hb := X.success_wide hx
  have hb' : g.base x.1 ∈ X.wide (g.energy * e) := X.pad_wide (X.core_pad hx'.1)
  refine ⟨hx', ?_⟩
  change Margins X.B X.m X.bin X.digit (X.P _ (g.base x.1)) (X.g.offset x.2)
  refine ⟨?_, hx.2.offset, ?_⟩
  · intro a ha
    rw [h.obs_symm hg hb hb' ha]
    exact hx.2.obs a ha
  · intro a ha j i hi
    rw [h.post_symm hg hb hb' ha (h.padded_cap j) (h.norm_offset (h.success_offset hx))]
    exact hx.2.post a ha j i hi

end Good

/-- The remaining loss inequality. -/
def LossOK : Prop :=
  ∀ e j, X.flux e (some j) (X.cylinder e \ X.success e) ≤ ENNReal.ofReal X.loss

end Desk
end OAI.MathematicalPhysics.NewtonianGravity.Three.ND
