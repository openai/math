module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinDiffraction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Geometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinSep -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Comparison with Jacobi fields of a ruling

Identify the paraxial symplectic transfer on transverse pairs with
the real linearized ray in tube coordinates (ERays.1).
This is a qualitative lemma involving the geometric alignment
conditions on the leading operator; we state it in `Test` language
for ease of application.

For `Test.Geo.delta`, suppose a launched ruling runs along the axis
with covector pulling back to −du. Take a variation of initial data,
transverse in the sense of the tautological form. Use (x,p) variables
in the tube chart with sign of momentum flipped. Then:

* Tautological-form conservation gives δx₀ = 0.
* At axis p = du. Hamiltonian with principal matrix A gives
  x' = b A p, p' = −(b/2) (∂A)(p,p); b the speed factor, 1/A₃₀ on axis.
* Alignment: A₀₀ vanishes to second order, and Aᵢ₀ vanishes (i = 1,2).
  Hence the differentiated null constraint gives δp₃ = 0.
* Linearizing these Hamilton equations in the transverse slots
  gives exactly `Quad.ham` acting on (δx,δp) in these slots.
  Variation of b drops out as the transverse RHS vanishes on axis.
  The formula is local; then integrate along the whole axis segment.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

open Ray (Phase)
open Filter Topology Set

@[expose] public section

/-- Transverse momentum-to-position Jacobi matrix from the waist. -/
def Tube.transfer (g : Tube) (s : Span) (u t : ℝ) : Mat 2 :=
  (Quad.mkOf (g.A s)).jacobi u 0 t

/-- Position variation in the tube basis. -/
def Launch.deltaX (L : Launch) (g : Tube) (s : ℝ) (w v : Phase 3) : X 4 :=
  fderiv ℝ g.back (L.E s w) (fderiv ℝ (L.E s) w v)

/-- Transverse observers: position and signed covector. At fixed
master stamp; equivalent to using fixed tube time since the axial
transverse state is constant zero. -/
def Launch.delta (L : Launch) (g : Tube) (z : X 4) (s : ℝ) (w v : Phase 3) : XP :=
  let dx := L.deltaX g s w v
  (xx dx,
    xx (-((fderiv ℝ (jac g.emb) z dx).tp.mv (L.N s w) +
      (jac g.emb z).tp.mv (fderiv ℝ (L.N s) w v))))

end

-- begin internal

namespace Jacobi
open StableAttractors.Extensions
open scoped Dominance

open scoped Accelerate FastAdditive

/-! ## Linearizing the paraxial system -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ × ℝ → E} {t s : ℝ}

lemma fst_d (h : DifferentiableAt ℝ f (t, s)) :
    HasDerivAt (fun r => f (r, s)) (pd (.inl ()) f (t, s)) t :=
  h.along_left

lemma snd_d (h : DifferentiableAt ℝ f (t, s)) :
    HasDerivAt (fun y => f (t, y)) (pd (.inr ()) f (t, s)) s :=
  h.along_right

end

lemma component {n : ℕ} {f : ℝ → X n} {x : X n} {t : ℝ}
    (h : HasDerivAt f x t) (i) : HasDerivAt (fun s => f s i) (x i) t :=
  hasDerivAt_pi.mp h i

lemma mixed {f : ℝ × ℝ → X 4} {t : ℝ} {i : Fin 4}
    (hf : CAt 2 f (t, 0))
    {g : ℝ → ℝ}
    (hg : ∀ᶠ y in 𝓝 0, HasDerivAt (fun r => f (r, y) i) (g y) t)
    {v : ℝ} (hv : HasDerivAt g v 0) :
    HasDerivAt (fun r => pd (.inr ()) f (r, 0) i) v t := by
  have e : (fun y => pd (.inl ()) f (t, y) i) =ᶠ[𝓝 0] g := by
    filter_upwards [hg, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hf.ev (by decide))]
      with y hy hf'
    exact (component (fst_d (hf'.diff (by decide))) i).unique hy
  rw [← (component (snd_d (hf.pd (.inl ()) (by decide)).diff1) i).unique
    (hv.congr_of_eventuallyEq e), pd_comm _ _ hf]
  exact component (fst_d (hf.pd _ (by decide)).diff1) i

lemma tp_d {n m : ℕ} {t : ℝ} {A : ℝ → Mat n m} {dA}
    (ha : HasDerivAt A dA t) : HasDerivAt (fun r => (A r).tp) dA.tp t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    component (hasDerivAt_pi.mp ha j) i

section
variable {u t : ℝ}

lemma axial (u t : ℝ) :
    HasDerivAt (fun r => axisPt (u, r)) (axis (X 4) 3) t :=
  hasDerivAt_ixt_t u 0 t

/-- Variation of an entry vanishing on axis only sees transverse derivatives. -/
lemma entry_d {A : X 4 → Mat 4} {dx : X 4} {i j}
    (h : CAt 1 A (axisPt (u, t))) (hd : dx 0 = 0)
    (hz : ∀ᶠ r in 𝓝 t, A (axisPt (u, r)) i j = 0) :
    fderiv ℝ A (axisPt (u, t)) dx i j =
      ∑ k, pd (tx k) (fun z => A z i j) (axisPt (u, t)) * dx (tx k) := by
  have e : pd 3 (fun z => A z i j) (axisPt (u, t)) = 0 :=
    ((h.entry i j).diff1.hasFDerivAt.comp_hasDerivAt t (axial _ _)).unique
      ((hasDerivAt_const _ 0).congr_of_eventuallyEq hz)
  rw [fderiv_eq_sum, Finset.sum_apply, Finset.sum_apply, sum_tx]
  change dx 0 * _ + (∑ k, dx (tx k) * pd (tx k) A _ i j) + dx 3 * pd 3 A _ i j = _
  simp only [hd, zero_mul, ← pd_mat_entry _ h.diff1, e, mul_zero, zero_add, add_zero]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Symbol hypotheses at an axial event. -/
structure Symbol (A : X 4 → Mat 4) (u t : ℝ) : Prop where
  reg : CAt 2 A (axisPt (u, t))
  symm : ∀ᶠ x in 𝓝 (axisPt (u, t)), (A x).Symm
  align : ∀ᶠ r in 𝓝 t, Test.PhaseAligned A (u, r)
  nz : A (axisPt (u, t)) 3 0 ≠ 0

end

structure Orbit (A : X 4 → Mat 4) (x p : ℝ → X 4) (b t : ℝ) : Prop where
  null : (A (x t)).bil (p t) (p t) = 0
  fst (i) : HasDerivAt (fun r => x r i) (b * (A (x t)).mv (p t) i) t
  snd (i) : HasDerivAt (fun r => p r i) (b * (-(pd i A (x t)).bil (p t) (p t) / 2)) t

def δ (x : ℝ × ℝ → X 4) (t : ℝ) := pd (.inr ()) x (t, 0)

/-- Local setup for the Hamiltonian linearization. First argument time,
second argument variation parameter. -/
structure Variation (A : X 4 → Mat 4) (u t : ℝ)
    (x p : ℝ × ℝ → X 4) (b : ℝ → ℝ) : Prop extends Symbol A u t where
  xr : CAt 2 x (t, 0)
  pr : CAt 2 p (t, 0)
  x_ax : ∀ᶠ r in 𝓝 t, x (r, 0) = axisPt (u, r)
  p_ax : p (t, 0) = axis (X 4) 0
  orbit : ∀ᶠ y in 𝓝 0, Orbit A (fun r => x (r, y)) (fun r => p (r, y)) (b y) t

namespace Variation
variable {A : X 4 → Mat 4} {u t : ℝ} {x p : ℝ × ℝ → X 4} {b : ℝ → ℝ}
  (h : Variation A u t x p b)
include h

local notation "z" => axisPt (u, t)

lemma x0 : x (t, 0) = z := h.x_ax.self_of_nhds
lemma dA : CAt 1 A z := h.reg.lower (by decide)

lemma coeff {B : X 4 → Mat 4} (hd : CAt 1 B z) :
    HasDerivAt (fun y => B (x (t, y))) (fderiv ℝ B z (δ x t)) 0 := by
  rw [← h.x0] at hd ⊢
  exact hd.diff1.hasFDerivAt.comp_hasDerivAt _ (snd_d (h.xr.diff (by decide)))

lemma mom : HasDerivAt (fun y => p (t, y)) (δ p t) 0 :=
  snd_d (h.pr.diff (by decide))

lemma vel (i) :
    HasDerivAt (fun y => (A (x (t, y))).mv (p (t, y)) i)
      (fderiv ℝ A z (δ x t) i 0 + (A z).mv (δ p t) i) 0 := by
  have v := component ((h.coeff h.dA).mv h.mom) i
  rwa [Pi.add_apply, h.x0, h.p_ax, Mat.mv_axis_apply] at v

lemma form {B : X 4 → Mat 4} (hd : CAt 1 B z) (hs : (B z).Symm) :
    HasDerivAt (fun y => (B (x (t, y))).bil (p (t, y)) (p (t, y)))
      (fderiv ℝ B z (δ x t) 0 0 + 2 * (B z).tp.mv (δ p t) 0) 0 := by
  have v := (h.coeff hd).matBil h.mom h.mom
  rwa [h.x0, h.p_ax, Mat.bil_axis_axis, hs.bil (axis _ _), Mat.bil_axis_right,
    add_assoc, ← two_mul] at v

lemma scale : b 0 = (A z 3 0)⁻¹ := by
  have e := (h.orbit.self_of_nhds.fst 3).unique
    (component ((axial u t).congr_of_eventuallyEq h.x_ax) 3)
  rw [h.x0, h.p_ax, Mat.mv_axis_apply] at e
  exact eq_inv_of_mul_eq_one_left e

lemma scale_d : DifferentiableAt ℝ b 0 := by
  have nz : (A (x (t, 0))).mv (p (t, 0)) 3 ≠ 0 := by
    rw [h.x0, h.p_ax, Mat.mv_axis_apply]; exact h.nz
  have nd := component (snd_d (h.xr.pd (.inl ()) (by decide)).diff1) 3
  refine (nd.div (h.vel 3) nz).differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [h.orbit,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.xr.ev (by decide)),
    (h.vel 3).continuousAt.eventually_ne nz] with y o d v
  exact (eq_div_iff v).mpr ((o.fst 3).unique (component (fst_d (d.diff (by decide))) 3))

variable (h0 : δ x t 0 = 0)
include h0

lemma end_zero : δ p t 3 = 0 := by
  have s := h.form h.dA h.symm.self_of_nhds
  have e := s.unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
    (h.orbit.mono fun _ m => m.null))
  obtain ⟨v, d, a⟩ := h.align.self_of_nhds
  rw [entry_d h.dA h0 (h.align.mono fun _ m => m.1), Mat.mv, sum_tx] at e
  simp only [Mat.tp, d, a, v, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))).resolve_left h.nz

local notation "q" => Quad.mkOf A

lemma fst (i) :
    HasDerivAt (fun r => δ x r (tx i))
      (((q).L (u, t)).mv (xx (δ x t)) i + ((q).M (u, t)).mv (xx (δ p t)) i) t := by
  refine mixed h.xr (g := fun y => b y * (A (x (t, y))).mv (p (t, y)) (tx i))
    (h.orbit.mono fun _ o => o.fst _) ?_
  have a := h.align.mono fun _ m => m.2.2 i
  have w := h.scale_d.hasDerivAt.mul (h.vel (tx i))
  rw [entry_d h.dA h0 a, h.scale, h.x0, h.p_ax, Mat.mv_axis_apply,
    a.self_of_nhds, mul_zero, zero_add,
    Mat.mv, sum_tx, a.self_of_nhds, zero_mul, h.end_zero h0, mul_zero, add_zero, zero_add] at w
  simp only [Mat.mv, Quad.mkOf, xx, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum, ← mul_add]
  exact w

lemma snd (i) :
    HasDerivAt (fun r => δ p r (tx i))
      (-(((q).N (u, t)).mv (xx (δ x t)) i + ((q).L (u, t)).tp.mv (xx (δ p t)) i)) t := by
  let B := pd (tx i) A
  have hb : CAt 1 B z := h.reg.pd _ le_rfl
  have e (j k) : (fun w => B w j k) =ᶠ[𝓝 z] pd (tx i) (fun w => A w j k) :=
    (h.dA.ev (by decide)).mono fun _ d => (pd_mat_entry _ d.diff1 _ _).symm
  have s : (B z).Symm := fun j k => by
    rw [(e j k).eq_of_nhds, (e k j).eq_of_nhds]
    exact pd_congr _ (h.symm.mono fun _ sym => sym _ _)
  have a : ∀ᶠ r in 𝓝 t, B (axisPt (u, r)) 0 0 = 0 := by
    filter_upwards [h.align, (axial u t).continuousAt.eventually (e 0 0)] with r ha er
    exact er.trans (ha.2.1 i)
  have r (k) :
      pd k (fun w => B w 0 0) z = pd (tx i) (pd k (fun w => A w 0 0)) z :=
    (pd_congr k (e 0 0)).trans (pd_comm _ _ (h.reg.entry 0 0))
  refine mixed h.pr (g := fun y => b y * (-(B (x (t, y))).bil (p (t, y)) (p (t, y)) / 2))
    (h.orbit.mono fun _ o => o.snd _) ?_
  have w := h.scale_d.hasDerivAt.mul ((h.form hb s).neg.div_const 2)
  refine w.congr_deriv ?_
  symm
  rw [entry_d hb h0 a, h.scale, Pi.neg_apply, h.x0, h.p_ax, Mat.bil_axis_axis, a.self_of_nhds]
  unfold Mat.mv
  rw [sum_tx]
  have val (j) : B z j 0 = pd (tx i) (fun w => A w j 0) z := (e j 0).eq_of_nhds
  simp only [Mat.tp, Quad.mkOf, xx, r, a.self_of_nhds, h.end_zero h0, zero_mul, mul_zero,
    zero_add, add_zero, div_eq_inv_mul, mul_inv_rev, mul_assoc, ← Finset.mul_sum]
  simp only [val]
  ring

lemma deriv :
    HasDerivAt (fun r => (xx (δ x r), xx (δ p r)))
      ((q).ham (u, t) (xx (δ x t), xx (δ p t))) t :=
  (hasDerivAt_pi.mpr (h.fst h0)).prodMk (hasDerivAt_pi.mpr (h.snd h0))

end Variation

/-! ## Hamiltonian transformation to tube coordinates -/

structure Chart (g : Tube) (x : X 4) : Prop where
  f : CAt 3 g.emb x
  b : CAt 3 g.back (g.emb x)
  left : g.back ∘ g.emb =ᶠ[𝓝 x] id
  right : g.emb ∘ g.back =ᶠ[𝓝 (g.emb x)] id

def plain (g : Tube) := pullMetric g.emb g.base.metric
def weight (s : Span) (x : X 4) := (s.d (x 3))⁻¹

namespace Chart
variable {g : Tube} {x : X 4} (h : Chart g x)
include h

lemma back : g.back (g.emb x) = x := h.left.eq_of_nhds

lemma near : ∀ᶠ y in 𝓝 x, Chart g y := by
  filter_upwards [h.f.ev (by decide), h.left.eventually_nhds,
    h.f.continuousAt.eventually ((h.b.ev (by decide)).and h.right.eventually_nhds)]
    with y a b c
  exact ⟨a, c.1, b, c.2⟩

lemma rear : ∀ᶠ y in 𝓝 (g.emb x), Chart g (g.back y) ∧ g.emb (g.back y) = y :=
  (h.b.continuousAt.eventually (by rw [h.back]; exact h.near)).and h.right

lemma fb : (jac g.emb x).mm (jac g.back (g.emb x)) = Mat.one 4 := by
  have e := jac_congr h.right
  rwa [jac_comp _ (h.b.diff (by decide)), h.back, jac_id] at e
  rw [h.back]; exact h.f.diff (by decide)

lemma push : pullMetric g.back (plain g) (g.emb x) = g.base.metric (g.emb x) := by
  unfold plain pullMetric
  rw [h.back, ← Mat.pull_mm, h.fb, Mat.pull_one]

lemma prin (s : Span) : (weight s x • plain g x).inv = g.A s x := by
  unfold weight plain pullMetric
  rw [Mat.inv_smul, inv_inv, Mat.inv_pull, Mat.inv_eq_right_inv h.fb]
  funext i j
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    ← Mat.bil_axis_axis (Mat.pull _ _) i j, Mat.pull_bil]
  unfold Tube.A Tube.inv Tube.host Tube.jacBack
  rw [ER.invTen_unpack]
  congr 1
  have row (k) : (jac g.back (g.emb x)).tp.mv (axis _ k) = jac g.back (g.emb x) k :=
    funext fun _ => Mat.mv_axis_apply _ _ _
  rw [row, row]; rfl

end Chart

lemma of_null {G A : X 4 → Mat 4} {x p : ℝ → X 4} {t a}
    (h : Coord.NullAt G x p a univ t) (hg : MetricAt 1 G (x t))
    (e : (fun z => (G z).inv) =ᶠ[𝓝 (x t)] A) :
    Orbit A x p a t := by
  constructor
  · rw [← e.eq_of_nhds]; exact h.null
  · intro i
    rw [← e.eq_of_nhds]; exact component (hasDerivWithinAt_univ.mp h.deriv) i
  · intro i
    rw [← pd_congr i e, ← Coord.fullRhs_snd_inv hg]
    exact component (hasDerivWithinAt_univ.mp (Coord.hamAt_iff.mp h.toHamAt)).snd_val i

lemma map_orbit (s : Span) {g : Tube} {y q : ℝ → X 4} {a t}
    (h : Coord.NullAt g.base.metric y q a univ t)
    (hg : MetricAt 1 g.base.metric (y t))
    (hc : Chart g (g.back (y t))) (he : g.emb (g.back (y t)) = y t) :
    Orbit (g.A s) (g.back ∘ y) (fun r => -((jac g.emb (g.back (y r))).tp.mv (q r)))
      (weight s (g.back (y t)) * (a / (-1))) t := by
  have hp : MetricAt 1 (plain g) (g.back (y t)) :=
    MetricAt.pull (by rwa [he]) (hc.f.lower (by decide)) (Mat.det_ne_of_right_inv hc.fb)
  have hb := hc.b
  have hd := Mat.det_ne_of_left_inv hc.fb
  have re := hc.rear
  rw [he] at hb hd re
  have e : g.base.metric =ᶠ[𝓝 (y t)] pullMetric g.back (plain g) := by
    filter_upwards [re] with z hz
    exact hz.2 ▸ hz.1.push.symm
  have hm := ((h.congr_metric e.eq_of_nhds e.fderiv_eq).map
    (hb.lower (by decide)) hd hp).smul (b := -1) (by norm_num)
  have wt : CAt 1 (weight s) ((g.back ∘ y) t) :=
    ((contDiffAt_const.mul (contDiffAt_apply ℝ ℝ _ _)).exp).inv (Real.exp_ne_zero _)
  have ne : weight s ((g.back ∘ y) t) ≠ 0 := inv_ne_zero (Real.exp_ne_zero _)
  refine of_null ?_ (hp.conformal wt ne) (hc.near.mono fun _ hn => hn.prin s)
  refine (Coord.nullAt_conf hp wt ne).mpr (hm.congr (mem_univ _) .rfl ?_)
  rw [nhdsWithin_univ]
  filter_upwards [(hasDerivWithinAt_univ.mp h.deriv).continuousAt.eventually re] with r hr
  have m := Mat.inv_eq_left_inv hr.1.fb
  rw [hr.2] at m
  rw [m, neg_one_smul]

/-! ## Applying to a launched ray -/

/-- Data of a launched ray at label `w`, reparametrized (slide from tube time
to master stamp), to be studied at the axis with label `u`. -/
structure Setup where
  g : Tube
  s : Span
  L : Launch
  u : ℝ
  w : Phase 3
  slide : ℝ → ℝ

namespace Setup
variable (D : Setup)

def A := D.g.A D.s
def Q := Quad.mkOf D.A
def z (t : ℝ) := axisPt (D.u, t)

structure Centered (t : ℝ) : Prop where
  base : D.L.G = D.g.base.metric
  chart : Chart D.g (D.z t)
  symb : Symbol D.A D.u t
  reg : CAt 2 D.slide t
  runs : D.L.Runs (D.slide t) D.w
  follows : ∀ᶠ r in 𝓝 t, D.g.emb (D.z r) = D.L.E (D.slide r) D.w
  momentum : (jac D.g.emb (D.z t)).tp.mv (D.L.N (D.slide t) D.w) = -dtCov

variable (v : Phase 3)
def labels (a : ℝ × ℝ) := (D.slide a.1, D.w + a.2 • v)
def pos (a : ℝ × ℝ) := D.L.E (D.labels v a).1 (D.labels v a).2
def mom (a : ℝ × ℝ) := D.L.N (D.labels v a).1 (D.labels v a).2

def x (a : ℝ × ℝ) := D.g.back (D.pos v a)
def p (a : ℝ × ℝ) := -((jac D.g.emb (D.x v a)).tp.mv (D.mom v a))

def var (t : ℝ) : XP := (xx (δ (D.x v) t), xx (δ (D.p v) t))

lemma labels0 (r) : D.labels v (r, 0) = (D.slide r, D.w) := by
  simp only [labels, zero_smul, add_zero]

namespace Centered
variable {D} {t : ℝ} (h : D.Centered t)
include h

lemma pos0 : D.pos v (t, 0) = D.g.emb (D.z t) := by
  rw [pos, D.labels0, h.follows.self_of_nhds]

lemma x_ax : ∀ᶠ r in 𝓝 t, D.x v (r, 0) = D.z r := by
  filter_upwards [h.follows, (axial D.u t).continuousAt.eventually h.chart.left] with r he hl
  rw [x, pos, D.labels0, ← he]
  exact hl

omit h in
lemma mom0 : D.mom v (t, 0) = D.L.N (D.slide t) D.w := by rw [mom, D.labels0]

lemma labels_reg : CAt 2 (D.labels v) (t, 0) :=
  (h.reg.comp _ contDiffAt_fst).prodMk (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const))

lemma reg_full : CAt 2 (fun a => Function.uncurry D.L.state (D.labels v a)) (t, 0) :=
  .chain (by rw [D.labels0]; exact h.runs.reg) (h.labels_reg v)

lemma pos_reg : CAt 2 (D.pos v) (t, 0) := (h.reg_full v).fst
lemma mom_reg : CAt 2 (D.mom v) (t, 0) := (h.reg_full v).snd
lemma x_reg : CAt 2 (D.x v) (t, 0) :=
  .chain (g := D.g.back) (by rw [h.pos0]; exact h.chart.b.lower (by decide)) (h.pos_reg v)

lemma dj : CAt 2 (StableAttractors.jac D.g.emb) (D.x v (t, 0)) := by
  rw [(h.x_ax v).self_of_nhds]; exact jac_reg h.chart.f
lemma p_reg : CAt 2 (D.p v) (t, 0) :=
  (((h.dj v).chain (h.x_reg v)).tp.mv (h.mom_reg v)).neg

lemma varied : ∃ b, Variation D.A D.u t (D.x v) (D.p v) b := by
  let k (s : ℝ) :=
    deriv D.slide t * (D.L.rate (D.L.state (D.slide t) (D.labels v (t, s)).2))⁻¹
  refine ⟨(fun s => weight D.s (D.x v (t, s)) * (k s / (-1))),
    h.symb, h.x_reg v, h.p_reg v, h.x_ax v, ?_, ?_⟩
  · rw [p, (h.x_ax v).self_of_nhds, mom0, h.momentum, neg_neg]
    rfl
  have u := (h.labels_reg v).continuousAt
  have w := (h.pos_reg v).continuousAt
  rw [ContinuousAt, D.labels0] at u
  rw [ContinuousAt, h.pos0] at w
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((u.eventually h.runs.eventually).and (w.eventually h.chart.rear))]
    with s ⟨hr, hc, he⟩
  have n : Coord.NullAt D.g.base.metric (fun r => D.pos v (r, s)) (fun r => D.mom v (r, s))
      (k s) univ t := by
    rw [← h.base]
    exact hr.nullAt.comp ((h.reg.diff (by decide)).hasDerivAt.hasDerivWithinAt)
      (mapsTo_univ _ _)
  exact map_orbit D.s n
    (by rw [← h.base]; exact hr.endReady.metric.lower (by decide)) hc he

omit h in
lemma slice {f : ℝ → Phase 3 → X 4} {s : ℝ} {w}
    (hf : CAt 2 (Function.uncurry f) (s, w)) :
    fderiv ℝ (f s) w v = fderiv ℝ (Function.uncurry f) (s, w) (0, v) ∧
    HasDerivAt (fun y : ℝ => f s (w + y • v)) (fderiv ℝ (f s) w v) 0 := by
  have d := (hf.diff (by decide)).hasFDerivAt.comp w
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  exact ⟨DFunLike.congr_fun d.fderiv v, d.differentiableAt.along_line v⟩

lemma dx :
    δ (D.x v) t = D.L.deltaX D.g (D.slide t) D.w v := by
  refine (snd_d ((h.x_reg v).diff (by decide))).unique ?_
  have e := (slice v (f := D.L.E) h.runs.reg.fst).2
  unfold Launch.deltaX
  apply HasFDerivAt.comp_hasDerivAt 0 (l := D.g.back) _ e
  rw [zero_smul, add_zero, ← h.follows.self_of_nhds]
  exact (h.chart.b.diff (by decide)).hasFDerivAt

lemma value : D.var v t = D.L.delta D.g (D.z t) (D.slide t) D.w v := by
  have n : HasDerivAt (fun y => D.mom v (t, y)) (fderiv ℝ (D.L.N (D.slide t)) D.w v) 0 :=
    (slice v (f := D.L.N) h.runs.reg.snd).2
  have j := ((h.dj v).diff (by decide)).hasFDerivAt.comp_hasDerivAt 0
    (f := fun y => D.x v (t, y)) (snd_d ((h.x_reg v).diff (by decide)))
  have e : δ (D.p v) t = _ :=
    (snd_d ((h.p_reg v).diff (by decide))).unique ((tp_d j).mv n).neg
  unfold var Launch.delta
  rw [e, Function.comp_apply, mom0, (h.x_ax v).self_of_nhds, ← h.dx]
  rfl

variable (hv : D.w.2 ⬝ᵥ v.1 = 0)
include hv

lemma zero : D.L.deltaX D.g (D.slide t) D.w v 0 = 0 := by
  have e : D.L.deltaX D.g (D.slide t) D.w v ⬝ᵥ (-dtCov) = 0 := by
    rw [← h.momentum, Mat.dot_tp_mv, Launch.deltaX, ← jac_mv,
      ← h.follows.self_of_nhds, ← Mat.mm_mv, h.chart.fb, Mat.one_mv,
      (slice v (f := D.L.E) h.runs.reg.fst).1]
    exact (h.runs.taut _).trans hv
  rwa [dotProduct_neg, dtCov, dotProduct_single, mul_one, neg_eq_zero] at e

lemma deriv : HasDerivAt (D.var v) (D.Q.ham (D.u, t) (D.var v t)) t := by
  obtain ⟨_, m⟩ := h.varied v
  exact m.deriv (by rw [h.dx]; exact h.zero v hv)

end Centered
end Setup

/-! ## Integrating the Jacobi equation -/

lemma Symbol.coeff {A : X 4 → Mat 4} {u t : ℝ} (h : Symbol A u t) :
    CAt 0 (fun r => (Quad.mkOf A).ham (u, r)) t := by
  let q := Quad.mkOf A
  have z : CAt 0 (fun r => axisPt (u, r)) t :=
    contDiff_axisPt.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have val (i j) := ((h.reg.entry i j).lower zero_le).comp t z
  have L : CAt 0 (fun r => q.L (u, r)) t := CAt.mat_iff.mpr fun i j =>
    (((h.reg.entry (tx i) 0).pd (tx j) (by decide)).comp t z).div (val _ _) h.nz
  have M : CAt 0 (fun r => q.M (u, r)) t :=
    CAt.mat_iff.mpr fun i j => (val (tx i) (tx j)).div (val _ _) h.nz
  have N : CAt 0 (fun r => q.N (u, r)) t := CAt.mat_iff.mpr fun i j =>
    ((((h.reg.entry 0 0).pd (tx j) (l := 1) le_rfl).pd (tx i) (by decide)).comp t z).div
      ((CAt.const 2).mul (val _ _)) (mul_ne_zero (by norm_num) h.nz)
  refine CAt.of_columns fun i => ?_
  let v := axis XP i
  exact
    ((L.mv (.const v.1)).add (M.mv (.const v.2))).prodMk
      ((N.mv (.const v.1)).add (L.tp.mv (.const v.2))).neg

lemma Setup.jacobi {D : Setup} {t : ℝ} (h : ∀ r ∈ uIcc 0 t, D.Centered r)
    (v : Phase 3) (hv : D.w.2 ⬝ᵥ v.1 = 0) :
    D.L.deltaX D.g (D.slide t) D.w v 0 = 0 ∧
    D.L.delta D.g (D.z t) (D.slide t) D.w v =
      D.Q.S D.u 0 t (D.L.delta D.g (D.z 0) (D.slide 0) D.w v) := by
  have hc : Ode.Coeff (fun r => D.Q.ham (D.u, r)) 0 t := fun r hr => (h r hr).symb.coeff
  refine ⟨(h t right_mem_uIcc).zero v hv, ?_⟩
  rw [← (h t right_mem_uIcc).value, ← (h 0 left_mem_uIcc).value]
  exact hc.eq_prop_apply fun r hr => ((h r hr).deriv v hv).hasDerivWithinAt

/-! ## Hyper-test formulation -/

variable {ι P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)}
  {u t : ℋ ℝ}

lemma through (h0 : T.In (axisPt (u, 0))) (ht : T.In (axisPt (u, t)))
    {r : ℋ ℝ} (hr : Ev (r ∈ uIcc 0 t)) :
    T.In (axisPt (u, r)) := by
  refine ⟨?_, h0.2.seg ht.2 hr⟩
  simpa only [Span.Cross, axisPt, ixt_zero, xx_ixt] using h0.1

lemma symbol (hg : T.Geo p g) (ht : T.In (axisPt (u, t))) :
    Ev (Symbol ((g p).A T.s) u t) := by
  have sm : Ev (∀ i j, CAt 2 (fun z : P × X 4 => (g z.1).A T.s z.2 i j)
      (p, axisPt (u, t))) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (hg.A i j _ ht [] (by decide)).uc 2 le_top
  have sy := hg.principal.symm _ ht
  have al := hg.principal.aligned (u, t) ht
  have nz := (hg.principal.lower (u, t) ht).ne_of_ne (.all one_ne_zero)
  evt [sm, sy, al, nz]
  exact ⟨CAt.mat_iff.mpr fun i j =>
          (sm i j).comp _ (contDiffAt_const.prodMk contDiffAt_id),
        (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually sy,
        (tendsto_const_nhds.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually al, nz⟩

lemma chart (hg : T.Geo p g) {x : ℋ (X 4)} (hx : T.In x) : Ev (Chart (g p) x) := by
  have f := hg.emb _ hx 3 le_top
  have b := hg.back _ hx 3 le_top
  have l := hg.point _ hx
  have r := hg.rightInv _ hx
  evt [f, b, l, r]
  exact ⟨f.comp _ (contDiffAt_const.prodMk contDiffAt_id),
    b.comp _ (contDiffAt_const.prodMk contDiffAt_id),
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually l).mono (fun _ y => y.back),
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually r⟩

/-! ## Immediate response -/

lemma short {G : Gauge} (hs : ¬ G.Dom (1 : ℋ ℝ) t) {F : ℋ (ℝ → XP →L[ℝ] XP)}
    (h : Ev (Ode.Coeff F 0 t))
    (hb : ∀ r : ℋ ℝ, Ev (r ∈ uIcc 0 t) → G.Dom (F r) 1)
    (x : XP)
    {r : ℋ ℝ} (hr : Ev (r ∈ uIcc 0 t)) :
    G.Dom (Ode.prop F 0 r x - x) t := by
  let y : ℋ (ℝ → XP) := fun r => Ode.prop F 0 r x
  let D : ℋ (ℝ → XP) := fun r => F r (y r)
  have mv : Ev (∃ s ∈ uIcc 0 t, ∀ a ∈ uIcc 0 t, ‖y a - x‖ ≤ ‖D s‖ * |t|) := by
    evt [h]
    have dy r (hr : r ∈ uIcc 0 t) : HasDerivAt y (D r) r :=
      (h.mono left_mem_uIcc hr).hasDerivAt_apply x
    have c : ContinuousOn D (uIcc 0 t) := fun r hr =>
      ((h r hr).continuousAt.clm_apply (dy r hr).continuousAt).continuousWithinAt
    obtain ⟨s, hs', hm⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc c.norm
    have y0 : y 0 = x := by unfold y; rw [Ode.prop_self]; rfl
    refine ⟨s, hs', fun a ha => ?_⟩
    calc
      _ = ‖y a - y 0‖ := by rw [y0]
      _ ≤ ‖D s‖ * ‖a - 0‖ :=
        (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr => (dy r hr).hasDerivWithinAt) (fun _ hr => hm hr) left_mem_uIcc ha
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs, sub_zero] using abs_sub_left_of_mem_uIcc ha) (norm_nonneg _)
  simp only [Ev.exists_iff, Ev.and_iff, Ev.forall_iff, Ev.imp_iff] at mv
  obtain ⟨s, hs', mv⟩ := mv
  have bd : G.Dom (D s) 1 := by
    have op : Ev (‖D s‖ ≤ ‖F s‖ * ‖y s‖) := Ev.all (ContinuousLinearMap.le_opNorm ..)
    dominance only [op, hb s hs', mv s hs', hs]
  change G.Dom (y r - x) t
  dominance only [bd, mv r hr]

lemma quick {G : Gauge} (hs : ¬ G.Dom (1 : ℋ ℝ) t)
    {q : ℋ Quad} (h : Ev (Ode.Coeff (fun s => q.ham (u, s)) 0 t))
    (hb : ∀ r : ℋ ℝ, Ev (r ∈ uIcc 0 t) →
      G.Dom (q.ham (u, r)) 1 ∧ G.Dom (1 : ℋ ℝ) (q.M (u, r) 0 0)) :
    G.Dom t ‖q.jacobi u 0 t‖ := by
  let F : ℋ (ℝ → XP →L[ℝ] XP) := fun r => q.ham (u, r)
  let x : XP := (0, axis _ 0)
  let y : ℋ (ℝ → XP) := fun s => q.S u 0 s x
  have mv : Ev (∃ r ∈ uIcc 0 t, (y t).1 0 = (F r (y r)).1 0 * t) := by
    evt [h]
    obtain ⟨r, hr, e⟩ := mvt_uIcc (a := 0) (b := t) (f := fun s => (y s).1 0)
      (f' := fun s => (F s (y s)).1 0)
      (fun s hs => component ((h.mono left_mem_uIcc hs).hasDerivAt_apply x).fst_val _)
    refine ⟨r, hr, ?_⟩
    rwa [show (y 0).1 0 = 0 by unfold y Quad.S; rw [Ode.prop_self]; rfl,
      sub_zero, sub_zero] at e
  simp only [Ev.exists_iff, Ev.and_iff] at mv
  obtain ⟨r, hr, e⟩ := mv
  have bd : G.Dom (y r - x) t := short hs h (fun _ hs => (hb _ hs).1) x hr
  have back : Ev ((F r x).1 0 = q.M (u, r) 0 0) := by
    apply Ev.all
    intro
    change (q.L (u, r)).mv 0 0 + (q.M (u, r)).mv (axis _ 0) 0 = _
    rw [Mat.mv_zero, Pi.zero_apply, zero_add, Mat.mv_axis_apply]
  have lo : G.Dom (1 : ℋ ℝ) ((F r (y r)).1 0) := by
    have err : Ev (|(F r (y r)).1 0 - (F r x).1 0| ≤ ‖F r‖ * ‖y r - x‖) := by
      apply Ev.all
      intro
      change ‖(F r (y r) - F r x).1 0‖ ≤ _
      rw [← map_sub]
      exact (norm_le_pi_norm _ _).trans ((norm_fst_le _).trans ((F r).le_opNorm _))
    dominance +defeq only [back, err, hb r hr, bd, hs]
  have j : Ev (|(y t).1 0| ≤ ‖q.jacobi u 0 t‖) :=
    Ev.all ((norm_le_pi_norm ((q.jacobi u 0 t) 0) 0).trans (norm_le_pi_norm _ _))
  dominance only [e, lo, j]

end Jacobi
open Jacobi

-- end internal

/-! ## Test-level conclusions -/

namespace Test.Geo

variable {ι P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)}
  {u t : ℋ ℝ}

/-- Jacobi data of a launch on axis transfer by the paraxial system. -/
public theorem delta (hg : T.Geo p g)
    (h0 : T.In (axisPt (u, 0))) (ht : T.In (axisPt (u, t)))
    {L : ℋ Launch} {w : ℋ (Phase 3)} {slide : ℋ (ℝ → ℝ)}
    (hL : Ev (L.G = (g p).base.metric))
    (haxis : ∀ r : ℋ ℝ, T.In (axisPt (u, r)) →
      Ev (CAt 2 slide r ∧ L.Runs (slide r) w ∧
        (∀ᶠ s in 𝓝 r, (g p).emb (axisPt (u, s)) = L.E (slide s) w) ∧
        (jac (g p).emb (axisPt (u, r))).tp.mv (L.N (slide r) w) = -dtCov)) :
    Ev (∀ v : Phase 3, w.2 ⬝ᵥ v.1 = 0 →
      L.deltaX (g p) (slide t) w v 0 = 0 ∧
      L.delta (g p) (axisPt (u, t)) (slide t) w v =
        (Quad.mkOf ((g p).A T.s)).S u 0 t
          (L.delta (g p) (axisPt (u, 0)) (slide 0) w v)) := /-impl-/ by
  have h : Ev (∀ r ∈ uIcc 0 t, (Setup.mk (g p) T.s L u w slide).Centered r) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro r hr
    have f := through h0 ht hr
    have c := chart hg f
    have s := symbol hg f
    have a := haxis r f
    evt [hL, c, s, a]
    exact ⟨hL, c, s, a.1, a.2.1, a.2.2.1, a.2.2.2⟩
  exact h.mono fun d => Setup.jacobi d

/-- Very short times: the leading Jacobi response cannot vanish. -/
public theorem transfer_short (G : Gauge) (hg : T.Geo p g)
    (h0 : T.In (axisPt (u, 0))) (ht : T.In (axisPt (u, t)))
    (hs : ¬ G.Dom (1 : ℋ ℝ) t)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ Set.uIcc 0 t) →
      let q : ℋ Quad := Quad.mkOf ((g p).A T.s)
      G.Dom (q.ham (u, r)) 1 ∧ G.Dom (1 : ℋ ℝ) (q.M (u, r) 0 0)) :
    G.Dom t ‖(g p).transfer T.s u t‖ := /-impl-/ by
  let q : ℋ Quad := Quad.mkOf ((g p).A T.s)
  have f : Ev (Ode.Coeff (fun s => q.ham (u, s)) 0 t) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hr =>
      (symbol hg (through h0 ht hr)).mono fun m => m.coeff
  exact quick hs f h

end Test.Geo

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
