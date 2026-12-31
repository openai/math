module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Compact gap transport

Carry a quadratic gap criterion for sending timelike signals backwards
through one of the compact slabs glued at the pulse entry seam.
See VI IG2. This uses two complementary barrier arguments.

* If the signal can get through, its crossing of the top section
  has depth plus **squared** angular displacement at most a constant
  times the initial depth.
* If it can't, this fact too transports to the top section, but this
  time *choosing* an advantageous direction. The point reached has
  comparable depth to the starting point, and angular displacement
  itself at most of order that depth.

We formulate with ultralimits, to see how this works uniformly in
the experiment parameter near contact and at arbitrarily small
depths. For the main theorem see `Transport.transfer`.

This file has the setup and the near-axis estimates used below.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow

open Filter Set SmoothBranching.Ultra
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- Near the axis (`q=0`), q is nonnegative on K. The label is constant
along axis generators. Coordinate 0 measures advance through the slab. -/
structure Corridor where
  g : Lor (flat 4)
  K : Set (V 4)
  top : Set (V 4)
  q : V 4 → ℝ
  label : V 4 → V 3

def Corridor.normal (c : Corridor) := Coord.gradUp c.g.mat c.q

/-- Properties on a neighborhood of the axis in K. -/
structure Local (c : Corridor) (x : V 4) : Prop where
  good : (c.g.cone x).Good
  advance (v) : c.g.causal x v → 0 ≤ v 0
  step : 0 < c.q x → x ∉ c.top → ∀ᶠ y in 𝓝 x, x 0 < y 0 → y ∈ c.K

abbrev Pair := ℝ × V 4

section
variable (I : Set ℝ) (C : ℝ → Corridor)

def tube := {p : Pair | p.1 ∈ I ∧ p.2 ∈ (C p.1).K}

def axis := {p ∈ tube I C | (C p.1).q p.2 = 0}

structure RegularAt (p : Pair) : Prop where
  local_at : ∀ᶠ z in 𝓝 p, z ∈ tube I C → Local (C z.1) z.2
  mat : ContDiffAt ℝ 1 (fun z : Pair => (C z.1).g.mat z.2) p
  q : ContDiffAt ℝ 2 (fun z : Pair => (C z.1).q z.2) p
  label : ContDiffAt ℝ 2 (fun z : Pair => (C z.1).label z.2) p
  advance : 0 < (C p.1).normal p.2 0
  null : fderiv ℝ (C p.1).q p.2 ((C p.1).normal p.2) = 0
  ruling : fderiv ℝ (C p.1).label p.2 ((C p.1).normal p.2) = 0
  face : ∃ f : Pair → ℝ, ContDiffAt ℝ 1 f p ∧
    (∀ᶠ z in 𝓝 p, z ∈ tube I C ↔ z.1 ∈ I ∧ 0 ≤ (C z.1).q z.2 ∧ 0 ≤ f z) ∧
    (f p = 0 → fderiv ℝ (fun x => f (p.1, x)) p.2 ((C p.1).normal p.2) ≠ 0)

structure Regular : Prop where
  closed : IsClosed I
  compact : IsCompact (axis I C)
  regular {p} : p ∈ axis I C → RegularAt I C p

def Close (b : Hy ℝ) (x : Hy (V 4)) : Prop :=
  Ev ((b, x) ∈ tube I C) ∧ ∃ p ∈ axis I C, Near (𝓝 p) (b, x)

def Start (b : Hy ℝ) (x : Hy (V 4)) : Prop :=
  Close I C b x ∧ Ev (0 < (C b).q x)

end

structure Test where
  M : Mfd 4
  g : Lor M
  D : Set M
  target : Set M
  e : OpenPartialHomeomorph (V 4) M

def Test.yes (a : Test) (x : V 4) := ∃ y ∈ a.target, a.g.Chron a.D (a.e x) y

/-- How the test is presented in slab coordinates at a point. -/
structure Presented (a : Test) (c : Corridor) (x : V 4) : Prop where
  source : x ∈ a.e.source
  chart : IsChart a.M 1 a.e.symm
  time (v) : a.g.time (a.e x) (jac (flat 4) a.M a.e x *ᵥ v) ↔ c.g.time x v
  retained : a.e x ∈ a.D ↔ 0 < c.q x
  room : 0 < c.q x → a.D ∈ 𝓝 (a.e x)
  away : a.e x ∉ a.target

structure Trial (I : Set ℝ) (C : ℝ → Corridor) (b : Hy ℝ) (a : Hy Test) : Prop where
  good : Ev (a.g.GoodOn a.D)
  present {x : Hy (V 4)} : Close I C b x → Ev (Presented a (C b) x)

/-- Calibrated gap test: the threshold in depth lies at the scale
`exp(-d) + angular error squared`, up to constant factors. -/
def Compared (yes : Hy Prop) (q err s : Hy ℝ) : Prop :=
  (Ev yes → s + err^2 ≲ q) ∧ (Ev (¬ yes) → q ≲ s + err^2)

def Result (C : ℝ → Corridor) (b : Hy ℝ) (a : Hy Test) (z : Hy (V 3)) (s : Hy ℝ)
    (x : Hy (V 4)) : Prop :=
  Compared (a.yes x) ((C b).q x) (dist ((C b).label x) z) s

/-! ## Calculus utilities -/

lemma right_pos {q : ℝ → ℝ} {t q' : ℝ} (hq : HasDerivAt q q' t) (hp : 0 < q') :
    ∀ᶠ s in 𝓝[>] t, q t < q s := by
  filter_upwards [(hq.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)) (Ioi_mem_nhds hp),
    self_mem_nhdsWithin] with s h hs
  change 0 < slope q t s at h
  rwa [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hs), sub_pos] at h

lemma finite_size {x : Hy ℝ} {a} (h : Near (𝓝 a) x) : x ≲ 1 :=
  let ⟨_, _, e⟩ := h.bounded
  bound_one_iff.mpr ⟨_, e.mono le_of_lt⟩

lemma unit_size {x : Hy ℝ} {a} (h : Near (𝓝 a) x) (ha : a ≠ 0) : x ≐ 1 :=
  ⟨finite_size h, by
    by_contra h'
    exact ha (h.unique (near_zero_iff.mpr h'))⟩

lemma infinite_size {x : Hy ℝ} (h : Near atTop x) : 1 ≺ x := by
  intro b
  obtain ⟨C, e⟩ := bound_one_iff.mp b
  obtain ⟨_, h₁, h₂⟩ := (e.and (h.ev (eventually_gt_atTop C))).exists_point
  exact not_lt_of_ge ((le_abs_self _).trans h₁) h₂

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : E} {x y : Hy E}

lemma lip {f : E → F} (hf : ContDiffAt ℝ 1 f p)
    (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y) :
    dist (f x) (f y) ≲ dist x y := by
  obtain ⟨C, t, ht, hl⟩ := hf.exists_lipschitzOnWith
  refine .of_at C ?_
  filter_upwards [hx.mem ht, hy.mem ht] with _ a b
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
  exact hl.dist_le_mul x a y b

lemma secant [CompleteSpace F] {f : E → F} (hf : ContDiffAt ℝ 1 f p)
    (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y)
    {d : Hy ℝ} {v : Hy E} {v₀} (hv : Near (𝓝 v₀) v)
    (h : Ev (x - y = d • v)) :
    ∃ a : Hy F, Near (𝓝 (fderiv ℝ f p v₀)) a ∧ Ev (f x - f y = d • a) := by
  have hs : ∀ z ∈ segment ℝ p p, ContDiffAt ℝ 1 f z := by simpa using hf
  refine ⟨chord f (x, y) v, ?_, ?_⟩
  · rw [← chord_diag]
    exact ((hx.prodMk hy).map_nhds
      (contDiffAt_chord (n := 0) hs (by decide)).continuousAt).clm_apply hv
  · filter_upwards [(hx.prodMk hy).ev (eventually_chord_apply_sub hs), h] with _ e e'
    rw [← e, e', map_smul]

lemma secant_dist (x y : Hy E) {d : Hy ℝ}
    {v : Hy E} {v₀} (hv : Near (𝓝 v₀) v) (h : Ev (x - y = d • v)) :
    dist x y ≲ d := by
  have e : Ev (dist x y = |d| * ‖v‖) :=
    h.mono fun h => by rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs]
  ugrow [e, finite_size hv.norm]

end

/-! ## Cropping

Select a compact relative neighborhood of the axis.
-/

variable {I : Set ℝ} {C : ℝ → Corridor} {p : Pair} {b : Hy ℝ} {x : Hy (V 4)}

lemma RegularAt.depth (h : RegularAt I C p) (hp : p ∈ axis I C)
    (hn : Near (𝓝 p) (b, x)) : Near (𝓝 0) ((C b).q x) := by
  rw [← hp.2]
  exact hn.map_nhds h.q.continuousAt

lemma Regular.small (h : Regular I C) (hx : Close I C b x) : (C b).q x ≺ 1 :=
  let ⟨_, hp, hn⟩ := hx.2
  near_zero_iff.mp ((h.regular hp).depth hp hn)

structure Nice (I : Set ℝ) (C : ℝ → Corridor) (p : Pair) : Prop where
  tube : p ∈ tube I C
  here : Local (C p.1) p.2
  depth : 0 ≤ (C p.1).q p.2
  q : DifferentiableAt ℝ (fun z : Pair => (C z.1).q z.2) p
  label : DifferentiableAt ℝ (fun z : Pair => (C z.1).label z.2) p

structure Crop (I : Set ℝ) (C : ℝ → Corridor) (S : Set Pair) : Prop where
  compact : IsCompact S
  nice {p : Pair} : p ∈ S → Nice I C p
  room {p : Pair} : p ∈ axis I C → ∀ᶠ z in 𝓝 p, z ∈ tube I C → z ∈ S

lemma Regular.crop (h : Regular I C) : ∃ S, Crop I C S := by
  let U := {p | p ∈ closure (tube I C) → Nice I C p}
  have hh : axis I C ⊆ interior U := by
    intro p hp
    have g := h.regular hp
    obtain ⟨f, cf, e, _⟩ := g.face
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [g.local_at, g.q.eventually (by decide), g.label.eventually (by decide),
      cf.eventually (by decide), e.eventually_nhds] with z hl cq cl cf e
    intro hz
    have h' := (mem_closure_iff_frequently.mp hz).mp (e.mono fun _ h => h.mp)
    have hi : z.1 ∈ I := h.closed.mem_of_frequently_of_tendsto
      (h'.mono fun _ a => a.1) continuous_fst.continuousAt
    have hq : 0 ≤ (C z.1).q z.2 := isClosed_Ici.mem_of_frequently_of_tendsto
      (h'.mono fun _ a => a.2.1) cq.continuousAt
    have hf : 0 ≤ f z := isClosed_Ici.mem_of_frequently_of_tendsto
      (h'.mono fun _ a => a.2.2) cf.continuousAt
    have ht := e.self_of_nhds.mpr ⟨hi, hq, hf⟩
    exact ⟨ht, hl ht, hq, cq.differentiableAt (by decide), cl.differentiableAt (by decide)⟩
  obtain ⟨W, cw, hw, sub⟩ := exists_compact_between h.compact isOpen_interior hh
  refine ⟨W ∩ closure (tube I C), cw.inter_right isClosed_closure, ?_, ?_⟩
  · exact fun hz => interior_subset (sub hz.1) hz.2
  · intro p hp
    filter_upwards [mem_interior_iff_mem_nhds.mp (hw hp)] with _ h₁ h₂
    exact ⟨h₁, subset_closure h₂⟩

variable {S : Set Pair}

lemma Crop.close (h : Crop I C S) (hx : Ev ((b, x) ∈ S)) (hq : (C b).q x ≺ 1) :
    Close I C b x := by
  obtain ⟨p, hp, hn⟩ := h.compact.exists_near hx
  have g := h.nice hp
  exact ⟨hx.mono fun e => (h.nice e).tube, p, ⟨g.tube,
    (hn.map_nhds g.q.continuousAt).unique (near_zero_iff.mpr hq)⟩, hn⟩

lemma Crop.mem (h : Crop I C S) (hx : Close I C b x) : Ev ((b, x) ∈ S) :=
  let ⟨_, hp, hn⟩ := hx.2
  hx.1.mp (hn.ev (h.room hp))

lemma Crop.slice_room (h : Crop I C S) (hx : Close I C b x) :
    Ev (∀ᶠ y in 𝓝 x, y ∈ (C b).K → (b, y) ∈ S) := by
  obtain ⟨_, hp, hn⟩ := hx.2
  filter_upwards [hn.ev (h.room hp).eventually_nhds, hx.1] with _ e a
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e] with _ g hk
  exact g ⟨a.1, hk⟩

/-! ## Gradients -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pair → E}

lemma diff_slice (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun x => f (p.1, x)) p.2 :=
  hf.comp _ (hasFDerivAt_prodMk_right p.1 p.2).differentiableAt

lemma slice_deriv (hf : DifferentiableAt ℝ f p) (v : V 4) :
    fderiv ℝ f p (0, v) = fderiv ℝ (fun x => f (p.1, x)) p.2 v := by
  have e := (hf.hasFDerivAt.comp (f := Prod.mk p.1) p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  exact congrArg (fun L : V 4 →L[ℝ] E => L v) e.symm

lemma cd_slice_deriv (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (fun z : Pair => fderiv ℝ (fun x => f (z.1, x)) z.2) p :=
  ContDiffAt.fderiv (n := 2)
    (hf.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd le_rfl

end

def Corridor.up (c : Corridor) (x : V 4) : V 4 := (c.g.mat x)⁻¹ *ᵥ Pi.single 0 1

namespace Corridor
variable (c : Corridor) {y : V 4}

lemma grad (h : Lorentz (c.g.mat y)) (f : V 4 → ℝ) (v) :
    bil (c.g.mat y) (Coord.gradUp c.g.mat f y) v = fderiv ℝ f y v := by
  rw [Coord.gradUp, h.bil_raise_left, dotProduct_comm, fderiv_apply_eq_sum_pd]; rfl

lemma bil_normal (h : Lorentz (c.g.mat y)) (v) :
    bil (c.g.mat y) (c.normal y) v = fderiv ℝ c.q y v :=
  c.grad h _ _

end Corridor

namespace Local
variable {c : Corridor} {y : V 4}

lemma lor (h : Local c y) : Lorentz (c.g.mat y) := h.good.toLorentz

lemma up (h : Local c y) (v) :
    bil (c.g.mat y) (c.up y) v = v 0 := by
  rw [Corridor.up, h.lor.bil_raise_left, single_dotProduct, one_mul]

lemma deriv_up (h : Local c y) (f) :
    fderiv ℝ f y (c.up y) = Coord.gradUp c.g.mat f y 0 := by
  rw [← c.grad h.lor, h.lor.bil_comm, h.up]

end Local

namespace RegularAt
open SmoothBranching.Extensions
variable (h : RegularAt I C p)
include h

lemma here (hp : p ∈ axis I C) : Local (C p.1) p.2 := h.local_at.self_of_nhds hp.1

lemma grad (hp : p ∈ axis I C) {f : Pair → ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1
      (fun z : Pair => Coord.gradUp (C z.1).g.mat (fun x => f (z.1, x)) z.2) p :=
  (h.mat.matrix_inv (h.here hp).lor.det_ne).matrix_mulVec
    (contDiffAt_pi.mpr fun _ => (cd_slice_deriv hf).clm_apply contDiffAt_const)

lemma normal (hp : p ∈ axis I C) :
    ContDiffAt ℝ 1 (fun z : Pair => (C z.1).normal z.2) p :=
  h.grad hp (f := fun z => (C z.1).q z.2) h.q

/-! ## The axial estimate -/

/-- At the edge keep the variation pointing inside the extra face. -/
private lemma direction (c : ℝ) (hp : p ∈ axis I C) {f : Pair → ℝ}
    (hf : DifferentiableAt ℝ f p)
    (tr : f p = 0 → fderiv ℝ (fun x => f (p.1, x)) p.2 ((C p.1).normal p.2) ≠ 0) :
    ∃ v, fderiv ℝ (fun z : Pair => (C z.1).q z.2) p (0, v) = c ∧
      (f p = 0 → 0 < fderiv ℝ f p (0, v)) := by
  let n := (C p.1).normal p.2
  have hn : n 0 ≠ 0 := h.advance.ne'
  let w := (c / n 0) • (C p.1).up p.2
  let L := fderiv ℝ (fun x => f (p.1, x)) p.2
  refine ⟨w + ((1 - L w) / L n) • n, ?_, ?_⟩
  · have he : fderiv ℝ (C p.1).q p.2 ((C p.1).up p.2) = n 0 :=
      (h.here hp).deriv_up _
    rw [slice_deriv (h.q.differentiableAt (by decide))]
    dsimp only [w, n]
    rw [map_add, map_smul, map_smul, h.null, smul_zero, add_zero, he, smul_eq_mul]
    exact div_mul_cancel₀ _ hn
  · intro e
    rw [slice_deriv hf]
    change 0 < L _
    rw [map_add, map_smul L _ n, smul_eq_mul, div_mul_cancel₀ _ (tr e), add_sub_cancel]
    exact zero_lt_one

/-- A return to the axis on the depth scale, by one-dimensional root finding. -/
private lemma project (hp : p ∈ axis I C) (hn : Near (𝓝 p) (b, x))
    (hx : Start I C b x) :
    ∃ y : Hy Pair, Near (𝓝 p) y ∧ Ev (y ∈ axis I C) ∧ dist y (b, x) ≲ (C b).q x := by
  obtain ⟨f, cf, eq, tr⟩ := h.face
  obtain ⟨v, dv, df⟩ := h.direction (-2) hp (cf.differentiableAt one_ne_zero) tr
  let w : Pair := (0, v)
  let X : Hy Pair := (b, x)
  let Q (z : Pair) := (C z.1).q z.2
  have cq : ContDiffAt ℝ 1 Q p := h.q.of_le (by decide)
  have nq : Near (𝓝 0) (Q X) := h.depth hp hn
  have qp : Ev (0 < Q X) := hx.2
  have step {d : Hy ℝ} (nd : Near (𝓝 0) d) : Near (𝓝 p) (X + d • w) := by
    simpa only [zero_smul, add_zero] using hn.add (nd.smul (.const w))
  have root : Ev (∃ d ∈ Icc 0 (Q X), Q (X + d • w) = 0) := by
    obtain ⟨a, na, e⟩ := secant cq (step nq) hn (Near.const w)
      (d := Q X) (.of_forall (add_sub_cancel_left _ _))
    have ea : Ev (a < -1) := na.ev_lt (.const _) ((show fderiv ℝ Q p w = -2 from dv).trans_lt
      (by norm_num))
    have cont : Ev (∀ d ∈ Icc 0 (Q X), ContinuousAt Q (X + d • w)) := by
      refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
      have nd : Near (𝓝 0) d :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds nq hd.left hd.right
      exact ((step nd).ev (cq.eventually (by decide))).mono fun h => h.continuousAt
    filter_upwards [cont, e, ea, qp] with _ hc he ha hq
    refine intermediate_value_Icc' hq.le
      (f := fun d => Q (X + d • w))
      (fun d hd => ((hc d hd).comp (f := fun t : ℝ => X + t • w)
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const))).continuousWithinAt) ⟨?_, ?_⟩
    · have hh := mul_lt_mul_of_pos_left ha hq
      rw [smul_eq_mul] at he
      rw [← he, mul_neg_one] at hh
      exact (sub_lt_iff_lt_add.mp hh).le.trans_eq (neg_add_cancel _)
    · simpa using hq.le
  obtain ⟨d, hd⟩ := ev_exists.mp root
  let y : Hy Pair := X + d • w
  have nd : Near (𝓝 0) d :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds nq hd.left.left hd.left.right
  have ny : Near (𝓝 p) y := step nd
  have dy : Ev (y - X = d • w) := .of_forall (add_sub_cancel_left _ _)
  have fy : Ev (0 ≤ f y) := by
    rcases ((eq.self_of_nhds.mp hp.1).2.2).eq_or_lt with hf | hf
    · obtain ⟨a, na, e⟩ := secant cf ny hn (.const w) dy
      filter_upwards [na.ev_pos (df hf.symm), e, hd, hn.ev eq, hx.1.1]
        with _ ha he hd e hx
      exact (e.mp hx).2.2.trans (sub_nonneg.mp (he.ge.trans' (mul_nonneg hd.1.1 ha.le)))
    · exact ((ny.map_nhds cf.continuousAt).ev_pos hf).mono le_of_lt
  refine ⟨y, ny, ?_, (secant_dist y X (.const w) dy).trans
    (.of_le hd.left.left hd.left.right)⟩
  filter_upwards [fy, hd, ny.ev eq, hx.1.1] with _ hf hd e hx
  have hb : y.1 = b := by simp [y, X, w]
  exact ⟨e.mpr ⟨hb.symm ▸ hx.1, hd.2.ge, hf⟩, hd.2⟩

lemma vanish (hp : p ∈ axis I C) (hn : Near (𝓝 p) (b, x))
    (hx : Start I C b x)
    {f : Pair → ℝ} (hf : ContDiffAt ℝ 1 f p)
    (hz : ∀ z ∈ axis I C, f z = 0) : f (b, x) ≲ (C b).q x := by
  obtain ⟨y, ny, hy, bnd⟩ := h.project hp hn hx
  refine Bound.trans (.of_abs_le ?_) ((lip hf ny hn).trans bnd)
  filter_upwards [hy] with _ hy
  simp [hz _ hy]

omit h in
private lemma goes_pos {f : Pair → ℝ} (df : DifferentiableAt ℝ f p)
    (m : 0 ≤ f p) {v} (pos : f p = 0 → 0 < fderiv ℝ f p v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (p + t • v) := by
  let l := fun t : ℝ => p + t • v
  have e : l 0 = p := by simp [l]
  have d : HasDerivAt l v 0 := by
    simpa only [l, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  rw [← e] at df m pos
  have g := df.hasFDerivAt.comp_hasDerivAt 0 d
  rcases m.lt_or_eq with m | m
  · exact nhdsWithin_le_nhds (g.continuousAt (Ioi_mem_nhds m))
  · exact (right_pos g (pos m.symm)).mono fun _ l => m.trans_lt l

/-- Differentiating an axial vanishing. Even at an end face, this follows
from the depth bound by testing at points strictly inside: approach the
direction tangential to the axis, using the sign facing into the slab. -/
lemma tangent (hp : p ∈ axis I C) (i : I ∈ 𝓝 p.1)
    {g : Pair → ℝ} (cg : ContDiffAt ℝ 1 g p)
    (hz : ∀ z ∈ axis I C, g z = 0)
    {v} (dv : fderiv ℝ (fun z : Pair => (C z.1).q z.2) p v = 0) :
    fderiv ℝ g p v = 0 := by
  let Q (z : Pair) := (C z.1).q z.2
  have q0 : Q p = 0 := hp.2
  have cq : ContDiffAt ℝ 1 Q p := h.q.of_le (by decide)
  obtain ⟨f, cf, eq, tr⟩ := h.face
  have df := cf.differentiableAt one_ne_zero
  suffices ∀ w, fderiv ℝ Q p w = 0 → 0 ≤ fderiv ℝ f p w → fderiv ℝ g p w = 0 by
    rcases le_total 0 (fderiv ℝ f p v) with l | l
    · exact this _ dv l
    · simpa using this (-v) (by rw [map_neg, dv, neg_zero]) (by rwa [map_neg, neg_nonneg])
  intro w dw side
  obtain ⟨r, d, e⟩ := h.direction 1 hp df tr
  obtain ⟨ε, n⟩ := exists_near (𝓝[>] (0 : ℝ))
  let u : Hy Pair := w + ε • (0, r)
  have ne : Near (𝓝 0) ε := n.tendsto.mono_right nhdsWithin_le_nhds
  have nu : Near (𝓝 w) u := by
    simpa only [zero_smul, add_zero] using (Near.const w).add (ne.smul (.const (0, r)))
  have ex : Ev (∃ t ∈ Ioo 0 ε, 0 < Q (p + t • u) ∧ 0 < f (p + t • u)) := by
    filter_upwards [n.mem self_mem_nhdsWithin] with _ m
    have pq : 0 < fderiv ℝ Q p u := by
      rw [map_add, dw, zero_add, map_smul, d, smul_eq_mul, mul_one]
      exact m
    have pf (e₀ : f p = 0) : 0 < fderiv ℝ f p u := by
      rw [map_add, map_smul]
      exact add_pos_of_nonneg_of_pos side (mul_pos m (e e₀))
    exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT m)).and
      ((goes_pos (cq.differentiableAt one_ne_zero) q0.ge (fun _ => pq)).and
        (goes_pos df (eq.self_of_nhds.mp hp.1).2.2 pf))).exists
  obtain ⟨t, ht⟩ := ev_exists.mp ex
  have nt : Near (𝓝 0) t :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ne
      (ht.left.left.mono le_of_lt) (ht.left.right.mono le_of_lt)
  let x : Hy Pair := p + t • u
  have nx : Near (𝓝 p) x := by simpa using (Near.const p).add (nt.smul nu)
  have tx : Ev (x ∈ tube I C) := by
    filter_upwards [nx.ev eq, nx.fst.mem i, ht.right] with _ e i m
    exact e.mpr ⟨i, m.1.le, m.2.le⟩
  have st : Start I C x.1 x.2 := ⟨⟨tx, p, hp, nx⟩, ht.right.left⟩
  have a : g x ≲ Q x := h.vanish hp (b := x.1) (x := x.2) nx st cg hz
  have step : Ev (x - p = t • u) := .of_forall (add_sub_cancel_left _ _)
  obtain ⟨b, nb, q⟩ := secant cq nx (.const p) nu step
  obtain ⟨c, nc, g⟩ := secant cg nx (.const p) nu step
  simp only [dw] at nb
  simp only [q0, hz p hp, sub_zero, smul_eq_mul] at q g
  exact nc.unique (near_zero_iff.mpr (by ugrow [q, g, a, ht.left.left, near_zero_iff.mp nb]))

end RegularAt

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport
