module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHessian
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Events
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Vertical recovery by bending of the mass shell

We want coefficients v(x) in
`f(x,p) = (b(x,p),p) · v(x)`, i.e., linearity in the covector. If
the vertical (momentum) Laplacian of b is nonzero, this determines
v by vertical derivatives of f through order two; `parse` is this
recovery. We get a local differential test (`Parses`) whether f has
this form, and recovery and uniqueness carry over to distributions.
In particular, if smooth f has this form distributionally on a
dense open set, these tests vanish throughout and we recover v smooth
(locally). See `Dark.smooth_linear`.

Two graphs b:

* the future null cone for a temporal metric;
* b = length, to study affine functions on the sky via their homogeneous
  extensions (`shell_affine_near`; see also Beat.Detector).

Background in [V] I1, J4.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open scoped Accelerate FastAdditive

section

open Filter Topology Weak
open ER

abbrev vp (j : Fin 3) : Fin 4 ⊕ Fin 3 := .inr j

def traceP (f : Z → ℝ) (z : Z) : ℝ :=
  ∑ j : Fin 3, pd (vp j) (pd (vp j) f) z

def bent (b : Z → ℝ) (z : Z) : Prop := CAt ⊤ b z ∧ traceP b z ≠ 0

/-- Recover linear coefficients from phase scalar data. -/
def parseTime (b f : Z → ℝ) (z : Z) : ℝ :=
  (traceP b z)⁻¹ * traceP f z

def parse (b f : Z → ℝ) (z : Z) : X 4 :=
  X.cons (parseTime b f z)
    (fun j => pd (vp j) f z - pd (vp j) b z * parseTime b f z)

def headQ (b : Z → ℝ) (z : Z) : X 4 := X.cons (b z) z.2

variable {b f : Z → ℝ} {z : Z}

lemma traceP_reg (hf : CAt ⊤ f z) : CAt ⊤ (traceP f) z :=
  ContDiffAt.sum fun _ _ => (hf.pd _ (l := ⊤) le_top).pd _ le_top

lemma headQ_reg (hb : CAt ⊤ b z) : CAt ⊤ (headQ b) z := by
  unfold headQ CAt
  fun_prop

lemma parse_reg (hb : bent b z) (hf : CAt ⊤ f z) : CAt ⊤ (parse b f) z := by
  have h : CAt ⊤ (parseTime b f) z :=
    ((traceP_reg hb.1).inv hb.2).mul (traceP_reg hf)
  refine contDiffAt_pi.mpr (Fin.cases ?_ fun j => ?_)
  · simpa only [parse, X.cons_zero] using h
  · simp only [parse, X.cons_succ]
    exact (hf.pd _ le_top).sub ((hb.1.pd _ le_top).mul h)

variable {x : X 4} {p : X 3} {a : X 4}

/-- Recovery. First differentiate in p, giving `d`; then take the Laplacian. -/
lemma parse_of (hb : bent b (x, p)) (hf : CAt ⊤ f (x, p))
    (he : ∀ᶠ q in 𝓝 p, f (x, q) = headQ b (x, q) ⬝ᵥ a) :
    parse b f (x, p) = a := by
  simp only [X.dot_tail (d := 3), headQ, X.cons_zero, X.tail_cons] at he
  have ev : Tendsto (fun q => (x, q)) (𝓝 p) (𝓝 (x, p)) :=
    continuousAt_const.prodMk continuousAt_id
  have d (j : Fin 3) : ∀ᶠ q in 𝓝 p,
      pd (vp j) f (x, q) = pd (vp j) b (x, q) * a 0 + a.tail j := by
    filter_upwards [ev.eventually ((hb.1.lower (l := 1) le_top).ev (by decide)),
      ev.eventually ((hf.lower (l := 1) le_top).ev (by decide)), he.eventually_nhds]
      with q hq gq eq
    have u : DifferentiableAt ℝ (fun q => b (x, q)) q :=
      hq.diff1.comp q (differentiableAt_const x |>.prodMk differentiableAt_id)
    rw [vp, pd_inr j gq.diff1, pd_inr j hq.diff1, pd_congr j eq,
      pd_add j (u.fun_mul (differentiableAt_const _)) (by fun_prop),
      pd_mul j u (differentiableAt_const _), pd_const, mul_zero, add_zero]
    congr 1
    rw [pd, fderiv_dot differentiableAt_id (differentiableAt_const _)]
    simp

  have h : traceP f (x, p) = traceP b (x, p) * a 0 := by
    rw [traceP, traceP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ub := ((hb.1.pd (vp j) (l := ⊤) le_top).diff le_top)
    have u : DifferentiableAt ℝ (fun q => pd (vp j) b (x, q)) p :=
      ub.comp p (differentiableAt_const x |>.prodMk differentiableAt_id)
    rw [pd_inr j ((hf.pd (vp j) (l := ⊤) le_top).diff le_top), pd_inr j ub, pd_congr j (d j),
      pd_add j (u.fun_mul (differentiableAt_const _)) (differentiableAt_const _),
      pd_mul j u (differentiableAt_const _), pd_const, pd_const]
    ring
  rw [parse, parseTime, h, ← mul_assoc, inv_mul_cancel₀ hb.2, one_mul]
  refine Eq.trans ?_ (X.cons_tail a)
  congr 1
  exact funext fun j => by rw [(d j).self_of_nhds]; ring

/-- Test for vertically constant linear ansatz. -/
structure Parses (b f : Z → ℝ) (z : Z) : Prop where
  sound : headQ b z ⬝ᵥ parse b f z = f z
  vertical (j : Fin 3) : pd (vp j) (parse b f) z = 0

lemma parses_of (hb : ∀ᶠ z in 𝓝 (x, p), bent b z)
    (hf : ∀ᶠ z in 𝓝 (x, p), CAt ⊤ f z)
    (he : ∀ᶠ q in 𝓝 p, f (x, q) = headQ b (x, q) ⬝ᵥ a) :
    Parses b f (x, p) := by
  have ev : Tendsto (fun q => (x, q)) (𝓝 p) (𝓝 (x, p)) :=
    continuousAt_const.prodMk continuousAt_id
  have eq : ∀ᶠ q in 𝓝 p, parse b f (x, q) = a := by
    filter_upwards [ev.eventually hb, ev.eventually hf, he.eventually_nhds]
      with q h g e
    exact parse_of h g e
  refine ⟨by rw [eq.self_of_nhds, ← he.self_of_nhds], fun j => ?_⟩
  rw [pd_inr j ((parse_reg hb.self_of_nhds hf.self_of_nhds).diff le_top),
      pd_congr _ eq, pd_const]

lemma Parses.freq (hb : bent b z) (hf : CAt ⊤ f z)
    (h : ∃ᶠ w in 𝓝 z, Parses b f w) :
    Parses b f z := by
  have q := headQ_reg hb.1
  have p := parse_reg hb hf
  constructor
  · have d : CAt ⊤ (fun w => headQ b w ⬝ᵥ parse b f w) z := by
      unfold CAt
      fun_prop
    exact tendsto_nhds_unique_of_frequently_eq d.continuousAt hf.continuousAt
      (h.mono fun _ w => w.sound)
  · exact fun j => tendsto_nhds_unique_of_frequently_eq
      (p.pd (vp j) (l := ⊤) le_top).continuousAt tendsto_const_nhds
      (h.mono fun _ w => w.vertical j)

open Metric

/-- Integrate the test to get a local linear representation. -/
lemma parses_linear (hb : ∀ᶠ w in 𝓝 z, bent b w)
    (hf : ∀ᶠ w in 𝓝 z, CAt ⊤ f w) (h : ∀ᶠ w in 𝓝 z, Parses b f w) :
    ∃ v : VecF, (∀ᶠ x in 𝓝 z.1, CAt ⊤ v x) ∧
      ∀ᶠ w in 𝓝 z, f w = headQ b w ⬝ᵥ v w.1 := by
  obtain ⟨r, hr, e⟩ := Metric.eventually_nhds_iff.mp ((hb.and hf).and h)
  have e' (x : X 4) (hx : x ∈ ball z.1 r) (p : X 3) (hp : p ∈ ball z.2 r) :
      CAt ⊤ (parse b f) (x, p) ∧ Parses b f (x, p) := by
    obtain ⟨⟨a, g⟩, s⟩ := e (y := (x, p)) (by exact max_lt hx hp)
    exact ⟨parse_reg a g, s⟩
  refine ⟨fun x => parse b f (x, z.2), ?_, ?_⟩
  · filter_upwards [ball_mem_nhds z.1 hr] with x hx
    exact (e' x hx _ (mem_ball_self hr)).1.comp x (contDiffAt_id.prodMk contDiffAt_const)
  filter_upwards [continuousAt_fst.eventually (ball_mem_nhds z.1 hr),
    continuousAt_snd.eventually (ball_mem_nhds z.2 hr)] with w hx hp
  rw [← (e' _ hx _ hp).2.sound]
  congr 1
  refine isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball _ _).isPreconnected
    (f := fun p => parse b f (w.1, p)) ?_ ?_ hp (mem_ball_self hr)
  · intro q hq
    exact (((e' _ hx q hq).1.diff le_top).comp q
      (differentiableAt_const _ |>.prodMk differentiableAt_id)).differentiableWithinAt
  · intro q hq
    have hz (j : Fin 3) : pd j (fun p => parse b f (w.1, p)) q = 0 := by
      rw [← pd_inr _ ((e' _ hx q hq).1.diff le_top)]
      exact (e' _ hx q hq).2.vertical _
    apply ContinuousLinearMap.ext
    intro t
    rw [fderiv_eq_sum]
    simp [hz]

/-! ## Massless Hamiltonian -/

open Ray

def timeQ (G : X 4 → Mat 4) (z : Z) : ℝ := -ham (G z.1) 0 z.2

@[simp]
lemma headQ_timeQ (G : X 4 → Mat 4) : headQ (timeQ G) = Z.q G := rfl

variable {G : X 4 → Mat 4} {g : Mat 4}

lemma timeQ_reg (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0) : CAt ⊤ (timeQ G) z :=
  ((ham_reg hg.temporal ((radicand_zero_pos hg.temporal).mpr hn)).comp z
    ((hg.smooth.comp z contDiffAt_fst).prodMk (contDiffAt_const.prodMk contDiffAt_snd))).neg

lemma speed_smooth (hg : Temporal g) (hn : p ≠ 0) : CAt ⊤ (speed g 0) p :=
  (speed_reg hg ((radicand_zero_pos hg).mpr hn)).comp p
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma timeQ_vp (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0) (j : Fin 3) :
    pd (vp j) (timeQ G) z = -speed (G z.1) 0 z.2 j := by
  rw [pd_inr j ((timeQ_reg hg hn).diff le_top), pd]
  change fderiv ℝ (fun q => -ham (G z.1) 0 q) z.2 _ = _
  rw [fderiv_fun_neg, neg_apply,
    speed_is_gradient hg.temporal ((radicand_zero_pos hg.temporal).mpr hn), dot_axis]

lemma d2_timeQ (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0) (i j : Fin 3) :
    pd (vp i) (pd (vp j) (timeQ G)) z = -pd i (speed (G z.1) 0) z.2 j := by
  have e : ∀ᶠ p in 𝓝 z.2, pd (vp j) (timeQ G) (z.1, p) = -speed (G z.1) 0 p j :=
    (eventually_ne_nhds hn).mono fun p hp => timeQ_vp (z := (z.1, p)) hg hp j
  rw [pd_inr i (((timeQ_reg hg hn).pd (vp j) (l := ⊤) le_top).diff le_top),
    pd_congr _ e, pd_neg, pd_apply _ ((speed_smooth hg.temporal hn).diff le_top)]

lemma speed_radial (hg : Temporal g) (hn : p ≠ 0) :
    fderiv ℝ (speed g 0) p p = 0 := by
  have h := (radicand_zero_pos hg).mpr hn
  rw [fderiv_speed hg h]
  simp only [radicand, add_zero] at h
  simp [radicand, h.ne']

lemma speed_nonneg (hg : Temporal g) (hn : p ≠ 0) (w : X 3) :
    0 ≤ w ⬝ᵥ fderiv ℝ (speed g 0) p w := by
  by_cases h : ∃ a : ℝ, w = a • p
  · obtain ⟨_, rfl⟩ := h
    simp [speed_radial hg hn]
  exact (speed_pos hg hn (not_exists.mp h)).le

lemma traceP_neg (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0) :
    traceP (timeQ G) z < 0 := by
  simp only [traceP, d2_timeQ hg hn, Finset.sum_neg_distrib, neg_neg_iff_pos]
  refine Finset.sum_pos' ?_ ?_
  · intro i _
    rw [← axis_dot i (pd i _ _)]
    exact speed_nonneg hg.temporal hn _
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  obtain ⟨i, hi⟩ := exists_ne j
  refine ⟨i, Finset.mem_univ _, ?_⟩
  rw [← axis_dot i (pd i _ _)]
  apply speed_pos hg.temporal hn
  intro a ea
  have e := congrFun ea j
  simp only [axis_apply, ite_eq_right (Ne.symm hi), Pi.smul_apply, smul_eq_mul] at e
  rcases mul_eq_zero.mp e.symm with rfl | h
  · simpa using congrFun ea i
  · exact hj h

lemma bent_of_temporal (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0) :
    bent (timeQ G) z :=
  ⟨timeQ_reg hg hn, (traceP_neg hg hn).ne⟩

lemma Dark.Reads.bend {u : Dark} (h : u.Reads z) :
    ∀ᶠ w in 𝓝 z, bent (timeQ u.G) w := by
  filter_upwards [continuousAt_fst.eventually h.temporal,
    continuousAt_snd.eventually (eventually_ne_nhds h.nonzero)] with w t n
  exact bent_of_temporal t n

/-! ## Weak recovery -/

section
open MeasureTheory
variable {E ι V α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FDReal E] [Axes E ι] [Fintype ι] [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V] [Fintype α]
  {u v : 𝒲 (E → α → V)} {y : E}
include ι

lemma wEq_each :
    WEq u v y ↔ ∀ i, WEq (fun x => u x i) (fun x => v x i) y := by
  classical
  refine ⟨fun h i => h.clm (.proj i), fun h => ?_⟩
  have k := WEq.sum (s := Finset.univ) fun i _ =>
    (h i).clm (.single ℝ (fun _ => V) i)
  have e (f : α → V) : ∑ i, Pi.single i (f i) = f := by
    ext
    simp [Finset.sum_apply, Pi.single_apply]
  simpa [e] using k

end

section
variable {u v : 𝒲 (Z → ℝ)} {m n : 𝒲 (Z → X 4)}

lemma parse_congr (hb : ∀ᶠ w in 𝓝 z, bent b w) (h : WEq u v z) :
    WEq (parse b u) (parse b v) z := by
  have t : WEq (traceP u) (traceP v) z := WEq.sum fun _ _ => (h.pd _).pd _
  have p : WEq (parseTime b u) (parseTime b v) z :=
    t.smul (a := fun w => (traceP b w)⁻¹)
      (hb.mono fun _ g => (traceP_reg g.1).inv g.2)
  refine wEq_each.mpr (Fin.cases ?_ fun i => ?_)
  · simpa only [parse, X.cons_zero] using p
  · simp only [parse, X.cons_succ]
    exact (h.pd _).sub (p.smul (hb.mono fun _ g => g.1.pd _ le_top))

lemma qdot_congr (hb : ∀ᶠ w in 𝓝 z, bent b w) (h : WEq m n z) :
    WEq (fun w => headQ b w ⬝ᵥ m w) (fun w => headQ b w ⬝ᵥ n w) z :=
  WEq.sum fun i _ =>
    (wEq_each.mp h i).smul (a := fun w => headQ b w i)
      (hb.mono fun _ g => contDiffAt_pi.mp (headQ_reg g.1) i)

end

namespace Dark

variable {u : Dark} {v w : 𝒲 VecF} {y : 𝒲 (Z → ℝ)}

lemma qX_congr (h : u.Reads z) (e : WEq v w z.1) :
    WEq (qX u.g v) (qX u.g w) z :=
  qdot_congr h.bend ((wEq_fst z).mpr e)

variable {g : TenF}
local notation "B" => (timeQ (tensor g))

lemma parse_qX (hb : ∀ᶠ s in 𝓝 z, bent B s)
    (e : WEq y (qX g v) z) :
    WEq (parse B y) (fun s => v s.1) z := by
  have p := parse_congr hb e
  refine p.trans (p.right.eq ?_)
  filter_upwards [hb, e.near] with s hs q
  intro
  exact parse_of hs q.right.smooth (.of_forall fun _ => rfl)

lemma qX_unique (h : u.Reads z) (e : WEq (qX u.g v) (qX u.g w) z) :
    WEq v w z.1 :=
  (wEq_fst z).mp ((parse_qX h.bend e.left.refl).symm.trans (parse_qX h.bend e))

/-- Pointwise recovery tests, including in distributions. -/
lemma parse_tests (hb : ∀ᶠ s in 𝓝 z, bent B s)
    (e : WEq y (qX g v) z) :
    WEq (fun s => headQ B s ⬝ᵥ parse B y s) y z ∧
    ∀ j : Fin 3, WEq (pd (vp j) (parse B y)) 0 z := by
  have p := parse_qX hb e
  refine ⟨(qdot_congr hb p).trans e.symm, fun j => ?_⟩
  have q := p.pd (vp j)
  refine q.trans (q.right.eq ?_)
  filter_upwards [p.near] with s hs
  intro
  rw [pd_inr j (hs.right.smooth.diff le_top)]
  simp

lemma smooth_linear (h : u.Smooth z) (hu : u.Valid z)
    (hd : ∀ᶠ z' in 𝓝 z, ∃ᶠ z'' in 𝓝 z', ∃ s : 𝒲 VecF, WEq u.y (qX u.g s) z'') :
    u.Linear z := by
  obtain ⟨f, e⟩ := h
  have hf : ∀ᶠ z' in 𝓝 z, CAt ⊤ f z' := e.near.mono fun z' i =>
    letI : Tick := ⟨0⟩; i.right.smooth
  have hb := hu.bend
  have p : ∀ᶠ z' in 𝓝 z, Parses (timeQ u.G) f z' := by
    filter_upwards [hd, (e.near.and hb.eventually_nhds).eventually_nhds, hb, hf]
      with z' d q b g
    apply Parses.freq b g
    refine (d.and_eventually q).mono ?_
    rintro z'' ⟨⟨v', e'⟩, d', b'⟩
    obtain ⟨t, j⟩ := parse_tests b' (d'.symm.trans e')
    exact ⟨t.fixed, fun i => (j i).fixed⟩
  obtain ⟨v, hv, j⟩ := parses_linear hb hf p
  exact ⟨v, hv, e.trans (e.right.eq (j.mono fun _ t _ => t))⟩

end Dark
end

open Filter Topology

/-! ## Sphere-affine criterion with parameters -/

private def radQ (z : Z) := len z.2

private lemma rad_bent {z : Z} (hz : z.2 ≠ 0) : bent radQ z := by
  have hr := (contDiffAt_len (n := (⊤ : ℕ∞)) hz).comp z contDiffAt_snd
  have e (j : Fin 3) :
      pd (vp j) (pd (vp j) radQ) z =
        (len z.2)⁻¹ * (1 - ang z.2 j * ang z.2 j) := by
    rw [← show pds [j, j] len z.2 = pd (vp j) (pd (vp j) radQ) z from pds_right [j, j]
      (show CAt _ radQ (z.1, z.2) from CAt.lower hr le_top)]
    change pd j (pd j len) z.2 = _
    have h : ∀ᶠ p in 𝓝 z.2, pd j len p = ang p j :=
      (eventually_ne_nhds hz).mono fun _ => pd_len _
    rw [pd_congr j h, pd_apply _ (differentiableAt_ang hz), pd, fderiv_ang hz]
    simp [tanPart]
  refine ⟨hr, ?_⟩
  simp only [traceP, e, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← dotProduct, ← len_sq_dot, len_ang hz]
  exact mul_ne_zero (inv_ne_zero (len_ne_zero.mpr hz)) (by norm_num)

/-- Improve fiberwise local affine representations to a smooth local one. -/
lemma shell_affine_near {x : X 4} {d : X 3} {f : Z → ℝ}
    (hd : d ∈ shell 3)
    (hf : ∀ᶠ z in 𝓝 (x, d), CAt ⊤ f z)
    (hh : ∀ᶠ z in 𝓝 (x, d), z.2 ∈ shell 3 →
      ∃ (a : ℝ) (b : X 3), ∀ᶠ p in 𝓝[shell 3] z.2, f (z.1, p) = a + b ⬝ᵥ p) :
    ∃ a : X 4 → X 4, (∀ᶠ x' in 𝓝 x, CAt ⊤ a x') ∧
      ∀ᶠ z in 𝓝 (x, d), z.2 ∈ shell 3 → f z = a z.1 ⬝ᵥ X.cons 1 z.2 := by
  let g (z : Z) := len z.2 * f (z.1, ang z.2)
  have n := ne_zero_of_mem_shell hd
  have t : Tendsto (fun z => (z.1, ang z.2)) (𝓝 (x, d)) (𝓝 (x, d)) :=
    (continuousAt_fst (p := (x, d))).prodMk_nhds (by
      simpa [ang_of_mem hd, Function.comp_def] using
        (continuousAt_ang n).tendsto.comp (continuousAt_snd (p := (x, d))))
  have e : ∀ᶠ z in 𝓝 (x, d), z.2 ≠ 0 := continuousAt_snd.eventually (eventually_ne_nhds n)
  have hb := e.mono fun z hz => rad_bent hz

  have r : ∀ᶠ z in 𝓝 (x, d), CAt ⊤ g z := by
    filter_upwards [e, t.eventually hf] with z hz h
    exact ((contDiffAt_len hz).comp z contDiffAt_snd).mul
      (h.comp z (contDiffAt_fst.prodMk ((contDiffAt_ang hz).comp z contDiffAt_snd)))
  have j : ∀ᶠ z in 𝓝 (x, d), Parses radQ g z := by
    filter_upwards [e, hb.eventually_nhds, r.eventually_nhds, t.eventually hh]
      with z hz p q h
    obtain ⟨a, b, h⟩ := h (ang_mem hz)
    refine parses_of (a := X.cons a b) p q ?_
    have h' : Tendsto ang (𝓝 z.2) (𝓝[shell 3] (ang z.2)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_ang hz,
        (eventually_ne_nhds hz).mono fun _ h => ang_mem h⟩
    filter_upwards [h'.eventually h] with v hv
    simp only [headQ, radQ, g, X.dot_tail (d := 3), X.cons_zero, X.tail_cons]
    rw [hv, mul_add, dotProduct_comm b, ← smul_eq_mul, ← smul_eq_mul,
      ← smul_dotProduct, len_smul_ang]

  obtain ⟨a, u, v⟩ := parses_linear hb r j
  refine ⟨a, u, ?_⟩
  filter_upwards [v] with z h hz
  rw [dotProduct_comm]
  simpa [headQ, radQ, g, len_of_mem_shell hz, ang_of_mem hz] using h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
