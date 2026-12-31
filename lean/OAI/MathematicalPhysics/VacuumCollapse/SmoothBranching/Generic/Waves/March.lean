module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayTailSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Complex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.Core

/-!
# Incoming WKB expansion

Cf. V. Build an all-orders expansion, including a first variation, for
the incoming complex wave from given asymptotic pulse data.
This uses `Wedge.TailRun`, where the ray labels are constant to
base order. The domain (`PastOpen`) may have irregular future boundary.
There is no need of a finite past cutoff.

* `lead` is the leading amplitude.
* The first residual gains decay because of the cancellation with indicial
  rate. This lets us invert transport. Iterate (`march`), gaining a power of
  the frequency at each step. Preserve support in the incoming aperture.
* Saturate to get a field with tiny residual and good asymptotics.
  This order choice can be shared for finitely many expansions, to ensure
  the same expression at base order across many first variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Ultra _root_.Set _root_.Filter Function CVec WJ Wedge
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "Z" => V 4
local notation "Y" => V 3

variable {I : Type} [Fintype I]

namespace March

/-! ## Families -/

abbrev Family (I : Type) := ℝ → Z → I → ℂ
abbrev Seed := ℝ → Y → Fin 2 → ℂ

def re {X : Type*} (u : ℝ → X → I → ℂ) (s : ℝ) (x : X) := reV (u s x)
def im {X : Type*} (u : ℝ → X → I → ℂ) (s : ℝ) (x : X) := imV (u s x)

def pair : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℂ) :=
  (parts I).symm.toLinearMap.toContinuousLinearMap

lemma teq_pair {f g : ℝ → I → ℂ}
    (r : Teq (fun s => reV (f s)) (fun s => reV (g s)))
    (i : Teq (fun s => imV (f s)) (fun s => imV (g s))) : Teq f g :=
  (r.prodMk i).map pair

lemma teq_scale {f g : ℝ → I → ℂ} (s : ℂ) (p : Teq f g) :
    Teq (fun t => s • f t) (fun t => s • g t) :=
  p.map (ContinuousLinearMap.lsmul ℝ ℂ s)

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Budget} {w a : Hy ℝ} {u : Hy (ℝ → X → I → ℂ)} {x : Hy X}

lemma jet_pair
    (r : TJetAt B w a (re u) x) (i : TJetAt B w a (im u) x) :
    TJetAt B w a u x := (r.prodMk i).map pair

lemma jet_re (h : TJetAt B w a u x) : TJetAt B w a (re u) x :=
  h.map (fanout Complex.reCLM)

lemma jet_im (h : TJetAt B w a u x) : TJetAt B w a (im u) x :=
  h.map (fanout Complex.imCLM)

lemma jet_scale (h : TJetAt B w a u x) {z : Hy ℂ} {b : Hy ℝ} (hz : ‖z‖ ≲[B] b) :
    TJetAt B w (b*a) (fun s y => z • u s y) x :=
  (TJetAt.const hz).bilinear (ContinuousLinearMap.lsmul ℝ ℂ) h

end

/-! ## The demodulated equation (up to eikonal term) -/

def trans (r : TailRun I) (u : Family I) : Family I :=
  fun s x => (r.l s x).toComplex.transport (r.ξ s x) (j1 (u s) x)

def box (r : TailRun I) (u : Family I) : Family I :=
  fun s => emit (r.l s) (u s)

def op (r : TailRun I) (k : ℝ) (u : Family I) : Family I :=
  fun s x => box r u s x + (Complex.I * k) • trans r u s x

section

variable {r : TailRun I} {u v : Family I} {s : ℝ} {x : Z}

lemma trans_window (L : ℂ →L[ℝ] ℝ) (h : DifferentiableAt ℝ (u s) x) :
    fanout L (trans r u s x) =
      (r.l s x).transport (r.ξ s x) (j1 (fanout L ∘ u s) x) := by
  rw [trans, transport_window, j1_linear _ h]

lemma re_box (h : ContDiffAt ℝ 2 (u s) x) :
    re (box r u) s x = (r.l s x).resid (j2 (re u s) x) :=
  reV_emit _ h

lemma im_box (h : ContDiffAt ℝ 2 (u s) x) :
    im (box r u) s x = (r.l s x).resid (j2 (im u s) x) :=
  imV_emit _ h

private lemma cross_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : Cov) (p q : Jet1 E) : crossJet ξ (p+q) = crossJet ξ p + crossJet ξ q := by
  ext
  all_goals simp [crossJet, modGrad, smul_add]
  abel

lemma op_add (k : ℝ) (hu : ContDiffAt ℝ 2 (u s) x) (hv : ContDiffAt ℝ 2 (v s) x) :
    op r k (u+v) s x = op r k u s x + op r k v s x := by
  have e : j1 (u s + v s) x = j1 (u s) x + j1 (v s) x := Prod.ext rfl
    (funext fun _ => pd_add (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide)))
  have f : j2 (u s + v s) x = j2 (u s) x + j2 (v s) x := Prod.ext e
    (funext fun i => funext fun j => pds_add (l := [i,j]) hu hv)
  simp only [op, box, trans, emit, LC.transport, Pi.add_apply, e, f, cross_add,
    LC.resid_add, smul_add]
  abel

lemma op_scale (k : ℝ) (z : ℂ) (hu : ContDiffAt ℝ 2 (u s) x) :
    op r k (z • u) s x = z • op r k u s x := by
  let L := ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ) z
  have b : box r (z • u) s x = z • box r u s x := (emit_comm _ L hu).symm
  have t : trans r (z • u) s x = z • trans r u s x := by
    unfold trans
    rw [show (z • u) s = fanout L ∘ u s from rfl, j1_linear _ (hu.differentiableAt (by decide))]
    exact (ChangeScalar.trans L (r.l s x) _ _).symm
  rw [op, op, b, t, smul_add, smul_comm]

end

abbrev Twice (u : Family I) (x : Z) := ContDiffAt ℝ 2 (uncurry u) (0, x)

section

variable {x : Z} {u v : Family I}

lemma eventually_slice (h : Twice u x) :
    ∀ᶠ p in 𝓝 ((0:ℝ),x), ContDiffAt ℝ 2 (u p.1) p.2 :=
  (h.eventually (by decide)).mono fun p hy =>
    hy.comp (f := fun x => (p.1,x)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma eventually_slice' (h : Twice u x) :
    ∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ 2 (u s) x :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (eventually_slice h)

lemma jet_twice {B : Budget} {w a : Hy ℝ} {u : Hy (Family I)} {x : Hy Z}
    (h : TJetAt B w a u x) : Ev (Twice u x) := h.cd 2

variable (r : TailRun I)

def trR (u : ℝ → Z → I → ℝ) (s : ℝ) (x : Z) :=
  (r.l s x).transport (r.ξ s x) (j1 (u s) x)

def boxR (u : ℝ → Z → I → ℝ) (s : ℝ) (x : Z) :=
  (r.l s x).resid (j2 (u s) x)

variable {r}

lemma trans_eq_pair (h : Twice u x)
    (hr : Teq (fun s => trR r (re u) s x) (fun s => re v s x))
    (hi : Teq (fun s => trR r (im u) s x) (fun s => im v s x)) :
    Teq (fun s => trans r u s x) (fun s => v s x) := by
  refine teq_pair (hr.congr_left ?_) (hi.congr_left ?_)
  · filter_upwards [eventually_slice' h] with s hs using
      trans_window Complex.reCLM (hs.differentiableAt (by decide))
  · filter_upwards [eventually_slice' h] with s hs using
      trans_window Complex.imCLM (hs.differentiableAt (by decide))

lemma jet_box_pair {B : Budget} {w a : Hy ℝ} {u : Hy (Family I)} {x : Hy Z}
    (h : Ev (Twice u x))
    (hr : TJetAt B w a (boxR r (re u)) x)
    (hi : TJetAt B w a (boxR r (im u)) x) : TJetAt B w a (box r u) x := by
  refine jet_pair (hr.congr ?_) (hi.congr ?_)
  · filter_upwards [h] with n h
    filter_upwards [eventually_slice h] with p hp using re_box hp
  · filter_upwards [h] with n h
    filter_upwards [eventually_slice h] with p hp using im_box hp

end

/-! ## The recurrence and its structural properties -/

variable [DecidableEq I]
variable (r : TailRun I)

def lead (b : Seed) : Family I :=
  fun s x => mkV (r.wave (re b) s x) (r.wave (im b) s x)

def adjustR (u : ℝ → Z → I → ℝ) := r.solve (fun s x => (r.tc s x)⁻¹ • u s x)

def adjust (u : Family I) : Family I :=
  fun s x => mkV (adjustR r (re u) s x) (adjustR r (im u) s x)

structure State (I : Type) where
  amp : Family I
  defect : Family I

def start (b : Seed) : State I := ⟨lead r b, box r (lead r b)⟩

def step (k : ℝ) (a : State I) : State I :=
  let v := adjust r a.defect
  let z := Complex.I / k
  ⟨a.amp + z • v, z • box r v⟩

def march (k : ℝ) (b : Seed) : ℕ → State I
  | 0 => start r b
  | n+1 => step r k (march k b n)

attribute [irreducible] march adjustR

section

variable {r} {r' : TailRun I} {b b' : Seed}

lemma lead_same (h : r.Same r') (e : b 0 = b' 0) : lead r b 0 = lead r' b' 0 := by
  funext x
  simp only [lead, TailRun.wave, TailRun.label_zero, h.L_eq, re, im, e]

lemma adjust_same (h : r.Same r') {u v : Family I} (e : u 0 = v 0) :
    adjust r u 0 = adjust r' v 0 := by
  funext x
  simp only [adjust, adjustR, TailRun.solve_zero, h.ret_eq, TailRun.tc, TailRun.ξ,
    TailRun.phase_zero, h.l, h.φ, re, im, e]

theorem same (h : r.Same r') (e : b 0 = b' 0) (k n) :
    (march r k b n).amp 0 = (march r' k b' n).amp 0 ∧
    (march r k b n).defect 0 = (march r' k b' n).defect 0 := by
  induction n with
  | zero => simp only [march, start, box, lead_same h e, h.l, and_self]
  | succ n ih =>
    simp only [march, step, box, Pi.add_apply, Pi.smul_apply, ih.1, adjust_same h ih.2, h.l, and_self]

end

section

def Hush {X E : Type*} [TopologicalSpace X] [Zero E] (u : ℝ → X → E) (x : X) :=
  uncurry u =ᶠ[𝓝 (0, x)] 0

variable {u : Family I} {x : Z} {D : Set Z}

omit [DecidableEq I] in
lemma box_hush (h : Hush u x) : Hush (box r u) x := by
  filter_upwards [eventually_eventually_nhds.mpr h] with ⟨s,y⟩ he
  have e : u s =ᶠ[𝓝 y] 0 := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  have j : j2 (u s) y = 0 := Prod.ext
    (Prod.ext e.self_of_nhds (funext fun _ => e.pd_eq.trans pd_zero))
    (funext fun i => funext fun k => (e.pds_eq (l := [i,k])).trans pds_zero)
  change box r u s y = 0
  rw [box, emit, j, ← LC.residL_apply, map_zero]

lemma adjustR_zero (p : PastOpen D)
    {u : ℝ → Z → I → ℝ} (h : ∀ x ∈ D, Hush u x) (hx : x ∈ D) (s : ℝ) :
    adjustR r u s x = 0 := by
  rw [adjustR]
  refine r.solve_eq_zero p (fun y hy => (Teq.const 0).congr_left ?_) s hx
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (h y hy)] with a ha
  change u a y = 0 at ha
  rw [ha, smul_zero]

lemma adjust_hush (p : PastOpen D) (h : ∀ x ∈ D, Hush u x) (hx : x ∈ D) :
    Hush (adjust r u) x := by
  filter_upwards [continuous_snd.continuousAt.eventually (p.isOpen.mem_nhds hx)] with ⟨s,y⟩ hy
  have hr : ∀ x ∈ D, Hush (re u) x := fun x hx =>
    Filter.EventuallyEq.fun_comp (h x hx) reV
  have hi : ∀ x ∈ D, Hush (im u) x := fun x hx =>
    Filter.EventuallyEq.fun_comp (h x hx) imV
  change adjust r u s y = 0
  rw [adjust, adjustR_zero r p hr hy, adjustR_zero r p hi hy]
  rfl

variable {r} [RetAPI] {b : Seed} (g : r.Good D)

include g

lemma lead_hush (hx : x ∈ D) (h : Hush b (sp x)) : Hush (lead r b) x := by
  rw [← r.label_zero] at h
  filter_upwards [((continuous_fst.continuousAt.prodMk
    (g.smooth_label hx).continuousAt).eventually h)] with ⟨s,y⟩ hy
  change b s (r.label s y) = 0 at hy
  change lead r b s y = 0
  simp [lead, TailRun.wave, re, im, hy]

theorem hush (hx : x ∈ D) (h : Hush b (sp x)) (k n) :
    Hush (march r k b n).amp x := by
  let U := {v | Hush b v}
  have o : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hv =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (eventually_eventually_nhds.mpr hv)
  let V := D ∩ sp ⁻¹' U
  have p : PastOpen V :=
    ⟨g.openPast.isOpen.inter (o.preimage (continuous_pi fun i => continuous_apply i.succ)),
      fun ht h => ⟨g.openPast.past ht.1 h, ht.2⟩⟩
  suffices ∀ y ∈ V, Hush (march r k b n).amp y ∧ Hush (march r k b n).defect y by
    exact (this x ⟨hx, h⟩).1
  induction n with
  | zero =>
    intro y hy
    rw [march]
    have e := lead_hush g hy.1 hy.2
    exact ⟨e, box_hush r e⟩
  | succ n ih =>
    intro y hy
    have e := adjust_hush r p (fun z hz => (ih z hz).2) hy
    rw [march]
    constructor
    · filter_upwards [e, (ih y hy).1] with a he hh
      simp only [uncurry, Pi.zero_apply] at he hh
      simp [step, uncurry, he, hh]
    · filter_upwards [box_hush r e] with a hb
      simp only [uncurry, Pi.zero_apply] at hb
      simp [step, uncurry, hb]

end

/-! ## Finite estimates -/

lemma K_one [UIdx] : 1 ≤ K := le_max_of_le_left (by norm_num)
lemma K_pos [UIdx] : 0 < K := zero_lt_one.trans_le K_one

structure Row (I : Type) where
  run : TailRun I
  D : Set Z
  b : Hy Seed
  cost : ℕ

variable {r}
namespace Row

variable (R : Row I)

def weight : Hy (ℝ → ℝ) := fun t => R.run.v t + K ^ R.cost
def gain (t : ℝ) := R.run.η t * R.run.M t
def leading : Hy (Family I) := lead R.run R.b
def wave (n : Hy ℕ) : Hy (State I) := march R.run K R.b n

def Jet (a : Hy (ℝ → ℝ)) (u : Hy (Family I)) :=
  ∀ x : Hy Z, Ev (x ∈ R.D) → TJetAt .base (R.weight (x 0)) (a (x 0)) u x

structure Good : Prop where
  run : R.run.Good R.D
  seed (x : Hy Z) (hx : Ev (x ∈ R.D)) :
    TJetAt .base (R.weight (x 0)) 1 R.b (sp x)

omit [Fintype I] [DecidableEq I] in
lemma vle (t : Hy ℝ) : R.run.v t ≲[Budget.base] R.weight t :=
  .of_le (.of_forall (Real.exp_pos _).le) (.of_forall
    (le_add_of_nonneg_right (pow_nonneg K_pos.le _)))

namespace Good

variable {R} (g : R.Good) {x : Hy Z}
include g

lemma gain_falls : Falls .base R.run.μ R.gain := by
  unfold gain
  simpa only [TailRun.η, TailRun.M, add_mul, Real.exp_add]
    using Falls.exponential (B := .base)
      (show R.run.μ < R.run.ε + R.run.μ by linarith [g.run.pos])

lemma gain_w_falls : Falls .base R.run.μ (fun t => R.weight t * R.gain t) := by
  simp only [weight, add_mul]
  refine Falls.add ?_ (g.gain_falls.scale (.of_forall (pow_pos K_pos _)))
  simpa only [gain, TailRun.η, TailRun.M, TailRun.v, add_mul, Real.exp_add]
    using Falls.exponential (B := .base)
      (show R.run.μ < R.run.ν + (R.run.ε + R.run.μ) by linarith [g.run.add_pos])

lemma jet_box {a : Hy (ℝ → ℝ)} {u : Hy (Family I)}
    (h : R.Jet a u) : R.Jet a (box R.run u) := by
  intro x hx
  have l := (g.run.nice hx).coeff.mono_w (R.vle _)
  have j := h x hx
  exact jet_box_pair (jet_twice j)
    ((l.resid (jet_re j).j2).mono (by ugrow []))
    ((l.resid (jet_im j).j2).mono (by ugrow []))

variable [RetAPI]

private lemma column {b : Hy (ℝ → Y → Fin 2 → ℝ)} (hx : Ev (x ∈ R.D))
    (hb : TJetAt .base (R.weight (x 0)) 1 b (sp x)) :
    TJetAt .base (R.weight (x 0)) (R.run.M (x 0)) (R.run.wave b) x ∧
    TJetAt .base (R.weight (x 0)) (R.gain (x 0)) (boxR R.run (R.run.wave b)) x ∧
    Ev (Teq (fun s => trR R.run (R.run.wave b) s x) (fun _ => 0)) := by
  have w := g.run.wave_spec hx (R.vle _) hb
  simp only [mul_one] at w
  refine ⟨w.1, ((g.run.nice hx).mono_w (R.vle _)).resid_j2 w.1 w.2.2, ?_⟩
  filter_upwards [hx, w.2.1] with i hx hw
  have t := g.run.transport_eq hx hw
  simp only [smul_zero] at t
  exact t

lemma lead_spec (hx : Ev (x ∈ R.D)) :
    TJetAt .base (R.weight (x 0)) (R.run.M (x 0)) R.leading x ∧
    TJetAt .base (R.weight (x 0)) (R.gain (x 0)) (box R.run R.leading) x ∧
    Ev (Teq (fun s => trans R.run R.leading s x) (fun _ => 0)) := by
  obtain ⟨ra, rb, rt⟩ := g.column hx (jet_re (g.seed _ hx))
  obtain ⟨ia, ib, it⟩ := g.column hx (jet_im (g.seed _ hx))
  have h := jet_pair (u := R.leading) ra ia
  refine ⟨h, jet_box_pair (jet_twice h) rb ib, ?_⟩
  filter_upwards [jet_twice h, rt, it] with n h hr hi using
    trans_eq_pair (v := 0) h hr hi

private lemma adjustR_spec {a : Hy ℝ} {u : Hy (ℝ → Z → I → ℝ)}
    (ha : Ev (0 < a))
    (hu : ∀ x : Hy Z, Ev (x ∈ R.D) →
      TJetAt .base (R.weight (x 0)) (a * R.gain (x 0)) u x)
    (hx : Ev (x ∈ R.D)) :
    TJetAt .base (R.weight (x 0)) (a * R.gain (x 0)) (adjustR R.run u) x ∧
    Ev (Teq (fun s => trR R.run (adjustR R.run u) s x) (fun s => u s x)) := by
  have fall : Falls .base R.run.μ (fun t => R.weight t * (a * R.gain t)) := by
    simpa only [mul_left_comm] using g.gain_w_falls.scale ha
  obtain ⟨j, e⟩ := g.run.solve_spec
    (f := fun s x => (R.run.tc s x)⁻¹ • u s x)
    (g.gain_falls.scale ha) fall (fun _ _ => R.vle _)
    (fun y hy => (((g.run.jet_tc hy).inv_one (g.run.charge hy)).mono_w
      (R.vle _)).smul₁ (hu y hy)) hx
  unfold adjustR
  refine ⟨j, ?_⟩
  filter_upwards [hx, e] with i hx e
  refine (g.run.transport_eq hx e).congr_right ?_
  filter_upwards [g.run.tc_eventually hx] with s hs using (smul_inv_smul₀ hs _).symm

lemma adjust_spec {a : Hy ℝ} {u : Hy (Family I)} (ha : Ev (0 < a))
    (hu : R.Jet (fun t => a * R.gain t) u) (hx : Ev (x ∈ R.D)) :
    TJetAt .base (R.weight (x 0)) (a * R.gain (x 0)) (adjust R.run u) x ∧
    Ev (Teq (fun s => trans R.run (adjust R.run u) s x) (fun s => u s x)) := by
  obtain ⟨r, rt⟩ := g.adjustR_spec ha (fun _ hy => jet_re (hu _ hy)) hx
  obtain ⟨i, it⟩ := g.adjustR_spec ha (fun _ hy => jet_im (hu _ hy)) hx
  have h := jet_pair (u := adjust R.run u) r i
  refine ⟨h, ?_⟩
  filter_upwards [jet_twice h, rt, it] with n h hr hi using trans_eq_pair h hr hi

end Good

/-- Accuracy specification. `d` controls difference from leading;
`a` controls defect. -/
structure Accuracy (d a : Hy ℝ) (f : Hy (State I)) : Prop where
  diff : R.Jet (fun t => d * R.gain t) (f.amp - R.leading)
  defect : R.Jet (fun t => a * R.gain t) f.defect
  eqn (x : Hy Z) (hx : Ev (x ∈ R.D)) :
    Ev (Teq (fun s => op R.run K f.amp s x) (fun s => f.defect s x))

private lemma step_eq {k : ℝ} (hk : k ≠ 0) {x : Z} {a : State I}
    (ha : Twice a.amp x)
    (e : Teq (fun s => op r k a.amp s x) (fun s => a.defect s x))
    (hv : Twice (adjust r a.defect) x)
    (ev : Teq (fun s => trans r (adjust r a.defect) s x) (fun s => a.defect s x))
    (db : DifferentiableAt ℝ (fun s => box r (adjust r a.defect) s x) 0) :
    Teq (fun s => op r k (step r k a).amp s x) (fun s => (step r k a).defect s x) := by
  let v := adjust r a.defect
  let z := Complex.I / k
  have tv : Teq (fun s => z • op r k v s x)
      (fun s => z • (box r v s x + (Complex.I * k) • a.defect s x)) :=
    teq_scale _ ((Teq.refl db).add (teq_scale _ ev))
  refine ((e.add tv).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_slice' ha, eventually_slice' hv] with s ha hv
    change op r k (a.amp + z • v) s x = _
    rw [op_add k ha, op_scale k z hv]
    exact hv.const_smul z
  have zm : z * (Complex.I * k) = -1 := by
    dsimp [z]
    rw [mul_comm _ (k : ℂ), ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hk),
      Complex.I_mul_I]
  exact .of_forall fun s => by
    dsimp only
    rw [smul_add, smul_smul, zm, neg_one_smul, ← sub_eq_add_neg, add_sub_cancel]
    rfl

section

variable {R} [RetAPI] (g : R.Good)
include g

lemma Accuracy.amp {d a : Hy ℝ} {f : Hy (State I)} (h : R.Accuracy d a f) (hd : d ≲ 1) :
    R.Jet R.run.M f.amp := by
  intro x hx
  have h' := h.diff _ hx
  have m : d * R.gain (x 0) ≲[Budget.base] R.run.M (x 0) := by
    unfold gain; ugrow [g.run.bounded hx, hd]
  refine ((h'.mono m).add (g.lead_spec hx).1).cong ?_
  exact .of_forall fun _ _ => (sub_add_cancel ..).symm

private lemma Good.begin : R.Accuracy K⁻¹ 1 (start R.run R.b) where
  diff x _ := by
    simp only [start, leading, sub_self]
    exact TJetAt.zero
  defect x hx := by
    simp only [one_mul]
    exact (g.lead_spec hx).2.1
  eqn x hx := by
    obtain ⟨_, j, t⟩ := g.lead_spec hx
    filter_upwards [j.diff, t] with i hj ht
    have e := (Teq.refl (hasDerivAt_delta hj).differentiableAt).add
      (teq_scale (Complex.I * K) ht)
    simp only [smul_zero, add_zero] at e
    exact e

private lemma Good.advance {f : Hy (State I)} {n : ℕ}
    (h : R.Accuracy K⁻¹ (K⁻¹ ^ n) f) :
    R.Accuracy K⁻¹ (K⁻¹ ^ (n+1)) (step R.run K f) := by
  let v : Hy (Family I) := adjust R.run f.defect
  have s {x : Hy Z} (hx : Ev (x ∈ R.D)) :=
    g.adjust_spec (.of_forall (pow_pos (inv_pos.mpr K_pos) n)) h.defect hx
  have b := g.jet_box (u := v) (a := fun t => K⁻¹ ^ n * R.gain t) (fun _ hx => (s hx).1)
  have z : ‖Complex.I / K‖ ≲[Budget.base] K⁻¹ := by
    have hh [UIdx] : |K| = K := abs_of_pos K_pos
    simp only [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      hh, one_div]
    exact .refl _
  have m : K⁻¹ ≲ 1 := .of_le (.of_forall (inv_pos.mpr K_pos).le)
    (.of_forall (inv_le_one_of_one_le₀ K_one))
  have mn : K⁻¹ ^ n ≲ 1 := by simpa using m.pow n
  constructor
  · intro x hx
    refine ((h.diff _ hx).add ((jet_scale (s hx).1 z).mono (by ugrow [mn]))).cong ?_
    exact .of_forall fun _ _ => add_sub_right_comm ..
  · intro x hx
    simp only [pow_succ', mul_assoc]
    exact jet_scale (b _ hx) z
  · intro x hx
    filter_upwards [jet_twice (h.amp g m _ hx), h.eqn _ hx, jet_twice (s hx).1, (s hx).2,
      (b _ hx).diff] with i ha e hv ev db
    exact step_eq K_pos.ne' ha e hv ev (hasDerivAt_delta db).differentiableAt

lemma Good.finite (n : ℕ) : R.Accuracy K⁻¹ (K⁻¹ ^ n) (R.wave n) := by
  unfold wave
  induction n with
  | zero => simp only [march, pow_zero]; exact g.begin
  | succ n ih => simp only [march]; exact g.advance ih

end

/-! ## Choice of truncation order -/

end Row

open Real

def loss : Hy ℝ := K ^ (2⁻¹ : ℝ)
def blur : Hy ℝ := loss * K⁻¹
def error : Hy (ℕ → ℝ) := fun n => loss * K⁻¹ ^ n

lemma loss_pos [UIdx] : 0 < loss := rpow_pos_of_pos K_pos _
lemma error_pos [UIdx] (n : ℕ) : 0 < error n :=
  mul_pos loss_pos (pow_pos (inv_pos.mpr K_pos) _)

lemma loss_huge : Huge 0 loss :=
  huge_K.rpow (.const _) (.of_forall (by norm_num))

lemma blur_small : blur ≺ 1 := by
  have e [UIdx] : blur = loss⁻¹ := by
    rw [blur, loss, ← rpow_neg K_pos.le, ← rpow_neg_one K, ← rpow_add K_pos]
    norm_num
  have h : 1 ≺ loss := by
    rintro ⟨C, _, g⟩
    obtain ⟨i, hi, hj⟩ := (g.and (loss_huge C (.const C))).exists
    exact hj.not_ge (by simpa [abs_of_pos loss_pos] using hi)
  simp only [e]
  ugrow [h]

lemma error_tiny {n : Hy ℕ} (hn : Near atTop n) : error n ≺[poly] 1 := by
  refine huge_K.strict_poly_iff.mpr fun d hd => ?_
  obtain ⟨a, ha⟩ := std_zero_iff.mp hd
  obtain ⟨N, hN⟩ := exists_nat_gt (a + 1)
  filter_upwards [ha, near_atTop.mp hn N, huge_K 1 (.const 1)] with i hi h k
  rw [hi, abs_of_pos (error_pos n), error, loss, inv_pow, ← rpow_natCast, ← rpow_neg K_pos.le,
    ← rpow_add K_pos, ← rpow_add K_pos, abs_one, ← rpow_zero K, rpow_lt_rpow_left_iff k]
  linarith [show (N:ℝ) ≤ n by exact_mod_cast h]

namespace Row

section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def test (n : ℕ) (a : ℝ) (f : X → E) (x : X) :=
  ContDiffAt ℝ n f x ∧ jnorm n f x ≤ |a|

variable {a w : Hy ℝ} {f : Hy (X → E)} {x : Hy X}

private lemma test_finite (h : AllJetAt .base a f x) (n : ℕ) :
    Ev (test n (loss*a) f x) := by
  obtain ⟨C, _, g⟩ := Budget.bound_base.mp (h n).bound
  filter_upwards [g, (h n).cd, loss_huge C (.const C)] with i e c h
  refine ⟨c, (le_abs_self _).trans (e.trans ?_)⟩
  rw [abs_mul, abs_of_pos loss_pos]
  gcongr

private lemma test_limit {n : Hy ℕ} (hn : Near atTop n)
    (h : Ev (test n a f x)) : AllJetAt .base a f x :=
  fun k => (JetAt.of_bound (.abs (.refl _)) h).of_le (near_atTop.mp hn k)

private def ttest (n : ℕ) (w a : ℝ) (u : ℝ → X → E) (x : X) :=
  ContDiffAt ℝ n (uncurry u) (0,x) ∧ test n a (u 0) x ∧ test n (w*a) (Wedge.delta u) x

variable {u : Hy (ℝ → X → E)}

private lemma ttest_finite (h : TJetAt .base w a u x) (n : ℕ) :
    Ev (ttest n w (loss*a) u x) :=
  (h.cd n).and ((test_finite h.base n).and (by
    simpa only [mul_left_comm] using test_finite h.tan n))

private lemma ttest_limit {n : Hy ℕ} (hn : Near atTop n) (h : Ev (ttest n w a u x)) :
    TJetAt .base w a u x := by
  unfold ttest at h
  refine ⟨fun k => ?_, test_limit hn h.right.left, test_limit hn h.right.right⟩
  filter_upwards [h.left, near_atTop.mp hn k] with i c e using c.of_le (by exact_mod_cast e)

end

variable {R : Row I}

private def check (R : Row I) : Hy (ℕ → Prop) :=
  fun n =>
    let f := march R.run K R.b n
    ∀ x ∈ R.D,
      ttest n (R.weight (x 0)) (blur * R.gain (x 0)) (f.amp - R.leading) x ∧
      ttest n (R.weight (x 0)) (error n * R.gain (x 0)) f.defect x ∧
      Teq (fun s => op R.run K f.amp s x) (fun s => f.defect s x)

private lemma check_finite [RetAPI] (g : R.Good) (n : ℕ) : Ev (check R n) := by
  have h := g.finite n
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  simp only [blur, error, mul_assoc]
  exact (ttest_finite (h.diff x hx) n).and ((ttest_finite (h.defect x hx) n).and (h.eqn x hx))

/-- A sufficient marching order. -/
def Ready (R : Row I) (n : Hy ℕ) : Prop :=
  R.Accuracy blur (error n) (R.wave n)

private lemma check_limit {n : Hy ℕ} (hn : Near atTop n) (h : Ev (check R n)) : R.Ready n := by
  have e {x : Hy Z} (hx : Ev (x ∈ R.D)) := ev_imp.mp (ev_forall.mp h x) hx
  exact ⟨fun _ hx => ttest_limit hn (e hx).left, fun _ hx => ttest_limit hn (e hx).right.left,
    fun _ hx => (e hx).right.right⟩

/-- For any finite family of rows, a common sufficient marching order. -/
theorem ready [RetAPI] {ι : Type*} [Finite ι] (r : ι → Row I) (h : ∀ i, (r i).Good) :
    ∃ n : Hy ℕ, Near atTop n ∧ ∀ i, (r i).Ready n := by
  obtain ⟨n, hn, g⟩ := overspill (fun n => ∀ i, (r i).check n)
    (fun n => eventually_all.mpr fun i => check_finite (h i) n)
  exact ⟨n, hn, fun i => check_limit hn (eventually_all.mp g i)⟩

/-! ## Leading comparison with the indicial lift -/

end Row

section

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : Budget} {w a b : Hy ℝ} {x : Hy X} {f : Hy (ℝ → X → E)} {g : Hy (ℝ → E → F)}

/-- Sliding by a small tangent. -/
lemma slide (hf : TJetAt B w 1 (fun s y => f s y - f 0 x) x)
    (hg : TJetAt B w a g (f 0 x))
    (hs : TJetAt B w b (fun s y => f s y - f 0 y) x) :
    TJetAt B w (a*b) (fun s y => g s (f s y) - g s (f 0 y)) x := by
  have cd := (hg.comp_centered (f := f) hf).sub (hg.comp_centered
    (f := fun _ => f 0) (.stationary hf.base))
  have v := (hg.base.fderiv.comp_centered (f := f 0) hf.base).clm_apply hs.tan
  refine TJetAt.of_hasDeriv cd.cd ?_ (v.mono (by ugrow [])) ?_
  · simp only [sub_self]; exact .zero
  have c : Ev (ContinuousAt (f 0) x) := by
    filter_upwards [hf.base.oneDiff] with i h
    simpa using (h.continuousAt.add_const (f 0 x))
  filter_upwards [c, hs.ediff, hg.ediff] with i c d dg
  filter_upwards [d, c.eventually dg] with y h d
  have u := hasDerivAt_delta h
  have u' := u.add_const (f 0 y)
  simp only [sub_add_cancel] at u'
  have v := (delta_apply (v := fun s => f s y) d u'.differentiableAt).sub
    (hasDerivAt_delta d)
  rw [add_sub_cancel_left, u'.deriv] at v
  exact v

end

def sendV (A : Matrix I (Fin 2) ℝ) (v : Fin 2 → ℂ) :=
  mkV (A *ᵥ reV v) (A *ᵥ imV v)

namespace Row

def chief (R : Row I) : Hy (Family I) :=
  fun s x => sendV (R.run.J s (x 0)) (R.b s (sp x))

namespace Good

variable {R : Row I} [RetAPI] (g : R.Good) {x : Hy Z}

include g

lemma label_sub (hx : Ev (x ∈ R.D)) :
    TJetAt .base (R.weight (x 0)) 1
      (fun s y => R.run.label s y - R.run.label 0 x) x := by
  simp only [TailRun.label_zero]
  exact (g.run.label_sub hx).mono_w (R.vle _)

private lemma lead_diffR (hx : Ev (x ∈ R.D)) {b : Hy (ℝ → Y → Fin 2 → ℝ)}
    (hb : TJetAt .base (R.weight (x 0)) 1 b (sp x)) :
    TJetAt .base (R.weight (x 0)) (R.gain (x 0))
      (fun s y => R.run.wave b s y - R.run.J s (y 0) *ᵥ b s (sp y)) x := by
  have s : TJetAt .base (R.weight (x 0)) (R.run.η (x 0))
      (fun t y => R.run.label t y - R.run.label 0 y) x := by
    simp only [TailRun.label, TailRun.shift_zero, add_zero, add_sub_cancel_left]
    exact (g.run.jet_shift hx).mono_w (R.vle _)
  simp only [← TailRun.label_zero (r := R.run)] at hb
  have d := slide (f := R.run.label) (g.label_sub hx) hb s
  have l := (g.run.L_sub hx).mono_w (R.vle _)
  have j := (g.run.jet_J_time hx).mono_w (R.vle _)
  have p := hb.comp_centered (f := R.run.label) (g.label_sub hx)
  unfold gain
  refine (((l.mulVec p).mono (by ugrow [])).add ((j.mulVec d).mono (by ugrow []))).cong ?_
  exact .of_forall fun _ _ => by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, TailRun.label_zero, TailRun.wave]
    abel

lemma leading_diff : R.Jet R.gain (R.leading - R.chief) :=
  fun _ hx => jet_pair
    (g.lead_diffR hx (jet_re (g.seed _ hx)))
    (g.lead_diffR hx (jet_im (g.seed _ hx)))

end Good

end Row

/-! ## Restoring the oscillation -/

lemma jet_tone (a : Hy ℝ) : AllJetAt poly 1 Focus.tone a :=
  fun n => (Focus.tone_jet poly n a).mono ((Budget.PowClosed.const n) K_poly)

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {w a : Hy ℝ}
  {φ : Hy (ℝ → X → ℝ)} {u : Hy (ℝ → X → I → ℂ)} {x : Hy X}

omit [DecidableEq I] in
lemma jet_modulate (h : TJetAt poly w 1 φ x) (hu : TJetAt poly w a u x) :
    TJetAt poly w a (fun s => Focus.modulate (φ s) (u s)) x :=
  ((h.comp_left (.stationary (jet_tone _))).bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    hu).mono (by ugrow [])

lemma jet_tone_slide (h : TJetAt poly w 1 φ x)
    (hs : TJetAt poly w a (fun s y => φ s y - φ 0 y) x) :
    TJetAt poly w a (fun s y => Focus.tone (φ s y) - Focus.tone (φ 0 y)) x := by
  have c : ‖φ 0 x‖ ≲[poly] 1 := h.base.val
  exact (slide (f := φ) (h.sub (.const c)) (.stationary (jet_tone _)) hs).mono (by ugrow [])

end

omit [DecidableEq I] in
lemma teq_restore [UIdx] {x : Z} {u f : Family I}
    (hu : Twice u x)
    (hp : ContDiffAt ℝ 2 (uncurry r.phase) (0,x))
    (he : Teq (fun s => symb (r.l s x).a (r.ξ s x).1) (fun _ => 0))
    (hf : Teq (fun s => op r K u s x) (fun s => f s x)) :
    Teq (fun s => emit (r.l s) (Focus.modulate (r.phase s) (u s)) x)
      (fun s => Focus.modulate (r.phase s) (f s) x) := by
  have u' := (hasDerivAt_delta (hu.differentiableAt (by decide))).differentiableAt
  have p' := (hasDerivAt_delta (hp.differentiableAt (by decide))).differentiableAt
  have t := Teq.refl ((Focus.tone_deriv _).differentiableAt.comp _ p')
  have h := hf.sub (teq_scale (Focus.iK ^ 2) (he.smul (Teq.refl u')))
  simp only [zero_smul, smul_zero, sub_zero] at h
  refine (t.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) h).congr_left ?_
  filter_upwards [eventually_slice' hu,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hp.eventually (by decide))]
    with s hu hp
  rw [op, mul_comm Complex.I]
  exact Focus.resid_modulate
    (hp.comp (f := fun x => (s,x)) _ (contDiffAt_const.prodMk contDiffAt_id)) hu _

omit [DecidableEq I] in
lemma jet_box {B : Budget} {x : Hy Z} {w a : Hy ℝ} {u : Hy (Family I)}
    (hl : TJetAt B w 1 r.l x)
    (hu : TJetAt B w a u x) :
    TJetAt B w a (box r u) x :=
  jet_box_pair (jet_twice hu)
    ((hl.resid (jet_re hu).j2).mono (by ugrow []))
    ((hl.resid (jet_im hu).j2).mono (by ugrow []))

namespace Row

variable (R : Row I) (n : Hy ℕ)

def amp : Hy (Family I) := (R.wave n).amp

def signal : Hy (Family I) := fun s => Focus.modulate (R.run.phase s) (R.amp n s)

def head : Hy (Family I) := fun s => Focus.modulate R.run.φ (R.chief s)

structure Snapshot : Prop where
  good : R.Good
  near : Near atTop n
  ready : R.Ready n

theorem snapshot [RetAPI] {ι : Type*} [Finite ι] (r : ι → Row I) (h : ∀ i, (r i).Good) :
    ∃ n : Hy ℕ, Near atTop n ∧ ∀ i, (r i).Snapshot n := by
  obtain ⟨n,hn,g⟩ := ready r h
  exact ⟨n,hn,fun i => ⟨h i,hn,g i⟩⟩

lemma reuse {R R' : Row I} (h : R.run.Same R'.run) (e : Ev (R.b 0 = R'.b 0)) :
    Ev (R.amp n 0 = R'.amp n 0 ∧ R.signal n 0 = R'.signal n 0) := by
  filter_upwards [e] with i e
  have a : R.amp n 0 = R'.amp n 0 := (same h e K n).1
  exact ⟨a, by rw [signal, signal, TailRun.phase_zero, TailRun.phase_zero, h.φ, a]⟩

namespace Snapshot

variable {R n} (h : R.Snapshot n) {x : Hy Z}
include h

lemma diff (hx : Ev (x ∈ R.D)) :
    TJetAt .base (R.weight (x 0)) (blur * R.gain (x 0)) (R.amp n - R.leading) x :=
  h.ready.diff _ hx

variable [RetAPI]

lemma jet_amp (hx : Ev (x ∈ R.D)) :
    TJetAt .base (R.weight (x 0)) (R.run.M (x 0)) (R.amp n) x :=
  h.ready.amp h.good (by ugrow [blur_small]) _ hx

lemma amp_chief (hx : Ev (x ∈ R.D)) :
    TJetAt .base (R.weight (x 0)) (R.gain (x 0)) (R.amp n - R.chief) x := by
  have e := ((h.diff hx).mono (by ugrow [blur_small])).add (h.good.leading_diff _ hx)
  exact e.cong (.of_forall fun _ _ => (sub_add_sub_cancel ..).symm)

lemma support [UIdx] {x : Z} (hx : x ∈ R.D) (hq : Hush R.b (sp x)) :
    Hush (R.amp n) x ∧ Hush (R.signal n) x := by
  have e : Hush (R.amp n) x := hush h.good.run hx hq K n
  refine ⟨e, ?_⟩
  filter_upwards [e] with z hz
  exact (show Focus.tone _ • uncurry (R.amp n) z = 0 by rw [hz, Pi.zero_apply, smul_zero])

private lemma jet_phase (hx : Ev (x ∈ R.D)) :
    TJetAt poly (R.weight (x 0)) 1 R.run.phase x :=
  ((h.good.run.jet_phase hx).mono_w (R.vle _)).mono_budget (poly.base_le)

lemma jet_signal (hx : Ev (x ∈ R.D)) :
    TJetAt poly (R.weight (x 0)) (R.run.M (x 0)) (R.signal n) x :=
  jet_modulate (h.jet_phase hx) ((h.jet_amp hx).mono_budget poly.base_le)

lemma signal_head (hx : Ev (x ∈ R.D)) :
    TJetAt poly (R.weight (x 0)) (R.gain (x 0)) (R.signal n - R.head) x := by
  have s := jet_tone_slide (h.jet_phase hx) (a := R.run.η (x 0)) (by
    simp only [TailRun.phase_zero]
    exact ((h.good.run.phase_sub hx).mono_w (R.vle _)).mono_budget poly.base_le)
  have v := s.bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    ((h.jet_amp hx).mono_budget poly.base_le)
  refine (v.add (jet_modulate (.stationary (h.jet_phase hx).base)
    ((h.amp_chief hx).mono_budget poly.base_le))).cong (.of_forall fun s y => ?_)
  change _ = (_ - _ : ℂ) • (_ : I → ℂ) + (_ : ℂ) • (_ - _ : I → ℂ)
  rw [sub_smul, smul_sub, sub_add_sub_cancel, TailRun.phase_zero]
  rfl

private lemma teq_defect :
    Ev (∀ x ∈ R.D,
      Teq (fun s => box R.run (R.signal n) s x)
        (fun s => Focus.modulate (R.run.phase s) ((R.wave n).defect s) x)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [hx, jet_twice (h.jet_amp hx), (h.jet_phase hx).cd 2,
    h.ready.eqn x hx] with i hx hu hp hf using
      teq_restore hu hp (h.good.run.phase_eik hx) hf

lemma residual (hx : Ev (x ∈ R.D)) :
    TJetAt poly (R.weight (x 0)) (error n * R.gain (x 0))
      (box R.run (R.signal n)) x := by
  have u := (h.good.run.nice hx).coeff
  have b := jet_box ((u.mono_w (R.vle _)).mono_budget poly.base_le) (h.jet_signal hx)
  refine (jet_modulate (h.jet_phase hx) ((h.ready.defect _ hx).mono_budget poly.base_le)
    ).congr_teq b.cd ?_
  filter_upwards [hx,h.teq_defect] with i hx ht
  filter_upwards [h.good.run.openPast.isOpen.mem_nhds hx] with y hy using ht y hy

end Snapshot
end Row
end March

/-! ## Reading a tangent WKB family -/

namespace First

local notation "δ" => Wedge.delta

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Z → E} {x : Z}

lemma dpd (h : ContDiffAt ℝ 2 (uncurry f) (0,x)) (i : Fin 4) :
    HasDerivAt (fun s => pd i (f s) x) (pd i (δ f) x) 0 := by
  have d := hasDerivAt_delta ((cd_fderiv h (m := 1)
    (by decide)).differentiableAt one_ne_zero)
  rw [delta_fderiv h] at d
  exact ((ContinuousLinearMap.apply ℝ E _).hasFDerivAt).comp_hasDerivAt _ d

lemma dpd' (h : ContDiffAt ℝ 3 (uncurry f) (0,x)) (i j : Fin 4) :
    HasDerivAt (fun s => pd i (pd j (f s)) x) (pd i (pd j (δ f)) x) 0 := by
  have c : ContDiffAt ℝ 2 (uncurry fun s => pd j (f s)) (0,x) :=
    (cd_fderiv h (by decide)).clm_apply contDiffAt_const
  have e : δ (fun s => pd j (f s)) =ᶠ[𝓝 x] pd j (δ f) := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (h.eventually (by decide))] with y hy
    exact (dpd (hy.of_le (by decide)) j).deriv
  rw [← e.pd_eq]
  exact dpd c _

lemma dj2 (h : ContDiffAt ℝ 3 (uncurry f) (0,x)) :
    HasDerivAt (fun s => j2 (f s) x) (j2 (δ f) x) 0 :=
  ((hasDerivAt_delta (h.differentiableAt (by decide))).prodMk
    (hasDerivAt_pi.mpr (dpd (h.of_le (by decide))))).prodMk
      (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (dpd' h i))

end

section

def includeLC : LC I ℝ →L[ℝ] LC I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' _ _ := Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => Complex.ofReal_add ..)
      (Matrix.ext fun _ _ => Complex.ofReal_add ..))
    map_smul' _ _ := Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => map_smul Complex.ofRealCLM ..)
      (Matrix.ext fun _ _ => map_smul Complex.ofRealCLM ..))
  }

def liftResid : LC I ℝ →L[ℝ] Jet2 (I → ℂ) →L[ℝ] (I → ℂ) :=
  (LC.residL I ℂ).comp includeLC

lemma liftResid_apply (l : LC I ℝ) (j) : liftResid l j = l.toComplex.resid j := rfl

lemma demit {l : ℝ → Z → LC I ℝ} {dl : Z → LC I ℝ} {x : Z} {u : ℝ → Z → I → ℂ}
    (hl : HasDerivAt (fun s => l s x) (dl x) 0) (hu : ContDiffAt ℝ 3 (uncurry u) (0,x)) :
    HasDerivAt (fun s => emit (l s) (u s) x)
      (emit (l 0) (δ u) x + emit dl (u 0) x) 0 := by
  rw [add_comm]
  exact (liftResid.hasFDerivAt.comp_hasDerivAt _ hl).clm_apply (dj2 hu)

lemma delta_emit {l : ℝ → Z → LC I ℝ} {dl : Z → LC I ℝ} {x : Z} {u : ℝ → Z → I → ℂ}
    (hl : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => l s y) (dl y) 0)
    (hu : ContDiffAt ℝ 3 (uncurry u) (0,x)) :
    (δ (fun s => emit (l s) (u s))) =ᶠ[𝓝 x] emit (l 0) (δ u) + emit dl (u 0) := by
  filter_upwards [hl, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (hu.eventually (by decide))] with y hy c using (demit hy c).deriv

end

section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

lemma dmodulate [UIdx] {φ : ℝ → ℝ} {a : ℝ → E} {dφ : ℝ} {da : E}
    (hp : HasDerivAt φ dφ 0) (ha : HasDerivAt a da 0) :
    HasDerivAt (fun s => Focus.tone (φ s) • a s)
      (Focus.tone (φ 0) • (da + Focus.iK • dφ • a 0)) 0 := by
  have d := ((Focus.tone_deriv _).scomp _ hp).smul ha
  rw [smul_add, smul_smul, mul_comm, smul_comm _ dφ, ← smul_assoc]
  exact d

lemma demod_delta [UIdx] {φ : ℝ → X → ℝ} {a : ℝ → X → E} {x : X}
    (hp : DifferentiableAt ℝ (uncurry φ) (0,x))
    (ha : DifferentiableAt ℝ (uncurry a) (0,x)) :
    Focus.demod (φ 0) (δ (fun s => Focus.modulate (φ s) (a s))) x =
      δ a x + Focus.iK • δ φ x • a 0 x := by
  have d : δ (fun s => Focus.modulate (φ s) (a s)) x = _ :=
    (dmodulate (hasDerivAt_delta hp) (hasDerivAt_delta ha)).deriv
  rw [Focus.demod, d, smul_smul, Focus.untone_mul_tone, one_smul]

lemma jet_demod_delta {B : Budget} {φ : Hy (ℝ → X → ℝ)} {a : Hy (ℝ → X → E)}
    {w b : Hy ℝ} {x : Hy X} (hp : TJetAt B w 1 φ x) (ha : TJetAt B w b a x) :
    AllJetAt B (K * (w * b))
      (Focus.demod (φ 0) (δ (fun s => Focus.modulate (φ s) (a s)))) x := by
  have k : 1 ≲[B] K := .of_le (.of_forall zero_le_one) (.of_forall Focus.one_le_K)
  have c : ‖Focus.iK‖ ≲[B] K := by
    simp [Focus.iK]; ugrow []
  have e := AllJetAt.bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    (.const c) (hp.tan.smul ha.base)
  simp only [mul_one] at e
  refine ((ha.tan.mono (by ugrow [k])).add e).congr ?_
  filter_upwards [hp.ediff, ha.ediff] with i p q
  filter_upwards [p,q] with y h g using demod_delta h g

end

end First

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves
