module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Access
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Scale
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage

open Filter Symp Transmit
open scoped ContDiff Topology

section

variable {a b : Mode} {n N : ℕ} [NeZero n] [NeZero N]

/-! ## Transfer on compacts -/

namespace Setup

variable (X : Setup a n b N)

/-- Lifted gate chart. -/
def lift (C : Chart) (m) := C.trans (X.chart 0 m)

/-- Read a large square via a scaled chart, using arrival momenta
of the target system. -/
def read (rev m i s W) :=
  square s W ∘ X.D.arrive rev i ∘ (X.chart i m).symm

/-- Access in the old system to a given window in scaled coordinates. -/
def Awake (R : Request) (C : Chart) (rev m i s W) :=
  R.Live (X.lift C m) rev ((X.old m).lap rev) 0 hitTol (X.read rev m i s W)

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
variable {R : Request} {C : Chart} {B : Bands N} (hs : Success R X.D B C)
include h hs

/-- Transfer the return. -/
theorem returns : ∀ᶠ m in atTop, R.Returns (X.lift C m) (X.old m) := by
  obtain ⟨j, hj, hc⟩ := h.trips false N
  rw [sign_n, ← Dyn.full] at hc
  simp only [trip_def, Dyn.lap_false] at hc
  exact GateTest.Return.transfer hs.returns
    ((h.chart 0).mono fun _ hm => ⟨_, mul_pos (h.r_pos _) (h.unit_pos _), hm⟩)
    (hj.mono fun _ hm => (NeZero.pos N).trans_le hm)
    (fun x _ => (hc x).of_le le_top)

/-- Transfer access at the seed, uniformly over its scale band. -/
theorem seed (rev) :
    ∀ᶠ m in atTop, ∀ W ∈ B.span 0, X.Awake R C rev m (B.seed rev) (-1) W := by
  refine eventually_all_compact (B.compact _) fun W hW => ?_
  obtain ⟨k, hk, hh⟩ := hs.seed rev W hW
  obtain ⟨j, _, hc⟩ := h.trips rev k
  rw [hk] at hc
  have ha := hh.square_eventually hs.returns.contDiff
    (hs.light.toLarge.span_pos hW)
    (f := fun m => X.D.arrive rev (B.seed rev) ∘ X.trip rev m 0 (B.seed rev) (j m))
    (fun x => (hc x).post (fixed_cConv (X.D.arrive_isChart rev _).analytic _))
  simp only [trip_def] at ha
  exact ha.mono fun w hw => ⟨j w.1, Nat.zero_le _, (hw : _)⟩

end Setup.Sound

/-! ## Strict inequalities for growth -/

theorem coord_le (x : Q) (i : Fin 2) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

theorem norm2 (x : Q) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem sup_est {x : Q} {c : ℝ} (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 2*c := by
  est [norm2 x, h 0, h 1]

theorem diag_norm (s : ℝ) : ‖diag s‖ ≤ 2*|s| := sup_est fun _ => le_rfl

theorem swapL_norm (x : Q) : ‖swapL x‖ = ‖x‖ := by
  have h : ‖swapL x‖ ^ 2 = ‖x‖ ^ 2 :=
    (norm2 _).trans ((add_comm _ _).trans (norm2 _).symm)
  est [h]

theorem sqs_deriv_bound (x u : Q) : ‖fderiv ℝ sqs x u‖ ≤ 4*‖x‖*‖u‖ := by
  rw [show 4*‖x‖*‖u‖ = 2*(2*‖x‖*‖u‖) by vector]
  refine sup_est fun i => ?_
  rw [fderiv_sqs]
  est [coord_le x i, coord_le u i]

def around (s : ℝ) (x : Q) := diag s + x

theorem sqs_around {s : ℝ} (hs : |s| = 1) (x : Q) :
    sqs (around s x) = diag 1 + (2*s) • x + sqs x := by
  refine PiLp.ext fun i => ?_
  change (s + x i)^2 = 1 + 2*s*x i + (x i)^2
  est [hs]

theorem fst_le (z : P4) : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
theorem snd_le (z : P4) : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _

/-- Template for limiting input momentum tests. -/
def testIn (s c b : ℝ) (e : Q) (z : P4) :=
  (2*s) • z.1 + (sqs z.1 + c • (z.1 - swapL z.1) + b • z.2 + e)

variable {ι : Type} {l : Filter ι}

theorem passing_in {p : ι → P4 → Q} {s c b : ℝ} {e : Q}
    (hs : |s| = 1) (hc : |c| ≤ 0.000001) (hb : |b| ≤ 1) (he : ‖e‖ ≤ 0.0001)
    (h : ∀ z ∈ window, CConv ω l z p (testIn s c b e)) :
    ∀ᶠ k in l, Incoming (p k) := by
  let A : Q →L[ℝ] Q := (s/2) • 1
  have a (x) : A x = (s/2) • x := rfl
  refine eventually_incoming A ?_ ?_ (fun z hz => (h z hz).of_le le_top) ?_ ?_
  · intro x y hxy
    rw [a, a] at hxy
    have hne : s ≠ 0 := by est [hs]
    vector [hxy, hne]
  · refine A.opNorm_le_bound (by est) (fun x => ?_)
    rw [a]; est [hs]
  · have hz : sqs 0 = 0 := PiLp.ext fun _ => zero_pow (by decide)
    simp only [testIn, Prod.fst_zero, Prod.snd_zero, hz, map_zero, sub_self, smul_zero,
      zero_add, a]
    est [he, hs]
  · intro x hx
    have hs' : s^2 = 1 := by est [hs]
    rw [show (fun z => A (testIn s c b e z) - z.1) =
      (fun z => (s/2) • (sqs z.1 + c • (z.1 - swapL z.1) + b • z.2 + e)) from
        funext fun z => by rw [a, testIn]; vector [hs']]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := 0.8) (by est)
      fun z => ?_) (by est)
    fd [diff_sqs]
    have ha : ‖(fderiv ℝ sqs x.1) z.1‖ ≤ 0.05 * ‖z‖ := by
      est [sqs_deriv_bound x.1 z.1, fst_le z, (fst_le x).trans (norm_le_window hx)]
    have hc' : ‖c • (z.1 - swapL z.1)‖ ≤ 0.05 * ‖z‖ := by
      est [hc, fst_le z, swapL_norm z.1]
    rw [norm_smul, Real.norm_eq_abs, abs_div, hs, abs_of_pos (by est : (0:ℝ) < 2)]
    est [ha, hc', hb, snd_le z]

theorem passing_out {p : ι → P4 → Q} {s a : ℝ}
    (hs : |s| = 1) (ha : |a| ≤ 0.00000001)
    (h : ∀ z ∈ window, CConv ω l z p (fun z => a • around s z.1)) :
    ∀ᶠ k in l, Small 1 window (hitTol / 2) (p k) := by
  refine Small.eventually ?_ compact_window (fun z hz => (h z hz).of_le le_top)
  refine small_of_bound (δ := 0.0000001) (by unfold hitTol; est) fun z hz => ?_
  refine cBound_one ((h z hz).contDiffAt.of_le le_top) ?_ ?_
  · simp only [around]
    est [ha, (fst_le z).trans (norm_le_window hz), diag_norm s, hs]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by est) fun x => ?_
    unfold around
    fd
    est [ha, fst_le x]

/-! ## Arrival momenta at large squares -/

theorem square_inj (s : ℝ) {W : ℝ} (hw : W ≠ 0) :
    Function.Injective (square s W) := by
  intro x y h
  unfold square at h
  vector [h, hw]

namespace Setup

variable (X : Setup a n b N)

/-- At first endpoint, normalized arrival momentum. -/
def plus (rev i m W V) (z : P4) :=
  X.normalized rev i m W V z + X.half i W⁻¹ z.1

/-- As above, but arrival gauge of the opposite time direction.
Thus use this one at the *second* endpoint (with arguments flipped). -/
def minus (rev i m W V) (z : P4) :=
  -X.normalized rev i m W V z + X.half i W⁻¹ z.1

/-- Corresponding point in old phase space. -/
def point (rev i m) (W V : ℝ) (z : P4) :=
  X.chart i m (W • z.1, side rev (X.ask rev i m (W • z.1) (V • z.2)))

theorem read_inj (rev m i s) {W : ℝ} (hw : W ≠ 0) :
    Function.Injective (X.read rev m i s W) :=
  (square_inj s hw).comp ((X.D.arrive rev i).injective.comp (X.chart i m).symm.injective)

theorem half_conv (i) {f : ι → ℝ} {u : ℝ} (hf : Tendsto f l (𝓝 u)) (z : P4) :
    CConv ω l z (fun k z => X.half i (f k) z.1) (fun z => X.half i u z.1) := by
  have c : ContDiff ℝ ω (fun z : ℝ × Q => X.half i z.1 z.2) := by
    unfold half
    have cs : ContDiff ℝ ω sqs :=
      contDiff_iff_contDiffAt.mpr fun _ => cdQ_sqs contDiffAt_id
    simp only [← swapL_apply]
    cd [cs]
  exact ((cConv_const hf).prodMk cConv_id.fst).post (fixed_cConv c _)

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

theorem read_chart (rev m i s) {W : ℝ} (hw : W ≠ 0) (x p) :
    X.read rev m i s W (X.chart i m (W • around s x, p)) =
      (x, (W ^ 2)⁻¹ • side rev p + X.half i W⁻¹ (around s x)) := by
  rw [read, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Dyn.arrive_apply, square]
  simp only [inv_smul_smul₀ hw, smul_add, h.half_dilate _ hw]
  simp only [around, add_sub_cancel_left]

theorem read_plus (rev m i s) {W : ℝ} (hw : W ≠ 0) (V x y) :
    X.read rev m i s W (X.point rev i m W V (around s x, y)) =
      (x, X.plus rev i m W V (around s x, y)) := by
  unfold point
  rw [h.read_chart _ _ _ _ hw, side_side]
  rfl

theorem read_minus (rev m i s) {W : ℝ} (hw : W ≠ 0) (V x y) :
    X.read rev m i s W (X.point (!rev) i m W V (around s x, y)) =
      (x, X.minus (!rev) i m W V (around s x, y)) := by
  have e (p : Q) : side rev (side (!rev) p) = -p := by cases rev <;> rfl
  rw [point, h.read_chart _ _ _ _ hw, e, smul_neg]
  rfl

end Sound

/-! ## The inductive step of growth -/

def shift (s t : ℝ) (z : P4) := (around s z.1, around (-sgn t) z.2)

theorem shift_conv (s t : ℝ) (z : P4) :
    CConv ω l z (fun _ => shift s t) (shift s t) :=
  fixed_cConv (by unfold shift around; cd) z

/-- Limits along which we want a single ascent step. -/
structure Rise (rev : Bool) (i : ZMod N) (s : ℝ) (l : Filter ι) (m : ι → ℕ)
    (W V : ι → ℝ) (u : ℝ) : Prop where
  hs : |s| = 1
  pos (k) : 0 < W k
  le (k) : W k ≤ V k
  balance (k) : W k ^ 2 = |X.toll rev i| * V k
  tends : Tendsto m l atTop
  rv : Tendsto (fun k => X.r (m k) * V k) l (𝓝 0)
  inv : Tendsto (fun k => (W k)⁻¹) l (𝓝 u)
  small : Bands.SmallCoeff X.D rev i u

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
variable {R : Request} {C : Chart} {B : Bands N}
include h

section
variable {rev : Bool} {i : ZMod N} {s : ℝ} {m : ι → ℕ} {W V : ι → ℝ} {u : ℝ}
  (g : X.Rise rev i s l m W V u)
include g
local notation "t" => X.toll rev i

theorem forward_scales : X.Scales l m W V u |t|⁻¹ 0 := by
  refine ⟨g.pos, g.tends, ?_, g.rv, g.inv, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g.rv
      (fun k => (mul_pos (h.r_pos _) (g.pos k)).le)
      (fun k => mul_le_mul_of_nonneg_left (g.le k) (h.r_pos _).le)
  · exact tendsto_const_nhds.congr fun k => by vector [g.balance k, g.pos k]

theorem backward_scales : X.Scales l m V W (|t| * u^2) (t^2 * u^3) 0 := by
  refine ⟨fun k => (g.pos k).trans_le (g.le k), g.tends, g.rv, (h.forward_scales g).rw, ?_, ?_⟩
  · exact ((g.inv.pow 2).const_mul _).congr fun k => by vector [g.balance k, g.pos k]
  · rw [← sq_abs t]
    exact ((g.inv.pow 3).const_mul _).congr fun k => by vector [g.balance k, g.pos k]

theorem in_test :
    ∀ᶠ k in l, Incoming (fun z => X.plus rev i (m k) (W k) (V k) (shift s t z)) := by
  have hb := abs_sgn (h.toll_ne rev i)
  let e := diag (u^2 * X.D.A i)
  have he : ‖-e‖ ≤ 0.0001 := by unfold e; est [diag_norm (u^2 * X.D.A i), g.small.A]
  refine passing_in g.hs g.small.c hb.le he fun z _ => ?_
  have c := (shift_conv s t z).post ((h.scaled (h.forward_scales g) rev i _).add
    (X.half_conv i g.inv _))
  refine c.congr (.of_forall fun _ => rfl) (.of_forall fun _ => ?_)
  have cancel : sgn t • diag (-sgn t) = -diag 1 := by
    rw [smul_diag, show sgn t * -sgn t = -1 by est [hb]]
    exact ext₂ rfl rfl
  have wt : |t|⁻¹ * t = sgn t := (div_eq_inv_mul ..).symm
  simp only [shift, half, sqs_around g.hs, wt, testIn, swapL_apply, smul_diag, e]
  simp only [around, swap_add, swap_diag]
  vector [cancel]

theorem out_test :
    ∀ᶠ k in l, Small 1 window (hitTol / 2)
      (fun z => X.minus (!rev) (across rev i) (m k) (V k) (W k) (shift s t z).swap) := by
  have ht : |u * t| ≤ 0.000001 := g.small.t
  have ha : abs (-((u * t)^3)) ≤ 0.00000001 := by est [ht]
  refine passing_out g.hs ha fun z _ => ?_
  have sc := h.backward_scales g
  have j := shift_conv (l := l) s t z
  refine ((j.snd.prodMk j.fst).post ((h.scaled sc (!rev) (across rev i) _).neg.add
    (X.half_conv (across rev i) sc.inv _))).congr (.of_forall fun _ => rfl) ?_
  refine .of_forall fun _ => ?_
  simp only [shift, toll_across]
  vector

theorem rise_traj :
    ∀ᶠ k in l, ∀ᶠ z in 𝓝ˢ window,
      ((X.old (m k)).lap rev)^[X.len rev i (m k)]
          (X.point rev i (m k) (W k) (V k) (shift s t z)) =
        X.point (!rev) (across rev i) (m k) (V k) (W k) (shift s t z).swap := by
  suffices ∀ᶠ w in l ×ˢ 𝓝ˢ window,
      X.Spans rev i (m w.1) (W w.1 • (shift s t w.2).1) (V w.1 • (shift s t w.2).2)
    from this.curry
  exact compact_window.mem_prod_nhdsSet_of_forall fun z _ =>
    (shift_conv s t z).tendsto_nhds.eventually
      (h.scaled_spans (h.forward_scales g) rev i _)

/-- Step through one band transition. -/
theorem rise :
    ∀ᶠ k in l, X.Awake R C rev (m k) i s (W k) →
      X.Awake R C rev (m k) (across rev i) (-sgn t) (V k) := by
  filter_upwards [h.in_test g, h.out_test g, h.rise_traj g] with k hp hq he hk
  have hw := (g.pos k).ne'
  have hv := ((g.pos k).trans_le (g.le k)).ne'
  refine Request.Live.step hk ⟨X.read_inj _ _ _ _ hw, _, Nat.zero_le (X.len rev i (m k)),
    _, _, hp, hq, he.mono fun z hz => ?_⟩
  refine ⟨X.point _ _ _ _ _ (shift s t z),
    h.read_plus _ _ _ s hw _ z.1 _, ?_⟩
  rw [hz]
  exact h.read_minus _ _ _ (-sgn t) hv _ z.2 _

end

theorem climb (rev) : Bands.Climb X.S.r X.D rev (X.Awake R C rev) :=
  fun _ _ hs _ _ _ _ hw hl hb hm hv hi hc => h.rise ⟨hs, hw, hl, hb, hm, hv, hi, hc⟩

/-- Access through the growing squares, along the schedule. -/
theorem growth (hs : Success R X.D B C) (rev) {m} (hm : B.Scheduled X.S.r m) {L} (hL : 0 < L) :
    ∀ᶠ k in atTop, X.Awake R C rev (m k) (B.seed rev)
      (X.D.mark rev (B.seed rev)) (L / X.S.r ^ m k) :=
  Bands.propagate hs.light h.admissible.good h.rho_pos h.rho_lt hm
    (h.seed hs rev) (h.climb rev) hL

end Setup.Sound

namespace Setup

variable (X : Setup a n b N)

/-! ## One more saddle passage -/

def tail (rev : Bool) (A H : Station (Par n) Q) (m : ℕ) (z : P4) : P4 :=
  if rev then (Transmit.link X.S H A m (X.params m) z.swap).swap
  else Transmit.link X.S A H m (X.params m) z

def v0 (A : Station (Par n) Q) := A.v X.S.p0

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

section
variable {A H : Station (Par n) Q} {x y : Q}
  (ha : Branch X.S false A x) (hh : Branch X.S true H y)
include ha hh

theorem tail_fwd :
    CConv ω atTop (x, y) (X.tail false A H) (fun z => (X.v0 A z.1, X.v0 H z.2)) :=
  (((cConv_const h.params).prodMk cConv_id).post (h.transmit.single ha hh).conv : _)

theorem traj_fwd :
    ∀ᶠ w in atTop ×ˢ 𝓝 (x, y), (X.old w.1).full^[w.1]
      (A.g (X.params w.1) (w.2.1, (X.tail false A H w.1 w.2).1)) =
        H.g (X.params w.1) (w.2.2, (X.tail false A H w.1 w.2).2) := by
  have e := (tendsto_fst.prodMk ((h.params.comp tendsto_fst).prodMk_nhds
    tendsto_snd)).eventually (h.transmit.single ha hh).gen
  simp only [passage, h.contact.f_eq] at e
  exact e.mono fun _ hg => (H.g _).symm_apply_eq.mp hg.spans

end

theorem tail_conv {A H : Station (Par n) Q} {x y : Q} {rev}
    (ha : Branch X.S rev A x) (hh : Branch X.S (!rev) H y) :
    CConv ω atTop (x, y) (X.tail rev A H) (fun z => (X.v0 A z.1, X.v0 H z.2)) := by
  cases rev
  · exact h.tail_fwd ha hh
  · have c := ((cConv_id (x := (x, y))).snd.prodMk cConv_id.fst).post (h.tail_fwd hh ha)
    exact c.snd.prodMk c.fst

theorem tail_traj {A H : Station (Par n) Q} {x y : Q} {rev}
    (ha : Branch X.S rev A x) (hh : Branch X.S (!rev) H y) :
    ∀ᶠ w in atTop ×ˢ 𝓝 (x, y), ((X.old w.1).lap rev)^[w.1]
      (A.g (X.params w.1) (w.2.1, (X.tail rev A H w.1 w.2).1)) =
        H.g (X.params w.1) (w.2.2, (X.tail rev A H w.1 w.2).2) := by
  cases rev
  · exact h.traj_fwd ha hh
  · have t : Tendsto (Prod.map id Prod.swap) ((atTop : Filter ℕ) ×ˢ 𝓝 (x, y))
        (atTop ×ˢ 𝓝 (y, x)) := tendsto_id.prodMap continuous_swap.continuousAt
    exact (t.eventually (h.traj_fwd hh ha)).mono fun _ hw => (lap_back hw : _)

end Sound

/-! ## Choosing the crossing -/

def aimDir (rev i) := diag (-sgn (X.toll rev i))

def mark (rev i) (d : ℝ) := X.q + d • X.aimDir rev i

def error (rev i d) :=
  diag 1 + |X.toll rev i|⁻¹ • X.responseLim rev i (X.q, X.mark rev i d) (X.aimDir rev i)

/-- Limiting momentum mismatch where we join the growth link and
final passage. -/
def miss (rev i A x) :=
  side rev (X.v0 A x) + X.headLim (!rev) (across rev i) X.S.p0 x

/-- A transverse crossing close enough to a contact to apply
the variant scaling formula with small error. -/
structure Crossing (rev : Bool) (i : ZMod N) (d : ℝ) (A : Station (Par n) Q) : Prop where
  pos : 0 < d
  patch : X.Patch rev i (X.mark rev i d)
  small : ‖X.error rev i d‖ ≤ 0.0001
  chart : A.g = X.enter (across rev i)
  branch : Branch X.S rev A (X.mark rev i d)
  zero : X.miss rev i A (X.mark rev i d) = 0
  inv : (fderiv ℝ (X.miss rev i A) (X.mark rev i d)).IsInvertible

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

theorem error_good (rev i) :
    ∀ᶠ d in 𝓝 (0:ℝ), X.Patch rev i (X.mark rev i d) ∧ ‖X.error rev i d‖ ≤ 0.0001 := by
  have ht : Tendsto (X.mark rev i) (𝓝 0) (𝓝 X.q) := by
    have c : ContDiff ℝ ω (X.mark rev i) := by unfold mark; cd
    simpa only [mark, zero_smul, add_zero] using c.continuous.tendsto 0
  have hz : diag 1 + |X.toll rev i|⁻¹ • X.responseLim rev i (X.q, X.q) (X.aimDir rev i) = 0 := by
    rw [h.response_center, smul_apply, one_apply_eq_self, smul_smul,
      ← div_eq_inv_mul, ← sgn, aimDir, smul_diag]
    refine PiLp.ext fun j => ?_
    change 1 + _ * -sgn (X.toll rev i) = 0
    est [abs_sgn (h.toll_ne rev i)]
  have he : Tendsto (X.error rev i) (𝓝 0) (𝓝 0) := by
    rw [← hz]
    have c := ((h.patch rev i).resp.clm (.apply ℝ Q (X.aimDir rev i))).contDiffAt
    exact tendsto_const_nhds.add (tendsto_const_nhds.smul
      (c.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds ht)))
  exact (ht.eventually (h.patches rev i)).and
    (he.norm.eventually (ge_mem_nhds (by rw [norm_zero]; est)))

theorem crossing (rev i) : ∃ d A, X.Crossing rev i d A := by
  have hs : -sgn (X.toll rev i) ≠ 0 := by est [abs_sgn (h.toll_ne rev i)]
  have c : ∃ᶠ d in 𝓝[>] (0:ℝ), X.Crosses (across rev i) (!rev) (X.mark rev i d) := by
    simp only [mark, aimDir, smul_diag]
    exact h.contact.crossings _ _ hs
  obtain ⟨d, ⟨C, ht, hq, st⟩, hd, hp, he⟩ :=
    (c.and_eventually (eventually_mem_nhdsWithin.and
      ((h.error_good rev i).filter_mono nhdsWithin_le_nhds))).exists
  let A := if rev then C.un else C.st
  have miss_eq : X.miss rev i A = C.gap X.S.p0 := by
    funext x
    change _ + side (!rev) (X.v0 (X.station (across rev i) (!rev)) x) = _
    rw [← st]
    unfold A
    cases rev
    · exact (sub_eq_add_neg ..).symm
    · exact (add_comm _ _).trans (sub_eq_add_neg ..).symm
  refine ⟨d, A, hd, hp, he, ?_, ?_, ?_, ?_⟩
  · unfold A
    cases rev <;> exact congrArg Station.g st
  · rw [← hq]
    unfold A
    cases rev
    · exact ht.stable
    · exact ht.unstable
  · rw [miss_eq, ← hq]; exact ht.zero
  · rw [miss_eq, ← hq]; exact ht.invertible

end Sound

/-! ## Joining the links -/

/-- Data for joining two links to terminate growth high in the
old system. `i` is the input site, `s` the sign used for growth
there. From here go to a crossing near the next contact, at
distance proportional to `d`, then take the saddle passage
from station `A` at the crossing to station `H` high. -/
structure Landing where
  rev : Bool
  i : ZMod N
  s : ℝ
  d : ℝ
  A : Station (Par n) Q
  H : Station (Par n) Q
  sign : |s| = 1
  cross : X.Crossing rev i d A
  high : H.g = fun _ => Equiv.refl _

namespace Landing

variable {X : Setup a n b N} (L : X.Landing)

local notation "t" => X.toll L.rev L.i
local notation "j" => across L.rev L.i
local notation "foot" => X.mark L.rev L.i L.d

def scale := Real.sqrt (|t| * L.d)
def W (m : ℕ) := L.scale / X.S.r ^ m
def V (m : ℕ) := L.d / X.r m
def start (m : ℕ) (x : Q) := X.pos L.i m (L.W m • around L.s x)
def lastEdge (m : ℕ) := X.tail L.rev L.A L.H m

/-- Equation matching the two momentum requirements at the crossing. -/
def mismatch (m : ℕ) (z : P4) (x : Q) :=
  side L.rev (L.lastEdge m (x, z.2)).1 + X.raw (!L.rev) j m x (L.start m z.1)

/-- Position at the crossing (raw units), selected as root. -/
irreducible_def via (m : ℕ) (z : P4) := rootNear (L.mismatch m z) foot

/-- Position normalized at scale V. -/
def direction (m : ℕ) (z : P4) := L.d⁻¹ • (L.via m z - X.basePt j m)

/-- Momentum at input, read in scaled arrival coordinates. -/
def req (m : ℕ) (z : P4) :=
  X.plus L.rev L.i m (L.W m) (L.V m) (around L.s z.1, L.direction m z)

/-- Momentum at output, in old arrival coordinates. -/
def got (m : ℕ) (z : P4) :=
  ((X.old m).arrive L.rev 0 (z.2, (L.lastEdge m (L.via m z, z.2)).2)).2

def gotLim (y : Q) := ((a.dyn X.S.p0).arrive L.rev 0 (y, X.v0 L.H y)).2

def CanEnd (y : Q) : Prop := Branch X.S (!L.rev) L.H y

variable (h : X.Sound)
include h

theorem scale_pos : 0 < L.scale :=
  Real.sqrt_pos.mpr (mul_pos (abs_pos.mpr (h.toll_ne _ _)) L.cross.pos)

theorem scales :
    X.Scales atTop id L.W L.V 0 |t|⁻¹ L.d := by
  have a := L.scale_pos h
  have b : L.scale ^ 2 = |t| * L.d :=
    Real.sq_sqrt (mul_nonneg (abs_nonneg _) L.cross.pos.le)
  refine ⟨fun m => div_pos a (pow_pos h.rho_pos m), tendsto_id, ?_, ?_, ?_, ?_⟩
  · have c := h.rho_tends.const_mul L.scale
    rw [mul_zero] at c
    exact c.congr fun _ => by unfold id r W; vector
  · exact tendsto_const_nhds.congr fun _ => (mul_div_cancel₀ _ (h.r_pos _).ne').symm
  · simpa only [W, inv_div, zero_div] using h.rho_tends.div_const L.scale
  · exact tendsto_const_nhds.congr fun m => by
      unfold W V r
      vector [a, b, pow_pos h.rho_pos m]

theorem start_conv (x) :
    CConv ω atTop x L.start (fun _ => X.q) :=
  (((cConv_const (tendsto_const_nhds (x := diag L.s))).add cConv_id).post
    (h.pos_left (L.scales h) L.i (around L.s x)) : _)

theorem end_pos (m z) :
    X.pos j m (L.V m • L.direction m z) = L.via m z := by
  unfold pos direction V
  vector [h.r_pos m, L.cross.pos]

variable {z : P4} (hz : L.CanEnd z.2)
include hz

theorem solution :
    CConv ω atTop z L.via (fun _ => foot) ∧
      ∀ᶠ w in atTop ×ˢ 𝓝 z, L.mismatch w.1 w.2 (L.via w.1 w.2) = 0 := by
  have c : CConv ω atTop (z, foot)
      (fun m w => L.mismatch m w.1 w.2) (fun w => X.miss L.rev L.i L.A w.2) := by
    have cc := ((cConv_id (x := (z, foot))).snd.prodMk cConv_id.fst.snd).post
      (h.tail_conv L.cross.branch hz)
    have bb := ((cConv_id (x := (z, foot))).snd.prodMk
      (cConv_id.fst.fst.post (L.start_conv h z.1))).post L.cross.patch.back
    exact (cConv_side cc.fst L.rev).add bb
  have p := c.implicit_graph (q := fun _ => foot) le_top continuousAt_const
    (.of_forall fun _ => L.cross.zero) L.cross.inv
  rw [show L.via = _ from funext fun m => funext fun z => L.via_def m z]
  exact ⟨p.conv, p.solves⟩

theorem direction_conv :
    CConv ω atTop z L.direction (fun _ => X.aimDir L.rev L.i) := by
  have c := fixed_smul ((L.solution h hz).1.sub (cConv_const (h.basePt j))) L.d⁻¹
  unfold direction
  simpa only [mark, add_sub_cancel_left, inv_smul_smul₀ L.cross.pos.ne'] using c

theorem req_conv :
    CConv ω atTop z L.req (testIn L.s 0 0 (X.error L.rev L.i L.d)) := by
  let xy := (around L.s z.1, X.aimDir L.rev L.i)
  have c := (h.scaled_patch (L.scales h) L.rev L.i xy L.cross.patch).add
    (X.half_conv L.i (L.scales h).inv xy)
  have a : CConv ω (atTop : Filter ℕ) z (fun _ w => around L.s w.1) (fun w => around L.s w.1) :=
    fixed_cConv (by unfold around; cd) _
  refine ((a.prodMk (L.direction_conv h hz)).post c).congr (.of_forall fun _ => rfl) ?_
  exact .of_forall fun _ => by
    simp only [testIn, error, mark, half, sqs_around L.sign]
    vector

theorem got_conv : CConv ω atTop z L.got (fun z => L.gotLim z.2) := by
  have c := ((L.solution h hz).1.prodMk cConv_id.snd).post (h.tail_conv L.cross.branch hz)
  have d : Coeff a.dyn X.S.p0 := h.contact.p0_eq.symm ▸ a.coeff_base _
  have b (x : P4) : ContDiffAt ℝ ω (fun w => (a.dyn w.1).arrive L.rev 0 w.2)
      (X.S.p0, x) :=
    (d.comp (f := Prod.fst) contDiffAt_fst).arrive L.rev _ contDiffAt_snd
  exact (((cConv_const h.params).prodMk (cConv_id.snd.prodMk c.snd)).post
    (cConv_fixed ((b _).eventually (by simp)))).snd

theorem join :
    ∀ᶠ w in atTop ×ˢ 𝓝 z, ∃ x,
      X.read L.rev w.1 L.i L.s (L.W w.1) x = (w.2.1, L.req w.1 w.2) ∧
      (X.old w.1).arrive L.rev 0
        (((X.old w.1).lap L.rev)^[w.1 + X.len L.rev L.i w.1] x) =
          (w.2.2, L.got w.1 w.2) := by
  obtain ⟨sv, se⟩ := L.solution h hz
  have f := ((cConv_id.fst.post (L.start_conv h z.1)).prodMk sv).tendsto_nhds.eventually
    L.cross.patch.traj
  have g := (sv.prodMk cConv_id.snd).tendsto_nhds.eventually
    (h.tail_traj L.cross.branch hz)
  refine ((se.and f).and g).mono ?_
  rintro ⟨m, w⟩ ⟨⟨he, hf⟩, hg⟩
  dsimp only at he hf hg ⊢
  rw [L.cross.chart, L.high, Equiv.refl_apply] at hg
  have vel : (L.lastEdge m (L.via m w, w.2)).1 =
      side (!L.rev) (X.raw (!L.rev) j m (L.via m w) (L.start m w.1)) := by
    rw [mismatch] at he
    rw [side_not, ← side_side L.rev (L.lastEdge m (L.via m w, w.2)).1]
    rw [eq_neg_iff_add_eq_zero, ← side_add, he, side_zero]
  let x := X.point L.rev L.i m (L.W m) (L.V m) (around L.s w.1, L.direction m w)
  have first : ((X.old m).lap L.rev)^[X.len L.rev L.i m] x =
      X.enter j (X.params m) (L.via m w, (L.lastEdge m (L.via m w, w.2)).1) := by
    unfold x
    rw [point, h.chart_ask, L.end_pos h, vel]
    exact hf
  refine ⟨x, h.read_plus _ _ _ _ ((L.scales h).pos m).ne' _ _ _, ?_⟩
  rw [Function.iterate_add_apply, first, lastEdge, hg]
  exact Prod.ext (by rw [Dyn.arrive_apply]) rfl

end Landing
end Setup

/-! ## Estimates at the final squares or rectangles -/

/-- Either final target shape. Square: at width u on both axes,
momentum unit u². Rectangle: widths u² and u³ (or swapped if
`rev`), momentum unit u^(5/2); extra position factor on the wider
axis as in `StaggeredSpec`. -/
structure Shape where
  rect : Bool
  rev : Bool

namespace Shape

variable (S : Shape)

def width (i : Fin 2) (u : ℝ) := if S.rect then (if i = 0 then u^2 else u^3) else u
def weight (u : ℝ) := if S.rect then u^2 * Real.sqrt u else u^2
def slope (i : Fin 2) := if S.rect && i != 0 then Real.sqrt 2 else 1

theorem weight_pos {u} (hu : 16 < u) : 0 < S.weight u := by
  unfold weight
  split <;> est [hu]

theorem width_lower (i) {u} (hu : 16 < u) : 16 < S.width i u := by
  unfold width
  split
  · split <;> est [hu]
  · exact hu

theorem width_upper (i) {u} (hu : 16 < u) :
    S.width i u ≤ (S.weight u / u)^2 := by
  unfold width weight
  split
  · have e : (u^2 * Real.sqrt u / u)^2 = u^3 := by est [hu]
    rw [e]
    split <;> est [hu]
  · est [hu]

theorem slope_bound (i) : |S.slope i| ≤ 2 := by
  unfold slope
  split <;> est

/-- Destination position before permutation. -/
def pre (u : ℝ) (z : Q) : Q :=
  WithLp.toLp 2 (fun i => S.width i u * (-1 + S.slope i * z i))

def perm : Q →L[ℝ] Q := if S.rect && S.rev then swapL else 1

def dest (u : ℝ) (z : Q) := S.perm (S.pre u z)

def adjust (u : ℝ) (y : Q) := (S.weight u)⁻¹ • S.perm y

theorem rect_pos (rev : Bool) {u : ℝ} (hu : 16 < u) (z p : Q) :
    rectangle u ((mk true rev).pre u z, p) = (z, ((mk true rev).weight u)⁻¹ • p) := by
  refine Prod.ext (ext₂ ?_ ?_) rfl
  · change u^2 * (-1 + 1*z 0) / u^2 + 1 = z 0
    est [hu]
  · change (u^3 * (-1 + Real.sqrt 2 * z 1) / u^3 + 1) / Real.sqrt 2 = z 1
    have a : u ≠ 0 := by est [hu]
    have b : Real.sqrt 2 ≠ 0 := by est
    vector [a, b]

theorem read {u} (hu : 16 < u) (z p : Q) :
    finalRead S.rect S.rev u (S.dest u z, p) = (z, S.adjust u p) := by
  rcases S with ⟨_ | _, rev⟩
  · refine Prod.ext (PiLp.ext fun i => ?_) rfl
    change u⁻¹ * (u * (-1 + 1*z i)) - -1 = z i
    est [hu]
  · cases rev
    · exact rect_pos false hu z p
    · let T := mk true true
      change rectangle u (swap (swap (T.pre u z)), swap p) = _
      rw [swap_swap]
      exact rect_pos true hu z (swap p)

theorem width_cd (i) : ContDiff ℝ ω (S.width i) := by
  unfold width
  split
  · split <;> cd
  · cd

theorem dest_cd : ContDiff ℝ ω (fun z : ℝ × Q => S.dest z.1 z.2) := by
  refine S.perm.contDiff.comp (g := S.perm) (f := fun z : ℝ × Q => S.pre z.1 z.2)
    (contDiff_iff_contDiffAt.mpr fun _ => cdQ_iff.mpr fun i => ?_)
  change ContDiffAt ℝ ω (fun z : ℝ × Q => S.width i z.1 * (-1 + S.slope i * coord i z.2)) _
  cd [S.width_cd i]

theorem weight_cont : Continuous S.weight := by
  unfold weight
  cases S.rect <;> simp <;> fun_prop

theorem pre_bound (i) {u} (hu : 16 < u) {z : Q} (hz : ‖z‖ < 1/10) :
    -2 * S.width i u ≤ S.pre u z i ∧ S.pre u z i ≤ -S.width i u / 2 := by
  have h : |S.slope i * z i| < 0.2 := by est [S.slope_bound i, coord_le z i, hz]
  change _ ≤ _ * (-1 + S.slope i * z i) ∧ _ * (-1 + S.slope i * z i) ≤ _
  constructor <;> est [h, S.width_lower i hu]

theorem dest_bound {u} (hu : 16 < u) {z : Q} (hz : ‖z‖ < 1/10) :
    ∀ i, S.dest u z i < -4 := by
  have hp (i) : S.pre u z i < -4 := by est [(S.pre_bound i hu hz).2, S.width_lower i hu]
  unfold dest perm
  split
  · exact Fin.forall_fin_two.mpr ⟨hp 1, hp 0⟩
  · exact hp

theorem slot {p : ℝ → ℝ} {u} {z y : Q}
    (hy : ∀ i, y i = p (S.dest u z i)) :
    ∀ i, S.adjust u y i = (S.weight u)⁻¹ * p (S.pre u z i) := by
  unfold dest perm at hy
  unfold adjust perm
  split
  · next h =>
      rw [ite_eq_left h] at hy
      exact Fin.forall_fin_two.mpr ⟨congrArg (_ * ·) (hy 1), congrArg (_ * ·) (hy 0)⟩
  · next h =>
      rw [ite_eq_right h] at hy
      exact fun i => congrArg (_ * ·) (hy i)

def Law (p : ℝ → ℝ) : Prop :=
  ∀ x, x < -4 → DifferentiableAt ℝ p x ∧
    |p x| ≤ 4 * Real.sqrt (-x) ∧ |deriv p x| ≤ 2 / Real.sqrt (-x)

theorem scalar_est {p : ℝ → ℝ} (hp : Law p) {u b w x : ℝ}
    (hu : 16 < u) (hb : 0 < b) (hw : 16 < w) (hw' : w ≤ (b/u)^2)
    (lo : -2*w ≤ x) (hi : x ≤ -w/2) :
    DifferentiableAt ℝ p x ∧ |b⁻¹ * p x| ≤ 8/u ∧
      |b⁻¹ * deriv p x * w| ≤ 8/u := by
  obtain ⟨hd, hv, hd'⟩ := hp x (by est [hi, hw])
  let r := Real.sqrt (-x)
  have hr : 0 < r := Real.sqrt_pos.mpr (by est [hi, hw])
  have he : r^2 = -x := Real.sq_sqrt (by est [hi, hw])
  have ha : r ≤ 2 * (b/u) := by est [he, lo, hw', hb, hu]
  change _ ≤ 4 * r at hv
  change _ ≤ 2 / r at hd'
  refine ⟨hd, by est [hb, hv, ha, hu], ?_⟩
  rw [mul_assoc]
  have hwv : |deriv p x * w| ≤ 4 * r := by est [hd', hw, hr, hi, he]
  est [hb, hwv, ha, hu]

theorem slot_deriv {f : P4 → Q} {p : ℝ → ℝ} {z : P4} {i u}
    (hf : DifferentiableAt ℝ f z) (hp : DifferentiableAt ℝ p (S.pre u z.2 i))
    (he : ∀ᶠ y in 𝓝 z, f y i = (S.weight u)⁻¹ * p (S.pre u y.2 i)) (v) :
    fderiv ℝ f z v i =
      ((S.weight u)⁻¹ * deriv p (S.pre u z.2 i) * S.width i u) *
        S.slope i * v.2 i := by
  change ∀ᶠ y in 𝓝 z, coord i (f y) = (S.weight u)⁻¹ *
    p (S.width i u * (-1 + S.slope i * coord i y.2)) at he
  have h := AutoDiff.diffEq ℝ he v
  fd [hf, hp.hasDerivAt] at h
  · refine h.trans ?_
    change _ = _ * coord i v.2
    vector
  · rfl

theorem estimate {f : P4 → Q} {p : ℝ → ℝ} {z : P4} {u}
    (hp : Law p) (hu : 16 < u)
    (hz : ‖z.2‖ < 1/10) (hf : ContDiffAt ℝ 1 f z)
    (he : ∀ᶠ y in 𝓝 z, ∀ i, f y i = (S.weight u)⁻¹ * p (S.pre u y.2 i)) :
    CBound 1 f z (32/u) := by
  have bounds (i) := scalar_est hp hu (S.weight_pos hu)
    (S.width_lower i hu) (S.width_upper i hu)
    (S.pre_bound i hu hz).1 (S.pre_bound i hu hz).2
  refine cBound_one hf ?_ ?_
  · refine (sup_est (c := 8/u) (fun i => ?_)).trans (by est [hu])
    rw [he.self_of_nhds i]
    exact (bounds i).2.1
  · refine ContinuousLinearMap.opNorm_le_bound _ (by est [hu]) fun v => ?_
    refine (sup_est (c := 16/u * ‖v‖) (fun i => ?_)).trans_eq (by vector)
    rw [S.slot_deriv (hf.differentiableAt one_ne_zero) (bounds i).1
      (he.mono fun _ h => h i)]
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg
      ((mul_le_mul_of_nonneg (bounds i).2.2 (S.slope_bound i) (abs_nonneg _)
        (by est)).trans_eq (by vector))
      ((coord_le v.2 i).trans (snd_le v)) (by positivity) (norm_nonneg _)

end Shape

/-! ## Final bridge -/

theorem end_small {z : P4} (hz : z ∈ window) : ‖z.2‖ < 1/10 :=
  (mem_target.mp hz.2).trans_lt (by est)

namespace Setup

variable (X : Setup a n b N)

def output (rect rev m u) := finalRead rect rev u ∘ (X.old m).arrive rev 0

namespace Landing

variable {X : Setup a n b N} (L : X.Landing) (rect : Bool)

structure High (p : ℝ → ℝ) : Prop where
  law : Shape.Law p
  target (y : Q) (hy : ∀ i, y i < -4) : L.CanEnd y ∧ ∀ i, L.gotLim y i = p (y i)

local notation "S" => Shape.mk rect L.rev

def land (u) (z : P4) := (z.1, (S).dest u z.2)

def pa (w : ℕ × ℝ) (z : P4) := L.req w.1 (L.land rect w.2 z)
def pb (w : ℕ × ℝ) (z : P4) := (S).adjust w.2 (L.got w.1 (L.land rect w.2 z))
def pbLim (u) (z : P4) := (S).adjust u (L.gotLim ((S).dest u z.2))

variable (h : X.Sound) {p : ℝ → ℝ} (hp : L.High p) {u : ℝ} (hu : 16 < u)

theorem land_conv (z : P4) :
    CConv ω (atTop ×ˢ 𝓝 u : Filter (ℕ × ℝ)) z (fun w => L.land rect w.2) (L.land rect u) :=
  cConv_id.fst.prodMk (((cConv_const tendsto_snd).prodMk cConv_id.snd).post
    (fixed_cConv (S).dest_cd _))

include hp hu

theorem can {z : P4} (hz : z ∈ window) : L.CanEnd (L.land rect u z).2 :=
  (hp.target _ ((S).dest_bound hu (end_small hz))).1

include h

theorem in_test :
    ∀ᶠ w in atTop ×ˢ 𝓝 u, Incoming (L.pa rect w) := by
  refine passing_in (c := 0) (b := 0) L.sign (by est) (by est) L.cross.small fun z hz => ?_
  refine ((L.land_conv rect z).post ((L.req_conv h (L.can rect hp hu hz)).reindex
    tendsto_fst)).congr (.of_forall fun _ => rfl) ?_
  exact .of_forall fun _ => by simp only [land, testIn, zero_smul]

theorem out_conv {z : P4} (hz : z ∈ window) :
    CConv ω (atTop ×ˢ 𝓝 u) z (L.pb rect) (L.pbLim rect u) := by
  have c := (L.land_conv rect z).post ((L.got_conv h (L.can rect hp hu hz)).reindex tendsto_fst)
  exact (cConv_const ((((S).weight_cont.tendsto u).comp tendsto_snd).inv₀
    ((S).weight_pos hu).ne')).smul (c.clm (S).perm)

theorem out_test {δ} (hd : 32/u < δ/2) :
    ∀ᶠ w in atTop ×ˢ 𝓝 u, Small 1 window (δ/2) (L.pb rect w) := by
  have c := fun z hz => (L.out_conv rect h hp hu (z := z) hz).of_le (k' := 1) le_top
  refine Small.eventually (small_of_bound hd (fun z hz => ?_)) compact_window c
  refine (S).estimate hp.law hu (end_small hz) (c z hz).contDiffAt ?_
  exact (continuous_snd.norm.continuousAt.eventually_lt_const (end_small hz)).mono
    fun _ hy => (S).slot (hp.target _ ((S).dest_bound hu hy)).2

theorem trajectories :
    ∀ᶠ y in (atTop ×ˢ 𝓝 u : Filter (ℕ × ℝ)) ×ˢ 𝓝ˢ window,
      let w := y.1
      let z := y.2
      ∃ x,
        X.read L.rev w.1 L.i L.s (L.W w.1) x = (z.1, L.pa rect w z) ∧
        X.output rect L.rev w.1 w.2
          (((X.old w.1).lap L.rev)^[w.1 + X.len L.rev L.i w.1] x) = (z.2, L.pb rect w z) := by
  refine compact_window.mem_prod_nhdsSet_of_forall fun z hz => ?_
  have e := ((tendsto_fst.comp tendsto_fst).prodMk (L.land_conv rect z).tendsto).eventually
    (L.join h (L.can rect hp hu hz))
  refine (e.and ((tendsto_snd.comp tendsto_fst).eventually (lt_mem_nhds hu))).mono ?_
  rintro ⟨⟨m, v⟩, y⟩ ⟨⟨x, hx, hx'⟩, hv⟩
  refine ⟨x, hx, ?_⟩
  dsimp only [Function.comp_apply] at hv hx' ⊢
  rw [output, Function.comp_apply, hx']
  exact (S).read hv y.2 _

theorem bridge {δ} (hd : 32/u < δ/2) :
    ∀ᶠ w in atTop ×ˢ 𝓝 u, Request.Bridge ((X.old w.1).lap L.rev)
      (X.read L.rev w.1 L.i L.s (L.W w.1)) (X.output rect L.rev w.1 w.2) 1 δ := by
  filter_upwards [L.in_test rect h hp hu, L.out_test rect h hp hu hd,
    (L.trajectories rect h hp hu).curry,
    tendsto_fst.eventually (eventually_ge_atTop 1)] with w ha hb he hw
  exact ⟨X.read_inj _ _ _ _ ((L.scales h).pos _).ne', _, hw.trans (Nat.le_add_right ..),
    _, _, ha, hb, he⟩

end Landing

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
variable {R : Request} {C : Chart} {B : Bands N} (hs : Success R X.D B C)
include h hs

theorem terminal {m} (hm : B.Scheduled X.S.r m)
    (rect rev) {u δ : ℝ} (hu : 16 < u) (hd : 32/u < δ/2) :
    ∀ᶠ z in atTop ×ˢ 𝓝 u, R.Live (X.lift C (m z.1)) rev ((X.old (m z.1)).lap rev) 1 δ
      (X.output rect rev (m z.1) z.2) := by
  let i := B.seed rev
  obtain ⟨d, A, hc⟩ := h.crossing rev i
  obtain ⟨H, p, hi, ht, hp⟩ := h.contact.high
  let L : X.Landing := ⟨rev, i, X.D.mark rev i, d, A, H (!rev),
    h.admissible.good.mark rev i, hc, hi _⟩
  have high : L.High p := by
    refine ⟨hp, fun y hy => ?_⟩
    have e := ht (!rev) y hy
    simp only [Bool.not_not] at e
    exact e
  have grow : ∀ᶠ k in atTop, X.Awake R C L.rev (m k) L.i L.s (L.W (m k)) :=
    h.growth hs rev hm (L.scale_pos h)
  exact ((tendsto_fst.eventually grow).and ((hm.tends.prodMap tendsto_id).eventually
    (L.bridge rect h high hu hd))).mono fun _ hz => Request.Live.step hz.1 hz.2

theorem deliver : Delivered R a n := by
  obtain ⟨m, hm⟩ := hs.light.toLarge.schedule h.rho_pos h.rho_lt
  refine ⟨X.A, X.params ∘ m, X.lift C ∘ m, ?_, hm.tends.eventually (h.returns hs), ?_⟩
  · rw [← h.contact.p0_eq]
    exact h.params.comp hm.tends
  · intro rect rev δ hd
    filter_upwards [eventually_gt_atTop 16, eventually_gt_atTop (64/δ)] with u hu hu'
    exact h.terminal hs hm rect rev hu (by est [hu, hu', hd])

end Setup.Sound

end

/-! ## Conclusion -/

/-- Transfer from free coupled cycles back to a single staggered pair. -/
public theorem staggered (T : Transmission) (I : Drive.DriveSpec)
    (S : SynthSpec) : StaggeredSpec := by
  apply cascade S
  intro R a n b N _ _ har solved
  obtain ⟨D, B, C, ha, hs⟩ := solved
  obtain ⟨t, ⟨X, he, h⟩, hs⟩ :=
    ((Setup.arrange T I har ha).and_eventually (hs.eventually ha.coeff)).exists
  rw [← he] at hs
  exact h.deliver hs

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage
