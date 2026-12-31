module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Chip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.DeviceSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Eval -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKEval -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported -- internal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Realizing the analytic circuit

This file instantiates `Engine` in a scale of spaces of test functionals.
We solve in one Banach space, then change viewpoint to weaker memory
spaces for higher regularity. The resulting classical scalar signal is
shown to satisfy the integral equations.

For the system, see `Chip`; for why solving suffices, see
the application in `Make`.

Here is the realization:

* Memory space `Charges` = dual of a test path space, C^(k+1) in time
  with values in the angular test space. Memory stores the integrated
  weak emissions. `feed` supplies the instantaneous emission as an
  element of this dual; it's C^k in time.
* `tape` bundles a scalar kernel on labels as such a path; `collect`
  reads out vector-valued kernel tests on memory by components.
* `listener` evaluates incoming signal at a label
  (time and angular argument); it couples the memory against
  `impulse`. `angular` is its counterpart with only a time argument,
  but angular test space values. With the latter we build an
  engine satisfying resonance. The former gives the scalar
  device inputs requested in the conclusion.
* Start with `k=0`, so memory lives in the dual of the C¹ path
  space. The same solution lives in all weaker spaces via `relift`;
  hence we read a signal with all-orders regularity (`signal_reg`).
  This now also lets us use varying-time angular slices of the signal
  and identify the memory integral (`tally_eq`).
* `solve`: assemble with the estimates of `Engine`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Topology
open Gauge

-- begin internal

namespace DeviceSolve
open scoped OperatorCache

/-! ### Slicing smooth kernels -/

abbrev Global {X S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (f : X → S) :=
  COn ⊤ f univ

variable {X Y A B ι κ : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {G : Gauge} {r : ℋ ℝ}

lemma Global.map {f : X → A} (h : Global f) (L : A →L[ℝ] B) :
    Global (fun x => L (f x)) := fun x _ => (h x trivial).clm L

lemma Global.freeze {f : X × Y → A} (h : Global f) (x : X) :
    Global (fun y => f (x, y)) :=
  fun _ _ => (h _ trivial).chain (contDiffAt_const.prodMk contDiffAt_id)

section
variable [Axes Y κ] {s : Set Y} {k : ℕ}

def curry (s : Set Y) (k : ℕ) (f : X × Y → A) (x : X) : CKSpace k s A :=
  ckRep k (fun y => f (x, y)) s

variable [Finite κ]

/-- Test gauge domination on all partials on the interior. -/
lemma domCK {u : ℋ (CKSpace k s A)}
    (h : ∀ w : List κ, w.length ≤ k → ∀ y : ℋ Y, Ev (y ∈ interior s) →
      G.Dom (u.jet w y) r) :
    G.Dom u r := by
  have big (c : ℋ ℝ) (hc : ¬ G.Dom c 1) (hp : Ev (1 ≤ c)) :
      Ev (‖u‖ ≤ c * |r|) := by
    have e : Ev (∀ w : List κ, w.length ≤ k → ∀ y ∈ interior s,
        ‖u.jet w y‖ ≤ |c| * |r|) :=
      Ev.forall_words fun w hw =>
        Ev.forall_imp.mpr fun y hy => (h w hw y hy).factor_big hc
    evt [e, hp] with e hp
    have h0 := zero_le_one.trans hp
    rw [abs_of_nonneg h0] at e
    exact u.norm_le_of_interior (mul_nonneg h0 (abs_nonneg _)) e
  obtain ⟨_, hc, e⟩ := Dom.underspill (p := fun c => ‖u‖ ≤ c * |r|) big
  exact hc.apply (e.mono And.right)

variable (hs : IsCompact (closure (interior s))) {f : X × Y → A}

include hs

lemma Global.ck (h : Global f) (x) : CKOn k (fun y => f (x, y)) s :=
  CKOn.of_cOn hs fun y _ => (h.freeze x y trivial).lower le_top

variable [CompleteSpace A]

lemma Global.curry (h : Global f) : Global (curry s k f) :=
  fun _ _ => CKSpace.cAt_ckRep hs fun _ _ => (h _ trivial).lower le_top

/-- Currying preserves smooth symbol estimates: test output partials
by evaluating input partials. -/
lemma smooth_curry [Axes X ι] {f : ℋ (X × Y → A)}
    (h : Smooth G f r) :
    Smooth G (curry s k f) r := by
  have reg : Ev (Global (curry s k f)) :=
    h.reg.mono (Global.curry hs)
  refine ⟨reg, fun x => .of_one_cost
    (UCAt.of_ev (reg.mono fun h => h x trivial))
    (fun v _ _ => domCK fun w hw y hy => ?_)⟩
  let w' : List (ι ⊕ κ) := w.map Sum.inr
  refine ((h.sym (x, y)).bound_one (v.map Sum.inl ++ w') le_top).congr ?_
  evt [h.reg, reg, hy] with h hc hy
  let L := CKSpace.eval (k := k) (s := s) (F := A) w y
  change _ = L _
  rw [← pds_clm L v ((hc x trivial).lower le_top)]
  have e : (fun z => L (curry s k f z)) = (fun z => pds w' f (z, y)) :=
    funext fun z => ((Global.ck hs h z).jet_eq w hw hy).trans
      (pds_right w ((h _ trivial).lower le_top))
  rw [e, pds_append, pds_left v ((h _ trivial).pds w' le_top)]

end

lemma smooth_map [Axes X ι] {f : ℋ (X → A)} (h : Smooth G f r) (L : A →L[ℝ] B) :
    Smooth G (fun x => L (f x)) r :=
  ⟨h.reg.mono (fun h => Global.map h L), fun x => (h.sym x).clm L⟩

lemma smooth_pre [Axes X ι] [Axes Y κ] [Fintype κ]
    {f : ℋ (Y → A)} (h : Smooth G f r) (L : X →L[ℝ] Y) :
    Smooth G (fun x => f (L x)) r :=
  ⟨h.reg.mono (fun h _ _ => (h _ trivial).chain L.contDiff.contDiffAt),
    fun _ => pre L (h.sym _)⟩

lemma Global.slice {f : Label → ℝ} (h : Global f) : Global (slice f) :=
  Global.curry compact_dome h

lemma smooth_slice {f : ℋ (Label → ℝ)} (h : Smooth G f r) : Smooth G (slice f) r :=
  smooth_curry compact_dome h

lemma test_ext {f g : Test}
    (h : ∀ d ∈ interior dome, eval d f = eval d g) : f = g :=
  CKSpace.ext h

/-- Lift a scalar listener family to one outputting angular profiles. -/
def listen (f : Label → A →L[ℝ] ℝ) (t : ℝ) : A →L[ℝ] Test :=
  (CKSpace.app (curry dome 4 f t)).comp (CKSpace.const 4 dome)

lemma smooth_listen {f : ℋ (Label → A →L[ℝ] ℝ)} (h : Smooth G f r) :
    Smooth G (listen f) r := by
  let L := (ContinuousLinearMap.compL ℝ A (CKSpace 4 dome A) Test).flip
    (CKSpace.const 4 dome)
  exact smooth_map (smooth_curry compact_dome h) (L.comp CKSpace.app)

lemma eval_listen {f : Label → A →L[ℝ] ℝ} (h : Global f)
    (t x) {d} (hd : d ∈ interior dome) :
    eval d (listen f t x) = f (t, d) x := by
  have hc := subset_closure hd
  refine (CKSpace.app_val (curry dome 4 f t) (CKSpace.const 4 dome x) hc).trans ?_
  rw [CKSpace.val_const _ hc, curry, (h.ck compact_dome t).rep hc]

/-! ### Memory spaces and input action -/

variable {U I : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable (b : Chip U I)

/-- Cut off outside the season (an auxiliary convenience to give
global bounds). -/
def gate : ContDiffBump (0 : ℝ) where
  rIn := |b.period| + 1
  rOut := |b.period| + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith only

def window : Set ℝ := Metric.closedBall 0 ((gate b).rOut + 1)

lemma compact_window : IsCompact (closure (interior (window b))) :=
  (Metric.isBounded_closedBall.subset interior_subset).isCompact_closure

/-- We test emissions against paths into the angular test space. -/
abbrev Paths (k : ℕ) := CKSpace (k+1) (window b) Test

abbrev Charges (k : ℕ) := Paths b k →L[ℝ] ℝ

def atTime {k : ℕ} (t : ℝ) : Paths b k →L[ℝ] Test :=
  CKSpace.eval [] t

def transpose : (A →L[ℝ] B) →L[ℝ] (B →L[ℝ] ℝ) →L[ℝ] (A →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip

/-- Dual of (cut-off) evaluation. -/
def feed (k : ℕ) (t : ℝ) : (Test →L[ℝ] ℝ) →L[ℝ] Charges b k :=
  transpose (gate b t • atTime b t)

variable {b} {k : ℕ}

lemma gate_inside {t} (ht : t ∈ tsupport (gate b)) : t ∈ interior (window b) := by
  rw [(gate b).tsupport_eq] at ht
  exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    (show dist t 0 < (gate b).rOut + 1 from lt_of_le_of_lt ht (lt_add_one _))

lemma gate_one {t} (ht : t ∈ Icc 0 b.period) : gate b t = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (ht.2.trans (le_abs_self _)).trans (lt_add_one _).le

lemma sym_gate (t : ℋ ℝ) {f : ℝ → A} (h : COn k f (interior (window b))) :
    ordinary.Sym k (fun s => gate b s • f s) t 1 1 :=
  ordinary.sym_of_compactSupport ((gate b).hasCompactSupport.smul_right (f' := f))
    (contDiff_smul_of_tsupport (gate b).contDiff fun s hs => h s (gate_inside hs)) t

lemma sym_feed (t : ℋ ℝ) : ordinary.Sym k (feed b k) t 1 1 := by
  have c : COn k (atTime (k := k) b) (interior (window b)) := CKSpace.cOn_eval
  exact (sym_gate t c).clm (G := (Test →L[ℝ] ℝ) →L[ℝ] Charges b k)
    (transpose (A := Paths b k) (B := Test))

lemma feed_apply (t : ℝ) (p : Test →L[ℝ] ℝ) (f : Paths b k) :
    feed b k t p f = p (gate b t • atTime b t f) := rfl

/-- Bundle a kernel as a memory test. -/
def tape (b : Chip U I) (k : ℕ) (f : Label → ℝ) : Paths b k :=
  ckRep (k+1) (slice f) (window b)

lemma paths_ext {f g : Paths b k}
    (h : ∀ t ∈ interior (window b), atTime b t f = atTime b t g) : f = g :=
  CKSpace.ext h

lemma at_tape {f : Label → ℝ} (h : Global f) {t} (ht : t ∈ interior (window b)) :
    atTime b t (tape b k f) = slice f t :=
  (CKOn.of_cOn (k := k+1) (compact_window b)
    (fun t _ => (h.slice t trivial).lower le_top)).rep (subset_closure ht)

lemma feed_tape {f : Label → ℝ} (h : Global f)
    {t} (ht : t ∈ Icc 0 b.period) (p : Test →L[ℝ] ℝ) :
    feed b k t p (tape b k f) = p (slice f t) := by
  have hw := gate_inside (b := b) (t := t)
    (subset_tsupport _ (show gate b t ≠ 0 from (gate_one ht).trans_ne one_ne_zero))
  rw [feed_apply, gate_one ht, one_smul, at_tape h hw]

lemma smooth_tape (b : Chip U I) (k : ℕ) {f : ℋ (Label × Label → ℝ)}
    (h : Smooth G f r) :
    Smooth G (fun z : Label => tape b k (fun l => f (z, l))) r := by
  let L : (Label × ℝ) × D →L[ℝ] Label × Label :=
    (ContinuousLinearEquiv.prodAssoc ℝ Label ℝ D).toContinuousLinearMap
  exact smooth_curry (compact_window b) (smooth_curry compact_dome (smooth_pre h L))

/-- Forget higher order test regularity. -/
def coarse : Paths b k →L[ℝ] Paths b 0 :=
  CKSpace.crop [] (by simp) Subset.rfl

lemma coarse_at (f : Paths b k) {t} (ht : t ∈ interior (window b)) :
    atTime b t (coarse f) = atTime b t f :=
  CKSpace.crop_val f [] _ Subset.rfl (subset_closure ht)

/-- View a memory functional as acting on higher-order tests. -/
def lift (b : Chip U I) (k : ℕ) : Charges b 0 →L[ℝ] Charges b k :=
  transpose coarse

lemma lift_tape (z : Charges b 0) {f : Label → ℝ} (h : Global f) :
    lift b k z (tape b k f) = z (tape b 0 f) := by
  change z (coarse (tape b k f)) = _
  refine congrArg z (paths_ext fun t ht => ?_)
  rw [coarse_at _ ht, at_tape h ht, at_tape h ht]

lemma lift_feed (b : Chip U I) (k : ℕ) (t : ℝ) (p : Test →L[ℝ] ℝ) :
    lift b k (feed b 0 t p) = feed b k t p := by
  refine ContinuousLinearMap.ext fun f => ?_
  change feed b 0 t p (coarse f) = _
  rw [feed_apply, feed_apply]
  by_cases h : gate b t = 0
  · simp [h]
  rw [coarse_at _ (gate_inside (subset_tsupport _ h))]

/-! ### Operators on memory -/

def pairing : Paths b k →L[ℝ] Charges b k →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ

/-- Mixer to hear scalar signal at arbitrary labels. -/
def listener (b : Chip U I) (k : ℕ) : Mixer U I (Charges b k) Label ℝ where
  hear := b.hear
  wire lag i j z := pairing (tape b k (fun l => b.impulse lag i j (z, l)))

/-- Same mixer, hearing at each time a whole angular profile. -/
def angular (b : Chip U I) (k : ℕ) : Mixer U I (Charges b k) ℝ Test where
  hear i := listen (b.hear i)
  wire lag i j := listen ((listener b k).wire lag i j)

section
variable [FiniteDimensional ℝ U]

local notation "e" => (Module.finBasis ℝ U)

def coordinate (j : Fin (Module.finrank ℝ U)) : U →L[ℝ] ℝ :=
  ((e).coord j).toContinuousLinearMap

lemma separate {x y : U} (h : ∀ g : U →L[ℝ] ℝ, g x = g y) : x = y :=
  (e).ext_elem (fun i => h (coordinate i))

/-- Collect vector information from scalar charges by duality. -/
def collect (b : Chip U I) (k : ℕ) (f : Label → U) : Charges b k →L[ℝ] U :=
  ∑ i, (pairing (tape b k (coordinate i ∘ f))).smulRight (e i)

lemma collected {f : Label → U} (h : Global f) (z : Charges b k) (g : U →L[ℝ] ℝ) :
    g (collect b k f z) = z (tape b k (g ∘ f)) := by
  have key : tape b k (g ∘ f) = ∑ i, g (e i) • tape b k (coordinate i ∘ f) := by
    refine paths_ext fun t ht => test_ext fun d hd => ?_
    have htape (l : U →L[ℝ] ℝ) :
        eval d (atTime b t (tape b k (l ∘ f))) = l (f (t, d)) := by
      rw [at_tape (show Global (l ∘ f) from h.map _) ht]
      exact eval_slice (h.map _) t hd
    simp only [map_sum, map_smul, htape]
    refine (congrArg g ((e).sum_repr _)).symm.trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul g _ _).trans (mul_comm ..)
  rw [key, map_sum, collect, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (map_smul g _ _).trans ((mul_comm ..).trans (map_smul z _ _).symm)

def engine (b : Chip U I) (k : ℕ) : Engine b (Charges b k) :=
  ⟨angular b k, feed b k, fun i => collect b k (b.send i)⟩

end

variable [Fintype I] (hb : b.Safe)
include hb

lemma listener_regular (k : ℕ) : (listener b k).Regular := by
  obtain ⟨a, ha, hd⟩ := hb.decay
  exact ⟨hb.hear, a, ha,
    fun lag i j => smooth_map (B := Charges b k →L[ℝ] ℝ)
      (smooth_tape b k (hd lag i j)) pairing⟩

lemma angular_regular (k : ℕ) : (angular b k).Regular := by
  obtain ⟨a, ha, hd⟩ := (listener_regular hb k).decay
  exact ⟨fun i => smooth_listen (hb.hear i), a, ha,
    fun lag i j => smooth_listen (hd lag i j)⟩

lemma regular [FiniteDimensional ℝ U] (k : ℕ) : (engine b k).Regular k :=
  ⟨angular_regular hb k, sym_feed⟩

lemma impulse_reg (lag i j) : Global (b.impulse lag i j) := by
  obtain ⟨_, _, h⟩ := hb.decay
  exact Ev.const_iff.mp (h lag i j).reg

lemma send_reg (i) : Global (b.send i) := Ev.const_iff.mp (hb.send i).reg
lemma hear_reg (i) : Global (b.hear i) := Ev.const_iff.mp (hb.hear i).reg

lemma eval_hear {d} (hd : d ∈ interior dome) (i t x) :
    eval d ((angular b k).hear i t x) = b.hear i (t, d) x :=
  eval_listen (hear_reg hb i) t x hd

lemma eval_wire {d} (hd : d ∈ interior dome) (lag i j t z) :
    eval d ((angular b k).wire lag i j t z) =
      (listener b k).wire lag i j (t, d) z := by
  exact eval_listen
    (Ev.const_iff.mp ((listener_regular hb k).wire_unit lag i j).reg) t z hd

/-! ### Detector computations -/

omit hb in
lemma thru (d : Detector) {f : D → A} (hf : CAt 2 f d.d) (L : A →L[ℝ] ℝ) :
    d.test (L ∘ f) = L (d.test f) := by
  rw [Detector.test, L.iteratedFDeriv_comp_left hf le_rfl]
  rfl

omit hb [Fintype I] in
lemma thru_chip (i : I) {f : Label → A} (hf : Global f) (L : A →L[ℝ] ℝ) :
    b.test i (L ∘ f) = L (b.test i f) :=
  thru _ ((hf.freeze (b.time i) _ trivial).lower le_top) L

lemma sensor_eq {i : I} {u : Test} {f : Label → ℝ}
    (h : ∀ d ∈ interior dome, eval d u = f (b.time i, d)) :
    b.sensor i u = b.test i f := by
  have hd := shell_inside (hb.good i).d
  let L := ContinuousLinearMap.apply ℝ ℝ u
  have he : L ∘ eval =ᶠ[𝓝 (b.detector i).d] (fun d => f (b.time i, d)) :=
    (isOpen_interior.eventually_mem hd).mono fun _ hd => h _ hd
  refine (thru (b.detector i) ((eval_reg _ hd).lower (by decide)) L).symm.trans ?_
  rw [Detector.test, (he.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  rfl

section
variable [FiniteDimensional ℝ U]

lemma sigma (i) {f : Label → ℝ} (h : Global f) :
    (engine b k).σ i (tape b k f) = b.test i f :=
  (feed_tape h (Ioo_subset_Icc_self (hb.stamp i)) _).trans
    (sensor_eq hb (fun _ => eval_slice h _))

lemma send_spec (i : I) (z : Charges b k) (g : U →L[ℝ] ℝ) :
    g ((engine b k).send i z) = z (tape b k (g ∘ b.send i)) :=
  collected (send_reg hb i) z g

/-- Compatibility of mixer readings with angular detector responses. -/
lemma resonance (k : ℕ) : (engine b k).Resonant where
  send j := by
    refine separate fun g => ?_
    have h := send_reg hb j
    rw [send_spec hb, sigma hb j (show Global (g ∘ b.send j) from h.map g), thru_chip j h]
  hear i x := by
    let L := ContinuousLinearMap.apply ℝ ℝ x
    exact (sensor_eq hb (f := L ∘ b.hear i)
      (fun _ hd => eval_hear hb hd i _ x)).trans (thru_chip i (hear_reg hb i) L)
  wire lag i j :=
    sensor_eq hb (fun _ hd => (eval_wire hb hd lag i j _ _).trans
      (sigma hb j ((impulse_reg hb lag i j).freeze _)))
  causal {i j} hij := by
    funext t
    refine ContinuousLinearMap.ext fun z => test_ext fun d hd => ?_
    change eval d ((angular b k).wire 0 i j t z) = eval d 0
    rw [eval_wire hb hd, map_zero]
    let f := fun l => b.impulse 0 i j ((t, d), l)
    change z (tape b k f) = 0
    refine Eq.trans (congrArg z ?_) (map_zero z)
    refine paths_ext fun s hs => test_ext fun d hd => ?_
    have h : Global f := (impulse_reg hb 0 i j).freeze _
    rw [at_tape h hs, eval_slice h s hd, map_zero, map_zero]
    simp [f, hb.causal hij]

end

/-! ### Classical solution from charges -/

omit hb

abbrev Base (b : Chip U I) := Memory I (Charges b 0)

def relift (k : ℕ) (Z : Base b) : Memory I (Charges b k) :=
  fun n i t => lift b k (Z n i t)

def offset (w : Playback I) : Input I :=
  fun n i => slice (w n i)

def signal (w : Playback I) (x : ℕ → U) (Z : Base b) : Playback I :=
  (listener b 0).read b Prod.fst w x Z

include hb

lemma listen_eq (w : Playback I) (x : ℕ → U) (Z : Base b) (k : ℕ) :
    (listener b k).read b Prod.fst w x (relift k Z) = signal w x Z := by
  have e lag i j z (u : Charges b 0) :
      (listener b k).wire lag i j z (lift b k u) = (listener b 0).wire lag i j z u :=
    lift_tape u ((impulse_reg hb lag i j).freeze z)
  funext n i t
  simp only [signal, Mixer.read, Mixer.prior, finalMem, relift, e]
  rfl

section
variable [FiniteDimensional ℝ U] {w : Playback I} {x : ℕ → U}

lemma eval_read (hw : ∀ n i, Global (w n i))
    (Z : Memory I (Charges b k)) (n i t) {d} (hd : d ∈ interior dome) :
    eval d ((engine b k).read (offset w) x Z n i t) =
      (listener b k).read b Prod.fst w x Z n i (t, d) := by
  change eval d ((angular b k).read b id _ _ _ _ _ _) = _
  simp only [Mixer.read, Mixer.prior, map_add, map_sum, eval_hear hb hd, eval_wire hb hd,
    offset, eval_slice (hw n i) t hd]
  rfl

/-- Preliminary level-zero solution. -/
structure Active (L : Program I) (w : Playback I) (dx x : ℕ → U) (Z : Base b) : Prop where
  flow : (engine b 0).Flow L (offset w) x Z
  seams : (engine b 0).Seams dx x Z
  drive (i) : Global (L i)
  off (i t) : t ∉ Icc 0 b.period → L i t = 0
  reg (n i) : Global (w n i)

lemma exists_active {L : Program I} (hl : ∀ i, Global (L i))
    (ho : ∀ i t, t ∉ Icc 0 b.period → L i t = 0)
    (hw : ∀ n i, Global (w n i)) (dx : ℕ → U) :
    ∃ (x : ℕ → U) (Z : Base b), Active L w dx x Z := by
  obtain ⟨x, Z, hf, hs⟩ := Engine.run (regular hb 0) (w := offset w)
    (fun i => continuousOn_univ.mp (hl i).continuousOn)
    (fun n i => continuousOn_univ.mp (hw n i).slice.continuousOn) dx
  exact ⟨x, Z, hf, hs, hl, ho, hw⟩

namespace Active

variable {L : Program I} {dx : ℕ → U} {Z : Base b}
    (h : Active L w dx x Z)
include h

/-- Same solution in weaker memory spaces, still solving the ODE. -/
lemma higher (k : ℕ) :
    (engine b k).Flow L (offset w) x (relift k Z) := by
  refine ⟨fun n i => by simp [relift, h.flow.init], fun n i t => ?_⟩
  have e : (engine b k).read (offset w) x (relift k Z) n i t =
      (engine b 0).read (offset w) x Z n i t := by
    refine test_ext fun d hd => ?_
    rw [eval_read hb h.reg _ _ _ _ hd, eval_read hb h.reg _ _ _ _ hd, listen_eq hb]
    rfl
  rw [e]
  exact ((lift b k).hasFDerivAt.comp_hasDerivAt t (h.flow.ode n i t)).congr_deriv
    (lift_feed b k t _)

lemma signal_reg (n i) : Global (signal w x Z n i) := by
  intro z hz
  refine contDiffAt_infty.mpr fun k => ?_
  have hc := (regular hb k).signal (listener_regular hb k) (.fst ℝ ℝ D)
    (higher hb h k) h.drive (fun n i => (h.reg n i).slice) h.reg n i z hz
  change CAt k ((listener b k).read b Prod.fst w x (relift k Z) n i) z at hc
  rw [listen_eq hb] at hc
  simpa [CAt] using hc

lemma slice_signal (n i t) :
    slice (signal w x Z n i) t = (engine b 0).read (offset w) x Z n i t :=
  test_ext fun _ hd =>
    (eval_slice (signal_reg hb h n i) t hd).trans (eval_read hb h.reg Z n i t hd).symm

/-- Identify the memory precisely as tallying weak emissions. -/
lemma tally_eq (n i t) {f : Label → ℝ} (hf : Global f) :
    tally L (signal w x Z) n i t f = Z n i t (tape b 0 f) := by
  let g r := L i r (slice (signal w x Z n i) r) (slice f r)
  have hc : Continuous g :=
    ((continuousOn_univ.mp (h.drive i).continuousOn).clm_apply
      (continuousOn_univ.mp (signal_reg hb h n i).slice.continuousOn)).clm_apply
        (continuousOn_univ.mp hf.slice.continuousOn)
  have d (r) : HasDerivAt (fun s => Z n i s (tape b 0 f)) (g r) r := by
    refine ((pairing (tape b 0 f)).hasFDerivAt.comp_hasDerivAt r
      (h.flow.ode n i r)).congr_deriv ?_
    unfold g
    rw [slice_signal hb h]
    by_cases hr : r ∈ Icc 0 b.period
    · exact feed_tape hf hr _
    · simp [h.off i r hr]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => d r) (hc.intervalIntegrable ..)).trans ?_
  simp [h.flow.init]

lemma response :
    b.Response L dx w x (signal w x Z) := by
  refine ⟨h.seams.start, fun n => ⟨_, h.seams.step n, fun g => ?_⟩, ?_⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [send_spec hb, tally_eq hb h _ _ _ (show Global (g ∘ b.send i) from (send_reg hb i).map g)]
    rfl
  · intro n i z
    have e m j t lag :
        tally L (signal w x Z) m j t (fun l => b.impulse lag i j (z, l)) =
          (listener b 0).wire lag i j z (Z m j t) :=
      tally_eq hb h m j t ((impulse_reg hb lag i j).freeze z)
    simp only [e]
    rfl

end Active
end

end DeviceSolve
open DeviceSolve

-- end internal

/-- Solution of the causal device system from collapsed success. -/
public theorem solve {U I : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype I]
    {b : Chip U I} (hb : b.Safe) {K : Scale}
    {δ : ℋ (I → ℝ)} {L : ℋ (Program I)} (hL : b.Plays K δ L)
    {dx : ℋ (ℕ → U)} {w : ℋ (Playback I)} (hw : Chip.Clean K dx w) :
    ∃ (x : ℋ (ℕ → U)) (y : ℋ (Playback I)),
      Chip.Clean K x y ∧ Ev (b.Response L dx w x y) := /-impl-/ by
  have := hb.finite
  have hl : Ev (∀ i, Global (L i)) := eventually_all.mpr fun i => (hL.smooth i).reg
  have hw' : Ev (∀ n i, Global (w n i)) :=
    Ev.forall_iff.mpr fun n => eventually_all.mpr fun i => (hw.2 n i).reg
  have ex : Ev (∃ x, ∃ Z : Base b, Active L w dx x Z) := by
    evt [hl, windows hb hL, hw'] with hl win hw
    exact exists_active hb hl win.supported hw dx
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp ex
  obtain ⟨Z, hZ⟩ := Ev.exists_iff.mp hx
  have ofst (n : ℋ ℕ) (i : I) : Smooth K.g (offset w n i) 1 :=
    smooth_slice (hw.2 n i)
  -- Stability in the strongest memory space.
  have bed := Engine.stable hb (regular hb 0) (resonance hb 0) hL (hZ.mono Active.flow)
    (hZ.mono Active.seams) (fun n i t => ((ofst n i).sym t).val)
    (fun n => Scale.Bd.zero_iff.mp (hw.1 n))
  refine ⟨x, signal w x Z, ⟨fun n => Scale.Bd.zero_iff.mpr (bed n).1, ?_⟩,
    hZ.mono (Active.response hb)⟩
  intro n i
  refine ⟨hZ.mono (fun h => Active.signal_reg hb h n i), fun z =>
    Sym.of_fin (fun k _ => ?_)⟩
  have bd (m : ℋ ℕ) (j : I) (t : ℋ ℝ) :
      K.g.Dom (relift k Z m j t) 1 :=
    ((bed m).2 j t).clm (lift b k)
  have ends (m : ℋ ℕ) (_ : Ev (m < n)) (j : I) :
      K.g.Dom (finalMem b (relift k Z) m j) 1 := bd m j _
  -- Bootstrap after relifting (so as to have C^k evaluation).
  have boot := (regular hb k).bootstrap
    (hZ.mono fun h => Active.higher hb h k) (fun j => (hL.smooth j).sym z.1)
    (fun j => (ofst n j).sym z.1) (bed n).1 (fun j => bd n j _) ends
  refine ((listener_regular hb k).read (.fst ℝ ℝ D) (((hw.2 n i).sym z).lower le_top)
    (bed n).1 boot ends).congr ?_
  evt []
  rw [← listen_eq hb w x Z k]
  exact EventuallyEq.refl _ _

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
