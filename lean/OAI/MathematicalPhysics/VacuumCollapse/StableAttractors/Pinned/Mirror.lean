module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
import Mathlib.Algebra.Order.Ring.Star -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyJetCur -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionStability -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt.WaveSpectralStrongStar

-- internal

/-!
# Smooth closed comparison evolutions

We will compare the true evolution with auxiliary equations smooth on the regime
of interest. The mirror is such a model reflecting the local coefficients.
We tuck the spatial coordinates onto the torus to use the full closed wave theory.
Applications in [V] M: in clean regions this enables microlocal tests; around the poles,
the mirror lets us exploit high-frequency contraction and (at the source) set up an
exact limiting invariant functional.

This file develops an API entirely at the level of wave equations:

* `Closed` hypothesis: `relay` (evolution of states) and `flight` (classical field).
* `Mirror` hypothesis: in addition to uniform `fare`, `range` and `slab_bounds`,
  get strong convergence (`converge`, `converge_jet`).
* `Mirror.extend`: build a mirror from local hypotheses.
* Also `cauchy`: solve at finite regularity on a prescribed compact set.

Unless indicated otherwise, `n` is used for both coefficient regularity and wave scale
level (Sobolev order `n` for displacement and `n-1` for velocity). For classical
field estimates allow three lost derivatives (one more when passing to jet convergence).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Topology

open Wave

variable {ι : Type} [Fintype ι]

@[expose] public section

/-- Well-behaved coefficients globally with space periodic. -/
structure Closed (n : ℕ∞) (A : LinearEq ι) : Prop where
  reg : COn n A univ
  good : ∀ x, (A x).p.Good
  per : ∀ t : ℝ, Torus.Per (slice A t)

/-- Closed models converging smoothly on bounded sets. Each finite amount of
regularity holds eventually, not necessarily infinite regularity. -/
structure Mirror (A : ℋ (LinearEq ι)) (B : LinearEq ι) : Prop where
  closed (n : ℕ) : Ev (Closed n A)
  limit : Closed ⊤ B
  cv {x : ℋ (X 4)} {y : X 4} : Cv x y → CvJet ⊤ A x B y

/-- Relay a wave state from time `s` to `t` (true wave, not para). -/
def relay (A : LinearEq ι) (s t : ℝ) (x : State ι) : State ι := A.U .raw t s x

/-- Read off the displacement field at all times. -/
def flight (A : LinearEq ι) (s : ℝ) (x : State ι) : X 4 → ι → ℂ :=
  fun y => ((relay A s (y 0) x).value y.tail).1

/-- Properties of the evolution starting from `x` at `s`. In particular, its
state on any slice displays exactly the data of the flight on that slice. -/
structure Relay (n : ℕ) (A : LinearEq ι) (s : ℝ) (x : State ι) : Prop where
  self : relay A s s x = x
  has (t : ℝ) : (Y ι).Has n (relay A s t x)
  reg : COn ↑(n - 3) (flight A s x) univ
  wave (y : X 4) : pds [0, 0] (flight A s x) y = (A y).acc (flight A s x) y
  value (t : ℝ) (y : X 3) :
    (relay A s t x).value y =
    (flight A s x (X.cons t y), pd 0 (flight A s x) (X.cons t y))

/-- Quantitative estimates over the times in `I`. -/
structure Fare (n : ℕ) (A : LinearEq ι) (I : Set ℝ) (C : ℝ) : Prop where
  cost {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (Y ι).Op n (Y ι) n (relay A s t) C
  bound {x : State ι} (hx : (Y ι).Has n x) {s : ℝ} (hs : s ∈ I) {y : X 4} (hy : y 0 ∈ I)
    {w : List (Fin 4)} (hw : w.length ≤ n - 3) :
    ‖pds w (flight A s x) y‖ ≤ C * (Y ι).norm n x

/-- Nonzero propagated data at `y` require nonzero initial data within range. -/
def Range (A : LinearEq ι) (I : Set ℝ) (C : ℝ) : Prop :=
  ∀ {x : State ι}, (Y ι).Has 10 x → ∀ {s t : ℝ}, s ∈ I → t ∈ I →
  ∀ {y : X 3}, (relay A s t x).value y ≠ 0 →
  ∃ z : X 3, ‖z - y‖ ≤ C * |t - s| ∧ x.value z ≠ 0

end

variable {n : ℕ}

public theorem Closed.lower {A : LinearEq ι} {m k : ℕ∞} (h : Closed m A) (hk : k ≤ m) :
    Closed k A := /-impl-/ { h with reg := h.reg.lower hk }

/-! ## Preparation on bounded slabs -/

-- begin internal

theorem slab_of_compact {I : Set ℝ} (h : IsCompact I) :
    ∃ a b, a < b ∧ I ⊆ Ioo a b := by
  obtain ⟨r, hr, hs⟩ := h.isBounded.subset_ball_lt 0 0
  rw [Real.ball_eq_Ioo] at hs
  exact ⟨_, _, by linarith only [hr], hs⟩

theorem slab_two (s t : ℝ) : ∃ a b, a < b ∧ s ∈ Ioo a b ∧ t ∈ Ioo a b := by
  obtain ⟨a, b, h, hs⟩ := slab_of_compact ((isCompact_singleton (x := t)).insert s)
  exact ⟨a, b, h, hs (.inl rfl), hs (.inr rfl)⟩

section

/-- Fixed-order hypothesis (use also for one equation by taking the constant family). -/
structure Foil (n : ℕ) (A : ℋ (LinearEq ι)) (B : LinearEq ι) : Prop where
  closed : Ev (Closed n A)
  limit : Closed n B
  cv {x : ℋ (X 4)} {y : X 4} : Cv x y → CvJet n A x B y

variable {A : ℋ (LinearEq ι)} {B : LinearEq ι}

theorem Mirror.foil (h : Mirror A B) (n : ℕ) : Foil n A B :=
  ⟨h.closed _, h.limit.lower le_top, fun hc => (h.cv hc).lower le_top⟩

theorem Closed.foil (h : Closed n B) : Foil n B B :=
  ⟨Ev.const_iff.mpr h, h, fun hc => CvJet.fixed (h.reg _ trivial) hc⟩

namespace Foil

variable (h : Foil n A B)
include h

variable {a b : ℝ} (hab : a < b)

theorem cvSlab : JetsCv n (slab (Icc a b)) A B := fun _ _ _ _ => h.cv

include hab

-- Uniform spatially global bounds on all the coefficient jets, by periodicity.

theorem slab_jet : ∃ M > 0, Ev (JetsBd n A (slab (Icc a b)) M) :=
  ((eventually_gt_atTop 0).and (h.cvSlab.ev_bd_slab hab
    (h.closed.mono fun h => ⟨fun x _ => h.reg x trivial, fun t _ => h.per t⟩))).exists

theorem bounds (hn : 10 ≤ n) : ∃ M N, Ev (LinearEq.Bounds A .raw (Icc a b) n M N) := by
  obtain ⟨M, hM⟩ := h.cvSlab.low_event (by exact_mod_cast (show 5 ≤ n by omega)) hab
    (h.closed.mono fun hA => ⟨fun x _ => hA.reg x trivial, fun t _ => hA.per t,
      fun x _ => hA.good x⟩)
    (fun x _ => h.limit.good x)
  obtain ⟨r, hp, hr⟩ := h.slab_jet hab
  obtain ⟨C, hC, g⟩ := FIR.slice_bd (Coeff ι) n
  refine ⟨M, C * r, ?_⟩
  evt [hM, hr, h.closed] with lo hi ha
  refine ⟨ordConnected_Icc, isCompact_Icc, lo, by positivity,
    fun _ => (neg_nonpos.mpr zero_le_one).trans (Nat.cast_nonneg n), fun _ t ht => ?_⟩
  exact (g (fun t _ => ha.per t) (hi.subset FIR.brick_sub) t ht).lower
    (sub_le_self _ zero_le_one)

theorem cost (hn : 10 ≤ n) : ∃ C > 0, Ev (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    (Y ι).Op n (Y ι) n (relay A s t) C) := by
  obtain ⟨M, N, hb⟩ := h.bounds hab hn
  obtain ⟨C, hC, g⟩ := LinearEq.uniform_fixed ι .raw n M N (b - a)
  exact ⟨C, hC, hb.mono fun h _ hs _ ht => g h ht hs (Real.dist_le_of_mem_Icc ht hs)⟩

/-! ## Realization by classical solutions -/

/-- Desired bits of relay and fare at a single spacetime point. -/
structure Landing (n : ℕ) (A : LinearEq ι) (s : ℝ) (x : State ι) (z : X 4) (C : ℝ) : Prop where
  self : relay A s s x = x
  has : (Y ι).Has n (relay A s (z 0) x)
  jets : JetBound (n - 3) (flight A s x) z (C * (Y ι).norm n x)
  wave : pds [0, 0] (flight A s x) z = (A z).acc (flight A s x) z
  value : (relay A s (z 0) x).value z.tail = (flight A s x z, pd 0 (flight A s x) z)

-- Uniform interior estimates and verification of the flight formula.

theorem landing (hn : 10 ≤ n) :
    ∃ D > 0, Ev (∀ s ∈ Icc a b, ∀ x, (Y ι).Has n x →
      ∀ z : X 4, z 0 ∈ Ioo a b → Landing n A s x z D) := by
  obtain ⟨M, _, hM⟩ := h.slab_jet hab
  obtain ⟨C, hC, hc⟩ := h.cost hab hn
  obtain ⟨_, _, hb⟩ := h.bounds hab hn
  obtain ⟨S, hS, g⟩ := LinearEq.synthesize_complex ι hab (by omega : 6 ≤ n) (4 ^ n * M)
  refine ⟨S * C, by positivity, ?_⟩
  evt [hM, hc, hb, h.closed] with hj ho hv ha
  intro s hs x hx
  -- Synthesis on the slab (zero forcing). This starts from the state evolution,
  -- controlled by C times the initial norm, and gives a field u representing it.
  have zero : (fun t : ℝ => ofFields 0 (slice (0 : X 4 → ι → ℂ) t)) = 0 := by
    ext <;> simp [ofFields, slice]
  obtain ⟨u, hu, e, bound⟩ := g (f := 0) (v := fun t => relay A s t x)
    (fun z hz => (hj.jetBound hz).lower (by omega)) (fun t _ => ha.per t)
    (by rw [zero]; exact hv.valid.solves_U hs hx) (hv.valid.cont_U hs hx)
    (fun t ht => ((ho s hs t ht).bd hx.bd).norm_le)
    (fun _ _ => ⟨contDiffAt_const, fun _ _ => by
      simpa using mul_nonneg hC.le ((Y ι).norm_nonneg _ x)⟩)
    (fun _ _ _ _ => rfl)
  -- Thus the formula 'flight' already locally agrees with this u.
  intro z hz'
  have hz := Ioo_subset_Icc_self hz'
  have eval (y : X 4) (hy : y 0 ∈ Icc a b) :
      (relay A s (y 0) x).value y.tail = (u y, pd 0 u y) := by
    rw [← e _ hy]
    have hsynth := (hu.path.has _ hy).fields_state (by omega)
    simpa [State.fields, ydata, slice, X.cons_tail] using congrArg
      (fun v => (v.1 y.tail, v.2 y.tail)) hsynth
  have germ : flight A s x =ᶠ[𝓝 z] u :=
    ((continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem hz')).mono
      fun y hy => congrArg Prod.fst (eval y (Ioo_subset_Icc_self hy))
  refine ⟨hv.valid.U_self hs hx, (ho s hs _ hz).has hx, ?_, ?_, ?_⟩
  · rw [mul_assoc]; exact (bound _ hz).congr germ
  · rw [pds_congr _ germ, Coeff.acc_congr _ germ]
    simpa using hu.eqn z hz
  · rw [germ.self_of_nhds, pd_congr _ germ]
    exact eval _ hz

end Foil
end

-- end internal

namespace Closed

variable {A : LinearEq ι}

-- begin internal

theorem valid (h : Closed ↑n A) (hn : 10 ≤ n) {a b : ℝ} (hab : a < b) :
    LinearEq.Valid A .raw (Icc a b) n := by
  obtain ⟨_, _, hb⟩ := h.foil.bounds hab hn
  exact (Ev.const_iff.mp hb).valid

-- end internal

public theorem relay_relay (h : Closed ↑n A) (hn : 10 ≤ n) (s t u : ℝ)
    {x : State ι} (hx : (Y ι).Has n x) :
    relay A t u (relay A s t x) = relay A s u x := /-impl-/ by
  obtain ⟨a, b, hab, hsub⟩ := slab_of_compact
    ((isCompact_singleton (X := ℝ) (x := s)).insert t |>.insert u)
  have sub := hsub.trans Ioo_subset_Icc_self
  exact (h.valid hn hab).U_U (sub (by simp)) (sub (by simp)) (sub (by simp)) hx

/-- Recentering in time doesn't change the field. -/
public theorem takeoff (h : Closed ↑n A) (hn : 10 ≤ n) (s t : ℝ)
    {x : State ι} (hx : (Y ι).Has n x) :
    flight A t (relay A s t x) = flight A s x := /-impl-/ by
  funext y; unfold flight; rw [h.relay_relay hn _ _ _ hx]

public theorem op (h : Closed ↑n A) (hn : 10 ≤ n) (s t : ℝ) :
    ∃ C, (Y ι).Op n (Y ι) n (relay A s t) C := /-impl-/ by
  obtain ⟨a, b, hab, hs, ht⟩ := slab_two s t
  obtain ⟨C, hC⟩ := (h.valid hn hab).op_U
  exact ⟨C, hC _ (Ioo_subset_Icc_self ht) _ (Ioo_subset_Icc_self hs)⟩

/-- The relay gives a genuine classical solution. -/
public theorem relay {s : ℝ} {x : State ι} (h : Closed ↑n A) (hn : 10 ≤ n)
    (hx : (Y ι).Has n x) : Relay n A s x := /-impl-/ by
  have loc (z : X 4) : ∃ D, Foil.Landing n A s x z D := by
    obtain ⟨a, b, hab, hs, hz⟩ := slab_two s (z 0)
    obtain ⟨D, _, hD⟩ := h.foil.landing hab hn
    exact ⟨D, Ev.const_iff.mp hD s (Ioo_subset_Icc_self hs) x hx z hz⟩
  choose D hD using loc
  refine ⟨(hD 0).self, fun t => (hD (X.cons t 0)).has, fun z _ => (hD z).jets.smooth,
    fun z => (hD z).wave, fun t y => ?_⟩
  simpa using (hD (X.cons t y)).value

end Closed

/-! ## Uniform estimates and finite speed -/

-- begin internal

open Wave.Energy in
theorem finiteSpeed {A : LinearEq ι} {x : State ι} {s t M : ℝ} (hA : Closed 10 A)
    (r : Relay 10 A s x) (hm : 0 < M)
    (hb : ∀ z : X 4, z 0 ∈ uIcc s t →
      ∀ v, Timelike (A.prin z).metric dtCov v → ‖v.tail‖ ≤ M * v 0)
    {y : X 3} (hy : (relay A s t x).value y ≠ 0) :
    ∃ z, ‖z - y‖ ≤ M * |t - s| ∧ x.value z ≠ 0 := by
  by_cases h : t = s
  · subst t
    exact ⟨y, by simp, r.self ▸ hy⟩
  have hr : 0 < M * |t - s| := by positivity
  let d := closure (cone s t y (M * |t - s|) M)
  have hq : Quiet A.prin (flight A s x) (pd 0 (flight A s x)) d :=
    Quiet.of_linear
      ⟨fun z _ => ((hA.reg z trivial).lower (by decide)).fst, fun z _ => hA.good z⟩
      (fun z _ => (hA.reg z trivial).continuousAt.snd.continuousWithinAt)
      (fun z _ => (r.reg z trivial).lower (by decide)) (fun z _ => r.wave z)
  by_contra! ha
  have side (z) (hz : z ∈ d) := hb z ((closure_cone hr).le hz).1
  have top : X.cons t y ∈ d := (closure_cone hr).ge ⟨by simp [slab], by simp⟩
  have e := hq.cone_zero side
    (fun z hz => Prod.ext_iff.mp (show _ = (0 : Pair ι ℂ) from
      (r.value s z).symm.trans (by rw [r.self]; exact ha z hz.le))) top
  exact hy <| (r.value t y).trans (Prod.ext (congrFun e none)
    (by simpa [jet] using congrFun e (some 0)))

-- end internal

/-- Strong convergence at the indicated scale level. -/
public abbrev LevelCv {E : Type} [AddCommGroup E] [Module ℂ E]
    (S : HScale E) (r : ℝ) (x : ℋ E) (y : E) : Prop := S.Lim r @x curU y

namespace Mirror

variable {A : ℋ (LinearEq ι)} {B : LinearEq ι} (h : Mirror A B) {I : Set ℝ}
include h

/-- Uniform slab bounds for the wave evolution theory. -/
public theorem slab_bounds {a b : ℝ} (hab : a < b) (hn : 10 ≤ n) :
    ∃ M N, Ev (LinearEq.Bounds A .raw (Icc a b) n M N) := /-impl-/
  (h.foil n).bounds hab hn

/-- Uniform cone bound on every compact time set. -/
public theorem speed (hI : IsCompact I) : ∃ C > 0, Ev (∀ z : X 4, z 0 ∈ I →
    ∀ v, Timelike (A.prin z).metric dtCov v → ‖v.tail‖ ≤ C * v 0) := /-impl-/ by
  obtain ⟨a, b, hab, hi⟩ := slab_of_compact hI
  obtain ⟨M, _, hM⟩ := (h.foil 0).slab_jet hab
  refine ⟨3 * max 1 M, by positivity, ?_⟩
  evt [hM, h.closed 0] with hM ha
  exact fun z hz _ => Energy.speed_timelike (ha.good z) (le_max_left ..)
    (((norm_fst_le _).trans (hM.norm_le (Ioo_subset_Icc_self (hi hz)))).trans (le_max_right ..))

/-- Uniform finite speed. -/
public theorem range (hI : IsCompact I) : ∃ C > 0, Ev (Range A I C) := /-impl-/ by
  obtain ⟨a, b, _, hi⟩ := slab_of_compact hI
  obtain ⟨C, hC, hc⟩ := h.speed (isCompact_Icc (a := a) (b := b))
  refine ⟨C, hC, ?_⟩
  evt [hc, h.closed 10] with hc ha
  intro x hx s t hs ht y hy
  have sub := hi.trans Ioo_subset_Icc_self
  exact finiteSpeed ha (ha.relay le_rfl hx) hC
    (fun _ hz => hc _ (ordConnected_Icc.uIcc_subset (sub hs) (sub ht) hz)) hy

/-- Uniform finite-time propagation cost and classical derivative estimate. -/
public theorem fare (hn : 10 ≤ n) (hI : IsCompact I) :
    ∃ C > 0, Ev (Fare n A I C) := /-impl-/ by
  obtain ⟨a, b, hab, hi⟩ := slab_of_compact hI
  obtain ⟨C, hC, hc⟩ := (h.foil n).cost hab hn
  obtain ⟨D, _, hd⟩ := (h.foil n).landing hab hn
  refine ⟨max C D, hC.trans_le (le_max_left ..), ?_⟩
  evt [hc, hd] with hc hd
  have sub := hi.trans Ioo_subset_Icc_self
  refine ⟨fun hs ht => (hc _ (sub hs) _ (sub ht)).mono (le_max_left ..), ?_⟩
  intro x hx s hs z hz w hw
  have hj := (hd s (sub hs) x hx z (hi hz)).jets
  exact (hj.pds w (m := 0) (by simpa)).norm_le.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) ((Y ι).norm_nonneg ..))

/-! ## Convergence of evolutions -/

/-- Also use the theory for the constant family. -/
public theorem steady : Mirror B B := /-impl-/
  ⟨fun _ => Ev.const_iff.mpr (h.limit.lower le_top), h.limit,
    fun hc => CvJet.fixed (h.limit.reg _ trivial) hc⟩

variable {S T : ℋ ℝ} {s t : ℝ} {x : ℋ (State ι)} {y : State ι}

/-- Propagate convergent data, even with varying times. -/
public theorem converge (hn : 10 ≤ n) (hx : LevelCv (Y ι) n x y)
    (hs : Cv S s) (ht : Cv T t) : LevelCv (Y ι) n (relay A S T x) (relay B s t y) := /-impl-/ by
  obtain ⟨a, b, hab, hs', ht'⟩ := slab_two s t
  obtain ⟨_, _, hb⟩ := h.slab_bounds hab hn
  have hv : LinearEq.Valid B .raw (Icc a b) (n + 1 : ℝ) := by
    simpa using (h.foil (n + 1)).limit.valid (by omega) hab
  have star := LinearEq.strongStarAt_U (a := @A) hb hv (fun _ => by positivity) n
    (by exact_mod_cast (show 4 ≤ n by omega)) (fun _ => sub_le_self _ zero_le_one)
    (fun _ => (h.foil n).cvSlab.slice_same ((h.closed n).mono fun h t _ => h.per t)
      (fun t _ => h.limit.per t))
    (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self hs')
    (ht.mono_right (nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht'.1 ht'.2)).ge)
    (hs.mono_right (nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs'.1 hs'.2)).ge)
  -- Strong-star in particular gives strong convergence; unpack.
  apply (HScale.lim_val_iff.mpr (star.clm_apply hx.pack)).congr'
  · filter_upwards [h.closed n, hx.ev] with i hc hx
    obtain ⟨_, ho⟩ := hc.op hn (@S i) (@T i)
    exact (ho.asCLM_val _).trans (congrArg _ hx.pack_val)
  · obtain ⟨_, ho⟩ := (h.foil n).limit.op hn s t
    exact (ho.asCLM_val _).trans (congrArg _ hx.has.pack_val)

-- begin internal

theorem values (hn : 10 ≤ n) (hx : LevelCv (Y ι) n x y)
    (hs : Cv S s) (z : X 4) : Cv (flight A S x z) (flight B s y z) := by
  have hl := h.converge hn hx hs (t := z 0) cv_const
  refine tendsto_pi_nhds.mpr fun i => ?_
  -- Sobolev controls pointwise.
  have hn' : (↑(3 : ℕ) : ℝ) / 2 < n :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hn)
  obtain ⟨C, _, hc⟩ := Torus.cBd_syn_of_bd 3 0 (s := n) (by simpa using hn')
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbound := hl.tendsto.const_mul C
  rw [mul_zero] at hbound
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbound
  filter_upwards [hl.ev] with j hj
  simp only [dist_eq_norm, flight, State.value]
  rw [← Pi.sub_apply, ← Torus.syn_sub ((hj.y1 i).tor_summable hn')
    ((hl.has.y1 i).tor_summable hn')]
  exact (hc ((hj.sub hl.has).bd.y1 i)).bound [] le_rfl _

-- end internal

/-- Jet convergence of flights, by spare derivative and pointwise convergence. -/
public theorem converge_jet (hn : 10 ≤ n) (hx : LevelCv (Y ι) n x y) (hs : Cv S s)
    {z : ℋ (X 4)} {v : X 4} (hz : Cv z v) :
    CvJet ↑(n - 4) (flight A S x) z (flight B s y) v := /-impl-/ by
  refine cvJet_of_pointwise isOpen_univ (fun z _ w hw => ?_) (fun _ _ => h.values hn hx hs _)
    v trivial z hz
  -- Uniform bounds including the spare order: landing on a large slab.
  obtain ⟨a, b, hab, hs', hz'⟩ := slab_two s (z 0)
  obtain ⟨C, _, hc⟩ := (h.foil n).landing hab hn
  have hsEv := hs.eventually (Icc_mem_nhds hs'.1 hs'.2)
  have hwEv := (tendsto_pi_nhds.mp hw 0).eventually (Ioo_mem_nhds hz'.1 hz'.2)
  rw [show ((n - 4 : ℕ) : ℕ∞) + 1 = ↑(n - 3) by exact_mod_cast (show n - 4 + 1 = n - 3 by omega)]
  refine Gauge.Sym.of_jetBound ?_ (Cv.dom (hx.norm.const_mul C))
  evt [hc, hx.ev, hsEv, hwEv] with hc hx hs hw
  exact (hc _ hs _ hx _ hw).jets

end Mirror

/-! ## From local to closed equations -/

open scoped ContDiff

/-- A smooth spatially periodic clamping map to tuck fields onto the torus:
respects time shifts, lands in the tube, doesn't change anything at half radius. -/
public theorem Mirror.exists_tuck (z : X 3) {r : ℝ} (hr : 0 < r) (hπ : r ≤ Real.pi) :
    ∃ F : X 4 → X 4, ContDiff ℝ ∞ F ∧ (∀ t, Torus.Per (slice F t)) ∧
      (∀ x t, F (x + X.cons t 0) = F x + X.cons t 0) ∧
      (∀ x, dist (F x).tail z < r) ∧
      (∀ x, dist x.tail z ≤ r / 2 → F x = x) := /-impl-/ by
  obtain ⟨q, h, hp⟩ := Energy.Wrap.wave (d := 3) hr hπ
  refine ⟨fun x => X.cons (x 0) (Energy.Wrap.center q z x.tail),
    X.contDiff_cons.comp ((contDiff_apply ℝ ℝ 0).prodMk
      ((h.c_smooth z).comp X.contDiff_tail)), ?_, ?_, ?_, ?_⟩
  · intro t y k; simp [slice, Energy.Wrap.center_per hp z y k]
  · intro x t; simp [← X.cons_add]
  · intro x; simpa using h.c_dist_lt z x.tail
  · intro x hx; simp [h.c_eq hx]

-- begin internal

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d u : Set (X 4)} {B : LinearEq ι}

/-- Extension (without constraints on values) preserving convergence. -/
theorem spread {k : ℕ∞} {F : ℋ (X 4 → E)} {f : X 4 → E}
    (hd : IsCompact d) (ht : ∀ x ∈ d, ‖x.tail‖ ≤ 1) (hu : IsOpen u) (hs : d ⊆ u)
    (hc : ∀ {x : ℋ (X 4)} {y}, Cv x y → y ∈ u → CvJet k F x f y) :
    ∃ (G : ℋ (X 4 → E)) (g : X 4 → E), Ev (EqOn G F d ∧ ∀ t, Torus.Per (slice G t)) ∧
      EqOn g f d ∧ (∀ t, Torus.Per (slice g t)) ∧ (∀ n : ℕ, n ≤ k → Ev (COn n G univ)) ∧
      (∀ {x : ℋ (X 4)} {y}, Cv x y → CvJet k G x g y) := by
  -- Cut off with support in a compact K still within the patch of convergence.
  obtain ⟨χ, hχ, hK, hKu, h1, _⟩ := cutoff_compact hd hu hs
  let K := tsupport χ
  change IsCompact K at hK
  let cut (f : X 4 → E) := fun x => χ x • f x
  have off (f : X 4 → E) {x} (hx : x ∉ K) : cut f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [cut, hy]
  have cv {x : ℋ (X 4)} {y} (h : Cv x y) : CvJet k (cut F) x (cut f) y := by
    by_cases hy : y ∈ K
    · exact ((CvJet.fixed hχ.contDiffAt h).lower le_top).smul (hc h (hKu hy))
    · refine (CvJet.fixed contDiffAt_const h).congr ?_ (off f hy)
      evt [h.eventually (hK.isClosed.isOpen_compl.mem_nhds hy)] with hx
      exact off F hx
  obtain ⟨tuck, reg, per_tuck, -, -, same_tuck⟩ :=
    Mirror.exists_tuck 0 (by norm_num) Real.two_le_pi
  have reg_tuck (k : ℕ∞) : ContDiff ℝ k tuck :=
    reg.of_le (WithTop.coe_le_coe.mpr le_top)
  have per (f) (t) : Torus.Per (slice (cut f ∘ tuck) t) := (per_tuck t).comp _
  have eq (f) : EqOn (cut f ∘ tuck) f d := by
    intro x hx
    simp [same_tuck x (by simpa using ht x hx), cut, (h1 x hx).self_of_nhds]
  refine ⟨_, _, Ev.all ⟨eq F, per F⟩, eq f, per f, ?_, ?_⟩
  · intro n hn
    -- Global regularity (order n) of the cut: for points in K pass to a limit there.
    have hr : Ev (COn n (cut F) univ) := by
      refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun _ => ?_
      by_cases hx : Ev (x ∈ K)
      · obtain ⟨_, _, h⟩ := exists_cv_mem hK hx
        exact (cv h).uc n hn
      · evt [Ev.not_iff.mpr hx] with hx
        exact contDiffAt_const.congr_of_eventuallyEq (off F hx)
    exact hr.mono fun hr x _ => (hr _ trivial).comp x (reg_tuck _).contDiffAt
  · intro x y hx
    have hj := CvJet.fixed (reg_tuck k).contDiffAt hx
    exact (cv hj.val).comp hj

-- Also use spread for a single field (constant family).

theorem force_ext (hd : IsCompact d) (ht : ∀ x ∈ d, ‖x.tail‖ ≤ 1)
    {f : X 4 → E} (hf : COn n f d) :
    ∃ g, COn n g univ ∧ (∀ t, Torus.Per (slice g t)) ∧ EqOn g f d := by
  let u := interior {x | CAt n f x}
  have hs : d ⊆ u := fun x hx => mem_interior_iff_mem_nhds.mpr ((hf x hx).eventually (by simp))
  obtain ⟨_, g, _, e, hp, _, cv⟩ := spread hd ht isOpen_interior hs
    (fun h hy => CvJet.fixed (show CAt n f _ from interior_subset hy) h)
  exact ⟨g, fun _ _ => (cv cv_const).reg, hp, e⟩

/-- Clip coefficients smoothly to good ones. No change for already good ones
near the compact range of interest. -/
theorem clip_eqn (hd : IsCompact d) (hc : ContinuousOn B d)
    (hg : ∀ x ∈ d, (B x).p.Good) :
    ∃ g : Coeff ι → Coeff ι, ContDiff ℝ ∞ g ∧ (∀ y, (g y).p.Good) ∧
      (∀ x ∈ d, ∀ᶠ y in 𝓝 (B x), y.p.Good → g y = y) := by
  obtain ⟨g, hr, hg, he⟩ := WP.exists_clip (hd.image_of_continuousOn hc.fst)
    (by rintro _ ⟨x, hx, rfl⟩; exact hg _ hx)
  refine ⟨fun y => (g y.1, y.2), (hr.comp contDiff_fst).prodMk contDiff_snd,
    fun _ => hg _, fun x hx => ?_⟩
  filter_upwards [continuousAt_fst.eventually (he _ ⟨x, hx, rfl⟩)] with y hy h
  exact Prod.ext (hy h.1) rfl

theorem clip_closed {g : Coeff ι → Coeff ι} (gr : ContDiff ℝ ∞ g)
    (gg : ∀ y, (g y).p.Good) {k : ℕ∞} (hb : COn k B univ)
    (hp : ∀ t, Torus.Per (slice B t)) : Closed k (g ∘ B) :=
  ⟨fun x hx => (gr.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp x (hb x hx),
    fun _ => gg _, fun t => (hp t).comp g⟩

theorem closed_ext (hd : IsCompact d) (ht : ∀ x ∈ d, ‖x.tail‖ ≤ 1)
    (hc : COn n B d) (hg : ∀ x ∈ d, (B x).p.Good) :
    ∃ A, Closed n A ∧ EqOn A B d := by
  obtain ⟨g, gr, gg, ge⟩ := clip_eqn hd hc.continuousOn hg
  obtain ⟨f, hf, hp, he⟩ := force_ext hd ht hc
  refine ⟨g ∘ f, clip_closed gr gg hf hp, fun x hx => ?_⟩
  rw [Function.comp_apply, he hx]
  exact (ge x hx).self_of_nhds (hg x hx)

end

-- end internal

/-- Pointwise criterion on a patch: smooth jet convergence and principal parts good. -/
public structure Mirror.At (A : ℋ (LinearEq ι)) (x : ℋ (X 4))
    (B : LinearEq ι) (y : X 4) : Prop where
  jet : CvJet ⊤ A x B y
  good : Ev (A x).p.Good
  limit : (B y).p.Good

/-- Extension of a locally smoothly converging family to a closed model.
Agreement on any fixed suitable compact. Cut off on a neighborhood,
tuck to the torus, then clip smoothly in coefficient space to restore
good principal parts. -/
public theorem Mirror.extend {d u : Set (X 4)} {A : ℋ (LinearEq ι)} {B : LinearEq ι}
    (hd : IsCompact d) (ht : ∀ x ∈ d, ‖x.tail‖ ≤ 1)
    (hu : IsOpen u) (hs : d ⊆ u)
    (hc : ∀ {x : ℋ (X 4)} {y}, Cv x y → y ∈ u → Mirror.At A x B y) :
    ∃ (A' : ℋ (LinearEq ι)) (B' : LinearEq ι),
      Mirror A' B' ∧ Ev (EqOn A' A d) ∧ EqOn B' B d := /-impl-/ by
  have hb (x) (hx : x ∈ d) := (hc cv_const (hs hx)).limit
  obtain ⟨g, gr, gg, ge⟩ := clip_eqn hd
    (fun x hx => (hc cv_const (hs hx)).jet.reg.continuousAt.continuousWithinAt) hb
  obtain ⟨A', B', ha, he, hp, hr, cv⟩ := spread hd ht hu hs (fun h hy => (hc h hy).jet)
  refine ⟨g ∘ A', g ∘ B', ⟨?_, clip_closed gr gg (fun _ _ => (cv cv_const).reg) hp,
    fun h => (cv h).smooth gr.contDiffAt⟩, ?_, ?_⟩
  · intro n
    evt [ha, hr n le_top] with ha hr
    exact clip_closed gr gg hr ha.2
  · -- Clip keeps equality on d: tested at any point of d,
    -- the original equation is good and converges into B '' d.
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨y, hy, hxy⟩ := exists_cv_mem hd hx
    have h := hc hxy (hs hy)
    evt [ha, hx, h.jet.val.eventually (ge _ hy), h.good] with ha hx he hg
    rw [Function.comp_apply, ha.1 hx]
    exact he hg
  · intro x hx
    rw [Function.comp_apply, he hx]; exact (ge x hx).self_of_nhds (hb x hx)

/-- On any suitable compact spacetime set, get a classical solution. Cauchy data
on any slice (even disjoint from the set). Proof by torus extension. -/
public theorem cauchy (hn : 10 ≤ n) {d : Set (X 4)} (hd : IsCompact d) (hd' : ∀ x ∈ d, ‖x.tail‖ ≤ 1)
    {A : LinearEq ι} (ha : COn n A d) (hg : ∀ x ∈ d, (A x).p.Good)
    {f : X 4 → ι → ℂ} (hf : COn n f d) {v : X 3 → Pair ι ℂ} (hv : COn n v univ) (t : ℝ) :
    ∃ u : X 4 → ι → ℂ, COn ↑(n - 3) u univ ∧
      (∀ x ∈ d, pds [0, 0] u x = (A x).acc u x + f x) ∧
      ∀ y, ‖y‖ ≤ 1 → (u (X.cons t y), pd 0 u (X.cons t y)) = v y := /-impl-/ by
  obtain ⟨B, hb, eb⟩ := closed_ext hd hd' ha hg
  obtain ⟨g, hr, hp, eg⟩ := force_ext hd hd' hf
  obtain ⟨w, hw, wp⟩ := Energy.Wrap.wave (d := 3) (by norm_num) Real.two_le_pi
  have reg : COn n (v ∘ w) univ :=
    fun y _ => (hv _ trivial).comp y (hw.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have lo : (↑(n - 3) : ℕ∞) + 3 ≤ n := by exact_mod_cast (show n - 3 + 3 ≤ n by omega)
  have hi : (3 : ℕ∞) ≤ ↑(n - 3) := by exact_mod_cast (show 3 ≤ n - 3 by omega)
  obtain ⟨u, hu, -, wave, du, dv⟩ := LinearEq.exists_classical_global hi
    (hb.reg.lower lo) hb.per hb.good (hr.lower lo) hp
    (fun y hy => ((reg y hy).lower lo).fst) (fun y hy => ((reg y hy).lower lo).snd)
    (wp.comp (Prod.fst ∘ v)) (wp.comp (Prod.snd ∘ v)) t
  refine ⟨u, hu, fun x hx => ?_, fun y hy => ?_⟩
  · rw [wave, eb hx, eg hx]
  · change (slice u t y, slice (pd 0 u) t y) = _
    rw [du, dv]
    change v (w y) = _
    rw [hw.eq y (by simpa)]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
