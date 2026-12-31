module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction
public import OAI.Analysis.AsymptoticField.TimeDuringRest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Layout

/-!
# Playback

On realization of the book, verify synchronization: the pressure
identities. Play the scripts of the layout against probes and
detect that the resulting densities are correct. This includes the
wake test (extended suffix), and external pins where only one
reading is taken.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.RibbonResponse OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.KernelSynthesis
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Detecting density identities with trace-free probes
-/

section

open Matrix Index
open scoped Topology

variable {c : Chart} {x : AsymptoticVector3}

/-- Probe a density on a suffix. -/
def response (a : 𝓡) (m f : 𝓡 → AsymptoticMatrix3) : 𝓡 :=
  intervalIntegral a finish fun t => contract (f t) (m t)

/-- Restrict to any subinterval carrying the probe. -/
lemma response_on_support {a : 𝓡} {m : 𝓡 → AsymptoticMatrix3}
    {g : 𝓡 → AsymptoticMatrix3} (n : NearlyInternalOn g (Icc a finish))
    (hm : NearlyInternalOn m (Icc a finish)) {u v}
    (hu : u ∈ Icc a finish) (hv : v ∈ Icc a finish)
    (hs : ∀ t ∈ Icc a finish, m t ≠ 0 → t ∈ Icc u v) :
    response a m g = intervalIntegral u v (fun t => contract (g t) (m t)) :=
  have l := hu.1.trans hu.2
  (ni_contract n hm).intervalIntegral_eq_of_support ordConnected_Icc
    (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) hu hv
    (fun t ht ne => ⟨ht, hs _ ht (fun e => ne (by rw [e, contract_zero]))⟩)

/-- Weighted sum across a density family. -/
def combo {I : Type} [Index I] (d : I → 𝓡 → AsymptoticMatrix3) (w : I → 𝓡) (t : 𝓡) :=
  total fun i => w i • d i t

variable [Params]

/-- The axis does not collapse in the pressure interval. -/
def AxisPresent (c : Chart) (x : AsymptoticVector3) := ∀ t ∈ span, (c.axes (t, x)).d ≠ 0

/-- Detect a zero density. First test against a scalar probe times a
constant trace-free matrix Z, to see that the contraction with Z
vanishes throughout the interval. Then, pointwise, the trace-free
matrix tests suffice by the plane condition. -/
lemma fundamental (axis : AxisPresent c x) {F : 𝓡 → AsymptoticMatrix3}
    (ni : NearlyInternalOn F span) (plane : ∀ t ∈ span, F t *ᵥ (c.axes (t, x)).d = 0)
    (h : ∀ m, Probe c start m → response start m F = 0)
    {t} (ht : t ∈ span) : F t = 0 := by
  have tf (Z : AsymptoticMatrix3) (hz : Z.trace = 0) : contract (F t) Z = 0 := by
    let g u := contract (F u) Z
    have ng : NearlyInternalOn g span := (contraction_ni Z).after ni
    let v u := (u - start) * g u
    have nv := (NearlyInternalOn.id.sub (NearlyInternalOn.const start)).mul ng
    let m u := v (max start u) • Z
    have mp : Probe c start m :=
      ⟨(nv.comp ((NearlyInternalOn.const start).max NearlyInternalOn.id)
          fun _ hu => ⟨le_max_left .., max_le start_lt_finish.le hu.2⟩).smul (.const Z),
        fun _ _ => by simp [m, hz],
        fun _ hu => by simp [m, v, max_eq_left hu.2]⟩

    have zero : intervalIntegral start finish (fun u => (u - start) * (g u * g u)) = 0 := by
      refine Eq.trans (intervalIntegral_congr ?_) (h m mp)
      rw [uIcc_of_le start_lt_finish.le]
      intro u hu
      dsimp only [m, v, g]
      rw [contract_smul, max_eq_right hu.1, mul_assoc]
    have eq : EqOn g (fun _ => 0) (Ioc start finish) := by
      intro u hu
      by_contra n
      refine (intervalIntegral_pos start_lt_finish
        ((NearlyInternalOn.id.sub (.const start)).mul (ng.mul ng)) ?_
        ⟨u, Ioc_subset_Icc_self hu, mul_pos (sub_pos.mpr hu.1) (mul_self_pos.mpr n)⟩).ne' zero
      exact fun _ hu => mul_nonneg (sub_nonneg.mpr hu.1) (mul_self_nonneg _)
    exact eq.of_subset_closure ng.continuousOn continuousOn_const Ioc_subset_Icc_self
      (closure_Ioc start_lt_finish.ne).ge ht
  refine contract_ext fun Z => ?_
  let d := (c.axes (t, x)).d
  have tr : (1 - screen d).trace = 1 := by
    rw [trace_sub, trace_screen (axis t ht)]
    norm_num
  have e := tf (Z - Z.trace • (1 - screen d)) (by rw [trace_sub, trace_smul, tr]; simp)
  rw [contract_sub, contract_smul, screen, sub_sub_cancel, contract_smul,
    contract_comm (F t) (vecMulVec d d), outer_contract, plane t ht,
    zero_dotProduct, mul_zero, mul_zero, sub_zero] at e
  exact e.trans (zero_contract Z).symm

variable {I J : Type} [Index I] [Index J] {m : 𝓡 → AsymptoticMatrix3}

/-- Densities on a suitable suffix. -/
structure Testable (c : Chart) (x : AsymptoticVector3) (a : 𝓡) (d : I → 𝓡 → AsymptoticMatrix3) : Prop
    extends Cast.Side c x a d where
  axis : AxisPresent c x
  begin : a ∈ Icc c.launch start

namespace Testable

variable {a b : 𝓡} {d : I → 𝓡 → AsymptoticMatrix3} (h : Testable c x a d)
include h

lemma span_sub : span ⊆ Icc a finish := Icc_subset_Icc_left h.begin.2
lemma tape : Icc a finish ⊆ c.tape := Icc_subset_Icc_left h.begin.1
lemma le : a ≤ finish := h.begin.2.trans start_lt_finish.le

lemma var_time {t} (ht : t ∈ Icc a finish) : Varies (fun i => d i t) :=
  h.joint.comp (NearlyInternalOn.id.prod (.const t)) fun _ hi => ⟨hi, ht⟩

lemma var_detect {t} (ht : t ∈ span) (Z) : Varies (fun i => contract (d i t) Z) :=
  (contraction_ni Z).after (h.var_time (h.span_sub ht))

lemma ni (i) : NearlyInternalOn (d i) (Icc a finish) := by
  simpa only [decode_encode] using
    h.joint.comp ((NearlyInternalOn.const (encode i)).prod (NearlyInternalOn.id (S := Icc a finish)))
      (fun _ ht => ⟨Index.mem _, ht⟩)

lemma response_varies (hm : NearlyInternalOn m c.tape) : Varies (fun i => response a m (d i)) := by
  refine NearlyInternalOn.intervalIntegral_const ?_
  rw [uIcc_of_le h.le]
  exact ni_contract h.joint (hm.comp NearlyInternalOn.id.snd (fun _ hp => h.tape hp.2))

lemma scale {w : I → 𝓡} (v : Varies w) :
    Testable c x a (fun i t => w i • d i t) :=
  { h with
    joint := (v.ni.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)).smul h.joint
    plane := fun i t ht => by rw [smul_mulVec, h.plane i t ht, smul_zero] }

lemma response_scale (hm : NearlyInternalOn m c.tape) (i) (w : 𝓡) :
    response a m (fun t => w • d i t) = w * response a m (d i) := by
  unfold response
  simp only [smul_contract]
  exact intervalIntegral_const_mul
    ((ni_contract (h.ni i) (hm.mono h.tape)).mono (uIcc_of_le h.le).le) w

variable {w : I → 𝓡} (v : Varies w)
include v

lemma weighted : NearlyInternalOn (fun p => w (decode p.2) • d (decode p.2) p.1)
    (Icc a finish ×ˢ (count I).idx) :=
  (h.scale v).joint.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
    (fun _ hp => ⟨hp.2, hp.1⟩)

lemma ni_combo : NearlyInternalOn (combo d w) (Icc a finish) :=
  (h.weighted v).isum

lemma combo_plane {t} (ht : t ∈ span) : combo d w t *ᵥ (c.axes (t, x)).d = 0 := by
  rw [combo, ← total_map (v.smul (h.var_time (h.span_sub ht))) (NearlyInternalOn.id.mulVec (.const _))
    (fun _ _ => sub_mulVec ..)]
  simp only [smul_mulVec, h.plane _ t ht, smul_zero, total_zero]

/-- Test the combination of densities. The densities are available
on a longer suffix `[a, finish]`, where we can interchange
integral and sum; our probe is silent through `start`. -/
lemma test (hm : Probe c start m) :
    response start m (combo d w) = total fun i => w i * response a m (d i) := by
  let f t i := contract (w i • d i t) (m t)
  have n := hm.ni.mono h.tape
  have s := (uIcc_of_le h.le).le
  calc
    _ = response a m (combo d w) :=
      (response_on_support (h.ni_combo v) n ⟨h.begin.2, start_lt_finish.le⟩ (right_mem_Icc.mpr h.le)
        (fun _ ht ne =>
          ⟨le_of_not_gt fun l => ne (hm.silent _ ⟨h.begin.1.trans ht.1, l.le⟩), ht.2⟩)).symm
    _ = intervalIntegral a finish (fun t => total (f t)) :=
      intervalIntegral_congr fun _ ht => dual_sum (v.smul (h.var_time (s ht))) _
    _ = (total fun i => intervalIntegral a finish (fun t => f t i)) :=
      intervalIntegral_isum
        ((ni_contract (h.weighted v) (n.comp NearlyInternalOn.id.fst (fun _ hp => hp.1))).mono
        (prod_mono s Subset.rfl))
    _ = _ := congrArg total (funext fun i => h.response_scale hm.ni i _)

lemma identify_zero {t} (ht : t ∈ span)
    (off : ∀ m, Probe c start m → (total fun i => w i * response a m (d i)) = 0) :
    combo d w t = 0 :=
  fundamental h.axis ((h.ni_combo v).mono h.span_sub) (fun _ => h.combo_plane v)
    (fun _ hm => (h.test v hm).trans (off _ hm)) ht

/-- Equal readings on admissible probes give equal densities. -/
lemma identify {e : J → 𝓡 → AsymptoticMatrix3} {u : J → 𝓡} (k : Testable c x b e) (q : Varies u)
    {t} (ht : t ∈ span)
    (eq : ∀ m, Probe c start m →
      (total fun i => w i * response a m (d i)) = total fun j => u j * response b m (e j)) :
    combo d w t = combo e u t := by
  have n := (h.ni_combo v).mono h.span_sub
  have m := (k.ni_combo q).mono k.span_sub
  refine sub_eq_zero.mp (fundamental h.axis (n.sub m) (fun _ hz => by
    rw [sub_mulVec, h.combo_plane v hz, k.combo_plane q hz, sub_zero]) ?_ ht)

  intro _ hm
  have p := hm.ni.mono (h.span_sub.trans h.tape)
  have r : uIcc start finish ⊆ span := (uIcc_of_le start_lt_finish.le).le
  have g := eq _ hm
  rw [← h.test v hm, ← k.test q hm] at g
  unfold response
  simp only [sub_contract]
  rw [intervalIntegral_sub ((ni_contract n p).mono r) ((ni_contract m p).mono r)]
  exact sub_eq_zero.mpr g

lemma scalar {t} (ht : t ∈ span) (Z) :
    contract (combo d w t) Z = total fun i => contract (d i t) Z * w i := by
  rw [combo, dual_sum (v.smul (h.var_time (h.span_sub ht)))]
  exact congrArg total (funext fun i => (smul_contract ..).trans (mul_comm ..))

end Testable

/-- Compare two realizations giving the same product readings (on all
admissible probe pairs). Apply `identify` twice to see that the
kernels agree. -/
lemma kernel {A : Cast I} {B : Cast J} {a b}
    (h : Testable c x a A.sensor) (k : Testable c x a A.actor)
    (j : Testable c x b B.sensor) (l : Testable c x b B.actor)
    (eq : ∀ m, Probe c start m → ∀ n, Probe c start n →
      (total fun i => response a m (A.sensor i) * response a n (A.actor i)) =
        total fun i => response b m (B.sensor i) * response b n (B.actor i))
    {t} (ht : t ∈ span) {s} (hs : s ∈ span) (Z) :
    combo A.sensor (fun i => contract (A.actor i t) Z) s =
      combo B.sensor (fun i => contract (B.actor i t) Z) s := by
  refine h.identify (k.var_detect ht Z) j (l.var_detect ht Z) hs fun m hm => ?_
  have v := h.response_varies hm.ni
  have q := j.response_varies hm.ni
  rw [← k.scalar v ht, ← l.scalar q ht, k.identify v l q ht (eq m hm)]

end

/-!
## Playback of the scripts
-/

open Index ShearTransfer Lift

/-- Pull out a constant coefficient, when the available
near-internality proof is on the side *before* pulling out. -/
lemma take_factor {I : Type} [Index I] {r : I → 𝓡} (hr : Varies r)
    {w g : I → 𝓡} {z} (hz : ShearTransfer.pair w g = z) (a : 𝓡)
    (h : ∀ i, r i = a * (w i * g i)) :
    total r = a * z := by
  by_cases t : a = 0
  · simp only [t, zero_mul] at h ⊢
    rw [funext h, total_zero]
  apply (inv_mul_eq_iff_eq_mul₀ t).mp
  rw [← smul_eq_mul, ← total_smul hr, ← hz, ShearTransfer.pair]
  simp [h, t]

attribute [local instance] Slope.organ
variable [p : Params]
attribute [local instance] kit

variable {J σ : Type} [Index J] [Index σ]

namespace Desk
variable (d : Desk J σ) {x : AsymptoticVector3}

/-- Sum over bins, flags and scripts. -/
lemma assemble (hx : x ∈ d.c.U)
    {r : Branch J → 𝓡} (hr : Varies r)
    (L R : J → Fin 2 → 𝓡)
    (h : ∀ (i : Date J) k j,
      Varies (fun y => r (i, (k, j), y)) →
      (total fun y => r (i, (k, j), y)) = d.pay i x * (L i.1 k * R i.1 j)) :
    total r = total fun i => (∑ k, L i k) * (d.S.weight i x * ∑ j, R i j) := by
  rw [total_prod hr, total_prod hr.total]
  refine congrArg total (funext fun i => ?_)
  have v := (d.cover.price.store.varies hx).pull ((Change.const i).prod Change.id)
  refine Eq.trans ?_ ((total_smul_const v ((∑ k, L i k) *
    (d.S.weight i x * ∑ j, R i j))).trans (by rw [d.cover.cover i x hx, one_smul]))
  refine congrArg total (funext fun k => ?_)
  have u : Varies (fun y : Flags × FourSteps => r ((i, k), y)) :=
    hr.pull ((Change.const (i, k)).prod Change.id)
  have s (j l) := h (i, k) j l (u.pull ((Change.const (j, l)).prod Change.id))
  change total (fun y : Flags × FourSteps => r ((i, k), y)) = _
  rw [total_prod u, total_fintype, Fintype.sum_prod_type]
  simp only [s, ← Finset.mul_sum, ← Finset.sum_mul, pay, smul_eq_mul]
  ac_rfl

/-- Target densities. -/
def target (x : AsymptoticVector3) : Cast J where
  sensor i t := d.S.microphone d.c i (t, x)
  actor i t := d.S.speaker d.c i (t, x)

/-- Actor density without weight. -/
abbrev unweighted (x) (i) (t) := d.c.extend start (d.S.actor i) (t, x)

/-- A realization, at one place. -/
structure Recording where
  q : d.Programming
  x : AsymptoticVector3
  hx : x ∈ d.c.U
  l : Loop
  wake : Wake d.c l
  D : Cast (Branch J)
  cast : D.Testimony d.c x l.a q.book d.O

namespace Recording
variable {d} (s : d.Recording)

lemma begin : s.l.a ∈ Icc d.c.launch start :=
  ⟨(le_add_of_nonneg_right margin_pos.le).trans s.wake.left.1,
    s.wake.left.2.trans (hand_strictMono.monotone (by norm_num))⟩

lemma probe {m} (h : Probe d.c start m) : Probe d.c s.l.a m :=
  ⟨h.ni, h.trace, fun t ht => h.silent t (Icc_subset_Icc_right s.begin.2 ht)⟩

lemma detect : AxisPresent d.c s.x :=
  fun t ht => (d.stage.valid (t, s.x) ⟨d.stage.span_tape ht, s.hx⟩).d_ne

lemma ready {g} (h : Cast.Side (ι := J) d.c s.x start g) : Testable d.c s.x start g :=
  ⟨h, s.detect, ⟨d.stage.start_tape.1, le_rfl⟩⟩

lemma sensor : Testable d.c s.x s.l.a s.D.sensor := ⟨s.cast.sensor, s.detect, s.begin⟩
lemma actor : Testable d.c s.x s.l.a s.D.actor := ⟨s.cast.actor, s.detect, s.begin⟩

lemma mic : Testable d.c s.x start (d.target s.x).sensor := s.ready (d.hear.density s.x s.hx)
lemma pre : Testable d.c s.x start (d.unweighted s.x) := s.ready (d.sound.density s.x s.hx)
lemma speaker : Testable d.c s.x start (d.target s.x).actor :=
  s.pre.scale (d.source.weight.store.varies s.hx)

variable {m n : 𝓡 → AsymptoticMatrix3}

abbrev L (m) i k := d.c.pick k s.x false (d.left.wave k i s.x) m
abbrev R (m) i k := d.c.pick k s.x true (d.right.wave k i s.x) m

/-- Reduce a sum of readings across all scripts to the target actuator
readings, given a factorization inside each bin and flag pair. -/
lemma play {r : Branch J → 𝓡} (hr : Varies r)
    (hn : Probe d.c start n) (f : J → Fin 2 → 𝓡) {g : J → 𝓡}
    (goal : ∀ i, ∑ k, f i k = g i)
    (parts : ∀ (i : Date J) k j,
      Varies (fun y => r (i, (k, j), y)) →
      (total fun y => r (i, (k, j), y)) = d.pay i s.x * (f i.1 k * s.R n i.1 j)) :
    total r = total fun i => g i * response start n ((d.target s.x).actor i) := by
  rw [d.assemble s.hx hr f (s.R n) parts]
  refine congrArg total (funext fun i => ?_)
  have a : ∑ k, s.R n i k = response start n (d.unweighted s.x i) :=
    d.sound.exact i s.x s.hx n hn
  rw [goal, a]
  exact congrArg _ (s.pre.response_scale hn.ni i _).symm

/-- Actuator response at all scripts in use. -/
lemma positive {i : Branch J} (hn : Probe d.c start n) (u : s.q.book.Used i s.x) :
    response s.l.a n (s.D.actor i) = s.q.book.read d.c s.x d.O i true n :=
  s.cast.positive i u _ (s.probe hn)

/-- Product of responses at each script. -/
lemma both (hm : Probe d.c s.l.a m) (hn : Probe d.c start n) (i : Branch J) :
    response s.l.a m (s.D.sensor i) * response s.l.a n (s.D.actor i) =
      s.q.book.coeff i s.x *
        (s.q.book.read d.c s.x d.O i false m * s.q.book.read d.c s.x d.O i true n) := by
  have e := s.cast.negative i m hm
  rw [response, e, mul_assoc]
  by_cases h : s.q.book.coeff i s.x = 0
  · rw [h, zero_mul, zero_mul]
  · rw [s.positive hn (.inl h)]

/-- Paired identity with general test in the wake window. -/
lemma pair (hm : Probe d.c s.l.a m) (hn : Probe d.c start n) {g : J → 𝓡}
    (goal : ∀ i, d.left.test d.c false i s.x m = g i) :
    (total fun i => response s.l.a m (s.D.sensor i) * response s.l.a n (s.D.actor i)) =
      total fun i => g i * response start n ((d.target s.x).actor i) := by
  refine s.play ((s.sensor.response_varies hm.ni).mul (s.actor.response_varies hn.ni)) hn (s.L m)
    goal fun i k j hr => take_factor hr (s.q.transcript i k j s.x s.hx hm hn).1 _ fun y => ?_
  exact (s.both hm hn _).trans (mul_assoc _ _ _)

lemma kernels {t} (ht : t ∈ span) {u} (hu : u ∈ span) (Z) :
    combo s.D.sensor (fun i => contract (s.D.actor i t) Z) u =
      combo (d.target s.x).sensor (fun i => contract ((d.target s.x).actor i t) Z) u :=
  kernel s.sensor s.actor s.mic s.speaker
    (fun _ hm _ hn => s.pair (s.probe hm) hn (fun i => d.hear.exact i s.x s.hx _ hm)) ht hu Z

/-- Test a low beat against all actuator probes. The paired
identity applies once we extend the beat to be a probe, and
gives zero because the corresponding sensor pickup vanishes.
We conclude on the actuator side by identification. -/
lemma kill (bm : s.l.Beat m)
    (tr : ∀ u ∈ s.l.span, (m u).trace = 0) (a : m s.l.a = 0) (b : m s.l.b = 0)
    {t} (ht : t ∈ span) :
    combo s.D.actor (fun i => intervalIntegral s.l.a s.l.b
      (fun u => contract (s.D.sensor i u) (m u))) t = 0 := by
  let v u := m (peg s.l.a s.l.b u)
  have p := peg_mem s.l.order
  have hv : Probe d.c s.l.a v :=
    ⟨bm.reg.ni.comp ((NearlyInternalOn.const _).min
      ((NearlyInternalOn.const _).max NearlyInternalOn.id))
        (fun u _ => s.l.ord.out s.l.left s.l.right (p u)),
      fun u _ => tr _ (p u), fun _ hu => by dsimp [v]; rw [peg_of_le s.l.order hu.2]; exact a⟩
  have vb (u) (hu : u ∈ Icc s.l.b finish) : v u = 0 := by dsimp [v]; rw [peg_of_ge hu.1]; exact b
  have e : EqOn v m s.l.span := fun _ hu => congrArg m (peg_of_mem hu)
  have le : s.l.b ≤ finish := s.wake.right.le.trans (hand_lt_finish (by simp)).le
  have eq (i) : response s.l.a v (s.D.sensor i) =
      intervalIntegral s.l.a s.l.b (fun u => contract (s.D.sensor i u) (m u)) := by
    refine (response_on_support (s.sensor.ni i) (hv.ni.mono s.sensor.tape)
      (left_mem_Icc.mpr s.sensor.le) ⟨s.l.order, le⟩
      (fun _ ht ne => ⟨ht.1, le_of_not_gt fun h => ne (vb _ ⟨h.le, ht.2⟩)⟩)).trans ?_
    exact intervalIntegral_congr (fun _ hu => congrArg _ (e ((uIcc_of_le s.l.order).le hu)))
  simp_rw [← eq]
  refine s.actor.identify_zero (s.sensor.response_varies hv.ni) ht fun n hn => ?_
  rw [s.pair hv hn (g := fun _ => 0) (fun i =>
    d.hear.kill rfl s.l s.wake i s.x s.hx v m hv vb bm e)]
  simp_rw [zero_mul, total_zero]

lemma solo (hn : Probe d.c start n) (i : Branch J) (z : σ) :
    s.q.book.pin i z s.x * response s.l.a n (s.D.actor i) =
      s.q.book.pin i z s.x * s.q.book.read d.c s.x d.O i true n := by
  by_cases h : s.q.book.pin i z s.x = 0
  · rw [h, zero_mul, zero_mul]
  · rw [s.positive hn (.inr ⟨z, h⟩)]

variable [Separated p]

/-- As in `pair`, use the transcript and assemble, now with the sensor
bypassed. Conclude again by identification. -/
lemma signal (z : σ) {t} (ht : t ∈ span) :
    combo s.D.actor (fun i => s.q.book.pin i z s.x) t =
      combo (d.target s.x).actor (fun j => d.S.pin j z s.x) t := by
  have a := (s.q.ok.pin.store.varies s.hx).pull (Change.id.prod (.const z))
  have b : Varies (fun j => d.S.pin j z s.x) :=
    (d.source.pin.store.varies s.hx).pull (Change.id.prod (.const z))
  refine s.actor.identify a s.speaker b ht fun n hn =>
    s.play (a.mul (s.actor.response_varies hn.ni)) hn (fun j _ => d.S.pin j z s.x * 2⁻¹)
      (fun _ => by rw [Fin.sum_univ_two]; ring)
      fun i k j hr => ?_
  rw [← mul_assoc]
  refine take_factor hr (s.q.transcript i k j s.x s.hx hn hn).2 _ fun y => ?_
  exact (s.solo hn _ z).trans (mul_assoc _ _ _)

lemma sync : Sync d.c s.x s.l d.S s.q.book s.D :=
  ⟨fun _ ht _ => s.kernels ht,
   fun _ ht z => s.signal z ht,
   fun _ bm tr a b _ => s.kill bm tr a b⟩

end Recording

variable [Separated p]

theorem playback :
    ∃ B : Book (Branch J) (Date J) σ, B.OK d.c d.g ∧ B.Programs d.c d.O d.S := by
  obtain ⟨q⟩ := d.programming
  exact ⟨_, q.ok, fun x hx l w D h => Recording.sync (d := d) ⟨q, x, hx, l, w, D, h⟩⟩

end Desk
end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
