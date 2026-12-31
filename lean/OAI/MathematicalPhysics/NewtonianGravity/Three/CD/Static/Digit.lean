module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
public import OAI.MathematicalPhysics.NewtonianGravity.Three.StaticNC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Exec
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Primitives for reading digits

## Reciprocal doubles

Apply many unit doubles or their inverses. Staying in frame only needs
checking at the two endpoints (each coordinate changes norm monotonically).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static

open Macro CB NC Filter

variable {d : ℕ} {α : Type} {C : Ctx α} {m : NC.Mode}

/-- Logarithmic zoom (an expansion on `a`, contraction on `a.swap`). -/
def zoom (a : Axis d) (t : ℕ) : Fin d → ℤ :=
  Pi.single a.pair (if a.isRight then -(t : ℤ) else t)

lemma zoom_zero (a : Axis d) : zoom a 0 = 0 := by simp [zoom]

lemma zoom_add (a : Axis d) (t u : ℕ) : zoom a (t + u) = zoom a t + zoom a u := by
  unfold zoom
  split <;> rw [← Pi.single_add, Int.natCast_add]
  rw [neg_add]

lemma gain_zoom (a c : Axis d) (t : ℕ) :
    gain (zoom a t) c = if c = a then (t : ℤ) else if c = a.swap then -(t : ℤ) else 0 := by
  cases a <;> cases c <;> simp [gain, zoom, Pi.single_apply, apply_ite Neg.neg]

/-- Effect on pose. -/
def scale (j : Fin d → ℤ) (s : State d) : State d := ⟨s.mem, diag j * s.pose⟩

lemma scale_zero (s : State d) : scale 0 s = s := by simp [scale]

lemma scale_add (j l : Fin d → ℤ) (s : State d) : scale (j + l) s = scale j (scale l s) := by
  simp [scale, diag_add, mul_assoc]

lemma scale_inside {s : State d} {f : Format} {dom : Set (Pairs d ℂ)}
    {j l} (h : s.In f dom) (hj : (scale j s).In f dom)
    (le : ∀ a, gain l a ≤ max (gain j a) 0) :
    (scale l s).In f dom := by
  refine ⟨h.1, fun z hz => ?_⟩
  have hj := hj.2 z hz
  rw [scale, Lift.f_mul, Equiv.Perm.mul_apply] at hj ⊢
  refine (pi_norm_le_iff_of_nonneg f.eps_pos.le).mpr fun a => ?_
  rcases le_max_iff.mp (le a) with ha | ha
  · refine le_trans ?_ ((norm_le_pi_norm _ a).trans hj)
    rw [diag_norm, diag_norm]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two ha) (norm_nonneg _)
  · refine le_trans ?_ ((norm_le_pi_norm _ a).trans (h.2 z hz))
    rw [diag_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (zpow_le_one_of_nonpos₀ one_le_two ha)

def zoomToken (a : Axis d) : Token d :=
  .pulse (.double a.pair) a.isRight (.const true)

def zoomPlan (a : Axis d) (t : ℕ) : Plan d :=
  sweep t (fun _ => [zoomToken a])

lemma length_zoomPlan (a : Axis d) (t : ℕ) : (zoomPlan a t).length = t :=
  (length_sweep (fun _ _ => rfl) (k := 1)).trans (Nat.mul_one _)

lemma act_zoomToken (a : Axis d) (f : Format) (mem : ℕ) :
    (zoomToken a).act f mem = diag (zoom a 1) := by
  cases a <;>
    simp [zoomToken, Token.act, Rev.Wire.read, Pulse.act, Pulse.pos, zoom,
      Pi.single_neg, diag_neg, diag_single_one]

lemma step_zoomToken (a : Axis d) {s : State d} {f : Format} {dom : Set (Pairs d ℂ)}
    (h : s.In f dom) (h' : (scale (zoom a 1) s).In f dom) :
    Macro.Step f (zoomToken a) dom s (scale (zoom a 1) s) 0 :=
  ⟨trivial, fun z hz => ⟨h.2 z hz, by rw [act_zoomToken]; exact h'.2 z hz,
    fun _ => ⟨trivial, trivial⟩⟩, rfl, by rw [act_zoomToken]; rfl, fun _ => rfl⟩

variable {f : α → Format} {dom : α → Set (Pairs d ℂ)} {s : α → State d}

@[nc] lemma runs_scale {j : α → Fin d → ℤ} (hj : Runs m C j)
    (poly : ∀ i, C.Poly (fun a => (j a i).natAbs))
    (hs : RunsState m C s) :
    RunsState m C (fun a => scale (j a) (s a)) := by
  unfold scale; nc

variable {a : α → Axis d} {t : α → ℕ}

@[nc] lemma runs_zoom (ha : Runs m C a) (ht : Runs m C t) :
    Runs m C (fun x => zoom (a x) (t x)) := by
  have hp := ha.finite Axis.pair
  have hr := ha.finite Sum.isRight
  apply Runs.pi
  intro i
  simp only [zoom, Pi.single_apply]
  nc

@[nc] lemma poly_zoom {l : Filter α} {n} (ht : IsPoly l n t) (i : α → Fin d) :
    IsPoly l n (fun x => (zoom (a x) (t x) (i x)).natAbs) := by
  refine ht.mono (.of_forall fun x => ?_)
  rw [zoom, Pi.single_apply]; split_ifs <;> omega

@[nc] lemma index_zoomPlan (ha : Runs m C a) (ht : Runs .nc C t) :
    Index m C (fun x => zoomPlan (a x) (t x)) :=
  index_sweep ht (.const 1) (fun e _ _ _ => ⟨.of_forall fun _ => rfl,
    Index.singleton ((ha.lift e).finite _)⟩)

lemma exec_zoom (ha : Runs m C a) (ht : Runs .nc C t) (poly : C.Poly t)
    (hs : RunsState m C s)
    (ok : ∀ᶠ x in C.l, (s x).In (f x) (dom x) ∧
      (scale (zoom (a x) (t x)) (s x)).In (f x) (dom x)) :
    Exec m C f (fun x => zoomPlan (a x) (t x)) dom s
      (fun x => scale (zoom (a x) (t x)) (s x)) := by
  refine (Exec.sweep ht (.const 1) (fun x i => scale (zoom (a x) i) (s x))
    (by nc) (ok.mono fun _ => And.right) ?_).src
      (.of_forall fun _ => by simp only [zoom_zero, scale_zero])
  intro β D p e i hi bi
  have pi := (e.poly poly).mono (bi.mono fun _ h => h.le)
  refine ⟨.of_forall fun _ => rfl,
    Exec.single (by nc) (by nc) (.const 0) ?_⟩
  filter_upwards [bi, e.tendsto.eventually ok] with y hy h
  have inbounds (j) (hj : j ≤ t (p y)) :
      (scale (zoom (a (p y)) j) (s (p y))).In (f (p y)) (dom (p y)) := by
    apply scale_inside h.1 h.2
    intro
    rw [gain_zoom, gain_zoom]; split_ifs <;> omega
  have h₀ := inbounds _ hy.le
  have h₁ := inbounds (i y + 1) hy
  rw [Nat.add_comm (i y), zoom_add, scale_add] at h₁ ⊢
  exact ⟨h₀.1, step_zoomToken _ h₀ h₁⟩

/-! ### Uniform q contraction -/

def prefixPlan (t : ℕ) : (i : ℕ) → i ≤ d → Plan d
| 0, _ => []
| i + 1, h => prefixPlan t i (Nat.le_of_succ_le h) ++ zoomPlan (.inr ⟨i, h⟩) t

/-- Contract on all q axes. -/
def shrinkPlan (d t : ℕ) : Plan d := prefixPlan t d le_rfl

lemma length_shrinkPlan (d t : ℕ) : (shrinkPlan d t).length = d * t := by
  suffices ∀ i (h : i ≤ d), (prefixPlan t i h).length = i * t from this d le_rfl
  intro i h
  induction i with
  | zero => simp [prefixPlan]
  | succ i ih => rw [prefixPlan, List.length_append, ih, length_zoomPlan, Nat.succ_mul]

@[nc] lemma index_shrinkPlan (d : ℕ) (ht : Runs .nc C t) :
    Index m C (fun x => shrinkPlan d (t x)) := by
  suffices ∀ i (h : i ≤ d), Index m C (fun x => prefixPlan (t x) i h) from this d le_rfl
  intro i h
  induction i with
  | zero =>
    simp only [prefixPlan]
    nc
  | succ i ih =>
    simp only [prefixPlan]
    exact (ih _).append (index_zoomPlan (.const _) ht)

lemma exec_shrink (ht : Runs .nc C t) (poly : C.Poly t) (hs : RunsState m C s)
    (ok : ∀ᶠ x in C.l, (s x).In (f x) (dom x) ∧
      (scale (fun _ => -(t x : ℤ)) (s x)).In (f x) (dom x)) :
    Exec m C f (fun x => shrinkPlan d (t x)) dom s
      (fun x => scale (fun _ => -(t x : ℤ)) (s x)) := by
  let expo (i : ℕ) (x : α) (j : Fin d) := if j.val < i then -(t x : ℤ) else 0
  have hi (i) : ∀ᶠ x in C.l, (scale (expo i x) (s x)).In (f x) (dom x) := by
    refine ok.mono fun x h => scale_inside h.1 h.2 ?_
    rintro (a | a) <;> simp only [gain, Sum.elim_inl, Sum.elim_inr, expo] <;> split <;> omega
  suffices ∀ i (h : i ≤ d), Exec m C f (fun x => prefixPlan (t x) i h) dom s
      (fun x => scale (expo i x) (s x)) from
    (this d le_rfl).dst (.of_forall fun _ => by simp [expo])
  intro i h
  induction i with
  | zero =>
    have e (x) : expo 0 x = 0 := funext fun _ => ite_eq_right (Nat.not_lt_zero _)
    simp only [prefixPlan, e, scale_zero]
    exact Exec.nil hs (ok.mono fun _ => And.left)
  | succ i ih =>
    have ih := ih (Nat.le_of_succ_le h)
    have e (x) : expo (i + 1) x = zoom (.inr ⟨i, h⟩) (t x) + expo i x := by
      funext j
      simp [expo, zoom, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega
    have last := hi (i + 1)
    simp only [e, scale_add] at last
    simp only [e, scale_add, prefixPlan]
    exact ih.append (exec_zoom (.const _) ht poly ih.dst_runs ((hi i).and last))

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static

/-!
## Half a pop (CC.1)

At an exposed digit: read one of its bits, or **pick up** the digit. To pick up,
copy the digit into temporary flags then subtract it (centered translation).
Do a pop by picking up, scaling, then *undoing* a pickup on the partner axis.
Each pickup is forward independent of partner stack structure; we will argue
separately that a digit exposed on one axis becomes exposed on the other.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static
open Filter NC CB Macro Rev

variable {d : ℕ} {A : Alphabet d} {α : Type} {C : Ctx α} {m : NC.Mode}

/-- Common depth bound for static routines. -/
def horizon (n : ℕ) := (6 * k + 2) * n

structure Kit (E : Engine A) (K : Knobs) where
  bands : A.bands = alphabet
  ready : Ready E K
  R : ℕ
  reach (n) : horizon n ≤ R * (fmt E K n).shift
  mint : CC.Mint d R

variable (K : Knobs) (n : ℕ)

/-- Reserve b bits at the high end of memory for digit pickup. -/
def limit := K.width n - b

/-- Magnification exponent to read the top digit. -/
def magnify := K.tabBits n + k

/-- Size in W units of a digit on top of a stack. -/
def weight (D : ℕ) : ℝ := K.tablet n * (D / radix)

/-- Lift subtracting a digit. -/
def pull (a : Axis d) (D : ℕ) : Lift d ℂ :=
  Lift.center (Pi.single a (-(weight K n D : ℂ)))

def pack (mem D : ℕ) := mem ^^^ (D <<< limit K n)

/-- Sufficient geometric conditions to read. -/
structure Exposed (dom : Set (Pairs d ℂ)) (pose : Lift d ℂ) (a : Axis d) (D : ℕ) : Prop where
  lt : D < alphabet
  small (z) (hz : z ∈ dom) : ‖pose.f z‖ ≤ K.tablet n
  close (z) (hz : z ∈ dom) : ‖2 ^ magnify K n * pose.f z a - D‖ ≤ 1 / 4

def see (a : Axis d) (i target : ℕ) : Plan d :=
  [.read a (magnify K n) i target (.const true)]

lemma small_weight {D} (hD : D < alphabet) :
    |weight K n D| ≤ K.tablet n := by
  have h : (D : ℝ) ≤ radix := Nat.cast_le.mpr (hD.le.trans alphabet_le_radix)
  unfold weight
  est [h, K.tablet_pos n, radix_cast_pos]

lemma pull_zero (a : Axis d) : pull K n a 0 = 1 := by
  simp [pull, weight, Lift.center_zero]

lemma pull_add (a : Axis d) (D D' : ℕ) :
    pull K n a (D + D') = pull K n a D' * pull K n a D := by
  rw [pull, pull, pull, Lift.center_mul_center, Pairs.pq_single,
    Pi.single_eq_of_ne a.swap_ne_self, ← Pi.single_add]
  have h : weight K n (D + D') = weight K n D + weight K n D' := by
    rw [weight, weight, weight, Nat.cast_add, add_div, mul_add]
  rw [h, Complex.ofReal_add, neg_add]
  simp

variable {K n}

lemma window {i} (h : b ≤ K.width n) (hi : i < b) : limit K n + i < K.width n := by
  unfold limit
  omega

lemma limit_le : limit K n ≤ K.width n := Nat.sub_le ..

lemma pack_zero (mem : ℕ) : pack K n mem 0 = mem := by simp [pack]

lemma pack_size {mem D} (h : b ≤ K.width n) (hm : mem.size ≤ limit K n) (hD : D < alphabet) :
    (pack K n mem D).size ≤ K.width n := by
  rw [Nat.size_le]
  refine Nat.xor_lt_two_pow (Nat.size_le.mp (hm.trans limit_le)) ?_
  have e : b + limit K n = K.width n := Nat.add_sub_of_le h
  rw [Nat.shiftLeft_eq, ← e, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hD (Nat.two_pow_pos _)

lemma pack_bit {mem} (hm : mem.size ≤ limit K n) (D i) :
    (pack K n mem D).testBit (limit K n + i) = D.testBit i := by
  rw [pack, Nat.testBit_xor, testBit_of_size_le (hm.trans (Nat.le_add_right _ i)),
    Bool.false_xor, Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right _ _),
    Bool.true_and, Nat.add_sub_cancel_left]

lemma pack_next (mem D i) :
    toggle (pack K n mem (D % 2 ^ i)) (limit K n + i) (D.testBit i)
      = pack K n mem (D % 2 ^ (i + 1)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [testBit_toggle, pack, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow]
  by_cases hj : j ≥ limit K n
  · by_cases e : j = limit K n + i
    · subst j; simp
    · simp [e, show j - limit K n < i + 1 ↔ j - limit K n < i by omega]
  · simp [hj, show j ≠ limit K n + i by omega]

private lemma depth {i} (hi : i < b) : i ≤ k :=
  hi.le.trans (Nat.sub_le ..)

lemma weight_pow {i} (hi : i < b) :
    weight K n (2 ^ i) = (2 ^ (magnify K n - i))⁻¹ := by
  have hi : i ≤ magnify K n := (depth hi).trans (Nat.le_add_left ..)
  rw [pow_sub₀ _ (by norm_num) hi, ← div_eq_mul_inv, inv_div, magnify, pow_add, weight,
    radix_cast, Knobs.tablet, Nat.cast_pow, Nat.cast_ofNat]
  est

lemma pull_next {mem i} (hm : mem.size ≤ limit K n) (hi : i < b) (a : Axis d) (D : ℕ) :
    (Shape.lin a.swap).lift
      (if (Wire.bit (limit K n + i)).read (pack K n mem D)
       then (CC.coin (!a.isRight) (magnify K n - i) : ℂ) else 0)
      * pull K n a (D % 2 ^ i) =
      pull K n a (D % 2 ^ (i + 1)) := by
  have e : D % 2 ^ (i + 1) = D % 2 ^ i + if D.testBit i then 2 ^ i else 0 := by
    rw [← NC.sum_testBit, Finset.sum_range_succ, NC.sum_testBit]
  rw [e, Wire.read, pack_bit hm]
  split
  · rw [pull_add]
    congr 1
    rw [pull, ← Shape.lift_lin_swap, weight_pow hi]
    cases a <;> simp [CC.coin]
  · rw [Shape.lift_zero, one_mul, Nat.add_zero]

lemma Exposed.pulled {dom pose} {a : Axis d} {D D'}
    (h : Exposed K n dom pose a D) (hD : D' < alphabet) (z) (hz : z ∈ dom) :
    ‖(pull K n a D' * pose).f z‖ ≤ 2 * K.tablet n := by
  rw [pull, Lift.f_mul, Equiv.Perm.mul_apply, Lift.f_center, two_mul]
  refine (norm_add_le ..).trans (add_le_add (h.small z hz) ?_)
  rw [Pi.norm_single, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact small_weight K n hD

variable {E : Engine A} (T : Kit E K)

namespace Kit

def copying (K : Knobs) (n : ℕ) (a : Axis d) : Plan d :=
  sweep b (fun i => see K n a i (limit K n + i))

def shot (n : ℕ) (a : Axis d) (i : ℕ) : Plan d :=
  T.mint.plan (fmt E K n).shift (.lin a.swap) (!a.isRight)
    (magnify K n - i) (.bit (limit K n + i))

def pickup (n : ℕ) (a : Axis d) : Plan d :=
  copying K n a ++ sweep b (T.shot n a)

def mintLen (n : ℕ) := T.mint.cost * ((fmt E K n).shift + 1)

def pickupLen (n : ℕ) := b + b * T.mintLen n

lemma length_shot (n a i) : (T.shot n a i).length = T.mintLen n := T.mint.length ..

lemma length_pickup (n a) : (T.pickup n a).length = T.pickupLen n := by
  rw [pickup, List.length_append, copying,
    length_sweep (k := 1) (fun _ _ => rfl),
    length_sweep (fun _ _ => T.length_shot ..), mul_one, pickupLen]

end Kit

section NC
variable {n : α → ℕ} {l : Filter α} {u : α → ℕ}

@[nc] lemma runs_limit (hn : Runs m C n) : Runs m C (fun x => limit K (n x)) := by
  unfold limit; nc

@[nc] lemma poly_limit (hn : IsPoly l u n) : IsPoly l u (fun x => limit K (n x)) :=
  (K.poly_width hn).mono (.of_forall fun _ => limit_le)

@[nc] lemma runs_horizon (hn : Runs m C n) :
    Runs m C (fun x => horizon (n x)) := by
  unfold horizon; nc

@[nc] lemma poly_horizon (hn : IsPoly l u n) : IsPoly l u (fun x => horizon (n x)) := by
  unfold horizon; nc

@[nc] lemma runs_magnify (hn : Runs m C n) : Runs m C (fun x => magnify K (n x)) := by
  unfold magnify; nc

@[nc] lemma runs_pack (hn : Runs m C n) (pn : C.Poly n)
    {mem D} (hm : Runs m C mem) (hD : Runs m C D) :
    Runs m C (fun x => pack K (n x) (mem x) (D x)) := by
  unfold pack; nc

@[nc] lemma runsQ_weight (hn : Runs m C n) (pn : C.Poly n) {D} (hD : Runs m C D) :
    RunsQ m C (fun x => weight K (n x) (D x)) := by
  unfold weight; nc

@[nc] lemma runsR_weight (hn : Runs m C n) (pn : C.Poly n) {D} (hD : Runs m C D) :
    RunsR m C (fun x => weight K (n x) (D x)) := (runsQ_weight hn pn hD).runsR

variable {a : α → Axis d}

@[nc] lemma runs_pull (hn : Runs m C n) (pn : C.Poly n)
    (ha : Runs m C a) {D} (hD : Runs m C D) :
    RunsLift m C (fun x => pull K (n x) (a x) (D x)) := by
  apply RunsLift.center
  apply RunsR.pi
  intro j
  simp only [Pi.single_apply]
  nc

@[nc] lemma index_see (hn : Runs m C n) (ha : Runs m C a)
    {i target} (hi : Runs m C i) (ht : Runs m C target) :
    Index m C (fun x => see K (n x) (a x) (i x) (target x)) := by
  unfold see; nc

namespace Kit

@[nc] lemma runs_mintLen (hn : Runs m C n) :
    Runs m C (fun x => T.mintLen (n x)) := by
  unfold mintLen; nc

@[nc] lemma poly_mintLen (hn : IsPoly l u n) :
    IsPoly l u (fun x => T.mintLen (n x)) := by
  unfold mintLen; nc

@[nc] lemma runs_pickupLen (hn : Runs m C n) :
    Runs m C (fun x => T.pickupLen (n x)) := by
  unfold pickupLen; nc

@[nc] lemma poly_pickupLen (hn : IsPoly l u n) :
    IsPoly l u (fun x => T.pickupLen (n x)) := by
  unfold pickupLen; nc

lemma index_shot (hn : Runs .nc C n) (pn : C.Poly n) (ha : Runs .nc C a)
    {i} (hi : Runs .nc C i) :
    Index .nc C (fun x => T.shot (n x) (a x) (i x)) :=
  T.mint.index (by nc) (by nc) (ha.finite (fun j => Shape.lin j.swap))
    (ha.finite (fun j => !j.isRight)) (by nc) (by nc)

@[nc] lemma index_pickup (hn : Runs .nc C n) (pn : C.Poly n) (ha : Runs .nc C a) :
    Index .nc C (fun x => T.pickup (n x) (a x)) := by
  unfold pickup copying
  exact (index_sweep (.const _) (.const 1)
    (fun _ _ _ _ => ⟨.of_forall fun _ => rfl, by nc⟩)).append
    (index_sweep (.const _) (T.runs_mintLen hn)
      (fun e _ hi _ => ⟨.of_forall fun _ => T.length_shot ..,
        T.index_shot (hn.lift e) (e.poly pn) (ha.lift e) hi⟩))

end Kit
end NC

namespace Kit

variable {n : α → ℕ} {dom : α → Set (Pairs d ℂ)}
  {pose : α → Lift d ℂ} {a : α → Axis d} {D mem : α → ℕ}

include T

/-- Read a bit at an exposed digit. -/
lemma exec_see (hn : Large C n)
    (hm : Runs m C mem) (hp : RunsLift m C pose) (hD : Runs m C D)
    {i t} (hi : Runs m C i) (ht : Runs m C t)
    (ok : ∀ᶠ x in C.l, i x < b ∧ t x < K.width (n x) ∧ (mem x).size ≤ K.width (n x) ∧
      Exposed K (n x) (dom x) (pose x) (a x) (D x)) :
    Exec m C (fun x => fmt E K (n x))
      (fun x => see K (n x) (a x) (i x) (t x))
      dom (fun x => ⟨mem x, pose x⟩)
      (fun x => ⟨toggle (mem x) (t x) ((D x).testBit (i x)), pose x⟩) := by
  have pt := (K.poly_width hn.poly).mono (ok.mono fun _ h => h.2.1.le)
  refine Exec.single ⟨hm, hp⟩ ⟨runs_toggle hm ht (hD.testBit hi) pt, hp⟩ hD ?_
  filter_upwards [ok, hn.eventually (T.ready.tablet_eps 1), hn.eventually (width_sq K 2),
    hn.eventually (eventually_ge_atTop k)] with x hok he hsq hk
  obtain ⟨hi', ht', hm', hex⟩ := hok
  have hb : (fmt E K (n x)).bands = alphabet := T.bands
  refine ⟨hm', ⟨?_, ?_, ht', trivial⟩, ?_, ?_, one_mul _, ?_⟩
  · refine le_trans ?_ hsq
    unfold magnify
    have := tabBits_le K (n x)
    omega
  · rw [hb]
    exact hi'.le.trans (Nat.lt_two_pow_self (n := b)).le
  · intro z hz
    rw [one_mul] at he
    have he := (hex.small z hz).trans he
    exact ⟨he, he, fun _ => ⟨hb.symm ▸ hex.lt, hex.close z hz⟩⟩
  · have h : (Wire.const true != Wire.bit (t x)) = true := by simp
    simp [Token.next, Token.want, h, Wire.read]
  · simp [uses, Token.want, Wire.read]

section
variable (hn : Large C n) (hm : Runs m C mem) (hp : RunsLift m C pose) (hD : Runs m C D)
    (ok : ∀ᶠ x in C.l, (mem x).size ≤ limit K (n x) ∧
      Exposed K (n x) (dom x) (pose x) (a x) (D x))
include hn hm hp hD ok

lemma exec_copying :
    Exec m C (fun x => fmt E K (n x)) (fun x => copying K (n x) (a x))
      dom (fun x => ⟨mem x, pose x⟩)
      (fun x => ⟨pack K (n x) (mem x) (D x), pose x⟩) := by
  refine (Exec.sweep_pos (.const b) (.const 1)
    (g := fun x i => see K (n x) (a x) i (limit K (n x) + i))
    (fun x i => ⟨pack K (n x) (mem x) (D x % 2 ^ i), pose x⟩)
    (.of_forall fun _ => b_pos) ?_).congr ?_
  · intro β F p e i hi bi
    refine ⟨.of_forall fun _ => rfl,
      (T.exec_see (hn.lift e)
        (runs_pack (hn.lift e).runs (hn.lift e).poly (hm.lift e) ((hD.lift e).low hi.up))
        (hp.lift e) (hD.lift e) hi.up ((runs_limit (hn.lift e).runs).add hi.up) ?_).dst ?_⟩
    · filter_upwards [e.tendsto.eventually ok, bi,
        (hn.lift e).eventually (K.tendsto_width.eventually (eventually_ge_atTop b))]
        with x h h' hw
      exact ⟨h', window hw h',
        pack_size hw h.1 ((Nat.mod_le ..).trans_lt h.2.lt), h.2⟩
    · exact .of_forall fun _ => by simp only [pack_next]
  · filter_upwards [ok] with x h
    simp [copying, Nat.mod_one, pack_zero, Nat.mod_eq_of_lt (show D x < 2 ^ b from h.2.lt)]

lemma exec_shot (ha : Runs .nc C a)
    {i} (hi : Runs .nc C i) (bi : ∀ᶠ x in C.l, i x < b) :
    Exec m C (fun x => fmt E K (n x)) (fun x => T.shot (n x) (a x) (i x)) dom
      (fun x => ⟨pack K (n x) (mem x) (D x),
        pull K (n x) (a x) (D x % 2 ^ (i x)) * pose x⟩)
      (fun x => ⟨pack K (n x) (mem x) (D x),
        pull K (n x) (a x) (D x % 2 ^ (i x + 1)) * pose x⟩) := by
  refine ((T.mint.exec (by nc) (by nc) (ha.finite (fun j => Shape.lin j.swap))
    (ha.finite (fun j => !j.isRight)) (by nc) (by nc) (by nc) ?_).frame_one
    ((runs_pull hn.runs hn.poly ha.up (hD.low hi.up)).mul hp) ?_).dst ?_
  · filter_upwards [ok, bi,
      hn.eventually (K.tendsto_width.eventually (eventually_ge_atTop b)),
      hn.eventually (T.ready.tendsto_shift.eventually (eventually_ge_atTop T.mint.start)),
      hn.eventually (T.ready.tabBits 0), hn.eventually (eventually_ge_atTop k)]
      with x h hi' hw hs htab hk
    refine ⟨hs, window hw hi', pack_size hw h.1 h.2.lt, le_trans ?_ (T.reach _), ?_⟩
    · rw [horizon, add_mul, magnify]
      have := tabBits_le K (n x)
      omega
    · have := depth hi'
      unfold magnify
      omega
  · filter_upwards [ok, hn.eventually (T.ready.tablet 2)] with x h hsmall
    exact fun z hz => (h.2.pulled ((Nat.mod_le ..).trans_lt h.2.lt) z hz).trans hsmall
  · filter_upwards [ok, bi] with x h hi'
    rw [← mul_assoc, pull_next h.1 hi']

lemma exec_pickup (ha : Runs .nc C a) :
    Exec m C (fun x => fmt E K (n x)) (fun x => T.pickup (n x) (a x))
      dom (fun x => ⟨mem x, pose x⟩)
      (fun x => ⟨pack K (n x) (mem x) (D x), pull K (n x) (a x) (D x) * pose x⟩) := by
  refine (T.exec_copying hn hm hp hD ok).append
    ((Exec.sweep_pos (.const b) (T.runs_mintLen hn.runs)
      (g := fun x => T.shot (n x) (a x))
      (fun x i => ⟨pack K (n x) (mem x) (D x), pull K (n x) (a x) (D x % 2 ^ i) * pose x⟩)
      (.of_forall fun _ => b_pos)
      (fun e _ hi bi => ⟨.of_forall fun _ => T.length_shot ..,
        T.exec_shot (hn.lift e) (hm.lift e) (hp.lift e) (hD.lift e)
          (e.tendsto.eventually ok) (ha.lift e) hi bi⟩)).congr ?_)
  filter_upwards [ok] with x h
  simp [Nat.mod_one, pull_zero, Nat.mod_eq_of_lt (show D x < 2 ^ b from h.2.lt)]

end

end Kit

/-! ### The pop maneuver -/

namespace Kit

def pop (n : ℕ) (a : Axis d) : Plan d :=
  T.pickup n a ++ zoomPlan a k ++ undo (T.pickup n a.swap)

def popLen (n : ℕ) := T.pickupLen n + k + T.pickupLen n

lemma length_pop (n a) : (T.pop n a).length = T.popLen n := by
  simp [pop, length_pickup, length_zoomPlan, popLen, Nat.add_assoc]

@[nc] lemma runs_popLen {n} (hn : Runs m C n) :
    Runs m C (fun x => T.popLen (n x)) := by
  unfold popLen; nc

@[nc] lemma poly_popLen {l : Filter α} {u n} (hn : IsPoly l u n) :
    IsPoly l u (fun x => T.popLen (n x)) := by
  unfold popLen; nc

@[nc] lemma index_pop {n} (hn : Runs .nc C n) (pn : C.Poly n)
    {a} (ha : Runs .nc C a) :
    Index .nc C (fun x => T.pop (n x) (a x)) := by
  have := ha.finite Sum.swap
  unfold pop; nc

lemma exec_pop {n mem D : α → ℕ} {dom : α → Set (Pairs d ℂ)}
    {p q : α → Lift d ℂ} {a : α → Axis d}
    (hn : Large C n) (ha : Runs .nc C a) (hm : Runs m C mem)
    (hp : RunsLift m C p) (hq : RunsLift m C q) (hD : Runs m C D)
    (ok : ∀ᶠ x in C.l, (mem x).size ≤ limit K (n x) ∧
      Exposed K (n x) (dom x) (p x) (a x) (D x) ∧
      Exposed K (n x) (dom x) (q x) (a x).swap (D x) ∧
      diag (zoom (a x) k) * (pull K (n x) (a x) (D x) * p x) =
        pull K (n x) (a x).swap (D x) * q x) :
    Exec m C (fun x => fmt E K (n x)) (fun x => T.pop (n x) (a x))
      dom (fun x => ⟨mem x, p x⟩) (fun x => ⟨mem x, q x⟩) := by
  have left := T.exec_pickup hn hm hp hD (ok.mono fun _ h => ⟨h.1, h.2.1⟩) ha
  have right := T.exec_pickup hn hm hq hD (ok.mono fun _ h => ⟨h.1, h.2.2.1⟩)
    (ha.finite Sum.swap)
  refine (left.append ((exec_zoom ha.up (.const k) (IsPoly.const _) left.dst_runs ?_).dst ?_)).append
    right.rev
  · filter_upwards [ok, left.dst_in, right.dst_in] with x h hl hr
    simp only [scale, h.2.2.2]
    exact ⟨hl, hr⟩
  · filter_upwards [ok] with x h
    simp only [scale, h.2.2.2]

end Kit
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static
