module

public import OAI.MathematicalPhysics.NewtonianGravity.TideBridge
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shooting
public import OAI.MathematicalPhysics.NewtonianGravity.Estimate

/-!
# Multiple shooting: batch estimate interface

See `Shooting`. In the passage to perturbed dynamics, batch
estimates are used

* directly, for analytic bounds,
* to ensure the shooting hypotheses (so the pointwise geometry applies),
* for compactness, Lipschitz bounds and rapid convergence needed in the
  proof of small-rate prediction.

`Tested` packages the main conclusions. `Survey` packages intermediate results
important to prediction: compact ranges for crucial NC/analytic subroutines
(like `answer`), and quantitative bounds for predicting a Newton step.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Triple Two Final Filter
open scoped Topology Asymptotics FastNormed FastBox FastBoxCLM FastCoord
set_option maxSynthPendingDepth 3

variable {D : Dim} {I : D.Idx} {ι : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {κ : Type}

/-! ### Helpers -/

section

variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Batch.Est

variable {b : Batch ι} {f f' : ι → E → F} {k : ℤ}

lemma mov (h : b.Est k f) :
    b.Est k (fun i z => f i z - f i 0) :=
  h.raw.mov

lemma offset (h : b.Est k f) (hd : b.Est k (fun i z => f' i z - f i z)) :
    b.Est k f' :=
  (h.add hd).congr' (.of_forall fun _ _ => (add_sub_cancel ..).symm)

lemma post (h : b.Est 0 f) {P : Set F}
    (hp : Lands (fun i => f i 0) b.l P)
    [CompleteSpace G] {g : F → G} (hg : ∀ z ∈ P, AnalyticAt ℝ g z) :
    b.Est 0 (fun i y => g (f i y)) := by
  rw [Est, p_zero'] at h ⊢
  exact h.post (hp.aEst hg)

lemma post_change (h : b.Est 0 f) {P : Set F}
    (hp : Lands (fun i => f i 0) b.l P)
    [CompleteSpace G] {g : F → G} (hg : ∀ z ∈ P, AnalyticAt ℝ g z)
    (hd : b.Est k (fun i z => f' i z - f i z)) (hk : k < 0) :
    b.Est k (fun i z => g (f' i z) - g (f i z)) := by
  have hb : AEst b.l (fun i => f i 0) (b.p 0) (fun _ => g) (b.p 0) := by
    rw [b.p_zero']
    exact hp.aEst hg
  exact (change_input hb h.mov hd hk).raise (by omega)

end Batch.Est

end

omit [NormedSpace ℝ E] in
lemma Batch.big_of_compact (b : Batch ι) {x : ι → E} {K}
    (hK : IsCompact K) (hx : ∀ᶠ i in b.l, x i ∈ K) :
    x =O[b.l] b.p 0 := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  refine Asymptotics.isBigO_iff.mpr ⟨C, hx.mono fun _ h => ?_⟩
  rw [b.norm, b.p_zero, mul_one]
  exact hC _ h

namespace Shoot

/-! ### Batches and probes -/

/-- A batch of shooting problems at a single power scale. -/
structure Family (D : Dim) (ι : Type) where
  b : Batch ι
  t : ι → Track D.d
  dom : ι → Set (Loc D.d)
  src : Track.EndRange D.d
  dst : Track.EndRange D.d
  ranges : Track.Ranges D.d
  ok : ∀ᶠ i in b.l, (t i).src.cut = src.cut ∧ (t i).dst.cut = dst.cut ∧
    ∀ p ∈ Metric.thickening (b.p (-1) i) (dom i),
      Track.At (b.p (-1) i) (b.T i) src dst ranges (t i) p

/-- Parameters and base. -/
def env (a : D.Args) : D.Inputs × D.Base := (a.1, a.2.1)

variable (I)

structure Probe (s : Family D ι) (a : ι → E → D.Args) : Prop where
  env_est : s.b.Est 0 (fun i z => env (a i z))
  confined : Lands (fun i => env (a i 0)) s.b.l (Dim.region I)
  field : s.b.Est (-16) (fun i z => (a i z).1.1)
  shadow : ∃ p : ι → Loc D.d, (∀ᶠ i in s.b.l, p i ∈ s.dom i) ∧
    s.b.Est (-16) (fun i z => (a i z).loc I - p i)

/-- Probe even narrower in the field, order at most T^(-4q). -/
structure Tiny (s : Family D ι) (q : ℤ) (a : ι → E → D.Args) : Prop extends Probe I s a where
  big : 1000 ≤ q
  tiny : s.b.Est (-(4 * q)) (fun i z => (a i z).1.1)

variable {I}

/-! ### Pull, recenter, read valid track data -/

def Family.pull (s : Family D ι) {l : Filter κ} {j : κ → ι}
    (h : Tendsto j l s.b.l) : Family D κ where
  b := s.b.pull h
  t x := s.t (j x)
  dom x := s.dom (j x)
  src := s.src
  dst := s.dst
  ranges := s.ranges
  ok := h.eventually s.ok

def Family.around (s : Family D ι) (E : Type) [TopologicalSpace E] [Zero E] :
    Family D (ι × E) :=
  s.pull (tendsto_fst (g := 𝓝 0))

variable {s : Family D ι} {q : ℤ}
variable {a a' : ι → E → D.Args}

theorem reconstruct (I : D.Idx) (x : D.Args) :
    ((env x).1, (env x).2, (pairsPC _).symm (x.loc I).2) = x :=
  Prod.ext rfl (Prod.ext rfl ((pairsPC _).symm_apply_apply _))

lemma est_args {b : Batch ι} {k : ℤ}
    (he : b.Est k (fun i z => env (a i z)))
    (hp : b.Est k (fun i z => ((a i z).loc I).2)) :
    b.Est k a := by
  have hx := hp.clm (pairsPC _).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (he.fst.pair (he.snd.pair hx)).congr' (.of_forall fun _ _ => (reconstruct _ _).symm)

namespace Probe
variable (h : Probe I s a)
include h

lemma reindex {l : Filter κ} {j : κ → ι} (hj : Tendsto j l s.b.l) :
    Probe I (s.pull hj) (fun x => a (j x)) :=
  ⟨h.env_est.reindex hj, h.confined.comp hj, h.field.reindex hj,
    h.shadow.elim fun p hp => ⟨fun x => p (j x), hj.eventually hp.1, hp.2.reindex hj⟩⟩

lemma around :
    Probe I (s.around E) (fun z y => a z.1 (z.2 + y)) := by
  refine ⟨h.env_est.around, ?_, h.field.around, ?_⟩
  · simp only [add_zero]
    exact (h.confined.comp tendsto_fst).offset h.env_est.small_move
  · obtain ⟨p, hp, h⟩ := h.shadow
    exact ⟨fun z => p z.1, tendsto_fst.eventually hp, h.around⟩

lemma pre {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : Z →L[ℝ] E) :
    Probe I s (fun i z => a i (f z)) := by
  refine ⟨h.env_est.pre f, ?_, h.field.pre f, ?_⟩
  · simpa only [map_zero] using h.confined
  · obtain ⟨p, hp, h⟩ := h.shadow
    exact ⟨p, hp, h.pre f⟩

lemma first {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    Probe I s (fun i (z : E × Z) => a i z.1) :=
  (h.pre (.fst ℝ E Z) :)

lemma thick {m : ℤ} (hm : -16 < m) : ∀ᶠ i in s.b.l,
    (a i 0).loc I ∈ Metric.thickening (s.b.p m i) (s.dom i) := by
  obtain ⟨p, hp, h⟩ := h.shadow
  exact (hp.and (h.lt hm)).mono fun _ hi => Metric.mem_thickening_iff.mpr
    ⟨_, hi.1, by rw [dist_eq_norm]; exact hi.2⟩

lemma track : ∀ᶠ i in s.b.l, Track.At (s.b.p (-1) i) (s.b.T i)
    s.src s.dst s.ranges (s.t i) ((a i 0).loc I) :=
  (s.ok.and (h.thick (m := -1) (by decide))).mono fun _ hi => hi.1.2.2 _ hi.2

/-- Track data around the probe on an actual fraction of the test radii. -/
lemma near_track : ∀ᶠ z in s.b.l ×ˢ 𝓝 0, Track.At (s.b.p (-1) z.1) (s.b.T z.1)
    s.src s.dst s.ranges (s.t z.1) ((a z.1 z.2).loc I) := by
  have h := h.around.track
  simp only [add_zero] at h
  exact h

lemma count : ∀ᶠ i in s.b.l, (s.t i).steps.count ≤ s.b.T i :=
  h.track.mono fun _ hi => hi.count

lemma mov : s.b.Est (-16) (fun i z => (a i z).loc I - (a i 0).loc I) := by
  obtain ⟨_, _, h⟩ := h.shadow
  exact h.mov.congr' (.of_forall fun _ _ => (sub_sub_sub_cancel_right ..).symm)

lemma loc : s.b.Est 1 (fun i z => (a i z).loc I) :=
  AMov.toEst (h.mov.raise (m := 1) (by decide)) (s.b.big_of_le
    (h.track.mono fun _ hi => hi.read.small.trans_eq (s.b.p_one _).symm))

lemma est : s.b.Est 1 a :=
  est_args (h.env_est.raise (by decide)) h.loc.snd

lemma good : ∀ᶠ i in s.b.l, (a i 0).1.Good I (a i 0).2.1 :=
  h.confined.eventually (fun _ hx => Dim.Inputs.Good.eventually hx)

lemma lam : s.b.Est (-16) (fun i z => (a i z).1.lam) := h.field.fst

/-! ### Add jitter -/

lemma jitter (hd : s.b.Est (-16) (fun i z => a' i z - a i z)) :
    Probe I s a' := by
  have he : s.b.Est (-16) (fun i z => env (a' i z) - env (a i z)) :=
    (hd.fst.pair hd.snd.fst :)
  refine ⟨h.env_est.offset (he.raise (by decide)), h.confined.offset (he.vanish (by decide)),
    h.field.offset hd.fst.fst, ?_⟩
  obtain ⟨p, hp, hs⟩ := h.shadow
  have hα := h.env_est.post_change h.confined (g := fun z => z.1.α I z.2)
    (fun _ hz => (Dim.Inputs.Good.ncAt_α hz).analyticAt) he (by decide)
  have he := hα.pair (hd.snd.snd.clm (pairsPC _).toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨p, hp, hs.offset (he.congr' (.of_forall fun _ _ => ?_))⟩
  rw [sub_sub_sub_cancel_right]
  exact Prod.ext rfl (map_sub (pairsPC _) _ _).symm

lemma jitter_add {v : ι → E → D.Args} (hv : s.b.Est (-16) v) :
    Probe I s (fun i z => a i z + v i z) :=
  h.jitter (hv.congr' (.of_forall fun _ _ => add_sub_cancel_left ..))

protected lemma shift {x : ι → E → Step D} (hx : s.b.Est (-16) x) :
    Probe I s (fun i z => shift (a i z) (x i z)) := by
  simp only [shift_eq]
  exact h.jitter_add (hx.clm _)

/-- Probe along a tape of corrections. -/
protected lemma along {v : ι → E → Vec D} {j : ι → ℕ} (hv : s.b.Est (-18) v)
    (hj : ∀ᶠ i in s.b.l, j i ≤ (s.t i).steps.count) :
    Probe I s (fun i z => along (a i z) (v i z) (j i)) :=
  (h.shift ((Newton.prefix_est hv ((hj.and h.count).mono fun _ hi =>
    (Nat.cast_le.mpr hi.1).trans hi.2)).raise (by decide)) :)

end Probe

/-- Replace the field parameters. -/
def setField (a : D.Args) (x : D.Field) : D.Args := ((x, a.1.2), a.2)

lemma setField_diff {b : Batch ι} {w : ι → E → D.Field} {m : ℤ}
    (ha : b.Est m (fun i z => (a i z).1.1))
    (hw : b.Est m w) : b.Est m (fun i z => setField (a i z) (w i z) - a i z) :=
  (((hw.sub ha).pair (b.e_zero m)).pair (b.e_zero m)).congr' (.of_forall fun _ _ =>
    Prod.ext (Prod.ext rfl (sub_self _)) (sub_self _))

protected lemma Probe.setField (h : Probe I s a) {w : ι → E → D.Field}
    (hw : s.b.Est (-16) w) : Probe I s (fun i z => setField (a i z) (w i z)) :=
  h.jitter (setField_diff h.field hw)

protected lemma Probe.ref (h : Probe I s a) : Probe I s (fun i z => ref (a i z)) :=
  (h.setField (s.b.e_zero _) :)

lemma Probe.replace (h : Probe I s a) (hq : 1000 ≤ q) {w : ι → E → D.Field}
    (hw : s.b.Est (-(4 * q)) w) : Tiny I s q (fun i z => setField (a i z) (w i z)) :=
  ⟨h.setField (hw.raise (by omega)), hq, hw⟩

namespace Tiny
variable (h : Tiny I s q a)
include h

lemma around :
    Tiny I (s.around E) q (fun z y => a z.1 (z.2 + y)) :=
  ⟨h.toProbe.around, h.big, h.tiny.around⟩

lemma pre {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : Z →L[ℝ] E) :
    Tiny I s q (fun i z => a i (f z)) :=
  ⟨h.toProbe.pre f, h.big, h.tiny.pre f⟩

lemma jitter (hd : s.b.Est (-(4 * q)) (fun i z => a' i z - a i z)) :
    Tiny I s q a' :=
  ⟨h.toProbe.jitter (hd.raise (by have := h.big; omega)), h.big,
    h.tiny.offset hd.fst.fst⟩

lemma jitter_add {v : ι → E → D.Args} (hv : s.b.Est (-(4 * q)) v) :
    Tiny I s q (fun i z => a i z + v i z) :=
  h.jitter (hv.congr' (.of_forall fun _ _ => add_sub_cancel_left ..))

end Tiny

/-! ### Slots give probes -/

/-- Criterion for a probe using movement of location. -/
lemma Probe.of_mov
    (he : s.b.Est 0 (fun i z => env (a i z)))
    (hc : Lands (fun i => env (a i 0)) s.b.l (Dim.region I))
    (hf : s.b.Est (-16) (fun i z => (a i z).1.1))
    (hl : ∀ᶠ i in s.b.l,
      (a i 0).loc I ∈ Metric.thickening (s.b.p (-16) i) (s.dom i))
    (hm : s.b.Est (-16) (fun i z => (a i z).loc I - (a i 0).loc I)) :
    Probe I s a := by
  let p i := Classical.epsilon (fun p =>
    p ∈ s.dom i ∧ dist ((a i 0).loc I) p < s.b.p (-16) i)
  have hp : ∀ᶠ i in s.b.l, p i ∈ s.dom i ∧ dist ((a i 0).loc I) (p i) < s.b.p (-16) i :=
    hl.mono fun _ hi => Classical.epsilon_spec (Metric.mem_thickening_iff.mp hi)
  refine ⟨he, hc, hf, p, hp.mono fun _ => And.left, ?_⟩
  have hn : ∀ᶠ i in s.b.l, ‖(a i 0).loc I - p i‖ ≤ s.b.p (-16) i :=
    hp.mono fun _ hi => by rw [← dist_eq_norm]; exact hi.2.le
  exact (hm.add (s.b.e_const (s.b.big_of_le hn))).congr'
    (.of_forall fun _ _ => (sub_add_sub_cancel ..).symm)

/-- The constant probe from a pointwise hypothesis. -/
lemma Tiny.of_point {x : ι → D.Args} {K}
    (hK : D.Bounded I K) (hq : 1000 ≤ q)
    (hx : ∀ᶠ i in s.b.l, env (x i) ∈ K ∧ ‖(x i).1.1‖ ≤ s.b.p (-(4 * q)) i ∧
      (x i).loc I ∈ Metric.thickening (s.b.p (-16) i) (s.dom i)) :
    Tiny I s q (fun i (_ : E) => x i) := by
  have hf := s.b.e_const (E := E) (s.b.big_of_le (hx.mono fun _ hi => hi.2.1))
  have he := hx.mono fun _ => And.left
  refine ⟨.of_mov (s.b.e_const (s.b.big_of_compact hK.compact he)) (hK.lands he)
    (hf.raise (by omega)) (hx.mono fun _ hi => hi.2.2) ?_, hq, hf⟩
  simp only [sub_self]
  exact s.b.e_zero _

/-! ### Make a family using L-powers -/

variable {l : Filter ι} {n : ι → ℕ} {u v : ℝ}

lemma L_mono {n : ℕ} (h : u ≤ v) : scaleL n ^ u ≤ scaleL n ^ v :=
  Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) h

lemma L_little (hn : Tendsto n l atTop) (h : u < v) :
    (fun i => scaleL (n i) ^ u) =o[l] (fun i => scaleL (n i) ^ v) := by
  apply Asymptotics.isLittleO_of_tendsto
    (fun _ e => ((Real.rpow_pos_of_pos (scaleL.pos _) _).ne' e).elim)
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp (scaleL.tendsto.comp hn)).congr ?_
  intro i
  rw [Function.comp_apply, Function.comp_apply, neg_sub, Real.rpow_sub (scaleL.pos _)]

def Lbatch (hv : 0 < v) (hn : Tendsto n l atTop) : Batch ι where
  l := l
  T i := scaleL (n i) ^ v
  ge _ := Real.one_le_rpow (scaleL.one_le _) hv.le
  large := (tendsto_rpow_atTop hv).comp (scaleL.tendsto.comp hn)

lemma Lbatch_p {hv : 0 < v} {hn : Tendsto n l atTop} (m : ℤ) (i : ι) :
    (Lbatch hv hn).p m i = scaleL (n i) ^ ((m : ℝ) * v) := by
  rw [mul_comm, Real.rpow_mul (scaleL.pos _).le, Real.rpow_intCast]
  rfl

/-- Family obtained from a good track sequence. `b` is `Lbatch hv hn`. -/
def family (D : Dim) {t : ℕ → Track D.d} {dom}
    (ht : Track.Good v t dom) (hv : 0 < v) (hn : Tendsto n l atTop) : Family D ι where
  b := Lbatch hv hn
  t i := t (n i)
  dom i := dom (n i)
  src := ht.bounds.choose
  dst := ht.bounds.choose_spec.choose
  ranges := ht.bounds.choose_spec.choose_spec.choose
  ok := by
    simp only [Lbatch_p, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    exact hn.eventually ht.bounds.choose_spec.choose_spec.choose_spec

variable {t : ℕ → Track D.d} {dom : ℕ → Set (Loc D.d)}

lemma family_p {ht : Track.Good v t dom} {hv : 0 < v} {hn : Tendsto n l atTop}
    (m : ℤ) (i : ι) :
    (family D ht hv hn).b.p m i = scaleL (n i) ^ ((m : ℝ) * v) :=
  Lbatch_p (hv := hv) (hn := hn) _ _

lemma family_le {ht : Track.Good v t dom} {hv : 0 < v} {hn : Tendsto n l atTop}
    {m : ℤ} (h : (m : ℝ) * v ≤ u) (i : ι) :
    (family D ht hv hn).b.p m i ≤ scaleL (n i) ^ u :=
  (family_p _ _).trans_le (L_mono h)

lemma le_family {ht : Track.Good v t dom} {hv : 0 < v} {hn : Tendsto n l atTop}
    {m : ℤ} (h : u ≤ (m : ℝ) * v) (i : ι) :
    scaleL (n i) ^ u ≤ (family D ht hv hn).b.p m i :=
  (L_mono h).trans_eq (family_p _ _).symm

lemma Tiny.of_valid {K} {x : ι → D.Args} (hK : D.Bounded I K)
    (ht : Track.Good v t dom) (hv : 0 < v) (hn : Tendsto n l atTop)
    (hq : 1000 ≤ q) (hu : 4 * q * v ≤ u)
    (ha : ∀ᶠ i in l, Slot.Valid I K (scaleL (n i) ^ (-u)) ((t (n i)).move (dom (n i))) (x i)) :
    Tiny I (family D ht hv hn) q (fun i (_ : E) => x i) := by
  let s := family D ht hv hn
  apply of_point hK hq
  refine ha.mono fun i hi => ?_
  have he : scaleL (n i) ^ (-u) ≤ s.b.p (-(4 * q)) i :=
    le_family (by rw [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, neg_mul]; exact neg_le_neg hu) i
  exact ⟨hi.env, hi.field.trans he,
    Metric.thickening_mono (he.trans (s.b.le (by omega : -(4 * q) ≤ -16) i)) _ hi.loc⟩

/-- Normalized probe from a stable-slot test. -/
lemma Tiny.of_test {K x r} (hK : D.Bounded I K)
    (ht : Track.Good v t dom) (hv : 0 < v) (hq : 1000 ≤ q) (hu : 4 * q * v ≤ u)
    (ha : Slot.Test u I K (fun n => (t n).move (dom n)) l n x r a) :
    Tiny I (family D ht hv ha.tendsto) q (fun i z => a i (x i + r i • z)) := by
  let s := family D ht hv ha.tendsto
  have he (i) : scaleL (n i) ^ (-u) ≤ s.b.p (-(4 * q)) i :=
    le_family (by rw [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, neg_mul]; exact neg_le_neg hu) i
  have hle : -(4 * q) ≤ -16 := by omega
  have hm := s.b.big_of_le (.of_forall fun i =>
    (Real.norm_of_nonneg (Real.rpow_pos_of_pos (scaleL.pos (n i)) (-u)).le).trans_le (he i))
  have hf : s.b.Est (-(4 * q)) (fun i z => (a i (x i + r i • z)).1.1) :=
    ha.field.rescale.mono hm
  refine ⟨.of_mov ?_ ?_ (hf.raise hle) ?_ ?_, hq, hf⟩
  · rw [Batch.Est, Batch.p_zero']
    exact ha.env.rescale
  · simp only [smul_zero, add_zero]
    exact hK.lands (ha.valid.mono fun _ hi => hi.env)
  · simp only [smul_zero, add_zero]
    exact ha.valid.mono fun i hi => Metric.thickening_mono
      ((he i).trans (s.b.le hle i)) _ hi.loc
  · simp only [smul_zero, add_zero]
    exact ha.loc.est.rescale.mono (hm.trans (s.b.big hle))

end Shoot

/-! ## What the family estimates give -/

namespace Shoot

/-! ### Prediction of flow steps: compact jobs -/

open StickIdx

/-- A call to either of the two fixed flows, with a sign to indicate
which. Shrink factor σ is one in a non-remote call. Matrix parameter
already divided by σ, and outer position shrunk. -/
abbrev Job (D : Dim) := ℝ × RemoteParams D.Body D.d × ℝ × Extended D

def request (I : D.Idx) (t : Track D.d) (a : D.Args) (j : ℕ) (τ : ℝ) : Job D :=
  (bif t.remote j then 1 else -1,
    (a.1.w.mass I, t.σ j, a.1.lam, (t.σ j)⁻¹ • a.1.U),
    dur I t j a + τ,
    tideShrink (t.σ j) (extend a.1 (mesh I t j a) 0))

def answer (I : D.Idx) (j : Job D) : Extended D :=
  if 0 < j.1 then
    (I.remoteFamily .B D.d j.2.1).flowOrd j.2.2.1 j.2.2.2
  else
    (I.tideFamily .B D.d (j.2.1.1, j.2.1.2.2)).flowOrd j.2.2.1 j.2.2.2

/-! ### Survey: at centers -/

/-- At every probe's center arguments. -/
structure Survey (I : D.Idx) (s : Family D ι) (x : ι → D.Args) : Prop where
  lift : ∀ᶠ i in s.b.l, LiftOK I (s.t i).iso (s.t i).src.prim (s.t i).dst.prim (x i)
  cmp_env : Lands (fun i => env (cmp I (s.t i) (x i))) s.b.l (Dim.region I)
  src : Lands (fun i => entry I (s.t i).src (x i)) s.b.l (epochCrossing I s.src.cut).dom
  dst : Lands (fun i => entry I (s.t i).dst (cmp I (s.t i) (x i))) s.b.l
    (epochCrossing I s.dst.cut).dom
  cmp_time : Tendsto (fun i => (x i).1.lam *
    (s.t i).iso.clock (s.t i).dst.prim ((x i).loc I)) s.b.l (𝓝 0)
  src_time : Tendsto (fun i => (x i).1.lam *
    (s.t i).src.push.clock (epochPrim D.d) ((x i).loc I)) s.b.l (𝓝 0)
  dst_time : Tendsto (fun i => (x i).1.lam *
    (s.t i).dst.push.clock (epochPrim D.d) ((cmp I (s.t i) (x i)).loc I)) s.b.l (𝓝 0)
  time {j : ι → ℕ} (hj : ∀ᶠ i in s.b.l, j i ≤ (s.t i).steps.count) :
    Tendsto (fun i => (x i).1.lam * clock I (s.t i) (j i) (x i)) s.b.l (𝓝 0)
  job {j : ι → ℕ} {τ : ι → ℝ}
      (hj : ∀ᶠ i in s.b.l, j i < (s.t i).steps.count)
      (hτ : τ =O[s.b.l] s.b.p (-16)) :
    Lands (fun i => request I (s.t i) (x i) (j i) (τ i)) s.b.l {z | NC.NCAt (answer I) z} ∧
    ∀ᶠ i in s.b.l, finish I (s.t i) (j i) (x i) (τ i) =
      tideShrink ((s.t i).σ (j i))⁻¹ (answer I (request I (s.t i) (x i) (j i) (τ i)))
  residual {j : ι → ℕ} (hj : ∀ᶠ i in s.b.l, j i < (s.t i).steps.count) :
    AEst s.b.l (fun _ => 0) (s.b.p (-16))
      (fun i => (prob I (s.t i)).residual (j i) (x i)) (s.b.p 2)
  inverse {j : ι → ℕ} (hj : ∀ᶠ i in s.b.l, j i < (s.t i).steps.count) :
    ∀ᶠ i in s.b.l, ((prob I (s.t i)).jac (j i) (ref (x i))).IsInvertible ∧
      ‖((prob I (s.t i)).jac (j i) (ref (x i))).inverse‖ ≤ s.b.p 173 i

/-! ### Main estimate -/

/-- Results of testing a `Tiny` probe. One power budget, independent of q,
for bounds and cost. The extra parameter q tunes the Picard gain and
solution radius (important for numerical prediction). -/
structure Tested (I : D.Idx) (s : Family D ι) (q : ℤ) (a : ι → E → D.Args) : Prop where
  valid : ∀ᶠ z in s.b.l ×ˢ 𝓝 0, ∀ᶠ x in 𝓝 (a z.1 z.2),
    Valid I (s.t z.1) (s.b.p 100 z.1) (s.b.p (-(2 * q)) z.1) (s.b.p (-q + 1) z.1) x
  cmp_est : s.b.Est 100 (fun i z => cmp I (s.t i) (a i z))
  f : s.b.Est 100 (fun i z => F I (s.t i) (a i z))
  g : s.b.Est 100 (fun i z => G I (s.t i) (a i z))
  scaled (hl : ∀ᶠ i in s.b.l, ∀ z, (a i z).1.lam ≠ 0) :
    s.b.Est 100 (fun i z =>
      (a i z).1.lam • (anchorCrossing I (s.t i).src).emb (a i z))

lemma Tested.center {s : Family D ι} {a : ι → E → D.Args} {q}
    (h : Tested I s q a) :
    ∀ᶠ i in s.b.l, ∀ᶠ x in 𝓝 (a i 0),
      Valid I (s.t i) (s.b.p 100 i) (s.b.p (-(2 * q)) i) (s.b.p (-q + 1) i) x :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually h.valid

structure FamilyAPI : Prop where
  survey {D : Dim} {I : D.Idx} {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {s : Family D ι} {a : ι → E → D.Args}
      (h : Probe I s a) : Survey I s (fun i => a i 0)
  test {D : Dim} {I : D.Idx} {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {s : Family D ι} {q} {a : ι → E → D.Args}
      (h : Tiny I s q a) : Tested I s q a

/-- Prediction assertion. -/
def Prediction : Prop :=
  ∀ (D : Dim) (a b : ℕ), 28500 < a → a < b →
    ∀ᶠ k in hierarchy, ∀ (I : D.Idx) (t : ℕ → Track D.d) (s),
      Track.Good (k.lo b) t s → ∀ K, D.Bounded I K →
        NC.Predict (k.lo 28500) (k.hi 28500) 100
          (Slot.Query (k.lo a) I K (fun n => (t n).move (s n))
            (fun n => realize I (t n)))

end Shoot
end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
