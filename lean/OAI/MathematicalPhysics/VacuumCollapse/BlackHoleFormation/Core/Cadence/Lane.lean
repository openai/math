module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.Algebra.Ring.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecayInterp

/-!
Generic tools for echo extraction: closeness, translated fields,
synchronization and its periodic limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter Topology

/-! Some uniform closeness notation for the merger. -/

@[expose] public section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform jet closeness to the base function. -/
def Close (k : ℕ) (s : Set E) (f : ℕ → E → F) (g : E → F) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ s,
    ContDiffAt ℝ k (f n) x ∧ jnorm k (f n - g) x ≤ ε

def Bounded (k : ℕ) (s : Set E) (g : E → F) : Prop :=
  ∃ B, ∀ x ∈ s, ContDiffAt ℝ k g x ∧ jnorm k g x ≤ B

variable {k j : ℕ} {s s' : Set E} {f : ℕ → E → F} {g : E → F}

lemma Close.restrict (h : Close k s f g) (hs : s' ⊆ s) : Close k s' f g :=
  fun ε he => (h ε he).mono fun _ hn x hx => hn x (hs hx)

lemma Close.of_le (h : Close k s f g) (hj : j ≤ k) : Close j s f g :=
  fun ε he => (h ε he).mono fun _ hn x hx =>
    ⟨(hn x hx).1.of_le (Nat.cast_le.mpr hj), (jnorm_mono hj).trans (hn x hx).2⟩

lemma Close.cd (h : Close k s f g) :
    ∀ᶠ n in atTop, ∀ x ∈ s, ContDiffAt ℝ k (f n) x :=
  (h _ zero_lt_one).mono fun _ hn x hx => (hn x hx).1

lemma Close.bounded (h : Close k s f g) (hg : Bounded k s g) :
    ∃ B, ∀ᶠ n in atTop, ∀ x ∈ s, ContDiffAt ℝ k (f n) x ∧ jnorm k (f n) x ≤ B := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨1+C, (h _ zero_lt_one).mono fun n hn x hx => ⟨(hn x hx).1, ?_⟩⟩
  obtain ⟨a, b⟩ := hn x hx
  obtain ⟨c, d⟩ := hC x hx
  rw [← sub_add_cancel (f n) g]
  exact (jnorm_add (a.sub c) c).trans (add_le_add b d)

lemma Bounded.cd (h : Bounded k s g) : ∀ x ∈ s, ContDiffAt ℝ k g x :=
  fun x hx => (h.choose_spec x hx).1

lemma Bounded.restrict (h : Bounded k s g) (hs : s' ⊆ s) : Bounded k s' g :=
  h.imp fun _ h x hx => h x (hs hx)

lemma Bounded.of_le (h : Bounded k s g) (hj : j ≤ k) : Bounded j s g :=
  h.imp fun _ h x hx =>
    ⟨(h x hx).1.of_le (Nat.cast_le.mpr hj), (jnorm_mono hj).trans (h x hx).2⟩

lemma shift_error (f g : E → F) (a x : E) (h : Function.Periodic g a) :
    jnorm k ((fun y => f (a + y)) - g) x = jnorm k (f-g) (a+x) := by
  rw [← jnorm_comp_add_left]
  congr 1
  funext y
  simp only [Pi.sub_apply, add_comm a y, h y]

/-- Recover local windows convergence after recentering. -/
lemma Close.slide (h : Close k s f g) {I : Type*} {l : Filter I} {u : I → ℕ}
    (hu : Tendsto u l atTop) {a : I → E} (ha : ∀ i, Function.Periodic g (a i))
    {x : E} (hg : ContDiffAt ℝ k g x)
    (hx : ∀ᶠ z in l ×ˢ 𝓝 x, a z.1 + z.2 ∈ s) :
    TendsCAt k l (fun i y => f (u i) (a i + y)) g x := by
  refine .of_tendsto_jnorm_sub hg ?_ ?_
  · exact hx.mp (((hu.comp tendsto_fst).eventually h.cd).mono fun _ hz hx =>
      (hz _ hx).comp _ (contDiffAt_const.add contDiffAt_id))
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hx, tendsto_fst.eventually (hu.eventually (h _ (half_pos he)))] with z hz h
    rw [Real.dist_0_eq_abs, abs_of_nonneg (jnorm_nonneg ..), shift_error _ _ _ _ (ha _)]
    exact (h _ hz).2.trans_lt (half_lt_self he)

end

/-!
# Extracting a periodic image from synchronization

A generic lemma used for the two chambers and for the drift derivative.
Given a field with bounded jets on an open tube, synchronizing
exponentially with both a time-translate of itself and an external
reference, we define a periodic profile canonically from that reference.
The actual field tends exponentially to the profile there. The convergence
holds also locally with derivatives, by Ascoli. Uniform jet comparisons
with a fixed base field transfer.
-/

section
open SmoothBranching.Extensions

variable {E F : Type*}

@[expose] public section

structure Lane (E : Type*) where
  domain : Set E
  clock : E → ℝ
  step : ℝ → E

variable [NormedAddCommGroup E]
  [NormedAddCommGroup F]

namespace Lane
variable (L : Lane E)

structure Valid : Prop where
  open_domain : IsOpen L.domain
  ct : Continuous L.clock
  shift (t : ℝ) (x : E) : L.clock (L.step t + x) = t + L.clock x
  mem (t : ℝ) {x : E} : x ∈ L.domain → L.step t + x ∈ L.domain
  add (s t : ℝ) : L.step (s+t) = L.step s + L.step t

def tail : Filter E := comap L.clock atTop ⊓ principal L.domain
def forward := L.domain ∩ {x | 0 < L.clock x}

/-- Canonical periodic profile from the reference field. -/
def image (T : ℝ) (r : E → F) (x : E) :=
  limUnder atTop (fun k : ℕ => r (L.step (k*T) + x))

structure Lock (T : ℝ) (f r : E → F) : Prop where
  self : Decay L.tail L.clock (fun x => f x - f (L.step T + x))
  reference : Decay L.tail L.clock (f - r)

structure Track [NormedSpace ℝ E] [NormedSpace ℝ F]
    (T : ℝ) (f g : E → F) (k : ℕ) : Prop where
  error : Decay L.tail L.clock (f - g)
  tends (x : E) : x ∈ L.domain →
    TendsCAt k atTop (fun n : ℕ => fun y => f (L.step (n*T) + y)) g x

end Lane
end

variable [NormedAddCommGroup E] [NormedAddCommGroup F]

namespace Lane

variable {L : Lane E} {T : ℝ} {f r : E → F} {x : E}

omit [NormedAddCommGroup E] in
private lemma eventually_tail {p : E → Prop} :
    (∀ᶠ x in L.tail, p x) ↔
      ∃ t, ∀ x ∈ L.domain, t ≤ L.clock x → p x := by
  rw [tail, eventually_inf_principal, eventually_comap, eventually_atTop]
  refine exists_congr fun t => ⟨fun h x hx hx' => h _ hx' x rfl hx, ?_⟩
  rintro h _ hy x rfl hx
  exact h x hx hy

public lemma Valid.nsmul (hL : L.Valid) (n : ℕ) (t : ℝ) :
    L.step (n*t) = n • L.step t := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, zero_smul] using
      (add_left_cancel ((hL.add 0 0).symm.trans (by simp)) : L.step 0 = 0)

  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hL.add, ih, succ_nsmul]

public lemma periodic (hL : L.Valid) (T : ℝ) (r : E → F) :
    Function.Periodic (L.image T r) (L.step T) := by
  intro x
  unfold image Filter.limUnder
  simp only [add_comm x, ← add_assoc, ← hL.add]
  conv_rhs =>
    rw [← map_add_atTop_eq_nat 1, map_map]
  simp [Function.comp_def, add_mul]

omit [NormedAddCommGroup E] in
private lemma tends_zero (h : Decay L.tail L.clock f) :
    Tendsto f L.tail (𝓝 0) :=
  h.tendsto (tendsto_abs_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left))

private lemma goes {I : Type*} {l : Filter I} {t : I → ℝ} {y : I → E}
    (hL : L.Valid) (ht : Tendsto t l atTop) (hy : Tendsto y l (𝓝 x)) (hx : x ∈ L.domain) :
    Tendsto (fun i => L.step (t i) + y i) l L.tail := by
  rw [tail, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  simp only [Function.comp_def, hL.shift]
  exact ⟨ht.atTop_add (hL.ct.continuousAt.tendsto.comp hy),
    (hy.eventually (hL.open_domain.mem_nhds hx)).mono fun _ hi => hL.mem _ hi⟩

private lemma error [CompleteSpace F] (hL : L.Valid) (hT : 0 < T) (h : L.Lock T f r) :
    Decay L.tail L.clock (f - L.image T r) := by
  obtain ⟨c, hc, C, _, hd⟩ := h.self
  obtain ⟨t, ht⟩ := eventually_tail.mp hd
  let q := Real.exp (-c*T)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hT)
  apply Decay.mk (C := C/(1-q)) hc
  apply eventually_tail.mpr
  refine ⟨max t 0, fun x hx hx' => ?_⟩
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx'
  let y (n : ℕ) := L.step (n*T) + x

  have hy (n : ℕ) :
      dist ((f ∘ y) n) ((f ∘ y) (n+1)) ≤ C * Real.exp (-c * L.clock x) * q ^ n := by
    have hn := mul_nonneg (Nat.cast_nonneg n) hT.le
    rw [dist_eq_norm, Function.comp_apply, Function.comp_apply,
      show y (n+1) = L.step T + y n from by
        simp only [y, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          add_comm (_*T) T, hL.add, add_assoc]]
    refine (ht _ (hL.mem (n*T) hx) (by
      rw [hL.shift]
      exact hx₁.trans (le_add_of_nonneg_left hn))).trans_eq ?_
    unfold q
    rw [hL.shift, abs_of_nonneg (add_nonneg hn hx₂), mul_assoc, ← Real.exp_nat_mul,
      ← Real.exp_add, mul_add, mul_left_comm, add_comm]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq hy)
  have goes' : Tendsto y atTop L.tail :=
    goes hL (tendsto_natCast_atTop_atTop.atTop_mul_const hT) tendsto_const_nhds hx
  have hr : Tendsto (r ∘ y) atTop (𝓝 a) := by
    simpa only [Function.comp_def, Pi.sub_apply, sub_sub_cancel, sub_zero] using
      ha.sub ((tends_zero h.reference).comp goes')
  have hz : y 0 = x := by unfold y; rw [hL.nsmul, zero_smul, zero_add]
  rw [Pi.sub_apply, show L.image T r x = a from hr.limUnder_eq, ← dist_eq_norm,
    abs_of_nonneg hx₂, div_mul_eq_mul_div]
  simpa only [pow_zero, mul_one, Function.comp_apply, hz] using
    dist_le_of_le_geometric_of_tendsto _ _ hq hy ha 0

omit [NormedAddCommGroup E] in
public lemma eventually_forward : ∀ᶠ x in L.tail, x ∈ L.forward :=
  eventually_tail.mpr ⟨1, fun _ hx ht => ⟨hx, zero_lt_one.trans_le ht⟩⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {k : ℕ}

private lemma track (hL : L.Valid) (hT : 0 < T) (h : L.Lock T f r)
    (hb : Bounded (k+1) L.forward f) :
    L.Track T f (L.image T r) k := by
  obtain ⟨B, hb⟩ := hb
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_const hT
  have hd := error hL hT h
  refine ⟨hd, fun x hx => .ascoli_of_pointwise (B := B) ?_ ?_⟩
  · have hg := goes hL (ht.comp tendsto_fst) tendsto_snd hx
    refine (hg.eventually eventually_forward).mono fun z hz => ?_
    obtain ⟨hc, hz⟩ := hb _ hz
    rw [Nat.cast_add, Nat.cast_one] at hc
    rw [jnorm_comp_add_left]
    exact ⟨hc.comp _ (contDiffAt_const.add contDiffAt_id), hz⟩
  · filter_upwards [hL.open_domain.mem_nhds hx] with y hy
    rw [← zero_add (L.image T r y)]
    apply (((tends_zero hd).comp (goes hL ht tendsto_const_nhds hy)).add_const
      (L.image T r y)).congr' (.of_forall fun n => ?_)
    dsimp only [Function.comp_apply, Pi.sub_apply]
    rw [add_comm _ y, hL.nsmul n T, (periodic hL T r).nsmul n y, sub_add_cancel]

public theorem extract (hL : L.Valid)
    {t : ℕ → ℝ} {a r : ℕ → E → F} {g : E → F}
    (ht : ∀ n, 0 < t n)
    (per : ∀ n, Function.Periodic g (L.step (t n)))
    (hg : Bounded (k+1) L.domain g)
    (ha : Close (k+1) L.forward a g)
    (lock : ∀ᶠ n in atTop, L.Lock (t n) (a n) (r n)) :
    Close k L.domain (fun n => L.image (t n) (r n)) g ∧
    ∀ᶠ n in atTop, L.Track (t n) (a n) (L.image (t n) (r n)) k := by
  obtain ⟨B, b⟩ := ha.bounded (hg.restrict inter_subset_left)
  have tr := lock.mp (b.mono fun n hb hl => track hL (ht n) hl ⟨B, hb⟩)
  refine ⟨fun ε he => ?_, tr⟩
  filter_upwards [tr, ha.of_le (Nat.le_succ k) ε he] with n hn ha x hx
  refine ⟨(hn.tends x hx).contDiffAt, ?_⟩
  have hg' := (hg.of_le (Nat.le_succ k)).cd x hx
  apply le_of_tendsto (((hn.tends x hx).sub hg'.tendsCAt).tendsto_jnorm le_rfl)
  filter_upwards [(goes hL
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (ht n)).comp tendsto_fst)
    tendsto_snd hx).eventually eventually_forward] with z hz
  change jnorm k ((fun y => a n (L.step (z.1*t n) + y)) - g) z.2 ≤ _
  rw [shift_error]
  · exact (ha _ hz).2
  · rw [hL.nsmul]
    exact (per n).nsmul _

end Lane

namespace Lane

variable {L : Lane E} {f : E → F} {k : ℕ} {T : ℝ}

private lemma slide (hL : L.Valid) (hT : 0 < T) (h : Decay L.tail L.clock f) :
    ∃ c > 0, ∀ x ∈ L.domain, ∃ C, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x,
      ‖f (L.step (p.1*T) + p.2)‖ ≤ C * Real.exp (-c * p.1) := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  refine ⟨_, mul_pos hc hT, fun x hx => ?_⟩
  obtain ⟨b, hb⟩ := exists_lt (L.clock x)
  refine ⟨C * Real.exp (-c * b), ?_⟩
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_const hT
  filter_upwards [(goes hL (ht.comp tendsto_fst) tendsto_snd hx).eventually h,
    tendsto_snd.eventually ((hL.ct.tendsto x).eventually (le_mem_nhds hb))] with z hz hb
  rw [hL.shift] at hz
  rw [mul_assoc, ← Real.exp_add]
  refine hz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  apply (mul_le_mul_of_nonpos_left ((add_le_add le_rfl hb).trans (le_abs_self _))
    (neg_nonpos.mpr hc.le)).trans_eq
  simp only [Function.comp_apply]
  ring

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

private lemma weighted {G : ℕ → E → F} {x : E} {c b C : ℝ} (hb : b < c)
    (cd : ∀ᶠ z in atTop ×ˢ 𝓝 x, ContDiffAt ℝ k (G z.1) z.2)
    (h : ∀ᶠ z in atTop ×ˢ 𝓝 x, jnorm k (G z.1) z.2 ≤ C * Real.exp (-c * z.1)) :
    TendsCAt k atTop (fun n : ℕ => Real.exp (b*n) • G n) 0 x := by
  have ht : Tendsto (fun p : ℕ × E => (p.1:ℝ)) (atTop ×ˢ 𝓝 x) atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_fst
  have hdec := (Real.tendsto_exp_atBot.comp
    (ht.const_mul_atTop_of_neg (sub_neg.mpr hb))).const_mul C
  rw [mul_zero] at hdec
  refine TendsCAt.of_tendsto_jnorm (cd.mono fun _ hz => hz.const_smul _)
    (squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_ hdec)
  filter_upwards [cd, h] with z hc hz
  rw [jnorm_const_smul _ hc, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, Function.comp_apply,
    ← add_mul, ← sub_eq_add_neg]

public lemma weight (hL : L.Valid) (hT : 0 < T)
    (h : Decay L.tail L.clock (jnorm k f)) (hf : ContDiff ℝ k f) :
    ∃ r > 0, ∀ b ≤ r, ∀ x ∈ L.domain,
      TendsCAt k atTop (fun n : ℕ => Real.exp (b*n) •
        (fun y => f (L.step (n*T) + y))) 0 x := by
  obtain ⟨_, hc, h⟩ := slide hL hT h
  refine ⟨_, half_pos hc, fun b hb x hx => ?_⟩
  obtain ⟨C, h⟩ := h x hx
  refine weighted (C := C) (hb.trans_lt (half_lt_self hc))
    (.of_forall fun _ => (hf.comp (contDiff_const.add contDiff_id)).contDiffAt) ?_
  filter_upwards [h] with z hz
  rw [jnorm_comp_add_left]
  exact (le_abs_self _).trans hz

omit [NormedSpace ℝ E] in
private lemma thick {x : E} {p : ℕ × E → Prop}
    (hp : ∀ᶠ z in atTop ×ˢ 𝓝 x, p z) :
    ∃ r > 0, ∀ᶠ z in atTop ×ˢ 𝓝 x, ∀ y ∈ Metric.ball z.2 r, p (z.1,y) := by
  obtain ⟨_, ha, _, hb, h⟩ := eventually_prod_iff.mp hp
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨_, half_pos hr, ?_⟩
  filter_upwards [prod_mem_prod ha (Metric.ball_mem_nhds x (half_pos hr))] with z hz y hy
  exact h hz.1 (hsub (((dist_triangle y z.2 x).trans_lt (add_lt_add hy hz.2)).trans_eq
    (add_halves r)))

/-- On the open domain (no uniform collar needed), exponential convergence
in values upgrades to exponential convergence through all but the last
derivative. -/
public lemma Track.rate {g : E → F}
    (h : L.Track T f g (k+1)) (hL : L.Valid) (hT : 0 < T)
    (hg : Function.Periodic g (L.step T)) :
    ∃ r > 0, ∀ b ≤ r, ∀ x ∈ L.domain,
      TendsCAt k atTop (fun n : ℕ => Real.exp (b*n) •
        ((fun y => f (L.step (n*T) + y)) - g)) 0 x := by
  obtain ⟨c, hc, he⟩ := slide hL hT h.error
  have hd : 0 < c / ((k+1:ℕ) : ℝ) :=
    div_pos hc (Nat.cast_pos.mpr (Nat.succ_pos _))
  refine ⟨_, half_pos hd, fun b hb x hx => ?_⟩
  obtain ⟨A, ha⟩ := he x hx
  let G (n : ℕ) := (fun y => f (L.step (n*T) + y)) - g
  have hlow : ∀ᶠ z in atTop ×ˢ 𝓝 x, ‖G z.1 z.2‖ ≤ A * Real.exp (-c * z.1) := by
    filter_upwards [ha] with z hz
    rw [Pi.sub_apply, hL.nsmul, add_comm _ z.2, (hg.nsmul z.1) z.2] at hz
    unfold G
    rw [hL.nsmul, Pi.sub_apply, add_comm _ z.2]
    exact hz
  have ht := h.tends x hx
  have cd : ∀ᶠ z in atTop ×ˢ 𝓝 x, ContDiffAt ℝ (k+1:ℕ) (G z.1) z.2 :=
    (ht.sub ht.contDiffAt.tendsCAt).eventually_contDiffAt le_rfl (by simp)
  have high := (ht.tendsto_jnorm_sub le_rfl).eventually_le_const zero_lt_one
  obtain ⟨_, hr, hbnd⟩ := thick (hlow.and (cd.and high))
  obtain ⟨C, hC⟩ := Decay.interp_exp (f := fun z : ℕ × E => G z.1)
    (tendsto_natCast_atTop_atTop.comp tendsto_fst) A 1 hc hr hbnd
  exact weighted (hb.trans_lt (half_lt_self hd))
    (cd.mono fun _ he => he.of_le (Nat.cast_le.mpr (Nat.le_succ _))) hC

end Lane

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence
