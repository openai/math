module

public import OAI.NumberTheory.Langlands.BlochKato.Eye.Capture
public import OAI.NumberTheory.Langlands.BlochKato.Eye.Law.Measurable
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
public import OAI.NumberTheory.Langlands.BlochKato.Tone.Good.ToneReplica
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaAPI
public import OAI.NumberTheory.Langlands.BlochKato.FlipAPI
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Weak readings

Assuming versions with weak-* convergence for squared solar distances,
derive weak-* convergence for negative Busemann tests too, by homogeneous
linear traps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Eye

open MeasureTheory _root_.Filter EN Lab
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Geo finiteKit} {A : Lab finiteKit}
variable (e : Eye X Ω) (d : PosReal)

def solar (u v : RepSeq X A) (n : ℕ) (ω : Ω) : ℝ :=
  repScale d n ^ 2 * (e.shade ω).D (u n) (v n) ^ 2

variable {e} (he : e.Law μ)
include he

lemma Law.solar_meas (u v : RepSeq X A) (n) : AEMeasurable (e.solar d u v n) μ :=
  aemeasurable_const.mul ((he.meas_D _ _).pow_const _)

lemma Law.solar_le (u v : RepSeq X A) (n ω) :
    e.solar d u v n ω ≤ (repScale d n * dist (u n) (v n)) ^ 2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((he.law ω).le_sq ..) (sq_nonneg _)

variable [ReplicaAPI] {d} {u v : RepSeq X A} {x y : State (replica d X) A}

lemma Law.solar_bounds (hu : RepTo u x) (hv : RepTo v y) :
    InBounds μ (e.solar d u v) :=
  inBounds_of_majorant ((hu.dist hv).pow 2) (Eventually.of_forall fun n => .of_forall fun ω =>
    by rw [abs_of_nonneg (by unfold solar; positivity)]; exact he.solar_le _ _ _ _ _)

variable {r : Eye (replica d X) Ω}

lemma IsReplica.solar (hr : e.IsReplica μ d r) (hu : RepTo u x) (hv : RepTo v y) :
    Capture μ (e.solar d u v) (fun ω => (r.shade ω).D x y ^ 2) :=
  .of_weakly (hr.weakly hu hv) (he.solar_bounds hu hv) (he.solar_meas d _ _)
    ((hr.law.meas_D _ _).pow_const _) (Eventually.of_forall fun ω =>
      (abs_of_nonneg (sq_nonneg _)).trans_le ((hr.law.law ω).le_sq ..))

variable [IsCone X] [SigmaFinite μ]

omit he [ReplicaAPI] in
lemma Capture.interval {F : ℕ → Ω → ℝ} {f : Ω → ℝ} (hf : Capture μ F f)
    {c : ℕ → ℝ} {C : ℝ} (hc : Tendsto c UFrame.omega.f (𝓝 C))
    (h : ∀ n ω, F n ω ∈ Set.Icc 0 (c n)) :
    ∀ᵐ ω ∂μ, f ω ∈ Set.Icc 0 C :=
  ((Capture.limit tendsto_const_nhds).mono hf
    (Eventually.of_forall fun n => .of_forall fun ω => (h n ω).1)).and
  (hf.mono (.limit hc) (Eventually.of_forall fun n => .of_forall fun ω => (h n ω).2))

lemma IsReplica.j (hr : e.IsReplica μ d r) (hu : RepTo u x) (hv : RepTo v y) :
    Capture μ (fun n ω => repScale d n ^ 2 * (e.shade ω).j (u n) (v n))
      (fun ω => (r.shade ω).j x y) := by
  let F n ω := repScale d n ^ 2 * (e.shade ω).j (u n) (v n)
  let f := capture μ F
  have hx := hu.dist (repTo_zero ..)
  have hy := hv.dist (repTo_zero ..)
  have hf : Capture μ F f := by
    apply Capture.of_bounds
    refine inBounds_of_majorant (hx.mul hy) (Eventually.of_forall fun n => .of_forall fun ω => ?_)
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((he.law ω).abs_j ..) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)

  have main (t : ℝ) (ht : 0 < t) : ∀ᵐ ω ∂μ, t * |f ω - (r.shade ω).j x y| ≤ dist y 0 ^ 2 := by
    have h := ((hf.const_mul (2*t)).add
      (hr.solar he (hu.dilate (t := t) tendsto_const_nhds) hv)).sub
      (.limit ((hx.const_mul t).pow 2))
    have i := h.interval (hy.pow 2) (fun n ω => by
      obtain ⟨l,r⟩ := (he.law ω).trap (u n) (v n) ht
      dsimp [Eye.solar, F]
      constructor
      · linear_combination (repScale d n)^2 * l
      · linear_combination (repScale d n)^2 * r)
    filter_upwards [i] with ω ⟨l₁,r₁⟩
    obtain ⟨l₂,r₂⟩ := (hr.law.law ω).trap x y ht
    rw [← abs_of_pos ht, ← abs_mul, abs_le]
    constructor <;> linarith only [l₁,r₁,l₂,r₂]
  apply hf.congr
  have := ae_all_iff.mpr fun n : ℕ => main (n + 1) (by positivity)
  filter_upwards [this] with ω h
  by_contra ne
  obtain ⟨n, hn⟩ := exists_nat_gt (dist y 0 ^ 2 / |f ω - (r.shade ω).j x y|)
  exact (not_lt.mpr (h n)) ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp
    (hn.trans (lt_add_one _)))

omit [ReplicaAPI] [SigmaFinite μ] in
lemma Law.J_lip_right (ω) (x : State X A) (a b : Tone A) :
    |e.J x a ω - e.J x b ω| ≤ dist x 0 * dist (a.state X) (b.state X) := by
  rw [he.J_eq, he.J_eq]
  have h := (he.law ω).j_mixed x 0 (a.state X) (b.state X)
  simp only [(he.law ω).j_zero_left, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((he.law ω).le ..) dist_nonneg)

lemma IsReplica.fixed (hr : e.IsReplica μ d r) (hu : RepTo u x)
    {a : Tone A} (ha : a.Good) :
    Capture μ (fun n ω => repScale d n ^ 2 * e.J (u n) (a.copies n) ω) (r.J x a) := by
  simpa only [he.J_eq, ← hr.law.J_eq] using hr.j he hu (ha.repTo d X)

omit he [ReplicaAPI] in
lemma Capture.abs_sub {F G H : ℕ → Ω → ℝ} {f g k : Ω → ℝ}
    (hf : Capture μ F f) (hg : Capture μ G g) (hk : Capture μ H k)
    (h : ∀ᶠ n in UFrame.omega.f, ∀ᵐ ω ∂μ, |F n ω - G n ω| ≤ H n ω) :
    ∀ᵐ ω ∂μ, |f ω - g ω| ≤ k ω := by
  simp only [abs_le', neg_sub] at h ⊢
  exact ((hf.sub hg).mono hk (h.mono fun _ hn => hn.mono fun _ => And.left)).and
    ((hg.sub hf).mono hk (h.mono fun _ hn => hn.mono fun _ => And.right))


/-- Probe with a thermal pattern varying over phases. Identify the limit
first by comparison to any fixed probe, then simultaneously countably
many; this avoids needing a sup-norm approximation. -/
lemma IsReplica.probe (hr : e.IsReplica μ d r) (hu : RepTo u x)
    {t : Ω → Tone A} (ht : AEMeasurable t μ)
    (good : ∀ᵐ ω ∂μ, (t ω).Good)
    {M : ℝ} (bdd : ∀ᵐ ω ∂μ, dist ((t ω).state (replica d X)) 0 ≤ M) :
    Capture μ (fun n ω => repScale d n ^ 2 * e.J (u n) ((t ω).copies n) ω)
      (fun ω => r.J x (t ω) ω) := by
  let P := Tone.state (A := A) (replica d X)
  let C := dist x 0 + 1
  have hC : dist x 0 < C := lt_add_one _
  have hc : 0 ≤ C := dist_nonneg.trans hC.le
  have h := (hu.dist (repTo_zero ..)).eventually (ge_mem_nhds hC)
  let F n ω := repScale d n ^ 2 * e.J (u n) ((t ω).copies n) ω
  let f := capture μ F
  have hf : Capture μ F f := by
    apply Capture.of_bounds
    refine ⟨C * M, h.mono fun n hn => ?_⟩
    filter_upwards [good, bdd] with ω g b
    dsimp [F]
    rw [he.J_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((he.law ω).abs_j ..) (sq_nonneg _)).trans ?_
    rw [sq, mul_mul_mul_comm, ← dist_repEmbed d (Tone.state _ _) 0 (A := A),
      repEmbed_zero, g.repEmbed]

    exact mul_le_mul hn b dist_nonneg hc
  have meas : AEStronglyMeasurable (fun ω => P (t ω)) μ := by
    obtain ⟨t',m,a⟩ := ht
    refine ⟨P ∘ t', (Tone.stronglyMeasurable_state _).comp_measurable m, ?_⟩
    filter_upwards [a] with ω h using congrArg P h
  have main (a : Tone A) (ha : a.Good) :
      ∀ᵐ ω ∂μ, |f ω - r.J x (t ω) ω| ≤ (C+C) * dist (P (t ω)) (P a) := by
    have hd : Capture μ (fun _ ω => dist (P (t ω)) (P a))
        (fun ω => dist (P (t ω)) (P a)) := by
      refine .constant (meas.dist aestronglyMeasurable_const).aemeasurable
        (C := M + dist 0 (P a)) ?_
      filter_upwards [bdd] with ω b
      rw [abs_of_nonneg dist_nonneg]
      exact (dist_triangle _ 0 _).trans (add_le_add_left b _)
    have eq := hf.abs_sub (hr.fixed he hu ha) (hd.const_mul C)
      (h.mono fun n hn => good.mono fun ω g => by
        dsimp [F]
        rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine (mul_le_mul_of_nonneg_left (he.J_lip_right ..) (sq_nonneg _)).trans ?_
        rw [sq, mul_mul_mul_comm, ← dist_repEmbed d (Tone.state _ _) _ (A := A),
          g.repEmbed, ha.repEmbed]
        exact mul_le_mul_of_nonneg_right hn dist_nonneg)

    filter_upwards [eq] with ω le
    rw [add_mul]
    refine (abs_sub_le _ (r.J x a ω) _).trans (add_le_add le ?_)
    rw [abs_sub_comm]
    exact (hr.law.J_lip_right ..).trans (mul_le_mul_of_nonneg_right hC.le dist_nonneg)
  apply hf.congr
  obtain ⟨s,c,ds⟩ := TopologicalSpace.exists_countable_dense ↥{a : Tone A | a.Good}
  let : Countable s := c
  have := ae_all_iff.mpr (fun a : s => main a.val a.val.property)
  filter_upwards [this, good] with ω le g
  let D := |f ω - r.J x (t ω) ω|
  have closed : IsClosed {a : {a : Tone A // a.Good} |
      D ≤ (C+C)*dist (P (t ω)) (P a.val)} :=
    isClosed_le continuous_const (continuous_const.mul (continuous_const.dist
      (Tone.continuousOn_state _).domRestrict))
  have hh := closure_minimal (fun a ha => le ⟨a,ha⟩) closed (ds ⟨_,g⟩)
  change D ≤ (C+C)*dist (P (t ω)) (P (t ω)) at hh
  simpa [D, sub_eq_zero] using hh

omit [IsCone X] in
lemma IsReplica.exact (hr : e.IsReplica μ d r)
    (hu : RepTo u x) (hv : RepTo v y)
    (h : ∀ n ω, (e.shade ω).D (u n) (v n) = dist (u n) (v n)) :
    ∀ ω, (r.shade ω).D x y = dist x y := by
  have eq := (hr.solar he hu hv).eq_of_eq (.limit ((hu.dist hv).pow 2))
    (Eventually.of_forall fun n => .of_forall fun ω => by rw [Eye.solar, mul_pow, h])
  exact hr.eq_const _ _ _ (eq.mono fun ω => (sq_eq_sq₀ ((hr.law.law ω).nonneg ..) dist_nonneg).mp)

omit [IsCone X] in
lemma IsReplica.prism (hr : e.IsReplica μ d r) (p : e.Prismatic) : r.Prismatic := by
  intro ω
  constructor
  intro A B x y
  refine hr.exact he ((repTo_realizer x).tens (repTo_zero ..))
    ((repTo_zero ..).tens (repTo_realizer y)) (fun n ω => ?_) ω
  rw [repTens, repTens, dist_push, (he.law ω).gate, (p ω).sector]

lemma IsReplica.motion (hr : e.IsReplica μ d r)
    (g : ∀ n, Gate (rep n A) (rep n A))
    (f : State (replica d X) A → State (replica d X) A)
    (h : ∀ {u x}, RepTo u x → RepTo (fun n => push (g n) (u n)) (f x))
    (x y) (s) (ω) :
    r.δ (f x) (f y) s ω = r.δ x y s ω := by
  rw [hr.law.δ_eq, hr.law.δ_eq]
  have hx := repTo_realizer x
  have hy := repTo_realizer y
  have hs : Tendsto (fun _ => s) UFrame.omega.f (𝓝 s) := tendsto_const_nhds
  have eq := (hr.solar he ((h hx).dilate hs) ((h hy).dilate hs)).eq_of_eq
    (hr.solar he (hx.dilate hs) (hy.dilate hs))
    (Eventually.of_forall fun n => .of_forall fun ω => by
      rw [Eye.solar, Eye.solar, ← push_dilate, ← push_dilate, (he.law ω).gate])
  apply hr.eq_of_ae
  exact eq.mono fun ω =>
    (sq_eq_sq₀ ((hr.law.law ω).nonneg ..) ((hr.law.law ω).nonneg ..)).mp

lemma repLaw_of_exists [FlipAPI] (ex : ∃ r, e.IsReplica μ d r) : e.RepLaw μ d := by
  have h : e.IsReplica μ d (e.repl μ d) := by
    unfold repl
    exact Classical.epsilon_spec ex
  refine
    { toIsReplica := h
      prism := h.prism he
      δ_flip := fun k => h.motion he _ _ (FlipAPI.repTo_flip k)
      δ_flipLeft := fun k => h.motion he _ _ (FlipAPI.repTo_flipLeft k)
      weak_δ := ?_
      weak_j := ?_
      weak_J := ?_ }
  · intro A u v x y hu hv s
    simp only [he.δ_eq, h.law.δ_eq]
    exact h.weakly (hu.dilate tendsto_const_nhds) (hv.dilate tendsto_const_nhds)
  · exact fun hu hv => (h.j he hu hv).weakly fun n =>
      aemeasurable_const.mul (he.j_aemeasurable aestronglyMeasurable_const aestronglyMeasurable_const)
  · exact fun {_ _ _} hu {_} ht good {_} bdd => (h.probe he hu ht good bdd).weakly fun n =>
      aemeasurable_const.mul (he.J_aemeasurable aestronglyMeasurable_const
        ((Tone.continuous_copies n).measurable.comp_aemeasurable ht))

end OAI.NumberTheory.Langlands.BlochKato.Eye
