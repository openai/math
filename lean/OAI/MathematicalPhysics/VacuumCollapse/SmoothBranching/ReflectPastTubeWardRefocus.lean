module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeStabilityTests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardPrism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Refract
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Lines
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Box-scale trilinear estimates

Proof of `TriAPI`, for the continuation argument of ADS.

* First the positivity (exact coercivity, then leading-order
  coercivity, for pairs of sampled modes).
* Then the cancellations (exact, in preparation for leading-order
  test calculations).
* Then set up the coherent leading-order geometry at a box
  and align the directions for any relevant pair of frequencies.
* Apply cancellations to interacting pairs. With spectral sampling
  (`Spectrum`), conclude for the integrated tests.

We work consistently with clean representatives
of leading-order quantities; thus the exact calculations on real tensors
will transfer cleanly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.Tube
open scoped Extensions.Matrix
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix
open Ultra
open Filter

namespace Stability.Focus
open scoped Toll.Ring Toll.Tactic FilterAll PolyFamily VRing
open Tube.Sym
open CEFE.Wave (kin quad)
open Refract

/-! ## Exact polarizations -/

section
variable {m : Mtx} {p : V 4} {a : Pot}

lemma exact_wedge {E : Type} [AddCommGroup E] [Module ℝ E] {x : Frm E}
    (hp : p ≠ 0) (hx : wedgeK p x = 0) :
    x = long4 p (contract4 (test p) x) := by
  have e := (Lines.Cartan.on_one p (test p) x).symm
  rw [hx, (plin% (ctr₂ (E := E) (test p))).map_zero, dot_test hp, one_smul] at e
  exact sub_eq_zero.mp e

lemma twice (m : Mtx) (a : Pot) :
    JC (colegs m) a a = (2 : ℝ) • waveCurrent (colegs m) a :=
  (smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) _).symm

variable [Wave.KineticAPI]

lemma null_or_long (hm : Thread m 0) (ha : kin m p a = 0)
    (hx : wedgeK p a ≠ 0) : quad m p = 0 := by
  by_contra h
  have e := (cmpMix_kin hm.det h a).symm
  rw [ha, (plin% (cmpMix m p)).map_zero] at e
  exact hx (by rw [sub_eq_zero.mp e, Lines.Cartan.wedge_long])

lemma no_current (hp : p ≠ 0) (ha : wedgeK p a = 0) :
    JC (colegs m) a a = 0 := by
  rw [twice, exact_wedge hp ha]
  have e := Wave.KineticAPI.current_long ((plin% (kin m p)).map_zero) (contract4 (test p) a)
  rw [zero_add] at e
  rw [e, ← twice, (plin% (JC (colegs m) 0)).map_zero]

variable [Wave.LiftAPI]

lemma ray (hp : Light m p) (ha : kin m p a = 0) :
    ∃ r : ℝ, m.det • JC (colegs m) a a = r • pp m p ∧
      0 ≤ r ∧ (wedgeK p a ≠ 0 → 0 < r) := by
  by_cases hx : wedgeK p a = 0
  · exact ⟨0,by rw [no_current hp.2.1 hx, smul_zero, zero_smul],le_rfl,fun h => (h hx).elim⟩
  obtain ⟨s,e,h⟩ := hp.current_pp ha
  have hv := mul_pos (by norm_num : (0:ℝ) < 2) (h hx)
  exact ⟨_,by rw [twice, e, smul_smul, smul_smul, mul_assoc, mul_left_comm],hv.le,fun _ => hv⟩

end

/-! ### A pair satisfying the gauge -/

def slack (C : ℝ) (p : V 4) (a : Bool → Pot) :=
  C * (∑ t, ‖wedgeK p (a t)‖) - ∑ t, ‖a t‖

structure Pairing (C : ℝ) (m : Mtx) (p : V 4) (a : Bool → Pot) : Prop where
  kinetic (t : Bool) : kin m p (a t) = 0
  gauge : 0 ≤ slack C p a

namespace Pairing

variable {C : ℝ} {m : Mtx} {p : V 4} {a : Bool → Pot}

lemma wedge (h : Pairing C m p a) (ha : a ≠ 0) :
    ∃ t, wedgeK p (a t) ≠ 0 := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp ha
  by_contra! hw
  have hp : 0 < ∑ t, ‖a t‖ := Finset.sum_pos' (fun _ _ => norm_nonneg _)
    ⟨t, Finset.mem_univ _, norm_pos_iff.mpr ht⟩
  have h' := sub_nonneg.mp h.gauge
  simp only [hw, norm_zero, Finset.sum_const_zero, mul_zero] at h'
  exact hp.not_ge h'

lemma smul (h : Pairing C m p a) (r : ℝ) :
    Pairing C m p (r • a) := by
  refine ⟨fun t => ?_,?_⟩
  · rw [Pi.smul_apply, (plin% (kin m p)).map_smul, h.kinetic, smul_zero]
  · have e : slack C p (r • a) = ‖r‖ * slack C p a := by
      simp only [slack, Pi.smul_apply, Rules.bi.wedgeK.smul_right, norm_smul, ← Finset.mul_sum]
      ring
    rw [e]
    exact mul_nonneg (norm_nonneg _) h.gauge

variable [Wave.KineticAPI]

lemma light (h : Pairing C m p a) (hm : Thread m 0) (ha : a ≠ 0) : Light m p := by
  obtain ⟨t,ht⟩ := h.wedge ha
  exact ⟨hm, fun hp => ht (by rw [hp]; tollring), null_or_long hm (h.kinetic t) ht⟩

variable [Wave.LiftAPI]

lemma total (h : Pairing C m p a) (hm : Thread m 0) (ha : a ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      m.det • (JC (colegs m) (a true) (a true) + JC (colegs m) (a false) (a false)) = r • pp m p := by
  have hp := h.light hm ha
  choose s e sn sp using fun t => ray hp (h.kinetic t)
  refine ⟨s true + s false, ?_, by rw [smul_add, e, e, add_smul]⟩
  obtain ⟨t,ht⟩ := h.wedge ha
  cases t
  · exact add_pos_of_nonneg_of_pos (sn _) (sp _ ht)
  · exact add_pos_of_pos_of_nonneg (sp _ ht) (sn _)

lemma radiant (h : Pairing C m p a) (hm : Thread m 0) (ha : a ≠ 0) :
    0 < ∑ t, flux m (a t) (a t) := by
  obtain ⟨r,hr,e⟩ := h.total hm ha
  simp only [Fintype.sum_bool, flux, ← mul_add]
  have eq := congrArg (fun J : Current => J 0 0) e
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at eq
  rw [eq]
  exact mul_pos hr (h.light hm ha).pp_time

lemma collection (h : Pairing C m p a) (hm : Thread m 0) (y : V 4) :
    0 ≤ ∑ t, fee m y (a t) (a t) ∧
      ((∑ t, fee m y (a t) (a t)) = 0 → a ≠ 0 → dotQ m y p = 0) := by
  by_cases ha : a = 0
  · subst a
    have z : fee m y 0 0 = 0 := by tollring
    simp [z]
  obtain ⟨r,hr,e⟩ := h.total hm ha
  have d : dot4 (pull₁ m⁻¹ y) (inside m p) = dotQ m y p := by
    rw [dotQ_inside]
    generalize inside m p = z
    rw [inside]
    generalize pull₁ m⁻¹ y = x
    vring
  have eq : (∑ t, fee m y (a t) (a t)) = r * (dotQ m y p)^2 := by
    calc _
      _ = dot4 (pull₁ m⁻¹ y) (contract4 y (m.det • (JC (colegs m) (a true) (a true) +
          JC (colegs m) (a false) (a false)))) := by rw [Fintype.sum_bool]; unfold fee; tollring
      _ = _ := by
        rw [e, pp, Rules.bi.contract4.smul_right, contract_long, dot4_symm (vec m p), ← dotQ,
          Rules.bi.dot4.smul_right, Rules.bi.dot4.smul_right, d]
        simp only [smul_eq_mul, sq]
  rw [eq]
  exact ⟨mul_nonneg hr.le (sq_nonneg _), fun e _ =>
    sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hr.ne')⟩

end Pairing

/-! ### Compact coercivity -/

def surplus (c : ℝ) (m : Mtx) (a : Bool → Pot) :=
  (∑ t, flux m (a t) (a t)) - c * ‖a‖ ^ 2

lemma surplus_smul (c : ℝ) (m : Mtx) (a : Bool → Pot) (r : ℝ) :
    surplus c m (r • a) = r^2 * surplus c m a := by
  simp only [surplus, Fintype.sum_bool, Pi.smul_apply, (bi_flux _).smul_left,
    (bi_flux _).smul_right, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma coercivity [Wave.KineticAPI] [Wave.LiftAPI] {K : Set Mtx} (hK : IsCompact K)
    (ht : ∀ m ∈ K, Thread m 0) (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m : Mtx} {p : V 4} {a : Bool → Pot},
        m ∈ K → ‖p‖ ≤ 1 → Pairing C m p a → 0 ≤ surplus c m a := by
  let D := (K ×ˢ ((Metric.closedBall 0 1) ×ˢ Metric.sphere 0 1)) ∩
    {x : Mtx × V 4 × (Bool → Pot) | (∀ t, kin x.1 x.2.1 (x.2.2 t) = 0) ∧
      0 ≤ slack C x.2.1 x.2.2}
  let f (x : Mtx × V 4 × (Bool → Pot)) := ∑ t, flux x.1 (x.2.2 t) (x.2.2 t)
  let A (t : Bool) (x : Mtx × V 4 × (Bool → Pot)) := x.2.2 t
  have ca (t : Bool) : Continuous (A t) :=
    (continuous_apply t).comp (continuous_snd.comp continuous_snd)
  have hD : IsCompact D := by
    refine (hK.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))).inter_right ?_
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun t => isClosed_eq ?_ continuous_const).inter
      (isClosed_le continuous_const ?_)
    · change Continuous (fun x : Mtx × V 4 × (Bool → Pot) => kin x.1 x.2.1 (A t x))
      poly_fam
      exact (ca t).continuousAt
    · unfold slack
      refine (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)).sub
        (continuous_finsetSum _ fun t _ => (ca t).norm)
      apply Continuous.norm
      change Continuous (fun x : Mtx × V 4 × (Bool → Pot) => wedgeK x.2.1 (A t x))
      poly_fam
      exact (ca t).continuousAt
  have cf : Continuous f := by
    change Continuous (fun x : Mtx × V 4 × (Bool → Pot) => ∑ t, flux x.1 (A t x) (A t x))
    apply continuous_finsetSum
    intro t _
    poly_fam
    exact (ca t).continuousAt
  have pf (x) (hx : x ∈ D) : 0 < f x :=
    Pairing.radiant ⟨hx.2.1,hx.2.2⟩ (ht _ hx.1.1) (by
      intro h
      simpa [h] using hx.1.2.2)
  obtain ⟨c,hc,hw⟩ := hD.exists_forall_le' cf.continuousOn pf
  refine ⟨c,hc,fun {m p a} hm hp ha => ?_⟩
  by_cases h : a = 0
  · subst a
    simpa using (show 0 ≤ surplus c m ((0:ℝ) • (0 : Bool → Pot)) by
      rw [surplus_smul]; simp)
  have hr := inv_pos.mpr (norm_pos_iff.mpr h)
  apply nonneg_of_mul_nonneg_right _ (pow_pos hr 2)
  rw [← surplus_smul]
  let b := ‖a‖⁻¹ • a
  have nb : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (by simpa)]
  have hb : Pairing C m p b := ha.smul _
  have hD' : (m,p,b) ∈ D :=
    ⟨⟨hm, show p ∈ _ by simpa, show b ∈ _ by simpa⟩,hb.kinetic,hb.gauge⟩
  change 0 ≤ surplus c m b
  rw [surplus, nb, one_pow, mul_one]
  exact sub_nonneg.mpr (hw (m,p,b) hD')

/-! ## Calculating with clean representatives -/

section
variable [Setup]
open PolyFamily

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In our finite product spaces, taking norm preserves cleanliness. -/
def Window (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : Eye → E, Seen x → Clean (‖dry x‖)

namespace Window

lemma real : Window ℝ := by
  intro x hx
  have hc := (real_seen.mp hx).clean
  by_cases h : Ev (0 ≤ dry x)
  · exact hc.congr (h.mono fun h => (Real.norm_of_nonneg h).symm)
  · exact hc.neg.congr ((ev_not.mpr h).mono fun h => (Real.norm_of_nonpos (le_of_not_ge h)).symm)

lemma prod (hE : Window E) (hF : Window F) : Window (E × F) := by
  intro x hx
  by_cases h : Ev (‖(dry x).1‖ ≤ ‖(dry x).2‖)
  · exact (hF _ (Good.snd hx)).congr (h.mono fun h => (max_eq_right h).symm)
  · exact (hE _ (Good.fst hx)).congr
      ((ev_not.mpr h).mono fun h => (max_eq_left (le_of_not_ge h)).symm)

lemma pi {ι : Type} [Fintype ι] [Nonempty ι] (h : Window E) : Window (ι → E) := by
  intro x hx
  obtain ⟨i,e⟩ : ∃ i, Ev (‖dry x i‖ = ‖dry x‖) := by
    by_contra! hn
    apply ev_const.mp
    have hall : Ev (∀ i, ‖dry x i‖ ≠ ‖dry x‖) := eventually_all.mpr fun i => ev_not.mpr (hn i)
    refine hall.mono fun hn => ?_
    obtain ⟨i,-,he⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
      (fun i => nnnorm (dry x i))
    exact hn i (by rw [Pi.norm_def (dry x), he]; rfl)
  exact (h _ (Good.eval hx i)).congr e

lemma alg : Window LorAlg :=
  prod (E := V 3) (F := V 3) real.pi real.pi

lemma pot : Window Pot := alg.pi

lemma norm [FiniteDimensional ℝ E] (h : Window E) {x : Eye → E} (hx : Seen x) :
    Seen (fun i => ‖x i‖) :=
  real_seen.mpr ⟨h _ hx, gain_shorter (gain_norm hx.close)
    (.of_forall (by intro; rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le ..))⟩

end Window

lemma approve {x : Eye → ℝ} (hx : Seen x) :
    Favor (raw x) ↔ Ev (0 ≤ dry x) := by
  constructor
  · intro h
    have d := h.transfer hx.close
    by_cases g : Gain Size 0 (dry x)
    · exact ((real_seen.mp hx).clean.clear g).mono fun h => h.ge
    · exact (d.positive g).mono fun h => h.le
  · intro h
    exact ⟨_,hx.close,h.mono fun h => sub_le_self _ h⟩

lemma compare {x y : Eye → ℝ} (hx : Seen x) (hy : Seen y)
    (h : Ev (raw x ≤ raw y)) : Ev (dry x ≤ dry y) :=
  ((approve (Good.sub hy hx)).mp (.of_nonneg (h.mono fun h => sub_nonneg.mpr h))).mono
    fun h => sub_nonneg.mp h

variable [FiniteDimensional ℝ E]

lemma same {x y : Eye → E} (hx : Seen x) (hy : Seen y)
    (h : Ev (raw x = raw y)) : Ev (dry x = dry y) :=
  (Seen.zero (Good.sub hx hy) (h.mono fun h => sub_eq_zero.mpr h)).mono
    fun h => sub_eq_zero.mp h

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma compact_size {K : Set E} (hK : IsCompact K)
    {x : Hy E} (hx : Ev (x ∈ K)) : Size 0 x :=
  let ⟨c,h⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  size_shorter (Size.const c) (hx.mono fun hx => h _ hx)

omit [Setup] in
lemma thread_open [MaxwellAPI] : IsOpen {m | Thread m 0} :=
  MaxwellAPI.open_thread.preimage (continuous_id.prodMk continuous_const)

lemma thicken {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (h : K ⊆ U) :
    ∃ D : Set E, IsCompact D ∧ D ⊆ U ∧
      ∀ {x : Eye → E}, Seen x → Ev (raw x ∈ K) → Ev (dry x ∈ D) := by
  obtain ⟨δ,hδ,hd⟩ := hK.exists_cthickening_subset_open hU h
  refine ⟨_, hK.cthickening, hd, fun {x} hx hm => ?_⟩
  have close := Refract.small (gain_norm hx.close) δ hδ
  exact filter_all _ => Metric.mem_cthickening_of_dist_le _ _ _ _ ¡hm
    (by rw [dist_comm,dist_eq_norm]; exact (le_abs_self _).trans (¡close).le)

lemma dry_mem {U : Set E} (hU : IsOpen U)
    {x : Eye → E} (hx : Seen x) (h : Within (· ∈ U) (raw x)) : Ev (dry x ∈ U) :=
  let ⟨_,hK,hu,hm⟩ := h
  let ⟨_,_,hd,H⟩ := thicken hU hK (fun _ => hu _)
  (H hx hm).mono fun h => hd h

/-! ### Through both views -/

def chord (k : Hy Axis) : Eye → V 4 := place (dir k)

lemma seen_chord (k : Hy Axis) : Seen (chord k) := display (dir_size k)

lemma chord_bound (k : Hy Axis) : Ev (‖dry (chord k)‖ ≤ 1) :=
  compare (Window.real.pi.norm (seen_chord k)) (Good.const (1 : ℝ))
    (.of_forall (dir_bound _))

lemma chord_ne {k : Hy Axis} (h : High k) : Ev (dry (chord k) ≠ 0) :=
  (same (Window.real.pi.norm (seen_chord k)) (Good.const (1:ℝ)) h.unit).mono
    fun he => norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)

omit [Setup] in
lemma guard_frame {m : Eye → Mtx} (h : Ev (Thread (dry m) 0)) :
    Clear.Guard (fun i => (m i).det) :=
  .inl (h.mono fun h => h.det)

lemma guarded {x : Eye → ℝ} (h : Clear.Guard x) : Clear.lens.allows x := h

/-- Build a `Seen` expression from `Seen` inputs, polynomially.
For nonconstant denominators we expect `Clear.Guard` proofs.
Input atoms can be local-variable applications; we also stop at
`chord` (automatically discharged). -/
scoped macro:max "seen% " f:term:max : term =>
  `(show Seen $f from by
    unfold Seen
    poly_fam [chord]
    all_goals first
      | with_reducible apply guarded; with_reducible_and_instances assumption
      | assumption
      | apply seen_chord)

end

/-! ## Positivity at leading order -/

section
open PolyFamily
variable [Setup]

lemma seen_sum {x : Eye → Bool → ℝ} (h : ∀ t : Bool, Seen (fun i => x i t)) :
    Seen (fun i => ∑ t, x i t) :=
  Good.sum x h _

variable {C : ℝ} {k : Hy Axis}
  {m : Eye → Mtx} {p : Eye → V 4} {a : Eye → Bool → Pot}

lemma card_seen (ha : Seen a) (t : Bool) : Seen (fun i => a i t) :=
  Good.eval ha t

lemma slack_seen (C : ℝ) (hp : Seen p) (ha : Seen a) :
    Seen (fun i => slack C (p i) (a i)) := by
  have h {b : Eye → Pot} (hb : Seen b) : Seen (fun i => ‖wedgeK (p i) (b i)‖) :=
    (Window.alg.pi.prod Window.alg.pi).norm (seen% (fun i => wedgeK (p i) (b i)))
  have hL : Seen (fun i => ∑ t, ‖wedgeK (p i) (a i t)‖) :=
    seen_sum (fun t => h (card_seen ha t))
  have hR : Seen (fun i => ∑ t, ‖a i t‖) := seen_sum (fun t => Window.pot.norm (card_seen ha t))
  exact Good.sub (Good.smul (Good.const C) hL) hR

lemma surplus_seen (c : ℝ) (hm : Seen m) (ha : Seen a) :
    Seen (fun i => surplus c (m i) (a i)) := by
  have h {b : Eye → Pot} (hb : Seen b) := seen% (fun i => flux (m i) (b i) (b i))
  have hL : Seen (fun i => ∑ t, flux (m i) (a i t) (a i t)) :=
    seen_sum (fun t => h (card_seen ha t))
  exact Good.sub hL (Good.smul (Good.const c) (Good.pow (Window.pot.pi.norm ha) 2))

lemma pairing (hm : Seen m) (ha : Seen a)
    (h : Doublet (raw m) k C (raw a)) :
    Ev (Pairing C (dry m) (dry (chord k)) (dry a)) := by
  have hg := (approve (slack_seen C (seen_chord k) ha)).mp h.gauge
  have hs {b : Eye → Pot} (hb : Seen b) := seen% (fun i => kin (m i) (chord k i) (b i))
  have hk : Ev (∀ t, kin (dry m) (dry (chord k)) (dry a t) = 0) :=
    eventually_all.mpr fun t => (hs (card_seen ha t)).gain.mp (h.kinetic t)
  exact filter_all _ => ⟨¡hk,¡hg⟩

lemma pair_ne (ha : Seen a) {t : Bool}
    (ht : ¬Gain Size 0 (raw a t)) : Ev (dry a ≠ 0) :=
  ((card_seen ha t).ne.mp ht).mono fun h hz => h (congrFun hz t)

lemma size_within {E : Type} [NormedAddCommGroup E]
    {P : E → Prop} {x : Hy E} (h : Within P x) : Size 0 x :=
  let ⟨_,hc,_,he⟩ := h
  compact_size hc he

variable [MaxwellAPI] [Wave.KineticAPI]

lemma sounds {m : Hy Mtx} (hw : Within (fun m => Thread m 0) m)
    {a : Hy (Bool → Pot)} (h : Doublet m k C a) (t : Bool) :
    Sound m k (a t) := by
  refine ⟨h.size t,h.kinetic t,fun ht => ⟨h.fast t ht, ?_⟩⟩
  obtain ⟨m,hm,rfl⟩ := fill (size_within hw)
  obtain ⟨a,ha,rfl⟩ := fill (Size.pi h.size)
  have hd : Ev (Thread (dry m) 0) := dry_mem thread_open hm hw
  have hD := guard_frame hd
  apply (seen% (fun i => quad (m i) (chord k i))).gain.mpr
  exact filter_all _ =>
    ((¡(pairing hm ha h)).light ¡hd ¡(pair_ne ha ht)).2.2

variable [Wave.LiftAPI]

lemma transverse {m : Hy Mtx} (hw : Within (fun m => Thread m 0) m)
    {a : Hy (Bool → Pot)} (h : Doublet m k C a)
    {y : Hy (V 4)} (hs : Size 0 y) :
    Favor (∑ t, fee m y (a t) (a t)) ∧
    (Gain Size 0 (∑ t, fee m y (a t) (a t)) →
      ∀ t, ¬Gain Size 0 (a t) → Gain Size 0 (dotQ m y (dir k))) := by
  obtain ⟨m,hm,rfl⟩ := fill (size_within hw)
  obtain ⟨a,ha,rfl⟩ := fill (Size.pi h.size)
  obtain ⟨y,hy,rfl⟩ := fill hs
  have hd : Ev (Thread (dry m) 0) := dry_mem thread_open hm hw
  have hD := guard_frame hd
  have hf {b : Eye → Pot} (hb : Seen b) := seen% (fun i => fee (m i) (y i) (b i) (b i))
  have hi : Seen (fun i => ∑ t, fee (m i) (y i) (a i t) (a i t)) :=
    seen_sum (fun t => hf (card_seen ha t))
  have hp := pairing hm ha h
  constructor
  · exact (approve hi).mpr (filter_all _ => ((¡hp).collection ¡hd (dry y)).1)
  · intro g t ht
    apply (seen% (fun i => dotQ (m i) (y i) (chord k i))).gain.mpr
    exact filter_all _ =>
      ((¡hp).collection ¡hd (dry y)).2 ¡(hi.gain.mp g) ¡(pair_ne ha ht)

lemma positive {K : Set Mtx} (hK : IsCompact K)
    (ht : ∀ m ∈ K, Thread m 0) (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m : Hy Mtx} {k : Hy Axis} {a : Hy (Bool → Pot)},
        Ev (m ∈ K) → Doublet m k C a →
          Favor (∑ t, (flux m (a t) (a t) - c * solid (a t) (a t))) := by
  obtain ⟨D,hD,hU,H⟩ := thicken thread_open hK (fun _ => ht _)
  obtain ⟨d,hd,h⟩ := coercivity hD (fun _ hm => hU hm) C
  let c := d / (2 * hardness Pot)
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) (hardness_pos (E := Pot))
  have hc : 0 < c := div_pos hd hp
  refine ⟨c,hc,fun {m k a} hw ha => ?_⟩
  have plus : Favor (surplus d m a) := by
    obtain ⟨m,hm,rfl⟩ := fill (compact_size hK hw)
    obtain ⟨a,hs,rfl⟩ := fill (Size.pi ha.size)
    apply (approve (surplus_seen d hm hs)).mpr
    exact filter_all _ => h ¡(H hm hw) ¡(chord_bound k) ¡(pairing hm hs ha)
  refine plus.mono (.of_forall ?_)
  intro
  rw [surplus, Finset.sum_sub_distrib, ← Finset.mul_sum]
  apply sub_le_sub_left
  have b (t : Bool) : solid (a t) (a t) ≤ hardness Pot * ‖a‖ ^ 2 :=
    (solid_le _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a t) _) hardness_pos.le)
  calc _
    _ ≤ c * (2 * hardness Pot * ‖a‖ ^ 2) := mul_le_mul_of_nonneg_left (by
      rw [Fintype.sum_bool, mul_assoc, two_mul]
      exact add_le_add (b _) (b _)) hc.le
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']

end

/-! ## Exact cancellations

For tests I and Ic, p is the optical covector, q the other null covector in
the longitudinal plane, with pairing 1. The correction to subtract is a
function of the cross current with p contracted into it (such terms will be
negligible, by `Across`). At a relevant pair of frequencies we will have
both kinetic modes aligned either with p or with q. At p, test and
correction vanish separately; at q, the correction is designed to
give precisely the test.

For II, the cross current itself is central. The wave interaction current j
(read at a frequency) must be divergence free and in the null direction,
if the speed variation is nonzero. We show that compatibility with the
structure equations for the coframe variation then forces j = 0.

We record definitions `errorOne`, `errorGrad`, `errorTwo` for the
test minus its intended replacement. For II there is also
`reshape` for the relevant null-direction condition.
-/

def crossing (m : Mtx) (p : V 4) (a c : Pot) :=
  contract4 p (JC (colegs m) a c)

def crossings (m : Mtx) (p : V 4) (A : Frm Pot) (c : Pot) :=
  fun i => crossing m p (A i) c

def replaceOne (m : Mtx) (q : V 4) (I : Tcr) (h : Pot) (u : V 4) :=
  pair13 h (HJ I (long4 (vec m q) u))

def errorOne (m : Mtx) (p q : V 4) (I : Tcr) (h a c : Pot) :=
  testOne m I h a c - replaceOne m q I h (crossing m p a c)

def replaceGrad (m : Mtx) (p q : V 4) (e : Legs) (u : Current) :=
  sweep m q (legsMat e) • contract4 (vec m p) u

def errorGrad (m : Mtx) (p q : V 4) (e : Legs) (A : Frm Pot) (c : Pot) :=
  testGrad e A c - replaceGrad m p q e (crossings m p A c)

def replaceTwo (m : Mtx) (p q : V 4) (e : Legs) (j : Current) :=
  sweep m p (legsMat e) • contract4 q j

def errorTwo (m : Mtx) (p q : V 4) (h : Pot) (e : Legs) (a : Pot) :=
  testTwo p h e a - replaceTwo m p q e (JC (colegs m) a h)

def reshape (m : Mtx) (p q : V 4) (e : Legs) (j : Current) :=
  sweep m p (legsMat e) • (j - long4 (vec m p) (contract4 q j))

def errorShape (m : Mtx) (p q : V 4) (h : Pot) (e : Legs) (a : Pot) :=
  reshape m p q e (JC (colegs m) a h)

poly_compile [
  crossing, crossings, replaceOne, replaceGrad, replaceTwo,
  errorOne, errorGrad, errorTwo, reshape, errorShape
]

section
variable (m : Mtx) (p q : V 4) (I : Tcr) (h : Pot) (e : Legs)

lemma bi_crossing : IsBilinearMap ℝ (crossing m p) := by poly_fam
lemma bi_crossings : IsBilinearMap ℝ (crossings m p) := by poly_fam
lemma bi_replaceTwo : IsBilinearMap ℝ (replaceTwo m p q) := by poly_fam
lemma bi_reshape : IsBilinearMap ℝ (reshape m p q) := by poly_fam
lemma bi_errorOne : IsBilinearMap ℝ (errorOne m p q I h) := by poly_fam
lemma bi_errorGrad : IsBilinearMap ℝ (errorGrad m p q e) := by poly_fam
lemma bi_errorTwo : IsBilinearMap ℝ (errorTwo m p q h) := by poly_fam
lemma bi_errorShape : IsBilinearMap ℝ (errorShape m p q h) := by poly_fam

lemma lin_replaceOne : IsLinearMap ℝ (replaceOne m q I h) := by poly_fam
lemma lin_replaceGrad : IsLinearMap ℝ (replaceGrad m p q e) := by poly_fam

end

section
variable {m : Mtx} {p q : V 4} {a c h : Pot}

lemma through_square (p q : V 4) (r : ℝ) :
    contract4 q (r • pp m p) = dotQ m q p • r • inside m p := by
  rw [Rules.bi.contract4.smul_right, pp, contract_long, dot4_symm, smul_comm]; rfl

variable [Wave.KineticAPI] [Wave.LiftAPI] [EngineAPI]

lemma crossing_polar (hp : Light m p) (q : V 4)
    (ha : kin m p a = 0) (hc : kin m p c = 0) :
    crossing m q a c =
      dotQ m q p • readPP m p (JC (colegs m) a c) • inside m p := by
  unfold crossing
  rw [← through_square]
  exact congrArg _ (hp.JC_pp ha hc)

lemma restore (hp : Light m p) (hpq : dotQ m q p = 1)
    (ha : kin m p a = 0) (hc : kin m p c = 0) :
    long4 (vec m p) (crossing m q a c) = JC (colegs m) a c := by
  rw [crossing_polar hp q ha hc, hpq, one_smul, Rules.bi.long4.smul_right]
  exact (hp.JC_pp ha hc).symm

lemma one_counter (hq : Light m q) (hpq : dotQ m p q = 1)
    (ha : kin m q a = 0) (hc : kin m q c = 0) (I : Tcr) (h : Pot) :
    errorOne m p q I h a c = 0 := by
  rw [errorOne, testOne, replaceOne, restore hq hpq ha hc, sub_self]

lemma one_aligned (hp : Light m p) (q : V 4)
    (ha : kin m p a = 0) (hc : kin m p c = 0) (I : Tcr) (hh : kin m p h = 0) :
    errorOne m p q I h a c = 0 := by
  rw [errorOne, crossing_polar hp p ha hc, dotQ_self, hp.2.2, zero_smul,
    (lin_replaceOne ..).map_zero, sub_zero, testOne]
  have e (r : ℝ) (x y : V 4) :
      pair13 h (HJ I (r • long4 x y)) = (I.Ω * r) • (contract4 x h).act y := by vring
  rw [hp.JC_pp ha hc, pp, e, hp.annihilates hh]
  tollring

lemma two_aligned (hp : Light m p) (hpq : dotQ m q p = 1)
    (ha : kin m p a = 0) (hh : kin m p h = 0) (e : Legs) :
    errorTwo m p q h e a = 0 ∧ errorShape m p q h e a = 0 := by
  constructor
  · change testTwo _ _ _ _ - _ • crossing m q a h = 0
    rw [crossing_polar hp q ha hh, hpq, one_smul, smul_smul, testTwo,
      hp.variation ha hh, sub_self]
  · change _ • (_ - long4 (vec m p) (crossing m q a h)) = 0
    rw [restore hp hpq ha hh, sub_self, smul_zero]

end

/-! ### Gradient input -/

section
variable {m : Mtx} {p q : V 4} {A : Frm Pot} {c : Pot}

lemma grad_long (e : Legs) (p : V 4) (a c : Pot) :
    testGrad e (long4 p a) c = pair13 c (kin (legsMat e) p a) := by
  unfold testGrad
  rw [Wave.kin_eq, show colegs (legsMat e) = e from rfl]
  simp only [long4, Rules.bi.kinetic.smul_right]
  exact congrArg (pair13 c) (by generalize kinetic e a = k; vring)

lemma crossings_long (m : Mtx) (p q : V 4) (a c : Pot) :
    crossings m p (long4 q a) c = long4 q (crossing m p a c) :=
  funext fun _ => (bi_crossing ..).smul_left ..

lemma extract (hp : p ≠ 0) (hw : wedgeK p A = 0)
    (ha : ∀ i, kin m p (A i) = 0) : ∃ a, A = long4 p a ∧ kin m p a = 0 := by
  have L := plin% (kin m p)
  exact ⟨_,exact_wedge hp hw,by
    simp only [contract4, sum4, L.map_add, L.map_smul, ha, smul_zero, add_zero]⟩

variable [Wave.KineticAPI] [Wave.LiftAPI] [EngineAPI]

lemma grad_aligned (hp : Light m p) (q : V 4) (hw : wedgeK p A = 0)
    (ha : ∀ i, kin m p (A i) = 0) (hc : kin m p c = 0)
    {e : Legs} (he : sweep m p (legsMat e) = 0) :
    errorGrad m p q e A c = 0 := by
  obtain ⟨a,rfl,hk⟩ := extract hp.2.1 hw ha
  rw [errorGrad, grad_long, hp.variation hc hk, he, zero_mul, zero_smul,
    replaceGrad, crossings_long, contract_long, ← dotQ, dotQ_self, hp.2.2, zero_smul,
    smul_zero, sub_self]

lemma grad_counter (hq : Light m q) (hpq : dotQ m p q = 1) (hw : wedgeK q A = 0)
    (ha : ∀ i, kin m q (A i) = 0) (hc : kin m q c = 0) (e : Legs) :
    errorGrad m p q e A c = 0 := by
  obtain ⟨a,rfl,hk⟩ := extract hq.2.1 hw ha
  rw [errorGrad, grad_long, hq.variation hc hk, replaceGrad, crossings_long, contract_long,
    ← dotQ, dotQ_symm, crossing_polar hq p hk hc, hpq, one_smul, one_smul, smul_smul,
    EngineAPI.JC_symm, sub_self]

end

/-! ### Line alignment -/

/-- Nonzero vector on a line. -/
def On (x y : V 4) : Prop := x ≠ 0 ∧ ∃ r : ℝ, x = r • y

namespace On
variable {x y z : V 4} {m : Mtx}

lemma trans (h : On x y) (h' : On y z) : On x z := by
  obtain ⟨hne,a,rfl⟩ := h
  obtain ⟨-,b,rfl⟩ := h'
  exact ⟨hne,_,smul_smul ..⟩

lemma lift {E : Type} [AddCommGroup E] [Module ℝ E] (h : On x y)
    {L : V 4 → E} (hL : IsLinearMap ℝ L) (hx : L x = 0) : L y = 0 := by
  obtain ⟨hne,a,rfl⟩ := h
  have ha : a ≠ 0 := fun e => hne (by rw [e, zero_smul])
  rw [hL.map_smul] at hx
  exact (smul_eq_zero.mp hx).resolve_left ha

lemma kinetic (h : On x y) {a : Pot} (ha : kin m x a = 0) : kin m y a = 0 :=
  h.lift (plin% (fun t => kin m t a)) ha

lemma wedge (h : On x y) {A : Frm Pot} (ha : wedgeK x A = 0) : wedgeK y A = 0 :=
  h.lift (plin% (fun t => wedgeK t A)) ha

end On

/-- A null pair in the longitudinal plane. -/
structure Mirror (m : Mtx) (p q : V 4) (y : Frm (V 4)) : Prop where
  light : Light m p
  bright : ∃ v, Bright (m,p,v)
  rear : Light m q
  pair : dotQ m p q = 1
  lines {x : V 4} : x ≠ 0 → quad m x = 0 →
    (∀ i : Fin 4, 2 ≤ i → dotQ m (y i) x = 0) → On x p ∨ On x q

lemma mirror_of {m : Mtx} {p : V 4} {y z : Frm (V 4)}
    (h : Compass m p y z) : Mirror m p (rear m p (z 1)) y where
  light := h.light
  bright := ⟨_,h.bright (k := fun _ => 1) (fun e => one_ne_zero (congrFun e 0))⟩
  rear := h.rear_light
  pair := h.pair
  lines hn hx ho := (h.rays ho hx).imp (fun e => ⟨hn,e⟩) (fun e => ⟨hn,e⟩)

namespace Mirror

variable {m : Mtx} {p q x u : V 4} {y : Frm (V 4)}

lemma flip (s : Mirror m p q y) : dotQ m q p = 1 :=
  (dotQ_symm ..).trans s.pair

variable [Wave.KineticAPI] [Wave.LiftAPI] [EngineAPI]

lemma one (s : Mirror m p q y) (hx : On x p ∨ On x q) (hu : On u x)
    (I : Tcr) {h a c : Pot}
    (hh : kin m p h = 0) (ha : kin m x a = 0) (hc : kin m u c = 0) :
    errorOne m p q I h a c = 0 := by
  rcases hx with hx|hx
  · exact one_aligned s.light q (hx.kinetic ha) ((hu.trans hx).kinetic hc) I hh
  · exact one_counter s.rear s.pair (hx.kinetic ha) ((hu.trans hx).kinetic hc) I h

lemma grad (s : Mirror m p q y) (hx : On x p ∨ On x q) (hu : On u x)
    {e : Legs} {A : Frm Pot} {c : Pot} (he : sweep m p (legsMat e) = 0)
    (hw : wedgeK x A = 0) (ha : ∀ i, kin m x (A i) = 0) (hc : kin m u c = 0) :
    errorGrad m p q e A c = 0 := by
  rcases hx with hx|hx
  · exact grad_aligned s.light q (hx.wedge hw) (fun i => hx.kinetic (ha i))
      ((hu.trans hx).kinetic hc) he
  · exact grad_counter s.rear s.pair (hx.wedge hw) (fun i => hx.kinetic (ha i))
      ((hu.trans hx).kinetic hc) e

lemma two (s : Mirror m p q y) (hu : On u p) {h a : Pot}
    (hh : kin m p h = 0) (ha : kin m u a = 0) (e : Legs) :
    errorTwo m p q h e a = 0 ∧ errorShape m p q h e a = 0 :=
  two_aligned s.light s.flip (hu.kinetic ha) hh e

end Mirror

/-! ## Speed versus current

A simple explicit substitute for the Ricci-symbol calculation.
If the testing frequency ζ is orthogonal to p, a kinetic response to pp
has vanishing ray contraction along p: subtract the explicit aligned
response, leaving only gauge (or possibly characteristic polarization
if ζ is parallel to p). Now the torsion equation forces the speed
variation to vanish.
-/

section
variable {m : Mtx} {p ζ : V 4}

lemma strike_quiet {d : Prism} (hd : Bright d) (ζ : V 4) :
    contract4 (vec d.m d.p) (strike d ζ) = 0 := by
  unfold strike
  dsimp only
  rw [Rules.bi.contract4.smul_right, contract_long, ← dotQ, (dotQR ..).map_sub,
    (dotQR ..).map_smul, (dotQR ..).map_smul, hd.transverse, dotQ_self, hd.light.2.2]
  simp

lemma response (hp : Light m p) (hb : ∃ v, Bright (m,p,v))
    (hne : ζ ≠ 0) (hz : dotQ m ζ p = 0) :
    ∃ a, kin m ζ a = ppH m p ∧ contract4 (vec m p) a = 0 := by
  rcases hp.orth hz with ⟨c,hc⟩|hst
  · obtain ⟨v,hv⟩ := hb
    exact ⟨_,hv.strike_kin hne c 0 (by rw [zero_smul, add_zero]; exact hc),
      strike_quiet hv ζ⟩
  · have h : Bright (m,p,ζ) := ⟨hp,hz,hst⟩
    exact ⟨_,h.strike_kin hne 0 1 (by rw [zero_smul, zero_add, one_smul]; rfl),
      strike_quiet h ζ⟩

variable [Wave.KineticAPI]

lemma quiet_kernel (hp : Light m p) (hne : ζ ≠ 0) (hz : dotQ m ζ p = 0)
    {a : Pot} (ha : kin m ζ a = 0) :
    contract4 (vec m p) a = 0 := by
  by_cases h : wedgeK ζ a = 0
  · rw [exact_wedge hne h, contract_long, ← dotQ, hz, zero_smul]
  · have e : On ζ p := ⟨hne,hp.collinear hz (null_or_long hp.1 ha h)⟩
    exact hp.annihilates (e.kinetic ha)

lemma quiet_pp (hp : Light m p) (hb : ∃ v, Bright (m,p,v))
    (hne : ζ ≠ 0) (hz : dotQ m ζ p = 0)
    {a : Pot} {r : ℝ} (ha : kin m ζ a = r • ppH m p) :
    contract4 (vec m p) a = 0 := by
  obtain ⟨b,hb,hby⟩ := response hp hb hne hz
  have h := quiet_kernel hp hne hz (a := a - r • b) (by
    have L := plin% (kin m ζ)
    rw [L.map_sub, L.map_smul, ha, hb, sub_self])
  have L := linear_contract LorAlg (vec m p)
  rwa [L.map_sub, L.map_smul, hby, smul_zero, sub_zero] at h

variable {a : Pot} {r s : ℝ} {e : Legs}

lemma conflict (hp : Light m p) (hb : ∃ v, Bright (m,p,v))
    (hne : ζ ≠ 0) (hz : dotQ m ζ p = 0)
    (ha : kin m ζ a = r • ppH m p) (he : wedgeK ζ e = s • torsionSrc m a) :
    sweep m p (legsMat e) = 0 := by
  have h := speed_torsion hp.det p ζ (test ζ) (legsMat e) a s
  rw [show colegs (legsMat e) = e from rfl, he, quiet_pp hp hb hne hz ha,
    hz, dot_test hne, one_mul, zero_mul, sub_zero, sub_self,
    (plin% (ctr₂ (E := V 4) (test ζ))).map_zero] at h
  rw [sub_eq_iff_eq_add.mp h.symm]
  tollring

lemma Mirror.defeat {q : V 4} {y : Frm (V 4)}
    (hs : Mirror m p q y) (hne : ζ ≠ 0) {j : Current}
    (ha : kin m ζ a = r • ppH m p) (he : wedgeK ζ e = s • torsionSrc m a)
    (hd : contract4 ζ j = 0) (hj : reshape m p q e j = 0) :
    replaceTwo m p q e j = 0 := by
  by_contra h
  obtain ⟨hn,hc⟩ : sweep m p (legsMat e) ≠ 0 ∧ contract4 q j ≠ 0 :=
    smul_ne_zero_iff.mp h
  have hdir := sub_eq_zero.mp ((smul_eq_zero.mp hj).resolve_left hn)
  rw [hdir, contract_long, dot4_symm, ← dotQ] at hd
  exact hn (conflict hs.light hs.bright hne ((smul_eq_zero.mp hd).resolve_right hc) ha he)

end

/-! ## Transfer the scene -/

variable [Setup]

structure Stage (m : Eye → Mtx) (p q : Eye → V 4) (y : Eye → Frm (V 4)) : Prop where
  seen_m : Seen m
  seen_p : Seen p
  seen_q : Seen q
  seen_y : Seen y
  mirror : Ev (Mirror (dry m) (dry p) (dry q) (dry y))

section

omit [Setup] in
lemma frame_within {m : Hy Mtx} {p v : Hy (V 4)} (h : Within Bright (m,p,v)) :
    Within (fun m => Thread m 0) m := by
  obtain ⟨K,hK,h,hx⟩ := h
  have c : Continuous Prism.m := by poly_fam
  refine ⟨_,hK.image c,?_,hx.mono fun hx => ⟨_,hx,rfl⟩⟩
  rintro _ ⟨_,hz,rfl⟩
  exact (h _ hz).light.1

variable [MaxwellAPI]

lemma rear_of {m : Eye → Mtx} {p : Eye → V 4} {y : Eye → Frm (V 4)}
    (hm : Seen m) (hp : Seen p) (hy : Seen y) (h : Scene (raw m) (raw p) (raw y)) :
    ∃ q, Stage m p q y := by
  have hd : Ev (Thread (dry m) 0) :=
    dry_mem thread_open hm (frame_within h.margin)
  have hD := guard_frame hd
  obtain ⟨z,hz,e⟩ := h.dual
  obtain ⟨z,hz',rfl⟩ := fill (Size.pi hz)
  have one : Ev (dry y 1 = dry p) := same (seen% (fun t => y t 1)) hp h.one
  have orth : Ev (∀ i, i ≠ 0 → dotQ (dry m) (dry y i) (dry p) = 0) := by
    refine eventually_all.mpr fun i => eventually_all.mpr ?_
    intro hi
    apply (seen% (fun t => dotQ (m t) (y t i) (p t))).zero
    change Ev (dotQ (raw m) (raw y i) (raw p) = 0)
    by_cases hi' : i = 1
    · subst i
      exact filter_all _ => by rw [¡h.one,dotQ_self]; exact (¡h.margin.ev).light.2.2
    · exact h.transverse i (by omega)
  have dual : Ev (∀ i j, dot4 (dry y i) (dry z j) = if i = j then 1 else 0) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      same (seen% (fun t => dot4 (y t i) (z t j)))
        (PolyFamily.Good.const (if i = j then 1 else (0 : ℝ)))
        (e.mono fun h => (euclid_dot ..).trans (h i j))
  exact ⟨_,hm,hp,(seen% (fun t => rear (m t) (p t) (z t 1))),hy,
    filter_all _ => mirror_of (z := dry z) ⟨¡hd,¡one,¡orth,¡dual⟩⟩

lemma stage {m : Hy Mtx} {p : Hy (V 4)} {y : Hy (Frm (V 4))}
    (h : Scene m p y) :
    ∃ u r q f, Stage u r q f ∧ @raw _ u = @m ∧ @raw _ r = @p ∧ @raw _ f = @y := by
  obtain ⟨_,hm,rfl⟩ := fill (size_within (frame_within h.margin))
  obtain ⟨_,hp,rfl⟩ := fill ((h.size 1).congr h.one)
  obtain ⟨_,hy,rfl⟩ := fill (Size.pi h.size)
  obtain ⟨_,hs⟩ := rear_of hm hp hy h
  exact ⟨_,_,_,_,hs,rfl,rfl,rfl⟩

end

/-! ## Frequency resonance

For k in the spectrum of the first packet and ℓ shifted from k
(via a carrier). When the second mode survives, ℓ is fast. We
relate the normalized direction at ℓ to that at k and the
optical covector.
-/

section
open scoped Ultra.Grow

lemma carrier_neg {p : Hy (V 4)} {k : Hy Axis} (h : Carrier p k) : Carrier p (-k) := by
  obtain ⟨c,hc,hg⟩ := h
  refine ⟨-c, by ugrow [hc], ?_⟩
  simp only [Micro.freq_neg, smul_neg, neg_smul, show ∀ x y : V 4, -x - -y = -(x-y) by intros; abel]
  toll [hg]

lemma carriers {p : Hy (V 4)} {k : Hy Axis} (h : Carrier p k) (j : Hy Axis) :
    Carrier p ((j + k) - j) ∧ Carrier p ((j - k) - j) := by
  simp only [show ∀ x y : Axis, (x-y)-x = -y by intros; abel, add_sub_cancel_left]
  exact ⟨h,carrier_neg h⟩

def ratio (k ℓ : Axis) := (pitch ℓ)⁻¹ * pitch k

omit [Setup] in
lemma norm_ratio_dir (k ℓ : Axis) :
    ‖ratio k ℓ • dir k‖ = ‖ratio k ℓ‖ := by
  by_cases e : pitch k = 0
  · simp [ratio,e]
  · rw [norm_smul, norm_dir e, mul_one]

def drift [UIdx] (ℓ : Axis) := (pitch ℓ)⁻¹ * w ^ (-2:ℝ)

lemma drift_dir [UIdx] (p : V 4) {ℓ : Axis} (h : pitch ℓ ≠ 0) (k : Axis) (c : ℝ) :
    drift ℓ • (w ^ (2:ℝ) • Micro.freq (ℓ-k) - c • p) =
      (dir ℓ - (drift ℓ * c) • p) - ratio k ℓ • dir k := by
  rw [smul_sub, smul_smul, smul_smul, Micro.freq_sub, ← pitch_dir, ← pitch_dir,
    drift, mul_assoc, Real.rpow_neg wpos.le, inv_mul_cancel₀ (wppos _).ne', mul_one,
    smul_sub, inv_smul_smul₀ h, smul_smul, ← ratio]
  abel

variable {k ℓ : Hy Axis}

/-- Relative dip. -/
lemma dip {c : Hy ℝ} (hc : c ≐[loss] 1) :
    (Fast k → Gain Size 0 (ratio k ℓ) → Gain Size 0 (drift ℓ * c)) ∧
    (Size (-2) (pitch k) → Gain Size 0 (drift ℓ * c) → Gain Size 0 (ratio k ℓ)) := by
  unfold ratio drift Fast
  simp only [real_gain, Size.real]
  constructor <;> intro h g <;> ugrow [h,g,hc]

lemma dip_low (h : Fast ℓ) (hl : ¬Fast k) : Gain Size 0 (ratio k ℓ) := by
  unfold ratio
  toll [h.inv, not_fast hl]

lemma size_dir {p : Hy (V 4)} (hp : Size 0 p) (h : Fast ℓ)
    {c : Hy ℝ} (hc : c ≐[loss] 1)
    (hg : Gain Size 0 (w ^ (2:ℝ) • Micro.freq (ℓ-k) - c • p)) :
    Size 0 (ratio k ℓ) ∧ Size 0 (drift ℓ * c) ∧
      Gain Size 0 (dir ℓ - (drift ℓ * c) • p - ratio k ℓ • dir k) := by
  have hd : Size 0 (drift ℓ) := by unfold drift; toll [h.inv,Size.wp (-2)]
  have hc' : Size 0 c := Size.unit.mpr (by ugrow [hc])
  have hdc : Size 0 (drift ℓ * c) := by toll [hd,hc']
  have he : Gain Size 0 (dir ℓ - (drift ℓ * c) • p - ratio k ℓ • dir k) :=
    adjust (by toll [hd,hg]) (filter_all _ => drift_dir p ¡h.high.ne k c)
  have hr : Size 0 (ratio k ℓ • dir k) := by
    apply near (y := dir ℓ - (drift ℓ * c) • p) (by toll [dir_size ℓ, hdc, hp])
    refine adjust ?_ (.of_forall (neg_sub ..))
    toll [he]
  exact ⟨Size.norm_iff.mp ((Size.norm_iff.mpr hr).congr (.of_forall (norm_ratio_dir ..))),
    hdc, he⟩

lemma focus {p : Eye → V 4} (hp : Seen p)
    (h : Fast ℓ) (hc : Carrier (raw p) (ℓ-k)) :
    ∃ a b : Hy ℝ,
      Ev (dry (chord ℓ) = a • dry (chord k) + b • dry p) ∧
      (Ev (a ≠ 0) ↔ Fast k) ∧
      (Size (-2) (pitch k) → Ev (b ≠ 0)) := by
  obtain ⟨c,hc,hg⟩ := hc
  obtain ⟨hr,hd,he⟩ := size_dir hp.size h hc hg
  let a := place (ratio k ℓ)
  let b := place (drift ℓ * c)
  have ha : Seen a := display hr
  have hb : Seen b := display hd
  have h0 : Ev (dry (chord ℓ) - dry b • dry p - dry a • dry (chord k) = 0) :=
    (seen% (fun i => chord ℓ i - b i • p i - a i • chord k i)).gain.mp he
  have e : Ev (dry (chord ℓ) = dry a • dry (chord k) + dry b • dry p) :=
    h0.mono fun h => sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
  have hn : Gain Size 0 (ratio k ℓ) → Gain Size 0 (drift ℓ * c) → False := fun ha' hb' =>
    ev_not.mp (chord_ne h.high) (filter_all _ => by
      rw [¡e, ¡(ha.gain.mp ha'), ¡(hb.gain.mp hb'), zero_smul, zero_smul, add_zero])
  refine ⟨dry a,dry b,e,⟨fun ha' => ?_,fun hk => ha.ne.mp fun ha' => ?_⟩,
    fun hk => hb.ne.mp fun hb' => ?_⟩
  · by_contra hk
    exact ha.ne.mpr ha' (dip_low h hk)
  · exact hn ha' ((dip hc).1 hk ha')
  · exact hn ((dip hc).2 hk hb') hb'

/-! ### Null direction of the pair -/

omit [Setup] in
lemma parallel {m : Mtx} {x u p : V 4} {a b : ℝ}
    (hp : Light m p) (hu : Light m u)
    (hx : a ≠ 0 → Light m x) (e : u = a • x + b • p) :
    (a ≠ 0 → On u x) ∧ (b ≠ 0 → On u p) := by
  by_cases ha : a = 0
  · exact ⟨fun h => (h ha).elim,fun _ => ⟨hu.2.1, b, by simpa [ha] using e⟩⟩
  by_cases hb : b = 0
  · exact ⟨fun _ => ⟨hu.2.1,a,by simpa [hb] using e⟩,fun h => (h hb).elim⟩
  have ez : dotQ m x p = 0 := by
    have h0 := hu.2.2
    rw [e, ray_shift hp.2.2, quad_smul, (hx ha).2.2, (dotQR ..).map_smul] at h0
    simpa [ha,hb] using h0
  have ox : dotQ m u x = 0 := by
    rw [e, (dotQR ..).map_add, (dotQR ..).map_smul, (dotQR ..).map_smul,
      dotQ_self, (hx ha).2.2, dotQ_symm, ez, smul_zero, smul_zero, add_zero]
  have op : dotQ m u p = 0 := by
    rw [e, (dotQR ..).map_add, (dotQR ..).map_smul, (dotQR ..).map_smul,
      ez, dotQ_self, hp.2.2, smul_zero, smul_zero, add_zero]
  exact ⟨fun _ => ⟨hu.2.1,(hx ha).collinear ox hu.2.2⟩,fun _ => ⟨hu.2.1,hp.collinear op hu.2.2⟩⟩

namespace Stage

variable {m : Eye → Mtx} {p q : Eye → V 4} {y : Eye → Frm (V 4)}

lemma guarded_frame (hs : Stage m p q y) :
    Clear.Guard (fun i => (m i).det) :=
  guard_frame (hs.mirror.mono fun h => h.light.1)

lemma light (hs : Stage m p q y) (hk : Fast k) (hr : Resonant (raw m) k) :
    Ev (Light (dry m) (dry (chord k))) := by
  have hm := hs.seen_m
  have hD := hs.guarded_frame
  have e := (seen% (fun i => quad (m i) (chord k i))).gain.mp hr
  exact filter_all _ => ⟨(¡hs.mirror).light.1, ¡(chord_ne hk.high), ¡e⟩

lemma align (hs : Stage m p q y) (h : Fast ℓ) (hc : Carrier (raw p) (ℓ-k))
    (hk : Fast k → Resonant (raw m) k) (hℓ : Resonant (raw m) ℓ) :
    (Fast k → Ev (On (dry (chord ℓ)) (dry (chord k)))) ∧
    (Size (-2) (pitch k) → Ev (On (dry (chord ℓ)) (dry p))) := by
  obtain ⟨a,b,e,ha,hb⟩ := focus hs.seen_p h hc
  have hak : Ev (a ≠ 0 → Light (dry m) (dry (chord k))) :=
    ev_imp.mpr fun hn => hs.light (ha.mp hn) (hk (ha.mp hn))
  constructor
  · exact fun hf => filter_all _ =>
      (parallel (¡hs.mirror).light ¡(hs.light h hℓ) ¡hak ¡e).1 ¡(ha.mpr hf)
  · exact fun hf => filter_all _ =>
      (parallel (¡hs.mirror).light ¡(hs.light h hℓ) ¡hak ¡e).2 ¡(hb hf)

end Stage
end

/-! ## At an interacting pair -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- For a bilinear test seen in both views, check the cancellation
on surviving inputs, in the dry (clean) view. -/
lemma check_pair {x : Eye → E} {y : Eye → F}
    (hx : Seen x) (hy : Seen y)
    {B : Eye → E → F → G} (hb : ∀ i, IsBilinearMap ℝ (B i))
    (hs : Seen (fun i => B i (x i) (y i)))
    (h : ¬Gain Size 0 (raw x) → ¬Gain Size 0 (raw y) →
      Ev (dry B (dry x) (dry y) = 0)) :
    Gain Size 0 (raw B (raw x) (raw y)) := by
  apply hs.gain.mpr
  change Ev (dry B (dry x) (dry y) = 0)
  by_cases ex : Gain Size 0 (raw x)
  · exact (hx.gain.mp ex).mono fun hx => by
      rw [hx]
      exact map_zero ((hb _).toLinearMap.flip _)
  by_cases ey : Gain Size 0 (raw y)
  · exact (hy.gain.mp ey).mono fun hy => by
      rw [hy]
      exact map_zero ((hb _).toLinearMap _)
  exact h ex ey

lemma check_zero {x : Eye → E}
    (hx : Seen x) (he : Gain Size 0 (raw x))
    {L : Eye → E → F} (hL : ∀ i, IsLinearMap ℝ (L i))
    (hs : Seen (fun i => L i (x i))) :
    Gain Size 0 (raw L (raw x)) := by
  apply hs.gain.mpr
  change Ev (dry L (dry x) = 0)
  exact (hx.gain.mp he).mono fun h => by rw [h]; exact (hL _).map_zero

lemma back {x : Hy E} (hx : Gain Size 0 x) : Size 0 x := by toll [hx]

lemma slots {ι : Type} [Fintype ι] {x : Hy (ι → E)}
    (h : ∀ i, Gain Size 0 (x i)) : Gain Size 0 x := by
  obtain ⟨x,hx,rfl⟩ := fill (x := @x) (Size.pi fun i => back (h i))
  have hx' (i : ι) : Seen (fun t => x t i) := PolyFamily.Good.eval hx i
  have e : Ev (∀ i, dry x i = 0) := eventually_all.mpr fun i => (hx' i).gain.mp (h i)
  exact hx.gain.mpr (e.mono fun h => funext h)

end

/-- The stronger spectral condition for a tangent packet. -/
def Along (m : Hy Mtx) (y : Hy (Frm (V 4))) (k : Hy Axis) (a : Hy Pot) : Prop :=
  Sound m k a ∧
    (¬Gain Size 0 a → ∀ i : Fin 4, 2 ≤ i → Gain Size 0 (dotQ m (y i) (dir k)))

def Curl (m : Hy Mtx) (y : Hy (Frm (V 4))) (k : Hy Axis) (A : Hy (Frm Pot)) : Prop :=
  (∀ i : Fin 4, Along m y k (A i)) ∧ Gain Size 0 (wedgeK (dir k) A)

namespace Stage

variable {m : Eye → Mtx} {p q : Eye → V 4} {y : Eye → Frm (V 4)}
variable {k ℓ : Hy Axis}

lemma quiet {a : Eye → Pot} (hm : Seen m) (ha : Seen a)
    (h : Sound (raw m) k (raw a)) :
    Ev (kin (dry m) (dry (chord k)) (dry a) = 0) :=
  (seen% (fun i => kin (m i) (chord k i) (a i))).gain.mp h.kinetic

lemma tone_ok {a : Eye → Pot} (hm : Seen m) (hp : Seen p) (ha : Seen a)
    (h : Ev (kin (raw m) (raw p) (raw a) = 0)) :
    Ev (kin (dry m) (dry p) (dry a) = 0) :=
  (seen% (fun i => kin (m i) (p i) (a i))).zero h

lemma lines (hs : Stage m p q y) {a : Hy Pot}
    (h : Along (raw m) (raw y) k a) (ha : ¬Gain Size 0 a) :
    Ev (On (dry (chord k)) (dry p) ∨ On (dry (chord k)) (dry q)) := by
  have hm := hs.seen_m
  have hy := hs.seen_y
  have hd := hs.guarded_frame
  have ho : Ev (∀ i : Fin 4, 2 ≤ i → dotQ (dry m) (dry y i) (dry (chord k)) = 0) :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      (seen% (fun t => dotQ (m t) (y t i) (chord k t))).gain.mp (h.2 ha i hi)
  obtain ⟨hk,hr⟩ := h.1.survives ha
  exact filter_all _ =>
    (¡hs.mirror).lines (¡(hs.light hk hr)).2.1 (¡(hs.light hk hr)).2.2 ¡ho

lemma along (hs : Stage m p q y)
    (hc : Carrier (raw p) (ℓ-k)) {a c : Hy Pot}
    (ha : Along (raw m) (raw y) k a) (hb : Sound (raw m) ℓ c)
    (hna : ¬Gain Size 0 a) (hnc : ¬Gain Size 0 c) :
    Ev ((On (dry (chord k)) (dry p) ∨ On (dry (chord k)) (dry q)) ∧
      On (dry (chord ℓ)) (dry (chord k))) := by
  obtain ⟨hk,ha'⟩ := ha.1.survives hna
  obtain ⟨hℓ,hb'⟩ := hb.survives hnc
  exact (hs.lines ha hna).and ((hs.align hℓ hc (fun _ => ha') hb').1 hk)

lemma two_dir (hs : Stage m p q y)
    (hc : Carrier (raw p) (ℓ-k)) {e : Hy Legs} {a : Hy Pot}
    (ht : Transfer (raw m) (raw p) k e) (ha : Sound (raw m) ℓ a)
    (hne : ¬Gain Size 0 e) (hna : ¬Gain Size 0 a) :
    Ev (On (dry (chord ℓ)) (dry p)) := by
  obtain ⟨hℓ,hr⟩ := ha.survives hna
  apply (hs.align hℓ hc (fun hk => (ht.2 hk.high hne).2.2 hk) hr).2
  by_cases hk : Fast k
  · exact (ht.2 hk.high hne).2.1
  · toll [not_fast hk]

/-! ### Beat versus transfer -/

variable [Wave.KineticAPI]

lemma defeat (hs : Stage m p q y)
    {e : Hy Legs} {j : Hy Current}
    (ht : Transfer (raw m) (raw p) k e) (hb : Beat k j)
    (hr : Gain Size 0 (reshape (raw m) (raw p) (raw q) e j)) :
    Gain Size 0 (replaceTwo (raw m) (raw p) (raw q) e j) := by
  have hm := hs.seen_m
  have hp := hs.seen_p
  have hq := hs.seen_q
  have hd := hs.guarded_frame
  obtain ⟨e,he,rfl⟩ := fill (x := @e) ht.1
  obtain ⟨j,hj,rfl⟩ := fill (x := @j) hb.size
  refine check_pair he hj (fun i => bi_replaceTwo (m i) (p i) (q i))
    (seen% (fun i => replaceTwo (m i) (p i) (q i) (e i) (j i))) ?_
  intro hne hnj
  have hv := (seen% (fun i => contract4 (chord k i) (j i))).gain.mp hb.div
  have hz := (seen% (fun i => reshape (m i) (p i) (q i) (e i) (j i))).gain.mp hr
  have hk := hb.high hnj
  obtain ⟨a,r,s,ha,hr',hs',h₁,h₂⟩ := (ht.2 hk hne).1
  obtain ⟨a,ha',rfl⟩ := fill (x := @a) ha
  obtain ⟨r,hR,rfl⟩ := fill (x := @r) hr'
  obtain ⟨s,hS,rfl⟩ := fill (x := @s) hs'
  have h₁' := (seen% (fun i =>
    kin (m i) (chord k i) (a i) - r i • ppH (m i) (p i))).gain.mp h₁
  have h₂' := (seen% (fun i =>
    wedgeK (chord k i) (e i) - s i • torsionSrc (m i) (a i))).gain.mp h₂
  exact filter_all _ => (¡hs.mirror).defeat ¡(chord_ne hk)
    (sub_eq_zero.mp ¡h₁') (sub_eq_zero.mp ¡h₂') ¡hv ¡hz

/-! ### Error tests -/

variable [Wave.LiftAPI] [EngineAPI]

lemma one_pair (hs : Stage m p q y)
    {I : Hy Tcr} (hI : Size 0 I)
    {h : Hy Pot} (hh : Size 0 h) (hz : Ev (kin (raw m) (raw p) h = 0))
    (hc : Carrier (raw p) (ℓ-k)) {a c : Hy Pot}
    (ha : Along (raw m) (raw y) k a) (hb : Sound (raw m) ℓ c) :
    Gain Size 0 (errorOne (raw m) (raw p) (raw q) I h a c) := by
  have hm := hs.seen_m
  have hp := hs.seen_p
  have hq := hs.seen_q
  have hd := hs.guarded_frame
  obtain ⟨I,hi,rfl⟩ := fill (x := @I) hI
  obtain ⟨h,hh',rfl⟩ := fill (x := @h) hh
  obtain ⟨a,hA,rfl⟩ := fill (x := @a) ha.1.size
  obtain ⟨c,hC,rfl⟩ := fill (x := @c) hb.size
  refine check_pair hA hC (fun i => bi_errorOne (m i) (p i) (q i) (I i) (h i))
    (seen% (fun i => errorOne (m i) (p i) (q i) (I i) (h i) (a i) (c i))) ?_
  intro hna hnc
  have e := hs.along hc ha hb hna hnc
  exact filter_all _ =>
    (¡hs.mirror).one (¡e).1 (¡e).2 (dry I) ¡(tone_ok hm hp hh' hz)
      ¡(quiet hm hA ha.1) ¡(quiet hm hC hb)

lemma grad_pair (hs : Stage m p q y)
    {e : Hy Legs} (he : Size 0 e) (hz : Ev (sweep (raw m) (raw p) (legsMat e) = 0))
    (hc : Carrier (raw p) (ℓ-k)) {A : Hy (Frm Pot)} {c : Hy Pot}
    (ha : Curl (raw m) (raw y) k A) (hb : Sound (raw m) ℓ c) :
    Gain Size 0 (errorGrad (raw m) (raw p) (raw q) e A c) := by
  have hm := hs.seen_m
  have hp := hs.seen_p
  have hq := hs.seen_q
  have hd := hs.guarded_frame
  obtain ⟨e,hE,rfl⟩ := fill (x := @e) he
  obtain ⟨A,hA,rfl⟩ := fill (x := @A) (Size.pi fun i => (ha.1 i).1.size)
  obtain ⟨c,hC,rfl⟩ := fill (x := @c) hb.size
  refine check_pair hA hC (fun i => bi_errorGrad (m i) (p i) (q i) (e i))
    (seen% (fun i => errorGrad (m i) (p i) (q i) (e i) (A i) (c i))) ?_
  intro hna hnc
  obtain ⟨i,hi⟩ : ∃ i : Fin 4, ¬Gain Size 0 (raw A i) := not_forall.mp (hna ∘ slots)
  have hdir := hs.along hc (ha.1 i) hb hi hnc
  have hz' := (seen% (fun t => sweep (m t) (p t) (legsMat (e t)))).zero hz
  have hw := (seen% (fun t => wedgeK (chord k t) (A t))).gain.mp ha.2
  have hk : Ev (∀ i, kin (dry m) (dry (chord k)) (dry A i) = 0) :=
    eventually_all.mpr fun i => quiet (a := fun t => A t i) hm (seen% (fun t => A t i)) (ha.1 i).1
  exact filter_all _ =>
    (¡hs.mirror).grad (¡hdir).1 (¡hdir).2 ¡hz' ¡hw ¡hk ¡(quiet hm hC hb)

lemma two_pair (hs : Stage m p q y)
    {h : Hy Pot} (hh : Size 0 h) (hz : Ev (kin (raw m) (raw p) h = 0))
    (hc : Carrier (raw p) (ℓ-k)) {e : Hy Legs} {a : Hy Pot}
    (ht : Transfer (raw m) (raw p) k e) (ha : Sound (raw m) ℓ a) :
    Gain Size 0 (errorTwo (raw m) (raw p) (raw q) h e a) ∧
    Gain Size 0 (errorShape (raw m) (raw p) (raw q) h e a) := by
  have hm := hs.seen_m
  have hp := hs.seen_p
  have hq := hs.seen_q
  have hd := hs.guarded_frame
  obtain ⟨h,hh',rfl⟩ := fill (x := @h) hh
  obtain ⟨e,hE,rfl⟩ := fill (x := @e) ht.1
  obtain ⟨a,hA,rfl⟩ := fill (x := @a) ha.size
  have hd' := hs.two_dir hc ht ha
  have hz' := tone_ok hm hp hh' hz
  have hk := quiet hm hA ha
  refine ⟨check_pair hE hA (fun i => bi_errorTwo (m i) (p i) (q i) (h i))
      (seen% (fun i => errorTwo (m i) (p i) (q i) (h i) (e i) (a i))) ?_,
    check_pair hE hA (fun i => bi_errorShape (m i) (p i) (q i) (h i))
      (seen% (fun i => errorShape (m i) (p i) (q i) (h i) (e i) (a i))) ?_⟩
  · exact fun he ha => filter_all _ => ((¡hs.mirror).two ¡(hd' he ha) ¡hz' ¡hk (dry e)).1
  · exact fun he ha => filter_all _ => ((¡hs.mirror).two ¡(hd' he ha) ¡hz' ¡hk (dry e)).2

end Stage

namespace Stage

variable {m : Eye → Mtx} {p q : Eye → V 4} {y : Eye → Frm (V 4)}

lemma one_correction (hs : Stage m p q y)
    {I : Hy Tcr} (hI : Size 0 I) {h : Hy Pot} (hh : Size 0 h)
    {u : Hy (V 4)} (hu : Gain Size 0 u) :
    Gain Size 0 (replaceOne (raw m) (raw q) I h u) := by
  have hm := hs.seen_m
  have hq := hs.seen_q
  have hd := hs.guarded_frame
  obtain ⟨I,hi,rfl⟩ := fill (x := @I) hI
  obtain ⟨h,hh',rfl⟩ := fill (x := @h) hh
  obtain ⟨u,hu',rfl⟩ := fill (x := @u) (back hu)
  exact check_zero hu' hu (fun i => lin_replaceOne (m i) (q i) (I i) (h i))
    (seen% (fun i => replaceOne (m i) (q i) (I i) (h i) (u i)))

lemma grad_correction (hs : Stage m p q y)
    {e : Hy Legs} (he : Size 0 e)
    {u : Hy Current} (hu : Gain Size 0 u) :
    Gain Size 0 (replaceGrad (raw m) (raw p) (raw q) e u) := by
  have hm := hs.seen_m
  have hp := hs.seen_p
  have hq := hs.seen_q
  have hd := hs.guarded_frame
  obtain ⟨e,hE,rfl⟩ := fill (x := @e) he
  obtain ⟨u,hu',rfl⟩ := fill (x := @u) (back hu)
  exact check_zero hu' hu (fun i => lin_replaceGrad (m i) (p i) (q i) (e i))
    (seen% (fun i => replaceGrad (m i) (p i) (q i) (e i) (u i)))

end Stage

/-! ## Listening at generic frequencies -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

def Reads (P : Hy Axis → Hy E → Prop) (f : HF E) : Prop :=
  ∀ᶠ s in ear, ∀ t, P s.idx (s.coeff t f)

def SoftPair (B : Hy (E → F → G)) (f : HF E) (g : HF F) : Prop :=
  ∀ᶠ s in ear, ∀ t, Gain Size 0 (B (s.coeff t f) (s.coeff t g))

variable {B : Hy (E → F → G)} {f : HF E} {g : HF F}

/-- Read two packets at frequencies related by the carrier. -/
lemma soft_shift (hB : Ev (IsBilinearMap ℝ B))
    {p : Hy (V 4)} {k : Hy Axis} (hc : Carrier p k) (t : Bool)
    {P : Hy Axis → Hy E → Prop} {Q : Hy Axis → Hy F → Prop}
    (hf : Reads P f) (hg : Reads Q g)
    (h : ∀ {j ℓ : Hy Axis}, Carrier p (ℓ-j) →
      ∀ {x : Hy E} {y : Hy F}, P j x → Q ℓ y → Gain Size 0 (B x y)) :
    SoftPair B f (modulate k t g) := by
  filter_upwards [hf, (ear_shift k).eventually hg, (ear_back k).eventually hg] with s h₀ h₁ h₂ b
  have c := carriers hc s.idx
  have h₁' := h c.1 (h₀ b) (h₁ (xor b t))
  have h₂' := h c.2 (h₀ b) (h₂ (xor b t))
  refine adjust (x :=
    (twist (b && t) / 2) • B (s.coeff b f) ((s.shift k).coeff (xor b t) g) +
    (twist (!b && t) / 2) • B (s.coeff b f) ((s.back k).coeff (xor b t) g))
    (by toll [h₁',h₂']) (hB.mono fun hb => ?_)
  unfold modulate
  rw [s.coeff_shift (@k), hb.add_right, hb.smul_right, hb.smul_right]

lemma heard [Ready] (hB : Ev (IsBilinearMap ℝ B))
    (hf : Ev (Fine f)) (hg : Ev (Fine g)) (h : SoftPair B f g) :
    Gain Size 0 (mean (fun x => B (f x) (g x))) :=
  mean_gain hB hf hg h

omit [Setup] [FiniteDimensional ℝ F] in
lemma mod_fine (hg : Ev (Fine g)) (k : Hy Axis) (t : Bool) : Ev (Fine (modulate k t g)) :=
  hg.mono fun h => fine_modulate h k t

lemma hear_shift [Ready] (hB : Ev (IsBilinearMap ℝ B))
    {p : Hy (V 4)} {k : Hy Axis} (hc : Carrier p k) (t : Bool)
    (hff : Ev (Fine f)) (hgg : Ev (Fine g))
    {P : Hy Axis → Hy E → Prop} {Q : Hy Axis → Hy F → Prop}
    (hf : Reads P f) (hg : Reads Q g)
    (h : ∀ {j ℓ : Hy Axis}, Carrier p (ℓ-j) →
      ∀ {x : Hy E} {y : Hy F}, P j x → Q ℓ y → Gain Size 0 (B x y)) :
    Gain Size 0 (mean (fun x => B (f x) (modulate k t g x))) :=
  heard hB hff (mod_fine hgg k t) (soft_shift hB hc t hf hg h)

lemma put_back {u v : HF E}
    (hv : Gain Size 0 (mean v))
    (h : Gain Size 0 (mean (fun x => u x - v x))) :
    Gain Size 0 (mean u) := by
  change Gain Size 0 (mean (u - v)) at h
  simp only [Receiver.sub] at h
  exact adjust (x := mean u - mean v + mean v)
    (by toll [h,hv]) (.of_forall (sub_add_cancel ..))

lemma lift_mean {L : Hy (E → F)} (hL : Ev (IsLinearMap ℝ L))
    (h : Gain Size 0 (L (mean f))) :
    Gain Size 0 (mean (fun x => L (f x))) :=
  adjust h (hL.mono fun h => mean.transport h f)

end

section
variable {m : Hy Mtx} {y : Hy (Frm (V 4))}

lemma reads_sound {f : HF Pot} (hf : Acoustic m f) :
    Reads (Sound m) f := hf.sounds

lemma reads_along {f : HF Pot} (hf : Tangent m y f) :
    Reads (Along m y) f := by
  filter_upwards [hf.sounds, hf.alongside] with s h h' t using ⟨h t,h' t⟩

lemma reads_curl {f : HF (Frm Pot)}
    (ht : ∀ i : Fin 4, Tangent m y (fun x => f x i))
    (hc : ∀ᶠ s in ear, ∀ b, Gain Size 0 (wedgeK (dir s.idx) (s.coeff b f))) :
    Reads (Curl m y) f := by
  filter_upwards [eventually_all.mpr (fun i => reads_along (ht i)), hc] with s h h' t
  refine ⟨fun i => ?_,h' t⟩
  simp only [Receiver.apply]
  exact h i t

lemma across_one {p : Hy (V 4)} {f g : HF Pot} (hx : Across m p f g) :
    Gain Size 0 (mean (fun x => crossing m p (f x) (g x))) := hx

lemma across_grad {p : Hy (V 4)} {f : HF (Frm Pot)} {g : HF Pot}
    (hx : ∀ i : Fin 4, Across m p (fun x => f x i) g) :
    Gain Size 0 (mean (fun x => crossings m p (f x) (g x))) := by
  refine slots fun i => ?_
  simp only [Receiver.apply]
  exact hx i

end

/-! ## Tests I and Ic -/

section
variable [Ready] [MaxwellAPI] [Wave.KineticAPI] [Wave.LiftAPI] [EngineAPI]

lemma one
    {m : Hy Mtx} {p : Hy (V 4)} {y : Hy (Frm (V 4))}
    (hs : Scene m p y) {k : Hy Axis} (hk : Carrier p k) {t : Bool}
    {I : Hy Tcr} (hI : Size 0 I) {h : Hy Pot} (hh : Size 0 h) (hp : Ev (kin m p h = 0))
    {f g : HF Pot} (hf : Tangent m y f) (hg : Acoustic m g)
    (hx : Across m p f (modulate k t g)) :
    Gain Size 0 (mean (fun x => testOne m I h (f x) (modulate k t g x))) := by
  obtain ⟨m,p,q,y,hs',rfl,rfl,rfl⟩ := stage (m := @m) (p := @p) (y := @y) hs
  have corr := hs'.one_correction hI hh (across_one hx)
  have rep := lift_mean (.of_forall (lin_replaceOne (raw m) (raw q) I h)) corr
  have err := hear_shift
    (.of_forall (bi_errorOne (raw m) (raw p) (raw q) I h)) hk t hf.fine hg.fine
    (reads_along hf) (reads_sound hg) (fun hc => hs'.one_pair hI hh hp hc)
  exact put_back rep err

lemma grad
    {m : Hy Mtx} {p : Hy (V 4)} {y : Hy (Frm (V 4))}
    (hs : Scene m p y) {k : Hy Axis} (hk : Carrier p k) {t : Bool}
    {e : Hy Legs} (he : Size 0 e) (hp : Ev (Sym.sweep m p (legsMat e) = 0))
    {f : HF (Frm Pot)} (hf : Ev (Fine f))
    (ht : ∀ i : Fin 4, Tangent m y (fun x => f x i))
    (hc : ∀ᶠ s in ear, ∀ b, Gain Size 0 (wedgeK (dir s.idx) (s.coeff b f)))
    {g : HF Pot} (hg : Acoustic m g)
    (hx : ∀ i : Fin 4, Across m p (fun x => f x i) (modulate k t g)) :
    Gain Size 0 (mean (fun x => testGrad e (f x) (modulate k t g x))) := by
  obtain ⟨m,p,q,y,hs',rfl,rfl,rfl⟩ := stage (m := @m) (p := @p) (y := @y) hs
  have corr := hs'.grad_correction he (across_grad hx)
  have rep := lift_mean (.of_forall (lin_replaceGrad (raw m) (raw p) (raw q) e)) corr
  have err := hear_shift
    (.of_forall (bi_errorGrad (raw m) (raw p) (raw q) e)) hk t hf hg.fine
    (reads_curl ht hc) (reads_sound hg) (fun hc => hs'.grad_pair he hp hc)
  exact put_back rep err

end

/-! ## Test II

We can take the carriers one at a time to estimate `errorTwo`
(in total on the slab) and `reshape` (at generic frequencies).
We first record some algebra to put these in a bilinear form
with modulation on the second input.
-/

section
omit [Setup]

def duet (m : Mtx) (u v : Fld Pot) :=
  fun x => JC (colegs m) (u x) (v x)

lemma lin_duet (m : Mtx) (u : Fld Pot) : IsLinearMap ℝ (duet m u) :=
  ⟨fun _ _ => funext fun _ => (Rules.bi.JC _).add_right ..,
   fun _ _ => funext fun _ => (Rules.bi.JC _).smul_right ..⟩

def gap (m : Mtx) (p q : V 4) (e : Fld Legs) (u v : Fld Pot) :=
  fun x => errorTwo m p q (v x) (e x) (u x)

lemma bi_flip (m : Mtx) (p q : V 4) (e : Legs) :
    IsBilinearMap ℝ (fun v u => errorTwo m p q v e u) := by poly_fam

lemma lin_gap (m : Mtx) (p q : V 4) (e : Fld Legs) (u : Fld Pot) :
    IsLinearMap ℝ (gap m p q e u) :=
  ⟨fun _ _ => funext fun _ => (bi_flip ..).add_left ..,
   fun _ _ => funext fun _ => (bi_flip ..).smul_left ..⟩

variable (m : Mtx) (p q : V 4) (k : Axis) (t : Bool)
    (g : Fld ℝ) (h : Pot) (u : Fld Pot)

lemma slide_gap (e : Fld Legs) :
    (fun x => errorTwo m p q h (e x) (modulate k t (fun z => g z • u z) x)) =
      gap m p q e u (modulate k t (fun z => g z • h)) := by
  funext x
  simp only [gap, modulate, smul_smul, (bi_flip ..).smul_right, (bi_flip ..).smul_left]

lemma slide_shape (r : Receiver (V 4)) (e : Legs) :
    errorShape m p q h e (r (modulate k t (fun z => g z • u z))) =
      reshape m p q e (r (duet m u (modulate k t (fun z => g z • h)))) := by
  unfold errorShape
  apply congrArg
  rw [r.transport (plin% (fun a => JC (colegs m) a h))]
  refine congrArg r.read (funext fun x => ?_)
  simp only [duet, modulate, smul_smul, (Rules.bi.JC _).smul_left, (Rules.bi.JC _).smul_right]

end

section
variable {X : Type} [AddCommGroup X] [Module ℝ X]
  {P : Hy X → Prop} {x : Hy X}
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

lemma blend_mean (hb : Blend P x)
    {L : Hy (X → Fld E)} (hL : Ev (IsLinearMap ℝ L))
    (h : ∀ z : Hy X, P z → Gain Size 0 (mean (L z))) :
    Gain Size 0 (mean (L x)) :=
  hb.gain (L := fun v => mean (L v))
    (hL.mono fun h => ((mean.lin.mk' _).comp (h.mk' L)).isLinear) h

omit [FiniteDimensional ℝ G] in
lemma blend_soft (hb : Blend P x)
    {L : Hy (X → Fld F)} (hL : Ev (IsLinearMap ℝ L))
    {B : Hy (E → F → G)} (hB : Ev (IsBilinearMap ℝ B)) {f : HF E}
    (h : ∀ z : Hy X, P z → SoftPair B f (L z)) :
    SoftPair B f (L x) :=
  eventually_all.mpr fun _ => hb.pair hL hB (fun z hz =>
    (h z hz).mono fun _ hs => hs _)

end

variable [Wave.KineticAPI] [Wave.LiftAPI] [EngineAPI]

namespace Stage

variable {m : Eye → Mtx} {p q : Eye → V 4} {y : Eye → Frm (V 4)}
variable {e : HF Legs} {u v : HF Pot}

lemma mean_gap [Ready] (hs : Stage m p q y)
    (he : Ev (Fine e)) (ht : Reads (Transfer (raw m) (raw p)) e)
    (hb : Blend (Ringing (raw m) (raw p) u) v) :
    Gain Size 0 (mean (gap (raw m) (raw p) (raw q) e u v)) := by
  apply blend_mean hb (.of_forall (lin_gap ..))
  rintro z ⟨k,t,g,h,hc,hg,hh,hp,hz⟩
  have h₁ := hear_shift
    (.of_forall (bi_errorTwo (raw m) (raw p) (raw q) h))
    hc t he hg.fine ht (reads_sound hg)
    (by intro _ _ hc _ _ ht ha; exact (hs.two_pair hh hp hc ht ha).1)
  exact adjust h₁ (hz.mono fun hz => by rw [slide_gap, ← hz])

lemma soft_shape (hs : Stage m p q y)
    (ht : Reads (Transfer (raw m) (raw p)) e)
    (hb : Blend (Ringing (raw m) (raw p) u) v) :
    SoftPair (reshape (raw m) (raw p) (raw q)) e (duet (raw m) u v) := by
  apply blend_soft hb (.of_forall (lin_duet ..)) (.of_forall (bi_reshape ..))
  rintro z ⟨k,t,g,h,hc,hg,hh,hp,hz⟩
  have h₁ := soft_shift
    (.of_forall (bi_errorShape (raw m) (raw p) (raw q) h))
    hc t ht (reads_sound hg)
    (by intro _ _ hc _ _ ht ha; exact (hs.two_pair hh hp hc ht ha).2)
  filter_upwards [h₁] with s h b
  exact adjust (h b) (hz.mono fun hz => by rw [slide_shape, ← hz])

end Stage

lemma two [Ready] [MaxwellAPI]
    {m : Hy Mtx} {p : Hy (V 4)} {y : Hy (Frm (V 4))}
    (hs : Scene m p y)
    {e : HF Legs} (he : Ev (Fine e))
    (ht : ∀ᶠ s in ear, ∀ t, Transfer m p s.idx (s.coeff t e))
    {u v : HF Pot} (hu : Ev (Fine u)) (hv : Ev (Fine v))
    (hb : Blend (Ringing m p u) v)
    (hj : ∀ᶠ s in ear, ∀ t, Beat s.idx (s.coeff t (fun x => JC (colegs m) (u x) (v x)))) :
    Gain Size 0 (mean (fun x => testTwo p (v x) (e x) (u x))) := by
  obtain ⟨m,p,q,y,hs',rfl,rfl,rfl⟩ := stage (m := @m) (p := @p) (y := @y) hs
  have err := hs'.mean_gap he ht hb
  have shape := hs'.soft_shape ht hb
  have soft : SoftPair (replaceTwo (raw m) (raw p) (raw q)) e (duet (raw m) u v) := by
    change Reads Beat (duet (raw m) u v) at hj
    filter_upwards [ht, hj, shape] with s h₁ h₂ h₃ b
    exact hs'.defeat (h₁ b) (h₂ b) (h₃ b)
  have hd : Ev (Fine (duet (raw m) u v)) := by
    unfold duet
    exact filter_all _ => Fine.bi (Rules.bi.JC _) ¡hu ¡hv
  have rep := heard (.of_forall (bi_replaceTwo (raw m) (raw p) (raw q))) he hd soft
  exact put_back rep err

/-! ## Assembly -/

omit [Setup] in
theorem dispatch [MaxwellAPI] : TriAPI where
  positive hK ht _ _ := positive hK ht _
  sounds hm _ _ := sounds hm
  transverse hm _ _ := transverse hm
  one := one
  grad := grad
  two := two

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.Stability.Focus.dispatch

end Stability.Focus
end ADS.Tube

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
