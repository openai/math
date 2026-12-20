module

public import OAI.NumberTheory.BSD.C11.D.Random.Spec
import OAI.NumberTheory.BSD.Prob.Degree.Nested
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.BSD.C11.D.Random.Concentration
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect

/-!
# Envelope estimate and random evaluation theorem

Compare random sample constraints to the stable cut Y and to a
finite test. Imposing the sample constraints on envelope sections
has a cost bounded *below*: upon taking expectations, this recovers
the penalty of Y. Then, using the envelope constraints at a higher
twist, compare to imposing Y at the test sites, now bounding the cost
above.

Use nested test approximations of the true degree. Thus test degrees
can be chosen to approximate the true calls on either side of the
target strike. This forces Y to converge to the true prefix.

We use neither distinctness of samples nor disjointness from test sites.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

open Finset
open scoped BigOperators

variable {ι T : Type} [AddCommGroup T] {w : ι → ℝ} {m : ℕ+}
  {C : Stage} [C.Full] {V : C.Obj}

namespace Row

variable (A : Row T V) (F : ι → V.Cut)

theorem sec_tests (s : Samples w T m) :
    A.sec (s.tests F) = ⨅ j, (A.eval (s j)).comap (F j.1) := by
  apply eq_of_forall_le_iff
  intro Z
  rw [A.le_sec, le_iInf_iff]
  simp only [Samples.le_tests]
  constructor
  · exact fun h j => ((A.eval (s j)).gc ..).mp (h _ j rfl)
  · rintro h _ j rfl
    exact ((A.eval (s j)).gc ..).mpr (h j)

theorem le_len_sample [Fintype ι] (P : V.Cut) (s : Samples w T m) :
    len (A.thru P) - (m : ℕ)^2 * (Penalty.ofFamily w F).cost P ≤
      len (A.sec (s.tests F)) := by
  rw [sub_le_comm, A.sec_tests, Penalty.ofFamily_cost]
  refine (sub_le_gap ..).trans ((gap_iInf_le ..).trans ?_)
  refine le_trans (sum_le_sum ?_) (sum_labels_le w (fun i => gap P (F i))
    (fun i => gap_nonneg ..) m)
  intro j _
  rw [← Stage.Obj.Hom.gap_map]
  exact gap_mono_left (A.map_eval_thru_le _ _) _

end Row

variable [Sites T]

namespace Wing

/-- Envelope with some of the sample conditions imposed. -/
def slice (W : Wing T V) (F : ι → V.Cut) (H : ℤ × T)
    (I : Finset (Labels w m)) (s : Samples w T m) : (W.row H).W.Cut :=
  (W.row H).sec (W.env F H s) ⊓ (⨅ j ∈ I, ((W.row H).eval (s j)).comap (F j.1))

variable {W : Wing T V} {F : ι → V.Cut} {H : ℤ × T}

theorem sample_le_env (s : Samples w T m) :
    (W.row H).sec (s.tests F) ≤ (W.row H).sec (W.env F H s) :=
  (W.row H).sec_le_sec.mpr (W.image_le_env F H s)

theorem sample_le_slice (I : Finset (Labels w m)) (s : Samples w T m) :
    (W.row H).sec (s.tests F) ≤ W.slice F H I s :=
  le_inf (sample_le_env s) (by rw [Row.sec_tests]; exact le_iInf₂ fun j _ => iInf_le _ j)

variable [DecidableEq ι]

/-- The crucial robustness of the envelope. -/
theorem sample_le_slice_update {I : Finset (Labels w m)} {j : Labels w m} (hj : j ∉ I)
    (s : Samples w T m) (b : grid T m) :
    (W.row H).sec (s.tests F) ≤ W.slice F H I (Function.update s j b) := by
  refine le_inf ((W.row H).sec_le_sec.mpr fun t => ?_) ?_
  · refine W.vent_change F t le_rfl _ j (fun i hi _ => ?_)
    rw [Function.update_of_ne hi]
    exact s.tests_le F i
  · refine le_iInf₂ fun i hi => ?_
    have h : i ≠ j := ne_of_mem_of_not_mem hi hj
    rw [Row.sec_tests, Function.update_of_ne h]
    exact iInf_le _ i

namespace Stable

variable [Fintype ι] {Y : V.Cut} {e : ℝ}
variable (st : W.Stable F w m H Y e)
include st

open EllipticRank.Inv.Palette

theorem slice_step {I : Finset (Labels w m)} {j : Labels w m} (hj : j ∉ I) :
    gap Y (F j.1) - e ≤
      (𝔼 s, len (W.slice F H I s)) - (𝔼 s, len (W.slice F H (insert j I) s)) := by
  rw [← expect_sub_distrib, expect_update _ j, expect_comm]
  refine le_expect univ_nonempty fun b _ => ?_
  rw [sub_le_comm]
  refine le_trans ?_ (st.below b)
  rw [sub_le_iff_le_add, ← expect_add_distrib]
  refine le_expect univ_nonempty fun s _ => ?_
  have eq (u) : W.slice F H (insert j I) u =
      W.slice F H I u ⊓ ((W.row H).eval (u j)).comap (F j.1) := by
    rw [slice, Finset.iInf_insert, slice, inf_assoc, inf_comm (((W.row H).eval _).comap _)]
  rw [eq, ← gap_eq, Function.update_self]
  refine (gap_triangle ..).trans (add_le_add le_rfl ?_)
  rw [Row.image, Stage.Obj.Hom.gap_map]
  exact gap_mono_left (sample_le_slice_update hj s b) _

theorem slice_steps (I : Finset (Labels w m)) :
    ∑ j ∈ I, (gap Y (F j.1) - e) ≤
      (𝔼 s : Samples w T m, len ((W.row H).sec (W.env F H s))) -
      (𝔼 s, len (W.slice F H I s)) := by
  induction I using Finset.induction_on with
  | empty => simp [slice]
  | insert j I hj ih =>
    rw [sum_insert hj, add_comm]
    exact (add_le_add ih (st.slice_step hj)).trans_eq (sub_add_sub_cancel ..)

/-- Envelope lower bound. -/
theorem lower (P : V.Cut) :
    W.tau H P - (m : ℕ)^2 * (Penalty.ofFamily w F).cost P +
      ((m : ℕ)^2 * (Penalty.ofFamily w F).cost Y -
        Fintype.card ι * total V.Cut - Fintype.card (Labels w m) * e) ≤
    𝔼 s : Samples w T m, len ((W.row H).sec (W.env F H s)) := by
  rw [← le_sub_iff_add_le']
  have hs := st.slice_steps univ
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_labels w m (fun i => gap Y (F i))] at hs
  refine le_trans (sub_le_sub ?_ le_rfl) (hs.trans (sub_le_sub le_rfl ?_))
  · rw [Penalty.ofFamily_cost, mul_sum, ← card_univ, ← nsmul_eq_mul,
      ← sum_const, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    have u : gap Y (F i) ≤ total V.Cut := by
      rw [gap_eq]
      exact (sub_le_self _ (len_nonneg _)).trans (len_le_total Y)
    rw [sub_le_iff_le_add]
    refine (mul_le_mul_of_nonneg_right (lt_sampleCount_add m (w i)).le (gap_nonneg ..)).trans ?_
    rw [add_mul, one_mul]; exact add_le_add le_rfl u
  · exact le_expect univ_nonempty fun s _ =>
      ((W.row H).le_len_sample F P s).trans (len_mono (sample_le_slice univ s))

theorem image_lower (b : grid T m) :
    len Y - e ≤ 𝔼 s : Samples w T m, len ((W.row H).image (W.env F H s) b) := by
  rw [sub_le_comm, ← expect_const (ι := Samples w T m) univ_nonempty (len Y), ← expect_sub_distrib]
  refine le_trans (expect_le_expect ?_) (st.below b)
  intro s _
  exact (sub_le_gap ..).trans
    (gap_anti_right Y (((W.row H).eval b).map_mono (sample_le_env s)))

/-- Envelope upper bound via test. -/
theorem upper {K : ℤ × T} (h : H.1 < K.1) (I : Finset T)
    (hi : ∀ b ∈ I, b ∈ grid T m) :
    (𝔼 s : Samples w T m, len ((W.row H).sec (W.env F H s))) +
      ((K.1 : ℝ) - H.1 - 1) * (len Y - e) ≤
    len ((W.row K).test I Y) + I.card * e := by
  have hn : (0:ℝ) ≤ K.1 - H.1 - 1 := by exact_mod_cast (show 0 ≤ K.1 - H.1 - 1 by omega)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (st.image_lower 0) hn)).trans ?_
  rw [mul_expect, ← expect_add_distrib, ← sub_le_iff_le_add',
    ← expect_const (ι := Samples w T m) univ_nonempty (len ((W.row K).test I Y)),
    ← expect_sub_distrib]
  calc
    _ ≤ 𝔼 s : Samples w T m, ∑ b ∈ I, gap (W.env F H s b) Y := by
      refine expect_le_expect fun s _ => ?_
      refine (sub_le_sub (W.len_sec_gain h _ _) le_rfl).trans ((sub_le_gap ..).trans ?_)
      exact ((W.row K).gap_test_le_sum ..).trans
        (sum_le_sum fun b _ => gap_mono_left ((W.row K).image_le _ b) _)
    _ ≤ I.card * e := by
      rw [expect_sum_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun b hb => st.above ⟨b, hi b hb⟩

end Stable
end Wing

namespace Estimate

/-- Algebra rearrangement. -/
private theorem combine {n b k H L J d cP cY test p y e r a t : ℝ}
    (hn : 0 < n) (hk : k = n / b)
    (h : n*d + H*p - n*cP + (n*cY-r-a*e) + (k*(L-1) - H - 1)*(y-e)
      ≤ k * test + J*k*e) :
    d - cP - t*p ≤
      (test-L*y)/b - cY - t*y + y/b +
      ((H/n+t+1/n)*y - (H/n+t)*p + (r-e)/n + ((J+L-1)/b-H/n+a/n)*e) := by
  subst k
  linear_combination h / n -
    (d - cP + cY + ((L-1)*(y-e) - test - J*e)/b) * (div_self hn.ne')

variable [Fintype ι] [DecidableEq ι] {X : Type} [AddCommGroup X]

/-- Estimate by every fixed finite test applied at a fixed positive
multiple h. Y varies; the test and h are kept fixed in this limit. -/
theorem eventually_le_score
    (A : Atlas T X V) (x : X) (F : ι → V.Cut) (t : ℝ)
    {P : V.Cut} (hp : (A.degree x).reg P)
    {H : ℕ+ → ℤ × T} {Y : ℕ+ → V.Cut} {e : ℕ+ → ℝ}
    (st : ∀ m : ℕ+, (A.wing ((m : ℕ) • x)).Stable F w m (H m) (Y m) (e m))
    (he : Tendsto e deep (𝓝 0))
    (ht : Tendsto (fun m => ((H m).1 : ℝ) / (m : ℕ)^2) deep (𝓝 (-t)))
    (h : ℕ+) (L : ℤ × T) (hL : -t < ((L.1 : ℝ) - 1) / (h : ℕ)^2)
    (J : Finset T) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in deep,
      (A.degree x).d P - (Penalty.ofFamily w F).cost P - t * len P ≤
        (A.wing ((h : ℕ) • x)).score L J (Y m) / (h : ℕ)^2 -
          (Penalty.ofFamily w F).cost (Y m) - t * len (Y m) +
          total V.Cut / (h : ℕ)^2 + ε := by
  let z (m) := ((H m).1 : ℝ) / (m : ℕ)^2
  change Tendsto z _ _ at ht
  let c := (J.card + (L.1 : ℝ) - 1) / (h : ℕ)^2
  let r := Fintype.card ι * total V.Cut
  let err (m) :=
    (z m + t + 1 / (m : ℕ)^2) * len (Y m) - (z m + t) * len P + (r-e m) / (m : ℕ)^2 +
    (c - z m + Fintype.card (Labels w m) / (m : ℕ)^2) * e m
  have hlim : Tendsto err deep (𝓝 0) := by
    have ht' := ht.add_const t
    rw [neg_add_cancel] at ht'
    have ht'' := ht'.add ((tendsto_const_nhds (x := 1)).div_atTop deep.tendsto_sq)
    rw [add_zero] at ht''
    have hy : deep.IsBoundedUnder (· ≤ ·) ((fun x => ‖x‖) ∘ fun m => len (Y m)) :=
      ⟨total V.Cut, eventually_map.mpr (Eventually.of_forall fun m => by
        simpa [abs_of_nonneg (len_nonneg _)] using len_le_total (Y m))⟩
    simpa only [zero_mul, mul_zero, sub_zero, add_zero] using
      ((((ht''.zero_mul_isBoundedUnder_le hy).sub (ht'.mul_const (len P))).add
        ((he.const_sub r).div_atTop deep.tendsto_sq)).add
        (((ht.const_sub c).add (tendsto_card_labels w)).mul he))
  apply (deep.eventually_mul h).mp
  filter_upwards [(deep.tendsto_mul h).eventually (ht.eventually (gt_mem_nhds hL)),
    (deep.tendsto_mul h).eventually (hlim.eventually (ge_mem_nhds hε)),
    eventually_pullSites_grid_mul J h] with k hk herr hgrid
  let m := h * k
  have hm : (0:ℝ) < (m : ℕ)^2 := by positivity
  have hrat : ((k : ℕ):ℝ)^2 = (m : ℕ)^2 / (h : ℕ)^2 := by
    rw [eq_div_iff (by positivity)]
    simp [m, mul_pow]; exact mul_comm ..
  let K : ℤ × T := ((k : ℕ)^2 * (L.1 - 1), 0)
  have hK : (K.1 : ℝ) = (k : ℕ)^2 * ((L.1 : ℝ) - 1) := by simp [K]
  have hlt : (H m).1 < K.1 := by
    rw [← Int.cast_lt (R := ℝ), hK, hrat, div_mul_eq_mul_div, mul_div_assoc]
    exact (div_lt_iff₀' hm).mp hk
  change err m ≤ ε at herr
  rw [Wing.score]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
    (len_le_total (Y m)) (sq_nonneg _))) herr)
  apply combine hm hrat
  have hu := (st m).upper hlt _ hgrid
  rw [hK, card_pullSites, Nat.cast_mul, Nat.cast_pow] at hu
  have hc := A.len_test_cover_le ((h : ℕ) • x) k (H := L) (K := K) le_rfl J (Y m)
  have hmx : (k : ℕ) • (h : ℕ) • x = (m : ℕ) • x := by
    rw [← mul_smul, mul_comm]; rfl
  rw [hmx] at hc
  refine le_trans (add_le_add (le_trans ?_ ((st m).lower P)) le_rfl)
    (hu.trans (add_le_add hc le_rfl))
  exact add_le_add (sub_le_sub (A.lower_tau_nsmul hp m _) le_rfl) le_rfl

end Estimate
end OAI.NumberTheory.BSD.C11.D

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology
namespace Estimate
open Finset
open scoped BigOperators

variable {ι T : Type} [AddCommGroup T]
  {C : Stage} [C.Full] {V : C.Obj}

theorem exists_test_degree (W : Wing T V) (L : ℤ × T) (hl : 0 ≤ L.1)
    (J : Finset T) (hJ : (W.row L).test J ⊥ = ⊥)
    (b : ℝ) (hb : 0 < b) (q : Penalty V.Cut) :
    ∃ E : Degree V.Cut, E.Closed ∧ (∀ Z, E.reg Z) ∧
      ∀ Z, E.d Z = W.score L J Z / b - q.cost Z := by
  let E : Degree V.Cut := {
    reg := fun _ => True
    d Z := W.score L J Z / b
    reg_bot := trivial
    reg_top := trivial
    reg_inf := by simp
    reg_sup := by simp
    d_bot := by simp [Wing.score, hJ]
    supermod := by
      intro _ _ _ _
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (W.score_super ..) hb.le
    bdd := ⟨total (W.row L).W.Cut / b, fun Z _ => div_le_div_of_nonneg_right
      ((sub_le_self _ (mul_nonneg (show (0:ℝ) ≤ L.1 by exact_mod_cast hl) (len_nonneg Z))).trans
        (len_le_total _)) hb.le⟩
    d_eq_zero := by simp
  }
  have hc : E.Closed := by
    rw [Degree.closed_iff_levels]
    intro t
    simp only [E, true_and]
    exact isClosed_le continuous_const ((W.continuous_score L J).div_const _)
  exact ⟨E.penalize q, hc.penalize q, fun _ => trivial, fun Z =>
    E.d_penalize (x := Z) trivial q⟩

variable [Sites T] {X : Type} [AddCommGroup X]

/-- Finite test approximating calls at two strikes. -/
theorem two_test (A : Atlas T X V) (x : X) (q : Penalty V.Cut)
    (h : ℕ+) (u s t η : ℝ) (hη : 0 < η) :
    let D := (A.degree x).penalize q
    ∃ (L : ℤ × T) (J : Finset T) (E : Degree V.Cut),
      u < ((L.1 : ℝ) - 1) / (h : ℕ)^2 ∧
      (∀ Z, E.reg Z) ∧
      (∀ Z, E.d Z = (A.wing ((h : ℕ) • x)).score L J Z / (h : ℕ)^2 - q.cost Z) ∧
      (∀ Z, D.reg Z → D.d Z ≤ E.d Z) ∧
      E.call s ≤ D.call s + η ∧ E.call t ≤ D.call t + η := by
  intro D
  let y := (h : ℕ) • x
  obtain ⟨L,J,hl,hL,hJ,_,ha,hlim⟩ :=
    A.exists_seq_score y (fun K _ => 0 ≤ K.1) fun n =>
      ⟨(max n 0, 0), le_max_left .., (Eventually.of_forall fun _ => le_max_right ..).frequently⟩
  have hb : 0 < ((h : ℕ):ℝ)^2 := by positivity
  choose E hc hr hd using fun n =>
    exists_test_degree (A.wing y) (L n) (hl n) (J n) (hJ n) _ hb q
  have haE : Antitone (fun n => (E n).extd) := by
    intro i j hij Z
    dsimp only
    rw [(E j).extd_eq (hr ..), (E i).extd_eq (hr ..), WithBot.coe_le_coe, hd, hd]
    exact sub_le_sub (div_le_div_of_nonneg_right (ha hij Z) hb.le) le_rfl
  have hm n Z (hz : D.reg Z) : D.d Z ≤ (E n).d Z := by
    change (A.degree x).reg Z at hz
    rw [hd, show D.d Z = _ from (A.degree x).d_penalize hz q]
    refine sub_le_sub ((le_div_iff₀' hb).mpr ?_) le_rfl
    rw [← A.d_nsmul]
    exact A.d_le_score (by rwa [A.reg_nsmul]) _ _
  have hg Z : IsGLB (Set.range fun n => (E n).extd Z) (D.extd Z) := by
    constructor
    · rintro _ ⟨n, rfl⟩
      dsimp only
      by_cases hz : D.reg Z
      · rw [D.extd_eq hz, (E n).extd_eq (hr ..)]
        exact WithBot.coe_le_coe.mpr (hm n Z hz)
      · rw [D.extd_not hz]; exact bot_le
    · intro c hc'
      induction c with
      | bot => exact bot_le
      | coe r =>
        have k : ↑((h : ℕ)^2 * (r + q.cost Z)) ≤ (A.degree y).extd Z := by
          refine ge_of_tendsto' (hlim Z) fun n => ?_
          have hne : ↑r ≤ (E n).extd Z := hc' (Set.mem_range_self n)
          rw [(E n).extd_eq (hr ..), WithBot.coe_le_coe, hd, le_sub_iff_add_le,
            le_div_iff₀' hb] at hne
          exact WithBot.coe_le_coe.mpr hne
        unfold y at k
        rw [Degree.coe_le_extd, A.reg_nsmul, A.d_nsmul, mul_le_mul_iff_right₀ hb] at k
        refine D.coe_le_extd.mpr ⟨k.1, ?_⟩
        rw [show D.d Z = _ from (A.degree x).d_penalize k.1 q]
        exact le_sub_iff_add_le.mpr k.2
  have he t' := (Degree.tendsto_call_of_antitone_extd E D hc haE hg t').eventually
    (ge_mem_nhds (lt_add_of_pos_right _ hη))
  have hh : ∀ᶠ n in atTop, u < (((L n).1 : ℝ) - 1) / (h : ℕ)^2 := by
    simp only [lt_div_iff₀ hb, lt_sub_iff_add_lt]
    exact (tendsto_intCast_atTop_atTop.comp hL).eventually (eventually_gt_atTop _)
  obtain ⟨n,hn,hs,ht⟩ := (hh.and ((he s).and (he t))).exists
  exact ⟨L n, J n, E n, hn, hr n, hd n, hm n, hs, ht⟩

variable [Fintype ι] [DecidableEq ι]

/-- Identification of stable limit at a differentiability strike. -/
theorem cutoff (A : Atlas T X V) (x : X) {w : ι → ℝ} {F : ι → V.Cut}
    {t : ℝ}
    {H : ℕ+ → ℤ × T} {Y : ℕ+ → V.Cut} {e : ℕ+ → ℝ}
    (st : ∀ m : ℕ+, (A.wing ((m : ℕ) • x)).Stable F w m (H m) (Y m) (e m))
    (he : Tendsto e deep (𝓝 0))
    (ht : Tendsto (fun m => ((H m).1 : ℝ) / (m : ℕ)^2) deep (𝓝 (-t))) :
    let D := (A.degree x).penalize (.ofFamily w F)
    DifferentiableAt ℝ D.call t → Tendsto Y deep (𝓝 (D.strict t)) := by
  intro D hdiff
  let q := Penalty.ofFamily w F
  let P := D.strict t
  have opt : D.Opt t P := ((A.degree_closed x).penalize q).opt_strict t
  have hp : (A.degree x).reg P := opt.reg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hsmall⟩ := Degree.exists_small_second_difference hdiff (half_pos hε)
  let η := δ * ε / 8
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨h,hh⟩ : ∃ h : ℕ+, total V.Cut / (h : ℕ)^2 ≤ η :=
    (((tendsto_const_nhds (x := total V.Cut)).div_atTop deep.tendsto_sq).eventually
      (ge_mem_nhds hη)).exists
  obtain ⟨L,J,E,hL,hr,hd,hE,hs,ht'⟩ := two_test A x q h (-t) (t+δ) (t-δ) η hη
  filter_upwards [eventually_le_score A x F t hp st he ht h L hL J η hη] with m hm
  have hm' : D.d P - t * len P ≤ E.d (Y m) - t * len (Y m) + η + η := by
    rw [show D.d P = _ from (A.degree x).d_penalize hp q, hd]
    exact hm.trans (add_le_add (add_le_add le_rfl hh) le_rfl)
  refine (mul_lt_mul_iff_right₀ hδ).mp ?_
  dsimp only [η] at hs ht' hm'
  linear_combination
    E.dist_le_call (hr (Y m)) (hr P) t δ + hs + ht' + hm' + hE P opt.reg + hsmall - 2*opt.eq

theorem eval_random (A : Atlas T X V) (x : X) (w : ι → ℝ) (F : ι → V.Cut) :
    A.EvalRandom x w F := by
  intro t hdiff d hd ε hε
  let W (m : ℕ+) := A.wing ((m : ℕ) • x)
  let P := ((A.degree x).penalize (.ofFamily w F)).strict t
  obtain ⟨L,Y,e,st,he,hL,lo⟩ := Wing.stable_sequence W F w d t false hd
  obtain ⟨R,Z,f,st',hf,hR,hi⟩ := Wing.stable_sequence W F w d t true hd
  have hY : Tendsto Y deep (𝓝 P) := cutoff A x st he hL hdiff
  have hZ : Tendsto Z deep (𝓝 P) := cutoff A x st' hf hR hdiff
  have ht : Tendsto (fun m => f m + gap (Z m) P + (gap P (Y m) + e m)) deep (𝓝 0) := by
    simpa using (hf.add (hZ.gap (tendsto_const_nhds (x := P)))).add
      (((tendsto_const_nhds (x := P)).gap hY).add he)
  filter_upwards [ht.eventually (ge_mem_nhds hε)] with m hm H hH b
  simp only [dist_eq_d1, d1_eq, expect_add_distrib]
  refine le_trans ?_ hm
  refine add_le_add (le_trans ?_ (add_le_add ((st' m).above b) le_rfl))
    (le_trans ?_ (add_le_add le_rfl ((st m).below b)))
  · rw [← expect_const (ι := Samples w T m) univ_nonempty (gap (Z m) P),
      ← expect_add_distrib]
    refine expect_le_expect fun s _ =>
      (gap_triangle ..).trans (add_le_add (gap_mono_left ?_ _) le_rfl)
    refine ((W m).image_le ?_ _ _).trans ((W m).image_le_env F (R m) s b)
    rw [hH]; exact hi m
  · rw [← expect_const (ι := Samples w T m) univ_nonempty (gap P (Y m)),
      ← expect_add_distrib]
    refine expect_le_expect fun s _ =>
      (gap_triangle ..).trans (add_le_add le_rfl (gap_anti_right _ ((W m).image_le ?_ _ _)))
    rw [hH]; exact lo m

end Estimate

public theorem randomEvalProof : RandomEvalGap :=
  ⟨fun A x w F => Estimate.eval_random A x w F⟩

end OAI.NumberTheory.BSD.C11.D
