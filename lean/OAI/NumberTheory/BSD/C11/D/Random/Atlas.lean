module

public import OAI.NumberTheory.BSD.C11.D.Random.Wing
public import OAI.NumberTheory.BSD.C11.D.Random.OfExtd
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Section degree of an atlas

The corrected section count in high twist gives a closed degree.
Covering compatibility yields exact homogeneity and, separately,
a finite-twist approximation on a large cover from tests downstairs.
Twist bands imply endpoint degree estimates. We give a monotone
finite-test approximation with exact endpoints.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

variable {T : Type} [AddCommGroup T] [Sites T] {X : Type} [AddCommGroup X]
  {C : Stage} [C.Full] {V : C.Obj}

namespace Wing

variable (W : Wing T V)

theorem value_super (Y Z : V.Cut) :
    W.value Y + W.value Z ≤ W.value (Y ⊓ Z) + W.value (Y ⊔ Z) := by
  let K (n : ℤ) := (n, (0 : T))
  have h := W.tendsto_value (K := K) tendsto_id
  open scoped ExtendedRiemannHypothesis in
  refine le_of_tendsto_of_tendsto' ((h Y).add (h Z)) ((h _).add (h _)) fun n => ?_
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe,
    sub_add_sub_comm, sub_add_sub_comm (W.tau (K n) (Y ⊓ Z)),
    ← mul_add, ← mul_add, len_val]
  exact sub_le_sub (W.tau_super ..) le_rfl

namespace Band

variable {W} {lo hi d : ℝ} {Y : V.Cut}

theorem value_eq (h : W.Band Y lo hi d) : W.value Y = ↑d := by
  let K (n : ℤ) := (n, (0 : T))
  refine tendsto_nhds_unique (W.tendsto_value (K := K) tendsto_id Y)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [tendsto_intCast_atTop_atTop.eventually (eventually_gt_atTop (-lo))]
    with n hn
  rw [h.high (K n) hn, add_sub_cancel_right]

omit [Sites T] in
theorem value_bot (h : W.Band Y lo hi d) : W.value ⊥ = 0 := by
  obtain ⟨n,hn⟩ := exists_int_lt (-hi)
  have hv := (W.tau_mono (n,0) bot_le).trans_eq (h.vanish _ hn)
  apply le_antisymm
  · exact (W.value_le (n,0) ⊥).trans (by simpa [← WithBot.coe_zero] using WithBot.coe_le_coe.mpr hv)
  · rw [W.le_value_iff]
    intro H
    simpa using WithBot.coe_le_coe.mpr (W.tau_nonneg H ⊥)

end Band
end Wing

omit [Sites T] in
theorem IsBand.one {wing : X → Wing T V} {x : X} {Y : V.Cut} {lo hi d : ℝ}
    (h : IsBand wing x Y lo hi d) :
    (wing x).Band Y lo hi d := by
  simpa using h 1

namespace Atlas

variable (A : Atlas T X V)

/-- The section degree. -/
def degree (x : X) : Degree V.Cut :=
  .ofExtd (A.wing x).value
    (by obtain ⟨_,_,_,h⟩ := A.total x; exact h.one.value_bot)
    (by obtain ⟨_,_,_,h⟩ := A.total x; rw [h.one.value_eq]; exact WithBot.coe_ne_bot)
    (A.wing x).value_super
    ⟨(A.wing x).tau 0 ⊤, fun Y => ((A.wing x).value_le 0 Y).trans
      (WithBot.coe_le_coe.mpr (by simpa using (A.wing x).tau_mono 0 (le_top (a := Y))))⟩

theorem extd_degree (x : X) : (A.degree x).extd = (A.wing x).value :=
  Degree.extd_ofExtd ..

theorem degree_closed (x : X) : (A.degree x).Closed := by
  rw [Degree.closed_iff_levels]
  intro t
  simp only [← Degree.coe_le_extd, extd_degree]
  exact (A.wing x).isClosed_value_ge t

theorem degree_congr (B : Atlas T X V) (x : X)
    (h : ∀ H, (A.wing x).row H = (B.wing x).row H) :
    A.degree x = B.degree x := by
  apply Degree.extd_ext
  intro Y
  simp only [extd_degree, Wing.value, Wing.tau]
  rw [funext h]

theorem d_le_score {x : X} {Y : V.Cut} (h : (A.degree x).reg Y)
    (H : ℤ × T) (J : Finset T) :
    (A.degree x).d Y ≤ (A.wing x).score H J Y := by
  rw [← WithBot.coe_le_coe, ← (A.degree x).extd_eq h, extd_degree]
  exact (A.wing x).value_le_score H J Y

theorem lower_tau {x : X} {Y : V.Cut} (h : (A.degree x).reg Y)
    (H : ℤ × T) :
    (A.degree x).d Y + H.1 * len Y ≤ (A.wing x).tau H Y := by
  rw [← le_sub_iff_add_le, ← WithBot.coe_le_coe,
    ← (A.degree x).extd_eq h, extd_degree]
  exact (A.wing x).value_le H Y

theorem tau_cover (x : X) (m : ℕ+) (H : ℤ × T) (Y : V.Cut) :
    (A.wing ((m : ℕ) • x)).tau (twistPull m H) Y =
      ∑ p : mu T m, (A.wing x).tau (H + (0,(p : T))) Y :=
  A.cover x m H (fun _ => Y)

/-- Homogeneity by testing twists of unbounded degree downstairs. -/
theorem value_nsmul (x : X) (m : ℕ+) (Y : V.Cut) :
    (A.wing ((m : ℕ) • x)).value Y = (m : ℕ)^2 • (A.wing x).value Y := by
  let H (n : ℕ) : ℤ × T := (n, 0)
  have high : Tendsto (fun n => (twistPull m (H n)).1) atTop atTop := by
    have hm : 1 ≤ ((m : ℕ):ℤ)^2 := one_le_pow₀ (by exact_mod_cast m.prop)
    exact tendsto_atTop_mono (f := fun n : ℕ => (n : ℤ))
      (fun n => le_mul_of_one_le_left (by positivity) hm) tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique ((A.wing _).tendsto_value
    (K := fun n => twistPull m (H n)) high Y) ?_
  have down (p : mu T m) := (A.wing x).tendsto_value
    (K := fun n => H n + (0, (p : T))) (f := atTop)
    (by simpa [H] using (tendsto_natCast_atTop_atTop (R := ℤ))) Y
  open scoped ExtendedRiemannHypothesis in
  have ht := tendsto_finsetSum Finset.univ (fun p _ => down p)
  rw [Finset.sum_const, Finset.card_univ, card_mu] at ht
  refine ht.congr fun n => ?_
  rw [tau_cover, ← WithBot.coe_sum, Finset.sum_sub_distrib]
  simp only [Prod.fst_add, add_zero, Finset.sum_const, Finset.card_univ, card_mu, nsmul_eq_mul,
    twistPull, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow, mul_assoc]

theorem degree_nsmul (x : X) (m : ℕ+) :
    A.degree ((m : ℕ) • x) = (A.degree x).scale ((m : ℕ)^2) := by
  apply Degree.extd_ext
  intro Y
  rw [extd_degree, value_nsmul, ← extd_degree]
  by_cases h : (A.degree x).reg Y
  · rw [(A.degree x).extd_eq h, ((A.degree x).scale ((m : ℕ)^2)).extd_eq h, Degree.d_scale _ (by positivity),
      ← WithBot.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
  · rw [(A.degree x).extd_not h, ((A.degree x).scale ((m : ℕ)^2)).extd_not h]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (m : ℕ)^2 ≠ 0 from by positivity)
    rw [hn, succ_nsmul, WithBot.add_bot]

theorem reg_nsmul (x : X) (m : ℕ+) :
    (A.degree ((m : ℕ) • x)).reg = (A.degree x).reg := by
  rw [degree_nsmul, Degree.reg_scale]

theorem d_nsmul (x : X) (m : ℕ+) (Y : V.Cut) :
    (A.degree ((m : ℕ) • x)).d Y = (m : ℕ)^2 * (A.degree x).d Y := by
  rw [degree_nsmul, Degree.d_scale _ (by positivity)]

theorem lower_tau_nsmul {x : X} {Y : V.Cut} (h : (A.degree x).reg Y)
    (m : ℕ+) (H : ℤ × T) :
    (m : ℕ)^2 * (A.degree x).d Y + H.1 * len Y ≤ (A.wing ((m : ℕ) • x)).tau H Y := by
  rw [← d_nsmul]
  exact A.lower_tau (by rwa [reg_nsmul]) _

variable {x : X} {Y : V.Cut} {lo hi d : ℝ}

theorem reg_band (h : IsBand A.wing x Y lo hi d) : (A.degree x).reg Y := by
  rw [← Degree.extd_ne_bot, extd_degree, h.one.value_eq]
  exact WithBot.coe_ne_bot

theorem d_band (h : IsBand A.wing x Y lo hi d) : (A.degree x).d Y = d := by
  rw [← WithBot.coe_eq_coe, ← Degree.extd_eq _ (A.reg_band h), extd_degree, h.one.value_eq]

private theorem squeeze {a : ℝ} (b : ℝ)
    (h : ∀ m : ℕ+, (m : ℕ)^2 * a ≤ b) : a ≤ 0 := by
  by_contra! ha
  have ht : Tendsto (fun m : ℕ+ => (m : ℕ)^2 * a) deep atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp deep.tendsto_real).atTop_mul_const ha
  obtain ⟨m, hm⟩ := (ht.eventually (eventually_gt_atTop b)).exists
  exact hm.not_ge (h m)

/-- Upper degree bound from the bottom endpoint. -/
theorem d_le_hi (h : IsBand A.wing x Y lo hi d) {Z : V.Cut}
    (hz : (A.degree x).reg Z) (hle : Z ≤ Y) :
    (A.degree x).d Z ≤ hi * len Z := by
  refine sub_nonpos.mp (squeeze (len Z) fun m => ?_)
  let t : ℝ := -((m : ℕ)^2 * hi)
  let H : ℤ × T := (⌈t⌉ - 1, 0)
  have hl : (H.1 : ℝ) < t := by simpa [H, sub_lt_iff_lt_add] using Int.ceil_lt_add_one t
  have hr : t - 1 ≤ H.1 := by simpa [H] using Int.le_ceil t
  have hv := (A.lower_tau_nsmul hz m H).trans
    (((A.wing _).tau_mono H hle).trans_eq ((h m).vanish H hl))
  cash only [hv, hr, len_nonneg Z]

/-- Upper degree bound from the upper endpoint. -/
theorem d_le_lo (h : IsBand A.wing x Y lo hi d) {Z : V.Cut}
    (hz : (A.degree x).reg Z) (hle : Z ≤ Y) :
    (A.degree x).d Z ≤ d - lo * (len Y - len Z) := by
  refine sub_nonpos.mp (squeeze (len Y - len Z) fun m => ?_)
  let t : ℝ := -((m : ℕ)^2 * lo)
  let H : ℤ × T := (⌊t⌋ + 1, 0)
  have hl : t < (H.1 : ℝ) := by simp [H]
  have hr : (H.1 : ℝ) ≤ t + 1 := by simpa [H] using Int.floor_le t
  have hv := (A.lower_tau_nsmul hz m H).trans
    (((A.wing _).tau_mono H hle).trans_eq ((h m).high H hl))
  cash only [hv, hr, len_mono hle]

theorem test_bot (h : IsBand A.wing x ⊤ lo hi d)
    (H : ℤ × T) (J : Finset T) (hJ : (H.1 : ℝ) + hi < J.card) :
    ((A.wing x).row H).test J ⊥ = ⊥ := by
  obtain ⟨K,rfl⟩ : ∃ K, H = K + twistOf J :=
    ⟨H - twistOf J, (sub_add_cancel ..).symm⟩
  have hK : (K.1 : ℝ) < -hi := by
    rw [Prod.fst_add, twistOf_fst, Int.cast_add, Int.cast_natCast] at hJ
    cash only [hJ]
  have hv := (A.wing x).len_thru_after_poles K J ⊤
  rw [Row.thru_top, inf_top_eq, h.one.vanish K hK] at hv
  exact len_eq_zero.mp hv

theorem eventually_test_bot (x : X) (H : ℤ × T) :
    ∀ᶠ J in atTop, ((A.wing x).row H).test J ⊥ = ⊥ := by
  obtain ⟨lo,hi,d,h⟩ := A.total x
  let := Sites.infinite T
  have t : Tendsto (fun J : Finset T => (J.card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_card_atTop_atTop
  filter_upwards [t.eventually (eventually_gt_atTop ((H.1 : ℝ) + hi))] with J hJ
  exact A.test_bot h H J hJ

theorem thru_bot (x : X) (H : ℤ × T) : ((A.wing x).row H).thru ⊥ = ⊥ := by
  obtain ⟨J,h⟩ := (A.eventually_test_bot x H).exists
  exact le_bot_iff.mp ((((A.wing x).row H).thru_le_test J ⊥).trans_eq h)

theorem score_top (h : IsBand A.wing x ⊤ lo hi d)
    (H : ℤ × T) (hH : -lo < (H.1 : ℝ)) (J : Finset T) :
    (A.wing x).score H J ⊤ = (A.degree x).d ⊤ := by
  rw [A.d_band h, Wing.score, Row.test_top, len_top, ← Wing.tau_top,
    h.one.high H hH, add_sub_cancel_right]

/-- Decreasing finite tests with exact endpoints. -/
theorem exists_seq_score (x : X) (P : ℤ × T → Finset T → Prop)
    (hp : ∀ n : ℤ, ∃ H : ℤ × T, n ≤ H.1 ∧ ∃ᶠ J in atTop, P H J) :
    ∃ (H : ℕ → ℤ × T) (J : ℕ → Finset T),
      (∀ n, P (H n) (J n)) ∧ Tendsto (fun n => (H n).1) atTop atTop ∧
      (∀ n, ((A.wing x).row (H n)).test (J n) ⊥ = ⊥) ∧
      (∀ n, (A.wing x).score (H n) (J n) ⊤ = (A.degree x).d ⊤) ∧
      Antitone (fun n => (A.wing x).score (H n) (J n)) ∧
      ∀ Y, Tendsto (fun n => ((A.wing x).score (H n) (J n) Y : WithBot ℝ))
        atTop (𝓝 ((A.degree x).extd Y)) := by
  obtain ⟨lo,hi,d,h⟩ := A.total x
  obtain ⟨k,hk⟩ := exists_int_gt (-lo)
  let Q (H : ℤ × T) (J : Finset T) := P H J ∧ -lo < (H.1 : ℝ) ∧
    ((A.wing x).row H).test J ⊥ = ⊥
  have hQ (n : ℤ) : ∃ H : ℤ × T, n ≤ H.1 ∧ ∃ᶠ J in atTop, Q H J := by
    obtain ⟨H,hH,h'⟩ := hp (max n k)
    obtain ⟨hn,hk'⟩ := max_le_iff.mp hH
    exact ⟨H, hn, h'.and_eventually
      ((Eventually.of_forall fun _ => hk.trans_le (Int.cast_le.mpr hk')).and
        (A.eventually_test_bot x H))⟩
  obtain ⟨H,J,hq,ht,ha,hc⟩ := (A.wing x).exists_seq_score Q hQ
  rw [A.extd_degree]
  exact ⟨H,J, fun n => (hq n).1, ht, fun n => (hq n).2.2,
    fun n => A.score_top h _ (hq n).2.1 _, ha, (A.wing x).tendsto_score hc⟩

end Atlas

namespace Wing
omit [Sites T]

open scoped NNReal

theorem lipschitz_score (W : Wing T V) (H : ℤ × T) (J : Finset T) :
    LipschitzWith ((J.card : ℝ≥0) + H.1.natAbs) (W.score H J) := by
  have h := (rankLen_lipschitz.comp ((W.row H).lipschitz_test J)).sub
    ((lipschitzWith_smul (H.1 : ℝ)).comp rankLen_lipschitz)
  have e : ‖(H.1 : ℝ)‖₊ = (H.1.natAbs : ℝ≥0) := by
    ext; simp
  rw [one_mul, mul_one, e] at h
  exact h

end Wing

namespace Atlas
variable (A : Atlas T X V)

theorem test_cover (x : X) (m : ℕ+) (H : ℤ × T) (J : Finset T) (Y : V.Cut) :
    len (((A.wing ((m : ℕ) • x)).row (twistPull m H)).test (pullSites m J) Y) =
      ∑ p : mu T m, len (((A.wing x).row (H + (0, (p : T)))).test J Y) := by
  classical
  unfold Row.test
  simp only [mem_pullSites]
  exact A.cover x m H (fun t => if t ∈ J then Y else ⊤)

private theorem exists_twistPull_deg (m : ℕ+) (d : ℤ) (K : ℤ × T) :
    ∃ H : ℤ × T, H.1 = d ∧
      (K.1 = (m : ℕ)^2 * d → K = twistPull m H) := by
  obtain ⟨y,e⟩ := Sites.div m K.2
  exact ⟨(d,y), rfl, fun h => Prod.ext h e.symm⟩

/-- Compare a pull-compatible monotone quantity by a lower-cover one. -/
private theorem cover_bound
    (m : ℕ+) {H K : ℤ × T} (hk : K.1 ≤ (m : ℕ)^2 * (H.1 - 1))
    (f g : ℤ × T → ℝ)
    (hf : ∀ L M : ℤ × T, L.1 < M.1 → f L ≤ f M)
    (hg : ∀ L M : ℤ × T, L.1 < M.1 → g L ≤ g M)
    (hc : ∀ L, g (twistPull m L) = ∑ p : mu T m, f (L + (0,(p : T)))) :
    g K ≤ (m : ℕ)^2 * f H := by
  obtain ⟨L,hL,e⟩ := exists_twistPull_deg m (H.1 - 1) K
  calc
    g K ≤ g (twistPull m L) := by
      rcases hk.lt_or_eq with h|h
      · exact hg _ _ (by simpa [twistPull,hL] using h)
      · exact le_of_eq (congrArg _ (e h))
    _ ≤ ∑ _p : mu T m, f H := by
      rw [hc]
      exact Finset.sum_le_sum fun _ _ => hf _ _ (by simp [hL])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_mu, nsmul_eq_mul, Nat.cast_pow]

theorem len_test_cover_le
    (x : X) (m : ℕ+) {H K : ℤ × T} (hk : K.1 ≤ (m : ℕ)^2 * (H.1 - 1))
    (J : Finset T) (Y : V.Cut) :
    len (((A.wing ((m : ℕ) • x)).row K).test (pullSites m J) Y) ≤
      (m : ℕ)^2 * len (((A.wing x).row H).test J Y) :=
  cover_bound m hk
    (fun H => len (((A.wing x).row H).test J Y))
    (fun K => len (((A.wing ((m : ℕ) • x)).row K).test (pullSites m J) Y))
    (fun _ _ h => Wing.len_test_le _ h _ _)
    (fun _ _ h => Wing.len_test_le _ h _ _)
    (fun L => A.test_cover x m L J Y)

theorem test_excess_cover_le
    (x : X) (m : ℕ+) {H K : ℤ × T} (hk : K.1 ≤ (m : ℕ)^2 * (H.1 - 1))
    (J : Finset T) (Y : V.Cut) :
    len (((A.wing ((m : ℕ) • x)).row K).test (pullSites m J) Y)
      - (A.wing ((m : ℕ) • x)).tau K Y ≤
      (m : ℕ)^2 * (len (((A.wing x).row H).test J Y) - (A.wing x).tau H Y) :=
  cover_bound m hk
    (fun H => len (((A.wing x).row H).test J Y) - (A.wing x).tau H Y)
    (fun K => len (((A.wing ((m : ℕ) • x)).row K).test (pullSites m J) Y)
      - (A.wing ((m : ℕ) • x)).tau K Y)
    (fun _ _ h => Wing.test_excess_le _ h _ _)
    (fun _ _ h => Wing.test_excess_le _ h _ _)
    (fun L => by rw [test_cover, tau_cover, Finset.sum_sub_distrib])

/-- At bounded degree rate there is a finite mask whose pullbacks
compute the full constant constraint up to the specified rank error. -/
theorem approx_test_excess
    (x : X) (Y : V.Cut) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J, ∀ (m : ℕ+) (K : ℤ × T), (K.1 : ℝ) ≤ (m : ℕ)^2 * r →
      len (((A.wing ((m : ℕ) • x)).row K).test (pullSites m J) Y)
        - (A.wing ((m : ℕ) • x)).tau K Y ≤ (m : ℕ)^2 * ε := by
  let H : ℤ × T := (⌈r⌉ + 1, 0)
  obtain ⟨J,hJ⟩ := ((((A.wing x).row H).tendsto_test Y).len.eventually
    (gt_mem_nhds (lt_add_of_pos_left _ hε))).exists
  refine ⟨J, ?_⟩
  intro m K hK
  have h : K.1 ≤ (m : ℕ)^2 * (H.1 - 1) := by
    have hr : r ≤ (H.1 : ℝ) - 1 := by simpa [H] using Int.le_ceil r
    exact_mod_cast hK.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  exact (A.test_excess_cover_le x m h J Y).trans
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hJ.le) (sq_nonneg _))

/-- Upper bound on corrected rank upstairs from a lower twist downstairs. -/
theorem tau_sub_cover_le
    (x : X) (m : ℕ+) {H K : ℤ × T} (hk : (m : ℕ)^2 * (H.1 + 1) ≤ K.1)
    (Y : V.Cut) :
    (A.wing ((m : ℕ) • x)).tau K Y - K.1 * len Y ≤
      (m : ℕ)^2 * ((A.wing x).tau H Y - H.1 * len Y) := by
  obtain ⟨L,hL,e⟩ := exists_twistPull_deg m (H.1 + 1) K
  calc
    _ ≤ (A.wing ((m : ℕ) • x)).tau (twistPull m L) Y - (twistPull m L).1 * len Y := by
      rcases hk.lt_or_eq with h|h
      · exact Wing.tau_sub_le _ (by simpa [twistPull,hL] using h) Y
      · rw [e h.symm]
    _ = ∑ p : mu T m, ((A.wing x).tau (L + (0,(p : T))) Y -
        (L + (0,(p : T))).1 * len Y) := by
      rw [tau_cover, Finset.sum_sub_distrib]
      simp only [Prod.fst_add, add_zero, Finset.sum_const, Finset.card_univ, card_mu,
        nsmul_eq_mul, twistPull, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow,
        mul_assoc]
    _ ≤ ∑ _p : mu T m, ((A.wing x).tau H Y - H.1 * len Y) :=
      Finset.sum_le_sum fun _ _ => Wing.tau_sub_le _ (by simp [hL]) Y
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_mu, nsmul_eq_mul, Nat.cast_pow]

end Atlas
end OAI.NumberTheory.BSD.C11.D
