module

public import OAI.NumberTheory.BSD.C07.Trial.Probability
public import OAI.NumberTheory.BSD.C07.Trial.Prob.Average

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof.SyncProof

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

open scoped Quaternion

section Dial

/-- Width square roots n + 1. -/
def d (l : ℚ) (n : ℕ) : Dial :=
  ⟨n+1, n+1, l, by positivity, by positivity⟩

lemma rat_d (l : ℚ) (n : ℕ) : (d l n).Rational := ⟨l, rfl⟩

/-- Threshold with displacement c. -/
def depth (c : ℝ) (n : ℕ) := ((n : ℝ)+1)+c

lemma tends_depth (c : ℝ) : Tendsto (depth c) atTop atTop := by
  exact tendsto_atTop_add_const_right _ c (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

lemma grows : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma eventual_good_d {B : Box} {l : ℚ} (hl : B.band.upper ≤ l) (c : ℝ) :
    ∀ᶠ n in atTop, (d l n).Good B (depth c n) := by
  have qd {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop,
      10^6 * (depth c n + B.band.upper * B.h) < r * ((n:ℝ) + 1)^2 := by
    filter_upwards [grows.eventually (eventually_ge_atTop (c + B.band.upper * B.h)),
      grows.eventually (eventually_gt_atTop (2 * 10^6 / r))] with n h₁ h₂
    have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ hr).mp h₂) (by positivity : 0 < (n:ℝ)+1)
    unfold depth
    linarith only [h₁, h]
  filter_upwards [(tends_depth c).eventually (eventually_gt_atTop 0),
    qd B.band.lower_pos, qd one_pos] with n h hv hh
  refine ⟨h, hl, ?_, ?_⟩
  · simpa [Dial.a_eq, d] using hv
  · simpa [Dial.c_eq, d] using hh

lemma exists_deep (B : Box) :
    ∃ a : Dial, ∃ e, a.Rational ∧ a.Good B e ∧ a.ell * B.h < e := by
  obtain ⟨l, hl⟩ := exists_rat_gt B.band.upper
  obtain ⟨n, h, h'⟩ := ((eventual_good_d hl.le 0).and
    ((tends_depth 0).eventually (eventually_gt_atTop ((l : ℝ) * B.h)))).exists
  exact ⟨_, _, rat_d _ _, h, h'⟩

def offset (t : ℝ) : ℝ :=
  (2 + 4*(δ : ℝ) + (δ : ℝ)^2) * (1 + Real.exp t) / (64 * Real.exp t)

def gain (t : ℝ) : ℝ :=
  2 * (δ : ℝ)^2 * Real.sqrt (Real.exp t) / (64 * Real.exp t)

def signal (q : Fin 4) (σ : Bool) (t : ℝ) (γ : ℍ) :=
  offset t + sign σ * gain t * ⟪qb q, γ⟫

lemma rate_limit (l : ℚ) (c t u : ℝ) (q : Fin 4) (σ : Bool) (γ : ℍ) :
    Tendsto (fun n : ℕ ↦ ((n:ℝ)+1) * (d l n).rate (depth c n) (q, σ) t u γ) atTop
      (𝓝 (signal q σ t γ)) := by
  have k : Tendsto (fun n : ℕ ↦ 1 + (c - l * u) / ((n:ℝ)+1)) atTop (𝓝 1) := by
    simpa only [add_zero] using (grows.const_div_atTop (c - l * u)).const_add 1
  rw [← one_mul (signal ..)]
  refine (k.mul tendsto_const_nhds).congr' ?_
  filter_upwards [(tends_depth c).eventually (eventually_ge_atTop (l * u))] with n hn
  simp only [signal, offset, gain, Dial.rate, Dial.A, Dial.b, Dial.D, Dial.a_eq, Dial.c_eq, d,
    max_eq_left (sub_nonneg.mpr hn)]
  unfold depth
  push_cast
  field_simp
  ring

end Dial

section Events

universe u
variable {α : Type u}

/-- Available events for simultaneous increasing tests; `ae` can encode multiple laws. -/
structure System (α : Type u) where
  has : Set α → Prop
  ae : Filter α
  congr {s t} : has s → s =ᶠ[ae] t → has t
  union {ι : Type} [Countable ι] {s : ι → Set α} : (∀ i, has (s i)) → has (⋃ i, s i)
  inter {ι : Type} [Countable ι] {s : ι → Set α} : (∀ i, has (s i)) → has (⋂ i, s i)

namespace System

variable (P : System α)

lemma empty : P.has ∅ := by
  simpa using P.union (s := fun _ : Empty ↦ ∅) Empty.elim

lemma univ : P.has univ := by
  simpa using P.inter (s := fun _ : Empty ↦ ∅) Empty.elim

/-- Reversible tests. -/
abbrev space : MeasurableSpace α where
  MeasurableSet' s := P.has s ∧ P.has sᶜ
  measurableSet_empty := ⟨P.empty, by simpa using P.univ⟩
  measurableSet_compl _ h := ⟨h.2, by simpa using h.1⟩
  measurableSet_iUnion _ h := ⟨P.union fun i ↦ (h i).1,
    by rw [compl_iUnion]; exact P.inter fun i ↦ (h i).2⟩

lemma cap {s t} (hs : P.has s) (ht : P.has t) : P.has (s ∩ t) := by
  rw [inter_eq_iInter]; exact P.inter (Bool.rec ht hs)

/-- Variable testable for high values. -/
def Low (f : α → ℝ) : Prop := ∀ a, P.has {x | a < f x}

lemma low {f : α → ℝ} (hf : Measurable[P.space] f) : P.Low f :=
  fun a ↦ (hf (measurableSet_Ioi (a := a))).1

lemma const (c : ℝ) : P.Low (fun _ ↦ c) := P.low measurable_const

lemma of_event {s} (hs : P.has s) : P.Low (s.indicator 1) := by
  intro a
  rcases lt_or_ge a 0 with h | h
  · convert P.univ using 1
    exact eq_univ_of_forall (fun x ↦ h.trans_le (indicator_nonneg (fun _ _ ↦ zero_le_one) x))
  rcases lt_or_ge a 1 with h' | h'
  · have : {x | a < s.indicator 1 x} = s := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx, h.not_gt, h']
    exact this.symm ▸ hs
  · convert P.empty using 1
    ext x; by_cases hx : x ∈ s <;> simp [hx, h, h']

variable {P} {f g : α → ℝ}

lemma Low.add (hf : P.Low f) (hg : P.Low g) : P.Low (fun x ↦ f x + g x) := by
  intro a
  have : {x | a < f x + g x} = ⋃ q : ℚ, {x | q < f x} ∩ {x | a - q < g x} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn ((sub_lt_iff_lt_add).mpr h)
      exact ⟨q, h₂, sub_lt_comm.mp h₁⟩
    · rintro ⟨q, h₁, h₂⟩
      exact sub_lt_iff_lt_add.mp ((sub_lt_comm.mp h₂).trans h₁)
  rw [this]
  exact P.union fun _ ↦ P.cap (hf _) (hg _)

lemma Low.mul (hf : P.Low f) {r : ℝ} (hr : 0 ≤ r) : P.Low (fun x ↦ r * f x) := by
  rcases hr.eq_or_lt with rfl | h
  · simp_rw [zero_mul]
    exact P.const _
  · intro a
    simp_rw [← div_lt_iff₀' h]
    exact hf _

lemma low_sum {F : ℕ → α → ℝ} (h : ∀ n, P.Low (F n)) (m : ℕ) :
    P.Low (fun x ↦ ∑ n ∈ Finset.range m, F n x) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact P.const _
  | succ _ ih => simp only [Finset.sum_range_succ]; exact ih.add (h _)

lemma Low.meas (hf : P.Low f) (hn : P.Low (fun x ↦ -f x)) :
    Measurable[P.space] f := by
  refine measurable_of_Ioi fun a ↦ ⟨hf a, ?_⟩
  have : (f ⁻¹' Ioi a)ᶜ = ⋂ q : {q : ℚ // (q : ℝ) < -a}, {x | q.val < -f x} := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_Ioi, mem_iInter, mem_ofPred_eq]
    constructor
    · exact fun h q ↦ q.2.trans_le (neg_le_neg (le_of_not_gt h))
    · intro h h'
      obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (neg_lt_neg h')
      exact h₁.asymm (h ⟨q, h₂⟩)
  rw [this]
  exact P.inter fun _ ↦ hn _

/-- Limits known on a common full set (for both systems). -/
lemma low_limit {F : ℕ → α → ℝ} (h : ∀ᶠ n in atTop, P.Low (F n))
    (ht : ∀ᶠ x in P.ae, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    P.Low f := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  intro a
  have he : P.has (⋃ q : {q : ℚ // a < q}, ⋃ m, ⋂ n : Ici (max m k), {x | q.val < F n x}) :=
    P.union fun _ ↦ P.union fun _ ↦ P.inter fun n ↦ hk _ ((le_max_right _ _).trans n.2) _
  refine P.congr he ?_
  filter_upwards [ht] with x hx
  apply propext
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨q, m, h⟩
    exact q.2.trans_le (ge_of_tendsto hx ((eventually_ge_atTop (max m k)).mono
      fun n hn ↦ (h ⟨n, hn⟩).le))
  · intro h
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hx.eventually (lt_mem_nhds h₂))
    exact ⟨⟨q, h₁⟩, m, fun n ↦ hm _ ((le_max_left _ _).trans n.2)⟩

/-- Strict superlevels of rates at both signs determine Borel phase tests. -/
lemma phase_meas {t : α → ℝ} {γ : α → ℍ} (ht : Measurable[P.space] t)
    (hs : ∀ q σ, P.Low (fun x ↦ signal q σ (t x) (γ x))) :
    Measurable[P.space] (fun x ↦ (t x, γ x)) := by
  let := P.space
  have off : Measurable (fun x ↦ offset (t x)) := by unfold offset; fun_prop
  have gn : Measurable (fun x ↦ gain (t x)) := by unfold gain; fun_prop
  have gn0 (r) : gain r ≠ 0 := by have := δ_pos; unfold gain; positivity
  have coord (q) : Measurable (fun x ↦ ⟪qb q, γ x⟫) := by
    have lo (σ) := (P.low off.neg).add (hs q σ)
    simp only [Pi.neg_apply, signal, neg_add_cancel_left] at lo
    have mg : Measurable (fun x ↦ gain (t x) * ⟪qb q, γ x⟫) :=
      Low.meas (by simpa only [sign_true, one_mul] using lo true)
        (by simpa only [sign_false, one_mul, neg_mul] using lo false)
    convert mg.div gn using 1
    exact funext fun x ↦ (mul_div_cancel_left₀ _ (gn0 _)).symm
  refine ht.prodMk ?_
  have eq : (fun x ↦ ∑ q, ⟪qb q, γ x⟫ • qb q) = γ := funext fun x ↦ qb.sum_repr' _
  rw [← eq]
  exact Finset.measurable_fun_sum _ fun _ _ ↦ (coord _).smul measurable_const

end System
end Events

open HeckeWeil.AR Sum

variable {B B' : Box} {L L' : Type*} [RankLat L] [RankLat L']
variable {C : Ctx B L} {C' : Ctx B' L'} {O : Reading C} {O' : Reading C'}
variable {R : L → L' → Prop} {exc sh aux} (H : O.Sync O' R exc sh aux)

include H in
lemma sup_sync {ι : Type} {x : ι → L} {x' : ι → L'} (h : ∀ i, R (x i) (x' i)) :
    R (⨆ i, x i) (⨆ i, x' i) := by
  classical
  refine H.closed.mem_of_tendsto ((tendsto_finset_sup _).prodMk_nhds (tendsto_finset_sup _))
    (.of_forall fun s ↦ ?_)
  change R (s.sup x) (s.sup x')
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using H.bot
  | @insert i _ _ ih => simpa only [Finset.sup_insert] using H.sup (h i) ih

include H in
lemma inf_sync {ι : Type} {x : ι → L} {x' : ι → L'} (h : ∀ i, R (x i) (x' i)) :
    R (⨅ i, x i) (⨅ i, x' i) := by
  classical
  refine H.closed.mem_of_tendsto ((tendsto_finset_inf _).prodMk_nhds (tendsto_finset_inf _))
    (.of_forall fun s ↦ ?_)
  change R (s.inf x) (s.inf x')
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using H.top
  | @insert i _ _ ih => simpa only [Finset.inf_insert] using H.inf (h i) ih

/-- System of events simultaneously realized by related cuts. -/
def joint : System (O.D.Ω ⊕ O'.D.Ω) where
  has s := ∃ x x', O.D.Represents x (inl ⁻¹' s) ∧ O'.D.Represents x' (inr ⁻¹' s) ∧ R x x'
  ae := (ae O.D.mass).map inl ⊔ (ae O'.D.mass).map inr
  congr := by
    rintro _ _ ⟨_, _, hx, hx', hr⟩ he
    obtain ⟨hl, hr'⟩ := eventually_sup.mp he
    exact ⟨_, _, hx.congr hl, hx'.congr hr', hr⟩
  union h := by
    choose x x' hx hx' hr using h
    simp_rw [preimage_iUnion]
    exact ⟨_, _, Stone.Represents.iSup hx O.closed, Stone.Represents.iSup hx' O'.closed,
      sup_sync H hr⟩
  inter h := by
    choose x x' hx hx' hr using h
    simp_rw [preimage_iInter]
    exact ⟨_, _, Stone.Represents.iInf hx O.closed, Stone.Represents.iInf hx' O'.closed,
      inf_sync H hr⟩

lemma meas_t : Measurable[(joint H).space] (Sum.elim O.t O'.t) := by
  refine measurable_of_Ioi fun a ↦ ⟨H.freq a _ (.inr rfl), ?_⟩
  rw [← preimage_compl, compl_Ioi]
  exact H.freq a _ (.inl rfl)

/-- A related pair of hits gives a low-observable on the disjoint union. -/
lemma low_I (i j) (e e') (h : (C.dial i).Good B e) (h' : (C'.dial j).Good B' e')
    (k) (hr : R (C.hit i e k) (C'.hit j e' k)) :
    (joint H).Low (Sum.elim (O.I i e k) (O'.I j e' k)) := by
  let s := {z | Sum.elim (O.D.truth (C.hit i e k)) (O'.D.truth (C'.hit j e' k)) z}
  have hs : (joint H).has s :=
    ⟨_, _, O.D.represents_truth (O.hit_mem h k), O'.D.represents_truth (O'.hit_mem h' k), hr⟩
  have : Sum.elim (O.I i e k) (O'.I j e' k) = s.indicator 1 := by
    funext z
    cases z with
    | inl => exact indicator_comp_right (s := s) (g := 1) inl
    | inr => exact indicator_comp_right (s := s) (g := 1) inr
  rw [this]
  exact (joint H).of_event hs

/-- Take empirical limits with matched dials. -/
lemma low_rate {a : Dial} (ha : a.Rational) (no_exc : ∀ m, index a ha m ∉ exc)
    {e e' : ℝ} (he : e' = e + sh a.ell)
    (h : a.Good B e) (h' : a.Good B' e') (haux : a.Good aux e) (k : Sig) :
    (joint H).Low (Sum.elim
      (fun p ↦ a.rate e k (O.t p) (O.u p) (O.γ p))
      (fun p ↦ a.rate e' k (O'.t p) (O'.u p) (O'.γ p))) := by
  let trial m := Sum.elim (O.I (C.batch (index a ha m)) e k)
    (O'.I (C'.batch (index a ha m)) e' k)
  have ht (m) : (joint H).Low (trial m) := by
    refine low_I H _ _ _ _ ?_ ?_ k (H.hit _ (no_exc m) _ _ he h h' haux k)
    · rw [O.ok.dial_index]; exact h
    · rw [O'.ok.dial_index]; exact h'
  obtain ⟨φ, _, hl, hr⟩ := joint_subseq (O.rates ha h k) (O'.rates ha h' k)
  exact System.low_limit (.of_forall fun n ↦ (System.low_sum ht (φ n)).mul
    (by positivity : 0 ≤ (φ n:ℝ)⁻¹)) (eventually_sup.mpr ⟨hl, hr⟩)

include H in
lemma avoid (l : ℚ) :
    ∀ᶠ n in atTop, ∀ m, index (d l n) (rat_d l n) m ∉ exc := by
  let bad := (fun p : Index ↦ p.1.1) '' exc
  have hi : Function.Injective (d l) := fun _ _ eq ↦ by
    simpa [d] using congrArg Dial.r eq
  rw [← Nat.cofinite_eq_atTop]
  have hf : bad.Finite := H.finite.image _
  filter_upwards [hi.tendsto_cofinite hf.compl_mem_cofinite] with n hn
  exact fun _ hp ↦ hn ⟨_, hp, rfl⟩

lemma meas_phase : Measurable[(joint H).space] (Sum.elim O.phase O'.phase) := by
  have pair : Sum.elim O.phase O'.phase =
      fun p ↦ (Sum.elim O.t O'.t p, Sum.elim O.γ O'.γ p) :=
    funext fun p ↦ by cases p <;> rfl
  rw [pair]
  refine System.phase_meas (meas_t H) ?_
  obtain ⟨l, hl⟩ := exists_rat_gt (max (max B.band.upper B'.band.upper) aux.band.upper)
  obtain ⟨⟨h, h'⟩, ha⟩ := (max_le_iff.trans (and_congr_left' max_le_iff)).mp hl.le
  intro q σ
  let F n := Sum.elim
    (fun p ↦ (d l n).rate (depth 0 n) (q, σ) (O.t p) (O.u p) (O.γ p))
    (fun p ↦ (d l n).rate (depth (sh l) n) (q, σ) (O'.t p) (O'.u p) (O'.γ p))
  refine System.low_limit (F := fun n p ↦ ((n:ℝ)+1) * F n p) ?_ ?_
  · filter_upwards [avoid H l, eventual_good_d h 0, eventual_good_d h' (sh l),
      eventual_good_d ha 0] with n hn hb hb' haux
    exact (low_rate H _ hn (by simp [depth, d]) hb hb' haux (q, σ)).mul (by positivity)
  · exact .of_forall fun p ↦ by cases p <;> exact rate_limit ..

include H in
lemma realized {s} (hs : MeasurableSet s) :
    ∃ x x', O.D.Represents x (O.phase ⁻¹' s) ∧ O'.D.Represents x' (O'.phase ⁻¹' s) ∧ R x x' :=
  (meas_phase H hs).1

include H in
lemma sync {s} (hs : MeasurableSet s) : R (O.mask s) (O'.mask s) := by
  obtain ⟨x, y, hx, hy, r⟩ := realized H hs
  rw [Reading.mask, Reading.mask, hx.cut_eq, hy.cut_eq]
  exact r

/-- Accessibility by syncing with oneself, given both directions of the frequency test. -/
lemma observable (ht : ∀ a s, s = Iic a ∨ s = Ioi a → O.D.Accessible (O.t ⁻¹' s)) :
    O.D.Observable O.phase := by
  have h : O.Sync O (fun _ _ ↦ True) ∅ 0 B :=
    { closed := isClosed_univ
      bot := trivial
      top := trivial
      inf := fun _ _ ↦ trivial
      sup := fun _ _ ↦ trivial
      freq := fun a s hs ↦ by
        obtain ⟨x, hx⟩ := ht a s hs
        exact ⟨x, x, hx, hx, trivial⟩
      finite := finite_empty
      hit := by intros; trivial }
  refine ⟨O.measurable_phase, fun s hs ↦ ?_⟩
  obtain ⟨_, _, hx, _⟩ := realized h hs
  exact hx.accessible

end OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof.SyncProof
