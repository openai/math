module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Tail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Call
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete

/-!
# Relaxed degrees in rank ultralimits
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
open SharedCat _root_.CategoryTheory CategoryTheory Limits Filter Topology

variable {I : Type u}

/-- Tight slope family: tails outside a fixed interval go to zero in first
moment (in call/put terms). We permit scaling of length and degree by the
same weight. -/
def SlopeTight {L : I → Type u} [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, MetricSpace (L i)] [∀ i, LengthLattice (L i)]
    (u : Ultrafilter I) (w : I → ℝ) (d : ∀ i, Degree (L i)) : Prop :=
  ∃ a b : ℝ,
    Tendsto (fun i => w i * (d i).put a) u (𝓝 0) ∧
    Tendsto (fun i => w i * (d i).call b) u (𝓝 0)

section

variable {L : I → Type u} [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
    [∀ i, MetricSpace (L i)] [∀ i, LengthLattice (L i)]

/-- Uniformly integrable slopes: tails of first moments have arbitrarily
small (ultra)limit, allowing scaling. In call-put terms. -/
structure SlopeUI (u : Ultrafilter I) (w : I → ℝ) (d : ∀ i, Degree (L i)) : Prop where
  put : Tail u (fun i a => w i * (d i).put a)
  call : Tail u (fun i a => w i * (d i).call a)

lemma SlopeTight.ui {u w} {d : ∀ i, Degree (L i)} (h : SlopeTight u w d) : SlopeUI u w d := by
  obtain ⟨a, b, ha, hb⟩ := h
  exact ⟨.of_zero a ha, .of_zero b hb⟩

end

variable {C : I → Type u} [∀ i, SmallCategory (C i)] [∀ i, Abelian (C i)]
    [∀ i, Length (C i)] {U : Ultra C}
    (w : I → ℝ) (X : U.UL) (d : ∀ i, Degree (Subobject (X.rep i)))

/-- The degree is the relaxation. In addition to relaxation itself we include
that endpoint degrees do not increase in the relaxation (no endpoint loss). -/
structure Relaxed (D : Degree (Subobject X)) : Prop where
  scaled : U.ScaledBy w
  le (S) {f : I → ℝ} {r : ℝ} :
    Tendsto f U.u (𝓝 r) →
    (∀ᶠ i in U.u, (d i).Rat (S i) ∧ f i ≤ w i * (d i).val (S i)) →
    ↑r ≤ D (U.cut X S)
  recover {s} : D.Rat s → ∃ S,
    U.cut X S = s ∧ (∀ᶠ i in U.u, (d i).Rat (S i)) ∧
    Tendsto (fun i => w i * (d i).val (S i)) U.u (𝓝 (D.val s))
  tendsto_top : Tendsto (fun i => w i * (d i).val ⊤) U.u (𝓝 (D.val ⊤))

lemma Relaxed.unique {w X d} {D E : Degree (Subobject X)}
    (h : Relaxed (U := U) w X d D) (k : Relaxed w X d E) : D = E := by
  ext s
  suffices ∀ {D E}, Relaxed w X d D → Relaxed w X d E → D s ≤ E s from
    (this h k).antisymm (this k h)
  intro D E h k
  by_cases hs : D s = ⊥
  · rw [hs]
    exact bot_le
  have hr : D.Rat s := hs
  obtain ⟨S, rfl, hS, ht⟩ := h.recover hr
  rw [← hr.coe]
  exact k.le S ht (hS.mono fun _ hi => ⟨hi, le_rfl⟩)

namespace Relaxed

/-- Upper asymptotic bound. -/
def Below (u : Ultrafilter I) (f : I → ℝ) (x : WithBot ℝ) : Prop :=
  ∀ a : ℝ, x < a → ∀ᶠ i in u, f i < a

section

variable {u : Ultrafilter I} {f g : I → ℝ} {x y : WithBot ℝ} {r : ℝ}

lemma Below.of_le (h : ∀ a : ℝ, (∀ᶠ i in u, a ≤ f i) → ↑a ≤ x) : Below u f x := by
  intro a ha
  simp only [← not_le, Ultrafilter.eventually_not]
  exact fun h' => ha.not_ge (h _ h')

lemma Below.le (h : Below u f x) (hr : Tendsto g u (𝓝 r)) (hg : g ≤ᶠ[u] f) :
    ↑r ≤ x := by
  by_contra! hn
  obtain ⟨a, ha, h'⟩ := exists_between hn
  cases a
  · exact not_lt_bot ha
  obtain ⟨i, hg, hf, hi⟩ := (hg.and ((h _ ha).and
    (hr.eventually (le_mem_nhds (WithBot.coe_lt_coe.mp h'))))).exists
  exact hf.not_ge (hi.trans hg)

private lemma split (h : x + y < ↑r) : ∃ a b : ℝ, x < a ∧ y < b ∧ a+b=r := by
  cases x <;> cases y
  · exact ⟨r, 0, by simp⟩
  · rename_i y
    exact ⟨_, y+1, WithBot.bot_lt_coe _, WithBot.coe_lt_coe.mpr (lt_add_one _),
      sub_add_cancel _ _⟩
  · rename_i x
    exact ⟨x+1, _, WithBot.coe_lt_coe.mpr (lt_add_one _), WithBot.bot_lt_coe _,
      add_sub_cancel _ _⟩
  rename_i x y
  rw [← WithBot.coe_add, WithBot.coe_lt_coe] at h
  exact ⟨(r+x-y)/2, (r+y-x)/2, WithBot.coe_lt_coe.mpr (by linarith),
    WithBot.coe_lt_coe.mpr (by linarith), by ring⟩

lemma Below.add (h : Below u f x) (k : Below u g y) :
    Below u (fun i => f i + g i) (x+y) := by
  intro a ha
  obtain ⟨b, c, hb, hc, rfl⟩ := split ha
  filter_upwards [h b hb, k c hc] with i hi hi'
  exact add_lt_add hi hi'

end

lemma below {w X d} {D : Degree (Subobject X)}
    (h : Relaxed (U := U) w X d D) {S}
    (hS : ∀ᶠ i in U.u, (d i).Rat (S i)) :
    Below U.u (fun i => w i * (d i).val (S i)) (D (U.cut X S)) :=
  .of_le fun _ ha => h.le S tendsto_const_nhds (hS.and ha)

end Relaxed

/-! ### Existence -/

namespace RelaxImpl

private def good (s : Subobject X) (a : ℝ) : Prop :=
  ∃ S, U.cut X S = s ∧ ∀ᶠ i in U.u, (d i).Rat (S i) ∧ a ≤ w i * (d i).val (S i)

private structure Spec (c : Subobject X → WithBot ℝ) : Prop where
  scaled : U.ScaledBy w
  upper {s a} : good w X d s a → ↑a ≤ c s
  lower {s} {a : ℝ} : ↑a < c s → good w X d s a
  bounded : ∃ b : ℝ, ∀ s, c s ≤ b

variable {w X d}

private lemma exists_spec (hw : U.ScaledBy w) (ht : SlopeUI U.u w d) :
    ∃ c, Spec w X d c := by
  obtain ⟨b, hb⟩ := ht.call _ zero_lt_one
  let r := 1 + |b| * len X
  have h {s a} (ha : good w X d s a) : a ≤ r := by
    obtain ⟨S, _, hS⟩ := ha
    apply ge_of_tendsto (tendsto_const_nhds.add ((hw.tendsto_len X).const_mul |b|))
    filter_upwards [hS, hw, hb] with i hi wi hb
    have e : b * size (S i) ≤ |b| * len (X.rep i) :=
      mul_le_mul (le_abs_self _) (size_le_len _) (size_nonneg _) (abs_nonneg _)
    exact hi.2.trans (by
      have k := (d i).le_call hi.1 b
      linarith only [hb, mul_le_mul_of_nonneg_left k wi.1, mul_le_mul_of_nonneg_left e wi.1])
  let v (s) : Set (WithBot ℝ) := {t | ∃ a, good w X d s a ∧ ↑a = t}
  have hv (s) : ↑r ∈ upperBounds (v s) := by
    rintro _ ⟨_, ha, rfl⟩
    exact WithBot.coe_le_coe.mpr (h ha)
  refine ⟨fun s => sSup (v s), hw, fun {s a} ha => le_csSup ⟨_, hv s⟩ ⟨_, ha, rfl⟩,
    ?_, r, fun s => csSup_le' (hv s)⟩
  intro s a ha
  obtain ⟨_, ⟨a', ⟨S, e, hS⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup' ha
  exact ⟨S, e, hS.mono fun _ hi => ⟨hi.1, (WithBot.coe_lt_coe.mp hlt).le.trans hi.2⟩⟩

variable {c : Subobject X → WithBot ℝ}

private lemma Spec.below (h : Spec w X d c) {S} (hS : ∀ᶠ i in U.u, (d i).Rat (S i)) :
    Relaxed.Below U.u (fun i => w i * (d i).val (S i)) (c (U.cut X S)) :=
  .of_le fun _ ha => h.upper ⟨S, rfl, hS.and ha⟩

variable [CountablyIncomplete U.u]

/-- Recovery and closedness together: near-superlevel inputs suffice
to build a representative with limiting degree at least the threshold. -/
private lemma Spec.diagonal (h : Spec w X d c) {s} {a : ℝ}
    (ha : ∃ᶠ s' in 𝓝 s, ↑a ≤ c s') :
    ↑a ≤ c s ∧
    ∃ S, U.cut X S = s ∧
      (∀ᶠ i in U.u, (d i).Rat (S i)) ∧
      (∀ r < a, ∀ᶠ i in U.u, r < w i * (d i).val (S i)) := by
  obtain ⟨T, eT⟩ := U.cut_surjective X s
  obtain ⟨δ, hanti, hpos, hδ⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  let p (n : ℕ) (i : I) (S) :=
    (d i).Rat S ∧ w i * dist S (T i) ≤ δ n ∧ a - δ n ≤ w i * (d i).val S
  have hp (n) : ∀ᶠ i in U.u, ∃ S, ∀ m ≤ n, p m i S := by
    obtain ⟨t, ht, hd⟩ := (ha.and_eventually (Metric.ball_mem_nhds s (hpos n).1)).exists
    obtain ⟨S, rfl, hS⟩ := h.lower
      ((WithBot.coe_lt_coe.mpr (sub_lt_self a (hpos n).1)).trans_le ht)
    have kl := h.scaled.tendsto_dist X S T
    rw [eT] at kl
    filter_upwards [hS, kl.eventually (ge_mem_nhds hd)] with i hi kd
    exact ⟨S i, fun _ hm => ⟨hi.1, kd.trans (hanti.antitone hm),
      (sub_le_sub_left (hanti.antitone hm) _).trans hi.2⟩⟩
  obtain ⟨S, hS⟩ := CountablyIncomplete.realize U.u p hp
  have eS : U.cut X S = s := by
    rw [← dist_le_zero, ← eT]
    exact ge_of_tendsto hδ (.of_forall fun n =>
      le_of_tendsto (h.scaled.tendsto_dist X S T) ((hS n).mono fun _ hi => hi.2.1))
  have k (r : ℝ) (hr : r < a) : ∀ᶠ i in U.u, r < w i * (d i).val (S i) := by
    obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds (sub_pos.mpr hr))).exists
    exact (hS n).mono fun _ hi => lt_of_lt_of_le (by linarith only [hn]) hi.2.2
  have rat := (hS 0).mono fun _ hi => hi.1
  refine ⟨?_, S, eS, rat, k⟩
  by_contra! lt
  obtain ⟨r, hlt, hr⟩ := exists_between lt
  cases r
  · exact not_lt_bot hlt
  exact hlt.not_ge (h.upper ⟨S, eS, rat.and ((k _ (WithBot.coe_lt_coe.mp hr)).mono fun _ => le_of_lt)⟩)

private lemma Spec.recover (h : Spec w X d c) {s} {a : ℝ} (ha : ↑a = c s) :
    ∃ S, U.cut X S = s ∧
      (∀ᶠ i in U.u, (d i).Rat (S i)) ∧
      Tendsto (fun i => w i * (d i).val (S i)) U.u (𝓝 a) := by
  obtain ⟨_, S, rfl, rat, k⟩ := h.diagonal (s := s) (a := a)
    (fun he => he.self_of_nhds ha.le)
  exact ⟨S, rfl, rat, tendsto_order.mpr ⟨k, fun r hr =>
    h.below rat r (ha ▸ WithBot.coe_lt_coe.mpr hr)⟩⟩

private lemma Spec.super (h : Spec w X d c) (s t) :
    c s + c t ≤ c (s ⊓ t) + c (s ⊔ t) := by
  cases hs : c s
  · simp
  cases ht : c t
  · simp
  obtain ⟨S, rfl, hS, dS⟩ := h.recover hs.symm
  obtain ⟨T, rfl, hT, dT⟩ := h.recover ht.symm
  rw [← WithBot.coe_add, ← U.cut_inf, ← U.cut_sup]
  refine ((h.below ?_).add (h.below ?_)).le (dS.add dT) ?_
  · filter_upwards [hS, hT] with i hs ht using hs.inf ht
  · filter_upwards [hS, hT] with i hs ht using hs.sup ht
  filter_upwards [hS, hT, h.scaled] with i hs ht wi
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (Degree.val_super hs ht) wi.1

private lemma Spec.bot (h : Spec w X d c) (ht : SlopeUI U.u w d) :
    c ⊥ = 0 := by
  have hz : ↑(0:ℝ) ≤ c ⊥ :=
    h.upper ⟨fun _ => ⊥, U.cut_bot _, .of_forall (by simp)⟩
  refine le_antisymm ?_ hz
  cases e : c ⊥
  · exact bot_le
  rename_i a
  obtain ⟨S, hS, rat, k⟩ := h.recover e.symm
  have hs := h.scaled.tendsto_size X S
  rw [hS, size_bot] at hs
  refine WithBot.coe_le_coe.mpr (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
  obtain ⟨b, hb⟩ := ht.call _ hε
  have ha := k.sub (hs.const_mul b)
  rw [mul_zero, sub_zero] at ha
  apply le_of_tendsto ha
  filter_upwards [rat, h.scaled, hb] with i hi wi hb
  linarith only [hb, mul_le_mul_of_nonneg_left (Degree.le_call hi b) wi.1]

private lemma Spec.top (h : Spec w X d c) (ht : SlopeUI U.u w d) :
    ∃ a : ℝ, c ⊤ = ↑a ∧ Tendsto (fun i => w i * (d i).val ⊤) U.u (𝓝 a) := by
  have upper := h.below (S := fun _ => ⊤) (.of_forall fun i => (d i).rat_top)
  rw [U.cut_top] at upper
  have hs := h.scaled.tendsto_size X (fun _ => ⊤)
  rw [U.cut_top] at hs
  cases e : c ⊤
  · obtain ⟨b, hb⟩ := ht.put _ zero_lt_one
    have kl := upper.le ((hs.const_mul b).sub_const 1) (by
      filter_upwards [h.scaled, hb] with i hi hb
      unfold Degree.put at hb
      linarith only [hb, mul_nonneg hi.1 ((d i).call_nonneg b)])
    rw [e] at kl
    exact ((WithBot.bot_lt_coe _).not_ge kl).elim
  rename_i a
  obtain ⟨S, eS, rat, k⟩ := h.recover e.symm
  have hs' := h.scaled.tendsto_size X S
  rw [eS] at hs'
  refine ⟨a, rfl, tendsto_order.mpr ⟨fun r hr => ?_,
    fun r hr => upper r (by rw [e]; exact WithBot.coe_lt_coe.mpr hr)⟩⟩
  obtain ⟨r', hrr', hr'⟩ := exists_between hr
  obtain ⟨b, hb⟩ := ht.put _ (sub_pos.mpr hrr')
  have low := k.add ((hs.sub hs').const_mul b)
  rw [sub_self, mul_zero, add_zero] at low
  filter_upwards [low.eventually (lt_mem_nhds hr'), rat, h.scaled, hb] with i hi hir wi hb
  unfold Degree.put at hb
  linarith only [hb, hi, mul_le_mul_of_nonneg_left (Degree.le_call hir b) wi.1]

end RelaxImpl

open RelaxImpl in
lemma exists_relaxed [CountablyIncomplete U.u]
    (hw : U.ScaledBy w) (ht : SlopeUI U.u w d) :
    ∃ D, Relaxed w X d D := by
  obtain ⟨c, h⟩ := exists_spec hw ht
  obtain ⟨a, ha, htop⟩ := h.top ht
  let D : Degree (Subobject X) := {
    toFun := c
    bot := h.bot ht
    top := ha ▸ WithBot.coe_ne_bot
    bounded := h.bounded
    supermodular := h.super
    closed _ := isClosed_iff_frequently.mpr fun _ hs => (h.diagonal hs).1 }
  refine ⟨D, hw, fun _ _ _ hf he => ?_, fun hs => h.recover hs.coe, ?_⟩
  · exact (h.below (he.mono fun _ hi => hi.1)).le hf (he.mono fun _ hi => hi.2)
  · rw [show D.val ⊤ = a from WithBot.coe_eq_coe.mp (D.rat_top.coe.trans ha)]
    exact htop

namespace Relaxed

variable {w X d} {D : Degree (Subobject X)}
    (h : Relaxed w X d D)
include h

private lemma call_above {a b : ℝ} (hb : b < D.call a) :
    ∀ᶠ i in U.u, b < w i * (d i).call a := by
  obtain ⟨s, hs, k⟩ : ∃ s, D.Rat s ∧ b < D.val s - a * size s := by
    by_contra! k
    exact hb.not_ge (Degree.call_le k)
  obtain ⟨T, rfl, hr, ht⟩ := h.recover hs
  have hc := ht.sub ((h.scaled.tendsto_size X T).const_mul a)
  filter_upwards [hc.eventually (lt_mem_nhds k), h.scaled, hr] with i hi wi ri
  linarith only [hi, mul_le_mul_of_nonneg_left (Degree.le_call ri a) wi.1]

lemma wins {a : ℝ} {S} (hw : ∀ᶠ i in U.u, (d i).Wins a (S i)) :
    D.Wins a (U.cut X S) := by
  have hb := h.below (hw.mono fun _ hi => hi.rat)
  have hl : ↑(D.call a + a * size (U.cut X S)) ≤ D (U.cut X S) := by
    by_contra! k
    obtain ⟨z, hz, hz'⟩ := exists_between k
    cases z
    · exact not_lt_bot hz
    rename_i z
    obtain ⟨r, hr, hr'⟩ := exists_between (sub_lt_iff_lt_add.mpr (WithBot.coe_lt_coe.mp hz'))
    have ts := (h.scaled.tendsto_size X S).const_mul a
    obtain ⟨i, hc, hd, hs, wi⟩ := ((h.call_above hr').and ((hb z hz).and
      ((ts.eventually (lt_mem_nhds (sub_lt_comm.mp hr))).and hw))).exists
    rw [← wi.2] at hc
    linarith only [hc, hd, hs]
  obtain ⟨hr, hv⟩ := Degree.coe_le_iff.mp hl
  exact Degree.wins_of_ge hr (le_sub_iff_add_le.mpr hv)

variable [∀ i, Length.Complete (C i)]

lemma tendsto_call (a : ℝ) :
    Tendsto (fun i => w i * (d i).call a) U.u (𝓝 (D.call a)) := by
  refine tendsto_order.mpr ⟨fun _ => h.call_above, fun b hb => ?_⟩
  let S (i) := (d i).level a
  have hw (i) : (d i).Wins a (S i) := (d i).wins_level a
  have W := h.wins (.of_forall hw)
  have k := h.below (.of_forall fun i => (hw i).rat)
  have hs := (h.scaled.tendsto_size X S).const_mul a
  obtain ⟨r, hr, hr'⟩ := exists_between (show D.val (U.cut X S) < b + a * size (U.cut X S)
    from sub_lt_iff_lt_add.mp (W.2 ▸ hb))
  have hv := k r (W.rat.coe ▸ WithBot.coe_lt_coe.mpr hr)
  filter_upwards [hv, hs.eventually (lt_mem_nhds (sub_lt_iff_lt_add'.mpr hr'))]
    with i hi hi'
  rw [← (hw i).2]
  linarith only [hi, hi']

lemma tendsto_put (a : ℝ) :
    Tendsto (fun i => w i * (d i).put a) U.u (𝓝 (D.put a)) := by
  have hs := h.scaled.tendsto_size X (fun _ => ⊤)
  rw [U.cut_top] at hs
  unfold Degree.put
  exact ((h.tendsto_call a).sub (h.tendsto_top.sub (hs.const_mul a))).congr fun _ => by ring

end Relaxed

/-! ### Tilted limits -/

namespace Tilt

/-- Component tilt representatives give a limiting tilt (convergence of
scores). The list syntax and coefficients needn't agree exactly. -/
def Fits (p : ∀ i, Tilt (Subobject (X.rep i))) (t : Tilt (Subobject X)) : Prop :=
  ∀ S, Tendsto (fun i => w i * (p i).score (S i)) U.u
    (𝓝 (t.score (U.cut X S)))

variable {w X}

lemma fits_nil : Fits w X (fun _ => []) [] := by
  intro S
  simp

lemma Fits.cons {p t} (h : Fits w X p t) (hw : U.ScaledBy w) (T) (a) :
    Fits w X (fun i => (T i, a) :: p i) ((U.cut X T, a)::t) := by
  intro S
  simp only [score_cons, ← U.cut_inf]
  exact (((hw.tendsto_size X _).const_mul _).add (h S)).congr fun i => by ring

lemma Fits.append {p q t z} (h : Fits w X p t) (k : Fits w X q z) :
    Fits w X (fun i => p i ++ q i) (t ++ z) := by
  intro S
  simpa only [score_append, mul_add] using (h S).add (k S)

variable {A : Type*} (hw : U.ScaledBy w)
include hw

lemma fits_via (p : Tilt A) {f : ∀ i, A → Subobject (X.rep i)} {g}
    (h : ∀ a, U.cut X (fun i => f i a) = g a) :
    Fits w X (fun i => p.via (f i)) (p.via g) := by
  induction p with
  | nil => exact fits_nil
  | cons i _ ih =>
    rw [via_cons, ← h i.1]
    exact ih.cons hw _ _

lemma exists_fits (p : Tilt (Subobject X)) :
    ∃ q, Fits w X q p ∧ ∀ i, (q i).weight = p.weight := by
  choose f hf using U.cut_surjective X
  exact ⟨_, via_id p ▸ fits_via hw p (f := fun i a => f a i) (g := id) hf,
    fun _ => weight_via ..⟩

end Tilt

lemma Relaxed.tilt {w X d} {D : Degree (Subobject X)}
    (h : Relaxed (U := U) w X d D) {p t} (ht : Tilt.Fits w X p t) :
    Relaxed w X (fun i => (d i).tilt (p i)) (D.tilt t) where
  scaled := h.scaled
  le S _ _ hf ha := by
    have k := h.le S (hf.sub (ht S)) (by
      filter_upwards [ha] with i hi
      have hr := ((d i).tilt_rat ..).mp hi.1
      have hk := hi.2
      rw [(d i).tilt_val _ hr, mul_add] at hk
      exact ⟨hr, sub_le_iff_le_add.mpr hk⟩)
    obtain ⟨hr, hk⟩ := Degree.coe_le_iff.mp k
    refine Degree.coe_le_iff.mpr ⟨hr.tilt _, ?_⟩
    rw [D.tilt_val _ hr]
    exact sub_le_iff_le_add.mp hk
  recover {s} hs := by
    have hr := (D.tilt_rat _ _).mp hs
    obtain ⟨S, rfl, rat, k⟩ := h.recover hr
    refine ⟨S, rfl, rat.mono (fun _ hi => hi.tilt _), ?_⟩
    rw [D.tilt_val _ hr]
    refine (k.add (ht S)).congr' ?_
    filter_upwards [rat] with i hi
    rw [(d i).tilt_val _ hi, mul_add]
  tendsto_top := by
    have k := ht (fun _ => ⊤)
    rw [U.cut_top] at k
    rw [D.tilt_val _ D.rat_top]
    exact (h.tendsto_top.add k).congr fun i => by
      rw [(d i).tilt_val _ (d i).rat_top, mul_add]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
