module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Exchange.Budget
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Price exchange at the overlap

Abstract arithmetic heart of the gluing proof.
-/

/-! Tropical coefficient interpolation, used in transferring inequalities at overlap width zero.
-/

noncomputable section

open scoped NNReal
open Set
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Exchange

private structure Grid where
  S : Set ℝ≥0
  zero : 0 ∈ S
  one : 1 ∈ S
  mul : ∀ {a b}, a ∈ S → b ∈ S → a * b ∈ S
  div : ∀ {a b}, a ∈ S → b ∈ S → a / b ∈ S
  closed : IsClosed S

namespace Grid
variable (g : Grid) {ι : Type*}

private def Preserves (x y : ι → ℝ≥0) : Prop :=
  ∀ i j a b, a ∈ g.S → b ∈ g.S → x i * a ≤ x j * b → y i * a ≤ y j * b

open Classical

private def bump (x : ι → ℝ≥0) (t : ℝ≥0) (i : ι) :=
  if x i ∈ g.S then x i else t * x i

private def hits (x : ι → ℝ≥0) : Set ℝ≥0 :=
  {t | ∃ i, x i ∉ g.S ∧ t * x i ∈ g.S}

private def stop (x : ι → ℝ≥0) (t : ℝ≥0) : Prop :=
  ∀ c ∈ g.hits x, (1 ≤ c → t ≤ c) ∧ (c ≤ 1 → c ≤ t)

variable {g} {x : ι → ℝ≥0} {t : ℝ≥0}

private theorem gap (h : g.stop x t) (i : ι) {c : ℝ≥0} (hc : c ∈ g.S) :
    (x i ≤ c → g.bump x t i ≤ c) ∧ (c ≤ x i → c ≤ g.bump x t i) := by
  by_cases hi : x i ∈ g.S
  · simp [bump, hi]
  have hp : 0 < x i := pos_of_ne_zero (fun e => hi (e ▸ g.zero))
  specialize h (c / x i) ⟨i, hi, (div_mul_cancel₀ c hp.ne').symm ▸ hc⟩
  simpa only [bump, ite_eq_right hi, le_div_iff₀ hp, div_le_iff₀ hp, one_mul] using h

private theorem preserves (h : g.stop x t) : g.Preserves x (g.bump x t) := by
  intro i j a b ha hb e
  by_cases hi : x i ∈ g.S
  · rw [show g.bump x t i = x i by simp [bump, hi]]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ b) with rfl | hp
    · simpa using e
    exact (div_le_iff₀ hp).mp ((gap h j (g.div (g.mul hi ha) hb)).2 ((div_le_iff₀ hp).mpr e))
  by_cases hj : x j ∈ g.S
  · rw [show g.bump x t j = x j by simp [bump, hj]]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with rfl | hp
    · simp
    exact (le_div_iff₀ hp).mp ((gap h i (g.div (g.mul hj hb) ha)).1 ((le_div_iff₀ hp).mpr e))
  simpa only [bump, ite_eq_right hi, ite_eq_right hj, mul_assoc] using mul_le_mul_right e t

private theorem bracket [Finite ι] (hx : ∀ i, x i ≤ 1) (hn : ¬∀ i, x i ∈ g.S) :
    (∃ l ∈ g.hits x, l ≤ 1 ∧ g.stop x l) ∧
    (∃ u ∈ g.hits x, 1 ≤ u ∧ g.stop x u) := by
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hp : 0 < x i := pos_of_ne_zero (fun e => hi (e ▸ g.zero))
  have H : IsClosed (g.hits x) := by
    rw [show g.hits x = ⋃ i, ⋃ (_ : x i ∉ g.S), (fun t => t * x i) ⁻¹' g.S by ext; simp [hits]]
    exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
      g.closed.preimage (continuous_id.mul continuous_const)
  constructor
  · have h : (g.hits x ∩ Iic 1).Nonempty := ⟨0, ⟨i, hi, by simpa using g.zero⟩, by simp⟩
    obtain ⟨⟨a, b⟩, c⟩ := (H.inter isClosed_Iic).isGreatest_csSup h ⟨1, fun _ h => h.2⟩
    exact ⟨_, a, b, fun _ h => ⟨le_trans b, fun e => c ⟨h, e⟩⟩⟩
  · have h : (g.hits x ∩ Ici 1).Nonempty :=
      ⟨1 / x i, ⟨i, hi, by rw [div_mul_cancel₀ _ hp.ne']; exact g.one⟩,
        (le_div_iff₀ hp).mpr (by simpa using hx i)⟩
    obtain ⟨⟨a, b⟩, c⟩ := (H.inter isClosed_Ici).isLeast_csInf h ⟨1, fun _ h => h.2⟩
    exact ⟨_, a, b, fun _ h => ⟨fun e => c ⟨h, e⟩, fun e => e.trans b⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- To test implication P → Q it suffices to test grid vectors. -/
private theorem extend [Finite ι] {P Q : (ι → ℝ≥0) → Prop}
    (grid : ∀ x, (∀ i, x i ∈ g.S) → P x → Q x)
    (pres : ∀ x y, g.Preserves x y → P x → P y)
    (scale : ∀ x (t : ℝ≥0), 0 < t → Q (fun i => t * x i) → Q x)
    (mix : ∀ x y z l u, l ≤ 1 → 1 ≤ u →
      (∀ i, (y i = x i ∧ z i = x i) ∨ (y i = l * x i ∧ z i = u * x i)) →
      Q y → Q z → Q x) (x : ι → ℝ≥0) (hx : P x) : Q x := by
  suffices unit : ∀ z : ι → ℝ≥0, (∀ i, z i ≤ 1) → P z → Q z by
    obtain ⟨b, hb⟩ := (finite_range x).bddAbove
    have hp : 0 < max 1 b := lt_of_lt_of_le one_pos (le_max_left ..)
    apply scale x (1 / max 1 b) (div_pos one_pos hp)
    refine unit _ (fun i => ?_) (pres x _ ?_ hx)
    · rw [div_mul_eq_mul_div, div_le_iff₀ hp, one_mul, one_mul]
      exact le_trans (hb ⟨i, rfl⟩) (le_max_right ..)
    · intro i j a c _ _ e
      simpa only [mul_assoc] using mul_le_mul_right e (1 / max 1 b)
  let := Fintype.ofFinite ι
  let s := fun z : ι → ℝ≥0 => Finset.univ.filter (fun i => z i ∉ g.S)
  intro z
  induction z using (measure (fun z => (s z).card)).wf.induction with
  | h z ih =>
    intro hz pz
    by_cases he : ∀ i, z i ∈ g.S
    · exact grid z he pz
    have step t (ht : t ∈ g.hits z) (hs : g.stop z t) : Q (g.bump z t) := by
      refine ih _ ?_ (fun i => (gap hs i g.one).1 (hz i))
        (pres _ _ (preserves hs) pz)
      change (s (g.bump z t)).card < (s z).card
      apply Finset.card_lt_card
      simp only [s]
      constructor
      · intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        contrapose!
        intro hi
        simp [bump, hi]
      · obtain ⟨i, hi, hti⟩ := ht
        intro h
        simpa [bump, hi, hti] using h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    obtain ⟨⟨l, hl, a, b⟩, ⟨u, hu, c, d⟩⟩ := bracket hz he
    refine mix _ _ _ _ _ a c ?_ (step l hl b) (step u hu d)
    intro i
    by_cases hi : z i ∈ g.S <;> simp [bump, hi]

end Grid

variable {ι : Type*}

private def Tradable (Good : ℝ≥0 → Prop) (x : ι → ℝ≥0) : Prop :=
  ∀ ε : ℝ≥0, 1 < ε → ∃ c : ℝ≥0, 0 < c ∧
    ∀ i, ∃ y, Good y ∧ c * x i ≤ ε * y ∧ y ≤ ε * (c * x i)

namespace Tradable
variable {Good : ℝ≥0 → Prop}

open Filter

private theorem of_width [Finite ι] {d : ℝ} (hd : 0 < d) (x : ι → ℝ≥0)
    (hgood : ∀ n : ℕ, Good ((n : ℝ≥0) ^ d)) : Tradable Good x := by
  intro ε hε
  let δ := ε ^ (d⁻¹)
  have hδ : 1 < δ := by exact NNReal.one_lt_rpow hε (inv_pos.mpr hd)
  have step (i : ι) : ∀ᶠ r : ℝ≥0 in atTop, ∃ y, Good y ∧
      r ^ d * x i ≤ ε * y ∧ y ≤ ε * (r ^ d * x i) := by
    let a := x i ^ d⁻¹
    have : ∀ᶠ r : ℝ≥0 in atTop, (⌈r * a⌉₊ : ℝ≥0) ≤ δ * (r * a) := by
      rcases (zero_le : 0 ≤ a).eq_or_lt with h | h
      · exact Eventually.of_forall fun _ => by rw [← h]; simp
      obtain ⟨b, hb, e⟩ := exists_pos_add_of_lt hδ
      filter_upwards [eventually_ge_atTop (1 / (a * b))] with r hr
      rw [← e, add_mul, one_mul, mul_comm b, mul_assoc]
      exact (Nat.ceil_lt_add_one (show 0 ≤ r * a from zero_le)).le.trans
        (add_le_add le_rfl ((div_le_iff₀ (mul_pos h hb)).mp hr))
    filter_upwards [this] with r hr
    rw [show x i = a ^ d by simp [a, ← NNReal.rpow_mul, hd.ne'],
      ← NNReal.mul_rpow]
    refine ⟨_, hgood (⌈r * a⌉₊), (NNReal.rpow_le_rpow (Nat.le_ceil _) hd.le).trans
      (le_mul_of_one_le_left zero_le hε.le), ?_⟩
    exact (NNReal.rpow_le_rpow hr hd.le).trans_eq (by
      rw [NNReal.mul_rpow]; simp [δ, ← NNReal.rpow_mul, hd.ne'])
  obtain ⟨r, h, h'⟩ := ((eventually_gt_atTop (0 : ℝ≥0)).and
    (eventually_all.mpr step)).exists
  exact ⟨r^d, NNReal.rpow_pos h, h'⟩

private theorem closed_grid {U : Set ℝ≥0} (hz : 0 ∈ U) (ho : 1 ∈ U)
    (hm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U)
    (hi : ∀ a ∈ U, a⁻¹ ∈ U) :
    ∃ g : Grid, g.S = closure U := by
  have mul := fun {a b} ha hb => map_mem_closure₂ (f := (· * ·)) (x := a) (y := b)
    continuous_mul ha hb hm
  refine ⟨⟨_, subset_closure hz, subset_closure ho, mul, ?_, isClosed_closure⟩, rfl⟩
  intro a b ha hb
  rw [div_eq_mul_inv]
  apply mul ha
  by_cases h : b = 0
  · simpa [h] using hb
  rw [mem_closure_iff_nhds] at hb ⊢
  intro t ht
  obtain ⟨c, hc, e⟩ := hb _ ((continuousAt_inv₀ h) ht)
  exact ⟨_, hc, hi c e⟩

private theorem of_closure {U : Set ℝ≥0} (hz : 0 ∈ U)
    (h : ∀ x ∈ U, Good x) (x : ι → ℝ≥0) (hx : ∀ i, x i ∈ closure U) :
    Tradable Good x := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  intro i
  rw [one_mul]
  rcases (zero_le : 0 ≤ x i).eq_or_lt with e | e
  · rw [← e]; exact ⟨0, h 0 hz, by simp⟩
  have h' : x i < ε * x i := lt_mul_of_one_lt_left e hε
  obtain ⟨y, ⟨a, b⟩, c⟩ := mem_closure_iff.mp (hx i)
    ({y | x i < ε * y} ∩ {y | y < ε * x i})
    ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
      (isOpen_lt continuous_id continuous_const)) ⟨h', h'⟩
  exact ⟨_, h y c, le_of_lt a, le_of_lt b⟩

end Tradable
end OAI.NumberTheory.Langlands.BlochKato.Price.Exchange

end

/-! Main abstract lemmas -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Exchange
open scoped NNReal
variable {ι κ : Type} [Fintype ι] [Fintype κ] {E F : Type*}

@[expose] public section

/-- Compatible tests for the given family (r,z). -/
def Pol (d : ℝ≥0) (r : E → ι → ℝ≥0) (z : E → κ → ℝ≥0)
    (p : ι → ℝ≥0) (q : κ → ℝ≥0) : Prop :=
  ∀ e, N d (q * z e) ≤ N d (p * r e)

/-- Universal transfer of inequalities at overlap width to an inequality
at side width. -/
def Bridge (d s : ℝ≥0) (r : E → ι → ℝ≥0) (z : E → κ → ℝ≥0)
    (x : ι → ℝ≥0) (y : κ → ℝ≥0) : Prop :=
  ∀ p q, Pol d r z p q → N s (q * y) ≤ N s (p * x)

/-- Like Bridge, but only testing coefficients satisfying G. However
we allow overall factors D (helpful in approximation). -/
def Trial (d s : ℝ≥0) (r : E → ι → ℝ≥0) (z : E → κ → ℝ≥0)
    (x : ι → ℝ≥0) (y : κ → ℝ≥0) (G : ℝ≥0 → Prop) : Prop :=
  ∀ (p : ι → ℝ≥0) (q : κ → ℝ≥0), (∀ i, G (p i)) → (∀ i, G (q i)) →
    ∀ D : ℝ≥0,
      (∀ e, N d (q * z e) ≤ D * N d (p * r e)) →
      N s (q * y) ≤ D * N s (p * x)

end

variable {d a s t D : ℝ≥0} {r : E → ι → ℝ≥0} {z : E → κ → ℝ≥0}
  {x : ι → ℝ≥0} {y : κ → ℝ≥0}

private theorem Pol.smul {p q} (hp : Pol d r z p q) (u : ℝ≥0) :
    Pol d r z (u • p) (u • q) := by
  intro e
  simp only [smul_mul_assoc, N_smul]
  exact mul_le_mul_right (hp e) _

private theorem Pol.mix_in {p q p' q'} (hp : Pol d r z p q) (hp' : Pol d r z p' q') :
    Pol d r z (mix d p p') (mix d q q') := by
  intro e
  simp only [mix_mul, N_mix]
  exact blend_mono d (hp e) (hp' e)

open Filter Topology

private theorem via_limit (f : ℝ≥0 → ℝ≥0) {a b}
    (hc : Continuous f) (h : ∀ t, a < t → b ≤ f t) :
    b ≤ f a :=
  ge_of_tendsto ((hc.tendsto a).mono_left (nhdsWithin_le_nhds (s := Set.Ioi a)))
    (eventually_mem_nhdsWithin.mono h)

private theorem Bridge.lift (h : Bridge d (a + d) r z x y)
    {u} (hu : Valid a d u) (hD : 1 < D) :
    ∃ v, Valid a d v ∧
      ∀ p q, Pol d r z p q → N d (v * (q * y)) ≤ D * N d (p * (u * x)) := by
  let X := {w | ∃ p q, Pol d r z p q ∧ N d (p * (u * x)) ≤ 1 ∧ w = q * y}
  have hne : X.Nonempty :=
    ⟨_, 0, 0, fun _ => by simp, by simp, rfl⟩
  have hx : NConvex d X := by
    rintro _ ⟨p, q, hp, hb, rfl⟩ _ ⟨p', q', hp', hb', rfl⟩ s t e
    refine ⟨_, _, (hp.smul s).mix_in (hp'.smul t), ?_, ?_⟩
    · rw [mix_mul, N_mix, smul_mul_assoc, smul_mul_assoc, N_smul, N_smul]
      exact (blend_mono d (mul_le_of_le_one_right zero_le hb)
        (mul_le_of_le_one_right zero_le hb')).trans_eq e
    · rw [mix_mul, smul_mul_assoc, smul_mul_assoc]
  have bd : ∀ w ∈ X, N (a + d) w ≤ 1 := by
    rintro _ ⟨p, q, hp, hb, rfl⟩
    rw [mul_left_comm p] at hb
    exact (h p q hp).trans ((hu _).trans hb)
  obtain ⟨v, hv, hvg⟩ := weights_set hne hx bd hD
  refine ⟨v, hv, fun p q hp => via_limit (D * ·) (by fun_prop) ?_⟩
  intro t ht
  have tpos := zero_le.trans_lt ht
  have hit : (t⁻¹ • q) * y ∈ X :=
    ⟨_, _, hp.smul t⁻¹, by rw [smul_mul_assoc, N_smul, inv_mul_le_iff₀ tpos, mul_one]; exact ht.le,
      rfl⟩
  have := hvg _ hit
  rw [smul_mul_assoc, mul_smul_comm, N_smul, inv_mul_lt_iff₀ tpos] at this
  exact this.le.trans_eq (mul_comm ..)

/-- Exchange between two bridges, giving bound at inclusion-exclusion width. -/
public theorem Bridge.cross {r' : F → ι → ℝ≥0} {z' : F → κ → ℝ≥0}
    {x' y' w}
    (h : Bridge d s r z x y) (h' : Bridge d t r' z' x' y')
    (hs : d ≤ s) (ht : d ≤ t) (hw : w + d = s + t)
    (hp : ∀ e f, N d (z e * z' f) ≤ N d (r e * r' f)) :
    N w (y * y') ≤ N w (x * x') := by
  obtain ⟨a, ha⟩ := exists_add_of_le hs
  rw [ha, add_comm d] at h hw
  have : w = a + t := add_right_cancel (hw.trans (by ac_rfl))
  rw [this]
  by_contra! hh
  obtain ⟨u, hu, hug⟩ := weights hh
  apply hug.not_ge
  rw [← one_mul (N t _)]
  refine via_limit (· * _) (by fun_prop) ?_
  intro D hD
  obtain ⟨v, hv, hvg⟩ := h.lift (hu d) hD
  have : Pol d r' z' (D • (u * x)) (v * y) := by
    intro f
    have pp : Pol d r z (r' f) (z' f) := by
      intro e; rw [mul_comm, mul_comm (r' _)]
      exact hp e f
    rw [smul_mul_assoc, N_smul, mul_assoc, mul_comm y, mul_comm (u * x)]
    exact hvg _ _ pp
  have := h' _ _ this
  rw [smul_mul_assoc, N_smul, mul_assoc, mul_assoc] at this
  exact (hv.mono ht _).trans this

private theorem push {p p' q q' ε}
    (hp : p ≤ (ε : ℝ≥0) • p') (hq : q' ≤ ε • q)
    (h : N d (q * y) ≤ D * N d (p * x)) :
    N d (q'*y) ≤ (ε * D * ε) * N d (p'*x) := by
  calc
    _ ≤ N d ((ε • q) * y) := N_mono d fun i => mul_le_mul_left (hq i) _
    _ = ε * N d (q * y) := by rw [smul_mul_assoc, N_smul]
    _ ≤ ε * D * N d (p * x) := by rw [mul_assoc]; exact mul_le_mul_right h _
    _ ≤ _ := by
        rw [mul_assoc (ε * D), ← N_smul d ε, ← smul_mul_assoc]
        exact mul_le_mul_right (N_mono d (fun i => mul_le_mul_left (hp i) _)) _

variable {G : ℝ≥0 → Prop}

private theorem Trial.tradable (h : Trial d s r z x y G)
    {p q} (ht : Tradable G (Sum.elim p q))
    (hp : Pol d r z p q) : N s (q * y) ≤ N s (p * x) := by
  suffices N s (q * y) ≤ (1 * (1 * 1 * 1) * 1) * N s (p * x) by simpa
  refine via_limit (fun ε => (ε * (ε * 1 * ε) * ε) * _) (by fun_prop) ?_
  intro ε hε
  obtain ⟨c, hc, ht⟩ := ht ε hε
  choose p' pg hp₁ hp₂ using fun i => ht (.inl i)
  choose q' qg hq₁ hq₂ using fun i => ht (.inr i)
  rw [← mul_le_mul_iff_right₀ hc, mul_left_comm c, ← N_smul _ c, ← N_smul _ c,
      ← smul_mul_assoc, ← smul_mul_assoc]
  refine push (p := p') (q := q') hp₂ hq₁ (h p' q' pg qg _ ?_)
  intro e
  exact push (p := c • p) (q := c • q) hp₁ hq₂ (by rw [one_mul]; exact hp.smul c e)

/-- At positive overlap width, integer diagonals suffice. -/
public theorem Trial.positive (h : Trial d s r z x y G) (hd : 0 < d)
    (hg : ∀ n : ℕ, G ((n : ℝ≥0) ^ (d : ℝ))) :
    Bridge d s r z x y :=
  fun _ _ => h.tradable (.of_width hd _ hg)

private theorem interpolate (d) {l u : ℝ≥0} (hl : l ≤ 1) (hu : 1 ≤ u) :
    ∃ a b, 0 < blend d a b ∧ blend d (a * l) (b * u) = blend d a b := by
  obtain ⟨b, e⟩ := intermediate_value_univ₂ (a := 0) (b := 1)
    (f := fun t : ℝ≥0 => blend d ((1 - t) * l) (t * u))
    (g := fun t => blend d (1 - t) t)
    ((blend_cont d).comp (Continuous.prodMk (by fun_prop) (by fun_prop)))
    ((blend_cont d).comp (Continuous.prodMk (by fun_prop) (by fun_prop)))
    (by apply blend_mono <;> simp [hl]) (by apply blend_mono <;> simp [hu])
  refine ⟨_, _, ?_, e⟩
  rcases (zero_le : 0 ≤ b).eq_or_lt with rfl | hb
  · exact (show (0 : ℝ≥0) < 1 - 0 by simp).trans_le
      (le_soft_left d.coe_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  · exact hb.trans_le (le_soft_right d.coe_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

private def Pass (s : ℝ≥0) (x : ι → ℝ≥0) (y : κ → ℝ≥0) (p : ι ⊕ κ → ℝ≥0) : Prop :=
  N s ((p ∘ Sum.inr) * y) ≤ N s ((p ∘ Sum.inl) * x)

variable {p q : ι ⊕ κ → ℝ≥0}

private theorem scale (p) (t : ℝ≥0) (ht : 0 < t)
    (h : Pass s x y (t • p)) : Pass s x y p := by
  unfold Pass
  rwa [← mul_le_mul_iff_right₀ ht, ← N_smul, ← N_smul,
    ← smul_mul_assoc, ← smul_mul_assoc]

private theorem pass_mix (hp : Pass s x y p) (hq : Pass s x y q) (a b : ℝ≥0) :
    Pass s x y (mix s (a • p) (b • q)) := by
  change N s (mix s (a • (p ∘ Sum.inr)) (b • (q ∘ Sum.inr)) * y) ≤
      N s (mix s (a • (p ∘ Sum.inl)) (b • (q ∘ Sum.inl)) * x)
  simp only [mix_mul, N_mix, smul_mul_assoc, N_smul]
  exact blend_mono s (mul_le_mul_right hp a) (mul_le_mul_right hq b)

private theorem pass_bracket (v p q : ι ⊕ κ → ℝ≥0) (l u : ℝ≥0) (hl : l ≤ 1) (hu : 1 ≤ u)
    (e : ∀ i, (p i = v i ∧ q i = v i) ∨ (p i = l * v i ∧ q i = u * v i))
    (hp : Pass s x y p) (hq : Pass s x y q) : Pass s x y v := by
  obtain ⟨a, b, pos, eq⟩ := interpolate s hl hu
  apply scale v _ pos
  have : blend s a b • v = mix s (a • p) (b • q) := by
    funext i
    rcases e i with h | h <;> simp [mix, h, ← mul_assoc, blend_mul, eq]
  exact this.symm ▸ pass_mix hp hq a b

private theorem Pass.preserve {g : Grid} (e : g.Preserves p q)
    (hx : ∀ i, x i ∈ g.S) (hy : ∀ j, y j ∈ g.S) (hp : Pass 0 x y p) :
    Pass 0 x y q := by
  apply N_max.mpr
  intro j
  have h := (N_bound 0 _ j).trans hp
  cases isEmpty_or_nonempty ι
  · have : p (.inr j) * y j ≤ p (.inr j) * 0 := h.trans (N_max.mpr isEmptyElim)
    exact (e _ _ _ _ (hy j) g.zero this).trans (by simp)
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ ((p ∘ Sum.inl) * x) Finset.univ_nonempty
    refine le_trans ?_ (N_bound 0 _ i)
    exact e _ _ _ _ (hy j) (hx i) (h.trans (N_max.mpr (by simpa using hi)))

/-- At zero overlap width, if the family takes values in a group (with zero)
then testing coefficients in that group suffices. -/
public theorem Trial.tropical {U : Set ℝ≥0} (h : Trial 0 s r z x y G)
    (u0 : 0 ∈ U) (u1 : 1 ∈ U)
    (um : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) (ui : ∀ a ∈ U, a⁻¹ ∈ U)
    (ug : ∀ a ∈ U, G a)
    (hr : ∀ e i, r e i ∈ U) (hz : ∀ e j, z e j ∈ U) :
    Bridge 0 s r z x y := by
  obtain ⟨g, eg⟩ := Tradable.closed_grid u0 u1 um ui
  have inc : U ⊆ g.S := eg ▸ subset_closure
  intro p q hp
  refine Grid.extend (g := g) (P := fun v => ∀ e, Pass 0 (r e) (z e) v)
    (Q := Pass s x y) ?_ ?_ scale pass_bracket (Sum.elim p q) hp
  · intro v hv hp
    apply h.tradable _ hp
    exact Tradable.of_closure u0 ug _ (by rintro (i | i) <;> rw [← eg] <;> exact hv _)
  · exact fun _ _ h hp e => (hp e).preserve h (fun i => inc (hr e i)) (fun j => inc (hz e j))

end OAI.NumberTheory.Langlands.BlochKato.Price.Exchange
