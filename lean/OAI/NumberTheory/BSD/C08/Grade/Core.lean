module

public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.Order.Filter.AtTopBot.Archimedean

set_option autoImplicit false
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.C08.Grade

private lemma chase_forward {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (step : ∀ t, g t ≤ g (t+δ))
    {f : ℝ → ℝ} (ub : ∀ t, g t ≤ f t) (h : Tendsto f atTop (𝓝 0))
    (t : ℝ) : g t ≤ 0 := by
  have along : Tendsto (fun i : ℕ => t + (i:ℝ)*δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  apply ge_of_tendsto' (h.comp along)
  intro i
  refine le_trans ?_ (ub (t + (i:ℝ)*δ))
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact ih.trans (step _)

variable {L M : Type*} [RankLat L] [RankLat M]

/-- Structure hypotheses to apply a cylinder estimate on grades. -/
public structure IntervalBound (D : Degree L) (E : Degree M) (l : L → M) (n H : ℝ) :
    Prop where
  mono : Monotone l
  reg {x} : D.reg x → E.reg (l x)
  nonneg : 0 ≤ H
  bound {x y : L} : D.reg x → D.reg y → x ≤ y → ∀ t, D.callBetween x y t = 0 →
    E.callBetween (l x) (l y) (t-n) ≤ H * (len y - len x)

/-- Standard consequences of a degree being closed.

Explicit here to decouple from the slope-law implementation.
-/
public structure Converges (D : Degree L) : Prop where
  call {a b : L} : D.reg a → D.reg b → a ≤ b → Tendsto (D.callBetween a b) atTop (𝓝 0)
  put {a b : L} : D.reg a → D.reg b → a ≤ b → Tendsto (D.putBetween a b) atBot (𝓝 0)
  opt {a b : L} : D.reg a → D.reg b → a ≤ b →
    ∃ s, Antitone s ∧ ∀ t, D.OptBetween a b t (s t)

variable {D : Degree L} {E : Degree M} {l : L → M} {n H h : ℝ}
variable {a b : L} {U : M}

private def q (E : Degree M) (l : L → M) (n H : ℝ) (a : L) (U : M)
    (t : ℝ) (s : L) : ℝ :=
  E.d (U ⊓ l s) - E.d (l a)
  - (t-n) * (len (U ⊓ l s) - len (l a))
  - H * (len s - len a)

private theorem IntervalBound.q_mono (p : IntervalBound D E l n H)
    (hU : E.reg U) {t : ℝ} {s y : L}
    (hs : D.OptBetween a b t s) (hsy : s ≤ y) (hy : D.reg y) (hyb : y ≤ b) :
    q E l n H a U t y ≤ q E l n H a U t s := by
  have hz : D.callBetween s y t = 0 := by
    refine le_antisymm (D.callBetween_le hs.reg hsy ?_) (D.callBetween_nonneg hs.reg hsy _)
    intro x hx hsx hxy
    cash only [hs.eqBetween, D.le_callBetween hx (hs.lo.trans hsx) (hxy.trans hyb) t]

  have hy' := E.reg_inf hU (p.reg hy)
  have hs' := p.reg hs.reg
  have m := E.supermod hy' hs'
  have v := len_val (U ⊓ l y) (l s)
  rw [inf_assoc, inf_eq_right.mpr (p.mono hsy)] at m v
  have k := E.le_callBetween (E.reg_sup hy' hs')
    le_sup_right (sup_le inf_le_right (p.mono hsy)) (t-n)
  cash only [m, congrArg ((t-n)* ·) v, k, p.bound hs.reg hy hsy t hz] unfold [q]

private theorem IntervalBound.q_le (p : IntervalBound D E l n H)
    (d : Converges D) (e : Converges E)
    (ha : D.reg a) (hb : D.reg b) (hab : a ≤ b)
    (hU : E.reg U) (hUa : l a ≤ U) (hh : 0 ≤ h)
    (size : ∀ s, a ≤ s → s ≤ b →
      len (U ⊓ l s) - len (l a) ≤ h * (len s - len a))
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    q E l n H a U t b ≤ h * D.callBetween a b (t-δ) := by
  obtain ⟨s, mono, opt⟩ := d.opt ha hb hab
  let g t' := q E l n H a U t' (s t') - h * D.callBetween a b (t'-δ)
  refine (p.q_mono hU (opt t) (opt t).hi hb le_rfl).trans (sub_nonpos.mp ?_)
  change g t ≤ 0
  refine chase_forward hδ ?_ (f := fun t' => E.callBetween (l a) (l b) (t'-n)) ?_ ?_ t
  · intro x
    have cmp := p.q_mono hU (opt (x+δ)) (mono (le_add_of_nonneg_right hδ.le))
      (opt x).reg (opt x).hi
    have decrement : δ * (len (s x) - len a) ≤
        D.callBetween a b (x-δ) - D.callBetween a b x := by
      cash only [(opt x).eqBetween, D.le_callBetween (opt x).reg (opt x).lo (opt x).hi (x-δ)]
    unfold g
    rw [add_sub_cancel_right]
    cash only [cmp, mul_le_mul_of_nonneg_left decrement hh,
      mul_le_mul_of_nonneg_left (size _ (opt x).lo (opt x).hi) hδ.le] unfold [q]
  · intro x
    have qle := E.le_callBetween (E.reg_inf hU (p.reg (opt x).reg))
      (le_inf hUa (p.mono (opt x).lo)) (inf_le_right.trans (p.mono (opt x).hi)) (x-n)
    cash only [qle, mul_nonneg hh (D.callBetween_nonneg ha hab (x-δ)),
      mul_nonneg p.nonneg (sub_nonneg.mpr (len_mono (opt x).lo))] unfold [q]
  · exact (e.call (p.reg ha) (p.reg hb) (p.mono hab)).comp
      (tendsto_atTop_add_const_right _ (-n) tendsto_id)

/-- Grade estimate relative to the cylinder interval. -/
public theorem IntervalBound.charge (p : IntervalBound D E l n H)
    (d : Converges D) (e : Converges E)
    (ha : D.reg a) (hb : D.reg b) (hab : a ≤ b)
    (hU : E.reg U) (hUa : l a ≤ U) (hUb : U ≤ l b) (hh : 0 ≤ h)
    (size : ∀ s, a ≤ s → s ≤ b →
      len (U ⊓ l s) - len (l a) ≤ h * (len s - len a))
    (sizeTop : len U - len (l a) = h * (len b - len a)) :
    E.d U - E.d (l a) ≤ h * (D.d b - D.d a) + (H - n*h) * (len b - len a) := by
  -- First let strike → -∞, then strike step δ → 0.
  let diff := E.d U - E.d (l a) - (h * (D.d b - D.d a) + (H - n*h) * (len b - len a))
  apply sub_nonpos.mp
  change diff ≤ 0
  let c := h * (len b - len a)
  have lim : Tendsto (fun δ => c*δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      (a := (0:ℝ)) tendsto_id) |>.const_mul c
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have lim' : Tendsto (fun t => h * D.putBetween a b t + c*δ) atBot (𝓝 (c*δ)) := by
    simpa using ((d.put ha hb hab).const_mul h).add_const (c*δ)
  apply ge_of_tendsto' lim'
  intro t
  have step := p.q_le d e ha hb hab hU hUa hh size (t+δ) (δ := δ) hδ
  rw [q, inf_eq_left.mpr hUb, sizeTop, add_sub_cancel_right] at step
  cash only [step] unfold [Degree.putBetween]

/-- Uniform degree majorant via a penalty.

The target degree may be negative infinity: at nonregular points there is
no constraint on the given upper bound.
-/
public theorem uniform_pressure {Z : Type*} [TopologicalSpace Z] {K : Set Z}
    (hK : IsCompact K) {Y : Z → L} {ψ : Z → ℝ}
    (hY : ContinuousOn Y K) (hψ : ContinuousOn ψ K)
    (d : D.Closed)
    (upper : ∀ z ∈ K, D.reg (Y z) → D.d (Y z) ≤ ψ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℝ, 0 ≤ n ∧ ∀ z ∈ K,
      D.pressure n (Penalty.one (2*n) (Y z)) - n * len (Y z) ≤ ψ z + ε := by
  have compact := hK.image_of_continuousOn (hY.prodMk (hψ.add_const ε))
  obtain ⟨δ, hδ, sep⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => D.hypographᶜ)
    compact (fun _ => d.isClosed.isOpen_compl) (by
      rintro _ ⟨z, hz, rfl⟩
      refine Set.mem_iUnion.mpr ⟨(), fun ⟨hreg, h⟩ => ?_⟩
      exact (upper z hz hreg).not_gt ((lt_add_of_pos_right _ hε).trans_le h))
  obtain ⟨A, hA⟩ := D.bdd
  obtain ⟨B, hB⟩ := hK.bddBelow_image hψ
  let n := max ((A-B)/δ) 0
  have hn : 0 ≤ n := le_max_right ..
  refine ⟨n, hn, ?_⟩
  intro z hz
  apply sub_le_iff_le_add.mpr
  apply D.pressure_le
  intro x hx
  have approx : D.d x - n * dist x (Y z) ≤ ψ z + ε := by
    by_cases close : dist x (Y z) < δ
    · obtain ⟨_, sep'⟩ := sep (Y z, ψ z + ε) ⟨z, hz, rfl⟩
      have near : (x, ψ z + ε) ∈ Metric.ball (Y z, ψ z + ε) δ := by
        simp [Metric.mem_ball, Prod.dist_eq, close]
      apply le_trans (sub_le_self _ (mul_nonneg hn dist_nonneg))
      by_contra! h
      exact sep' near ⟨hx, h.le⟩
    · have bd : A - B ≤ n * δ := (div_le_iff₀ hδ).mp (le_max_left _ _)
      cash -zeta only [hε, hA x hx, hB (Set.mem_image_of_mem _ hz), bd,
        mul_le_mul_of_nonneg_left (not_lt.mp close) hn]
  rw [dist_eq_d1, d1_eq_sub] at approx
  rw [Penalty.one_cost, max_eq_left (by cash -zeta only [hn]), gap_eq]
  cash -zeta only [approx, congrArg (n* ·) (len_val x (Y z))]

variable {X : M}

private theorem cylinder_len (ml : Monotone l)
    {s : L} (has : a ≤ s) (hsb : s ≤ b) :
    len ((X ⊓ l b ⊔ l a) ⊓ l s) - len (l a) =
      len (X ⊓ l s) - len (X ⊓ l a) := by
  rw [sup_comm, sup_inf_assoc_of_le _ (ml has), inf_assoc, inf_eq_right.mpr (ml hsb)]
  have v := len_val (l a) (X ⊓ l s)
  rw [inf_comm (l a), inf_assoc, inf_eq_right.mpr (ml has)] at v
  cash only [v]

private theorem gap_increment (U A Y : M) :
    gap (U ⊔ A) Y = gap A Y + gap U (A ⊔ Y) := by
  rw [gap_eq_sup, gap_eq_sup, gap_eq_sup, sup_assoc]
  abel

/-- Charging plus tilt gives a grade estimate with leak penalty. -/
public theorem IntervalBound.charge_penalty {Y : M}
    (p : IntervalBound D (E.penalize (Penalty.one (2*n) Y)) l n H)
    (d : Converges D) (e : Converges (E.penalize (Penalty.one (2*n) Y)))
    (hn : 0 ≤ n)
    (ha : D.reg a) (hb : D.reg b) (hab : a ≤ b)
    (hU : E.reg (X ⊓ l b ⊔ l a)) (hh : 0 ≤ h)
    (size : ∀ s, len (X ⊓ l s) ≤ h * len s)
    (sizeA : len (X ⊓ l a) = h * len a)
    (sizeB : len (X ⊓ l b) = h * len b) :
    E.d (X ⊓ l b ⊔ l a) - E.d (l a) ≤
      h * (D.d b - D.d a) + (H - n*h) * (len b - len a) +
        2*n * gap (X ⊓ l b) (l a ⊔ Y) := by
  have hUb : X ⊓ l b ⊔ l a ≤ l b := sup_le inf_le_right (p.mono hab)
  have ch := p.charge d e ha hb hab hU le_sup_right hUb hh
    (fun s has hsb => by
      rw [cylinder_len p.mono has hsb, sizeA, mul_sub]
      exact sub_le_sub_right (size s) _) (by
      rw [← inf_eq_left.mpr hUb, cylinder_len p.mono hab le_rfl, sizeA, sizeB, mul_sub])
  rw [E.d_penalize hU, E.d_penalize (p.reg ha), Penalty.one_cost, Penalty.one_cost,
    max_eq_left (by cash only [hn]), gap_increment] at ch
  cash only [ch]

variable {N : Type*} [RankLat N] {C : Degree N} {r : N → M}

public theorem from_pressure (d : Converges D) (c : C.Closed)
    (e : ∀ p, Converges (E.penalize p))
    (interval : ∀ n : ℝ, 0 ≤ n → ∀ y : N,
      IntervalBound D (E.penalize (Penalty.one (2*n) (r y))) l n
        (C.pressure n (Penalty.one (2*n) y)))
    (size : ∀ s, len (X ⊓ l s) ≤ h * len s)
    {Z : Type*} [TopologicalSpace Z] {K : Set Z}
    (hK : IsCompact K) {Y : Z → N} {ψ : Z → ℝ}
    (hY : ContinuousOn Y K) (hψ : ContinuousOn ψ K)
    (lenY : ∀ z ∈ K, len (Y z) = h)
    (upper : ∀ z ∈ K, C.reg (Y z) → C.d (Y z) ≤ ψ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℝ, 0 ≤ n ∧ ∀ z ∈ K, ∀ a b, D.reg a → D.reg b → a ≤ b →
      len (X ⊓ l a) = h * len a →
      len (X ⊓ l b) = h * len b →
      E.reg (X ⊓ l b ⊔ l a) →
      E.d (X ⊓ l b ⊔ l a) - E.d (l a) ≤
        h * (D.d b - D.d a) + (ψ z + ε) * (len b - len a) +
          n * gap (X ⊓ l b) (l a ⊔ r (Y z)) := by
  obtain ⟨n, hn, hpres⟩ := uniform_pressure hK hY hψ c upper hε
  refine ⟨2*n, by cash only [hn], ?_⟩
  intro z hz a b ha hb hab sizeA sizeB hU
  have hh : 0 ≤ h := (len_nonneg _).trans_eq (lenY z hz)
  have cmp := hpres z hz
  rw [lenY z hz] at cmp
  exact ((interval n hn (Y z)).charge_penalty d (e _) hn ha hb hab hU hh size sizeA sizeB).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right cmp
      (sub_nonneg.mpr (len_mono hab)))) le_rfl)

end OAI.NumberTheory.BSD.C08.Grade
