module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
import Mathlib.LinearAlgebra.Lagrange

/-!
# Slow sequences

Analyticity (`Slow`) on a long interval of lattice points;
used in the shear argument (F.D).

This is essentially restriction of an arc. Rounding a generic
test point for the maximum principle, we get uniform control
and hence closure under pointwise limits, uniform interpolation
at lattice points, and preservation by integration.

Finally, slowness under a shift of Fourier modes (possibly with
a twist) is equivalent to exact Fourier-side support at dual width.
See `slow_shift_iff`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Set Filter
open scoped ComplexConjugate

variable [Zoom] {ℓ p q r : ℝ} {t : K} {f g : K → KC}

/-- Lattice interval (long for positive ℓ). -/
@[expose] def Slow.domain (ℓ : ℝ) : Set K := {t | IntK t ∧ High (-ℓ) t}

/-- Analyticity on a lattice interval. -/
@[expose] def Slow (ℓ : ℝ) (f : K → KC) : Prop :=
  ∃ g, Hol g (disc (-ℓ) 0) ∧ EqOn f g (Slow.domain ℓ)

namespace Slow

theorem zero_mem_domain : 0 ∈ domain ℓ := ⟨.zero, .zero⟩

theorem domain_mono (h : r ≤ ℓ) : domain r ⊆ domain ℓ :=
  fun _ ht => ⟨ht.1, ht.2.mono (neg_le_neg h)⟩

theorem congr (hf : Slow ℓ f) (e : EqOn f g (domain ℓ)) : Slow ℓ g :=
  let ⟨_, hh, he⟩ := hf
  ⟨_, hh, e.symm.trans he⟩

theorem mono (hf : Slow ℓ f) (h : r ≤ ℓ) : Slow r f :=
  let ⟨_, hh, he⟩ := hf
  ⟨_, hh.mono (fun _ ht => mem_disc.mpr ((mem_disc.mp ht).mono (neg_le_neg h))),
   he.mono (domain_mono h)⟩

theorem of_hol (h : Hol f (disc (-ℓ) 0)) : Slow ℓ f :=
  ⟨_, h, fun _ _ => rfl⟩

theorem const (a : KC) : Slow ℓ (fun _ => a) := of_hol (.const _)

theorem id : Slow ℓ (fun t => KC.ofK t) := of_hol fun _ h _ => h.ofK

theorem add (hf : Slow ℓ f) (hg : Slow ℓ g) : Slow ℓ (fun t => f t + g t) :=
  let ⟨_, h, ef⟩ := hf
  let ⟨_, i, eg⟩ := hg
  ⟨_, h.add i, fun _ ht => congrArg₂ _ (ef ht) (eg ht)⟩

theorem neg (hf : Slow ℓ f) : Slow ℓ (fun t => -f t) :=
  let ⟨_, h, e⟩ := hf
  ⟨_, h.neg, fun _ ht => congrArg _ (e ht)⟩

theorem sub (hf : Slow ℓ f) (hg : Slow ℓ g) : Slow ℓ (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Slow ℓ f) (hg : Slow ℓ g) : Slow ℓ (fun t => f t * g t) :=
  let ⟨_, h, ef⟩ := hf
  let ⟨_, i, eg⟩ := hg
  ⟨_, h.mul i, fun _ ht => congrArg₂ _ (ef ht) (eg ht)⟩

theorem «conj» (hf : Slow ℓ f) : Slow ℓ (fun t => conj (f t)) := by
  obtain ⟨g, h, e⟩ := hf
  refine ⟨fun t => conj (g t), ?_, fun _ ht => congrArg _ (e ht)⟩
  intro u hu d
  have hv := arc_kc_iff.mp (h hu d)
  simp only [arc_kc_iff, KC.conj_re, KC.conj_im]
  exact ⟨hv.1, hv.2.neg⟩

theorem of_nonpos (h : ℓ ≤ 0) : Slow ℓ f := by
  refine (const (f 0)).congr ?_
  intro t ht
  have e := (ht.2.mono (neg_nonneg.mpr h)).abs_lt_mon
  rw [mon_zero, abs_lt] at e
  refine congrArg f ?_
  apply le_antisymm
  · by_contra! g
    exact (not_le.mpr e.1) (le_neg_iff_add_nonpos_right.mpr (ht.1.add_one_le .zero g))
  · by_contra! g
    exact (not_le.mpr e.2) (by simpa using IntK.zero.add_one_le ht.1 g)

theorem sum {ι : Type*} {s : Finset ι} {f : K → ι → KC}
    (h : ∀ i ∈ s, Slow ℓ (fun t => f t i)) :
    Slow ℓ (fun t => ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

/-! ## Rounded maximum test -/

variable {ι : Type}

private theorem scale_arc (h : Hol g (disc (-ℓ) 0)) :
    Arc (fun t => g (mon (-ℓ) * t)) := by
  simpa only [smul_eq_mul, zero_add, mul_comm] using h.line (.mon (-ℓ))

private theorem scale_inv (ℓ t) : mon (-ℓ) * (mon ℓ * t) = t := by
  rw [← mul_assoc, ← mon_add, neg_add_cancel, mon_zero, one_mul]

private theorem scale_price (ht : Price (-r) t) (ℓ : ℝ) :
    Price (ℓ-r) (mon ℓ * t) :=
  (Price.mon _).mul ht

private theorem unscale_price (ht : Price (ℓ-r) t) :
    Price (-r) (mon (-ℓ) * t) := by
  simpa only [sub_eq_add_neg, neg_add_cancel_left] using (Price.mon (-ℓ)).mul ht

private theorem mem_outer (ht : Price (-r) t) (hr : r < ℓ) : t ∈ disc (-ℓ) (0 : K) :=
  mem_disc.mpr (by rw [sub_zero]; exact ht.high (neg_lt_neg hr))

private theorem price_floor (t : K) : Price 0 (t - t.floor) := by
  apply (Price.one (A := K)).of_abs_le
  rw [abs_one, abs_of_nonneg (sub_nonneg.mpr (K.floor_le t))]
  exact (sub_lt_iff_lt_add'.mpr (K.lt_floor_add_one t)).le

variable [ArcTheory]

private theorem rounded_test [Countable ι] {g : ι → K → KC}
    (hg : ∀ i, Hol (g i) (disc (-ℓ) 0)) (hr : 0 < r) (hr' : r < ℓ) :
    ∃ t ∈ domain ℓ, Price (-r) t ∧
      ∀ i p, Price p (g i t) → ∀ u, Price (-r) u → Price p (g i u) := by
  obtain ⟨v, hv, h⟩ := arc_exists_test (fun i => scale_arc (hg i)) (sub_pos.mpr hr')
  let t := mon (-ℓ) * v
  have ht : Price (-r) t := unscale_price hv.price
  have hd : High (-r) (t.floor - t) := (price_floor t).sub_symm.high (neg_neg_of_pos hr)
  have near {u} (hu : High (-r) (u-t)) : Price (-r) u := by
    simpa only [sub_add_cancel] using hu.price.add ht
  refine ⟨_, ⟨IntK.floor _, (near hd).high (neg_lt_neg hr')⟩, near hd, fun i p hf => ?_⟩
  have e {q} (hq : Price q (g i t)) (u) (hu : Price (-r) u) : Price q (g i u) := by
    simpa only [scale_inv] using h i q hq _ (scale_price hu ℓ)
  apply e
  by_cases h0 : g i t = 0
  · rw [h0]
    exact .zero
  obtain ⟨q, hq⟩ := exists_exact h0
  have hg' : Hol (g i) (disc (-r) t) :=
    (hg i).mono fun _ hu => mem_outer (near (mem_disc.mp hu)) hr'
  have hdiff := hg'.price_sub_disc (fun _ hu => e hq.price _ (near (mem_disc.mp hu)))
    (mem_disc.mpr hd) (by simp) (price_floor t).sub_symm
  rw [add_zero, sub_neg_eq_add] at hdiff
  have hl := hq.low.add (hdiff.high (lt_add_of_pos_right _ hr))
  rw [add_sub_cancel] at hl
  exact hq.price.mono (hf.le hl)

private theorem uniform_bound {g : ι → K → KC}
    (hg : ∀ i, Hol (g i) (disc (-ℓ) 0))
    (hb : ∀ t ∈ domain ℓ, ∃ p, ∀ i, Price p (g i t))
    (hr : 0 < r) (hr' : r < ℓ) :
    ∃ p, ∀ i t, Price (-r) t → Price p (g i t) := by
  by_contra! hh
  choose i t ht hh using fun n : ℕ => hh (-n)
  obtain ⟨u, hu, -, h⟩ := rounded_test (fun n => hg (i n)) hr hr'
  obtain ⟨p, hp⟩ := hb u hu
  obtain ⟨n, hn⟩ := exists_nat_gt (-p)
  exact hh n ((h n p (hp _) _ (ht n)).mono (neg_lt.mp hn).le)

omit [ArcTheory] in
private theorem find_disc (hℓ : 0 < ℓ) (ht : High (-ℓ) t) :
    ∃ r, 0 < r ∧ r < ℓ ∧ Price (-r) t := by
  obtain ⟨p, hp, ht⟩ := ht
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hℓ (neg_lt.mp hp))
  exact ⟨r, (max_lt_iff.mp hr).1, hr', ht.mono (neg_lt.mp (max_lt_iff.mp hr).2).le⟩

end Slow

open Slow (domain find_disc rounded_test)

variable [ArcTheory]

theorem slow_of_convs {a : ℕ → K → KC}
    (ha : ∀ n, Slow ℓ (a n))
    (h : ∀ t ∈ domain ℓ, Convs (fun n => a n t) (f t)) : Slow ℓ f := by
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · exact .of_nonpos hℓ
  choose g hg he using ha
  have hc (t) (ht : t ∈ domain ℓ) : Convs (fun n => g n t) (f t) := by
    rw [← show (fun n => a n t) = _ from funext fun n => he n ht]
    exact h t ht
  have ex (t) (ht : t ∈ disc (-ℓ) (0 : K)) :
      ∃ y, Convs (fun n => g n t) y := by
    obtain ⟨r, hr, hr', ht⟩ := find_disc hℓ (t := t) (by simpa only [mem_disc, sub_zero] using ht)
    obtain ⟨u, hu, -, e⟩ := rounded_test (fun z : ℕ × ℕ => (hg z.1).sub (hg z.2)) hr hr'
    refine PriceCauchy.complete fun p => ?_
    obtain ⟨n, hn⟩ := (hc u hu).cauchy p
    exact ⟨n, fun i hi j hj => e (i,j) p (hn i hi j hj) _ ht⟩
  choose! G hG using ex
  refine ⟨G, fun _ hv d => arc_of_convs (fun n => hg n hv d) (fun _ ht => hG _ (d ht)), ?_⟩
  exact fun _ ht => LimZ.uniq (hc _ ht)
    (hG _ (mem_disc.mpr (by rw [sub_zero]; exact ht.2)))

theorem slow_of_approx
    (h : ∀ r, 0 < r → r < ℓ → ∀ p, ∃ g, Slow ℓ g ∧
      ∀ t, IntK t → Price (-r) t → Price p (f t - g t)) :
    Slow ℓ f := by
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · exact .of_nonpos hℓ
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictMono_tendsto' hℓ
  choose g hg he using fun n => h (r n) (hr n).1 (hr n).2 n
  refine slow_of_convs hg (fun t ht p => ?_)
  obtain ⟨s, -, hs, ht'⟩ := find_disc hℓ ht.2
  filter_upwards [hr'.eventually (le_mem_nhds hs),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p)] with n hn hp
  exact (he n t ht.1 (ht'.mono (neg_le_neg hn))).sub_symm.mono hp

/-! ## Interpolation -/

namespace Slow
section
omit [ArcTheory]
open Polynomial
variable {n : ℕ} {x : Fin n → K}

private theorem exists_step (hr : 0 ≤ r) : ∃ a, IntK a ∧ ExactPrice (-r) a := by
  rcases hr.eq_or_lt with h | h
  · exact ⟨1, .one, by rw [← h, neg_zero]; exact .one⟩
  refine ⟨_, IntK.floor (mon (-r)), ?_⟩
  have hh := (ExactPrice.mon (-r)).sub ((price_floor (mon (-r))).high (neg_neg_of_pos h))
  rwa [sub_sub_cancel] at hh

private theorem basis_price (hx : ∀ i, Price p (x i))
    (h : ∀ i j, i ≠ j → ExactPrice p (x i - x j))
    (i : Fin n) (ht : Price p t) :
    Price 0 ((Lagrange.basis Finset.univ x i).eval t) := by
  rw [Lagrange.basis, eval_prod, ← Finset.sum_const_zero (s := Finset.univ.erase i)]
  refine .prod fun j hj => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, ← neg_add_cancel p]
  exact (h i j (Finset.mem_erase.mp hj).1.symm).low.inv.mul (ht.sub (hx j))

private theorem basis_exact (hi : Function.Injective x)
    (c : ℕ → KC) (a t : K) :
    (∑ j ∈ Finset.range n, (a*t)^j • c j) =
      ∑ i, (Lagrange.basis Finset.univ x i).eval t •
        (∑ j ∈ Finset.range n, (a*x i)^j • c j) := by
  simp only [Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hd : ((X : Polynomial K)^j).degree < n := by
    rw [degree_X_pow]; exact_mod_cast Finset.mem_range.mp hj
  have hi : InjOn x ↑(Finset.univ : Finset (Fin n)) := hi.injOn
  have e := congrArg (eval t) (Lagrange.eq_interpolate (f := X^j) hi (by simpa using hd))
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at e
  rw [mul_pow, e, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_pow, mul_comm, mul_smul]

end
end Slow

open Slow in
theorem slow_interp {ι : Type} {f : ι → K → KC}
    (hf : ∀ i, Slow ℓ (f i)) (hb : ∀ t ∈ domain ℓ, ∃ p, ∀ i, Price p (f i t))
    (hr : 0 ≤ r) (hr' : r < ℓ) (p : ℝ) :
    ∃ (n : ℕ) (u : Fin n → K) (P : Fin n → Polynomial K),
      (∀ j, IntK (u j) ∧ Price (-r) (u j)) ∧
      (∀ j t, Price (-r) t → Price 0 ((P j).eval t)) ∧
      ∀ i t, IntK t → Price (-r) t → Price p (f i t - ∑ j, (P j).eval t • f i (u j)) := by
  choose g hg he using hf
  have hb' : ∀ t ∈ domain ℓ, ∃ p, ∀ i, Price p (g i t) := by
    intro t ht
    simpa only [fun i => he i ht] using hb t ht
  obtain ⟨s, hs, hs'⟩ := exists_between hr'
  obtain ⟨q, hq⟩ := uniform_bound hg hb' (hr.trans_lt hs) hs'
  have hrs : ℓ-s < ℓ-r := by gcongr
  obtain ⟨n, hn⟩ := Archimedean.arch (p-q) (sub_pos.mpr hrs)
  rw [nsmul_eq_mul] at hn
  obtain ⟨a, ha, ha'⟩ := exists_step hr
  let u : Fin n → K := fun i => a * i.val
  have hu (i) : Price (-r) (u i) := by
    simpa only [add_zero] using ha'.price.mul (.natCast i.val)
  have hu' (i) : IntK (u i) := ha.mul (.natCast _)
  have hd (i j) (h : i ≠ j) : ExactPrice (-r) (u i - u j) := by
    have h' : (i.val : ℝ) - j.val ≠ 0 :=
      sub_ne_zero.mpr (CharZero.cast_injective.ne (Fin.val_injective.ne h))
    simpa only [add_zero, map_sub, map_natCast, mul_sub] using ha'.mul (.real h')
  have hi : Function.Injective u := fun i j he =>
    by_contra fun h => (hd i j h).ne_zero (sub_eq_zero.mpr he)
  refine ⟨n, u, Lagrange.basis Finset.univ u, fun i => ⟨hu' i, hu i⟩,
    fun j _ => basis_price hu hd j, fun i => ?_⟩
  let c := coeffZ (fun t => g i (mon (-ℓ) * t))
  have e t (ht : IntK t) (ht' : Price (-r) t) :
      Price p (f i t - ∑ j ∈ Finset.range n, (mon ℓ*t)^j • c j) := by
    have d := ((scale_arc (hg i)).price_sub_sum_range_of_bound (sub_pos.mpr hs')
      (fun _ hx => hq i _ (unscale_price hx)) hrs.le (scale_price ht' ℓ) n).mono
        (sub_le_iff_le_add'.mp hn)
    rw [he i ⟨ht, ht'.high (neg_lt_neg hr')⟩]
    simpa only [scale_inv] using d
  intro t ht ht'
  apply (e t ht ht').sub_trans
  rw [basis_exact hi, ← Finset.sum_sub_distrib]
  refine Price.sum fun j _ => ?_
  rw [← smul_sub, ← zero_add p]
  exact (basis_price hu hd j ht').smul (e _ (hu' j) (hu j)).sub_symm

theorem slow_of_linear {ι : Type} {f : ι → K → KC} {g : K → KC}
    (hf : ∀ i, Slow ℓ (f i)) (hb : ∀ t ∈ domain ℓ, ∃ p, ∀ i, Price p (f i t))
    (h : ∀ p : ℝ, ∃ q, ∀ (n : ℕ) (t : K) (u c : Fin n → K),
      t ∈ domain ℓ → (∀ j, u j ∈ domain ℓ) → (∀ j, Price 0 (c j)) →
      (∀ i, Price q (f i t - ∑ j, c j • f i (u j))) →
      Price p (g t - ∑ j, c j • g (u j))) :
    Slow ℓ g := by
  apply slow_of_approx
  intro r hr hr' p
  obtain ⟨q, h⟩ := h p
  obtain ⟨n, u, P, hu, hP, e⟩ := slow_interp hf hb hr.le hr' q
  refine ⟨fun t => ∑ j, (P j).eval t • g (u j), .sum ?_, fun t ht ht' => ?_⟩
  · intro j _
    apply Slow.of_hol
    intro v hv _
    refine Arc.smul ?_ (.const _)
    simp only [Polynomial.eval_eq_sum_range]
    exact Arc.sum fun _ _ => .mul (.const _) (hv.pow _)
  · exact h n t u _ ⟨ht, ht'.high (neg_lt_neg hr')⟩
      (fun j => ⟨(hu j).1, (hu j).2.high (neg_lt_neg hr')⟩)
      (fun j => hP j t ht') (fun i => e i t ht ht')

/-! ## Integration -/

section
variable [GenericTheory] {α R : Type} [Reps α R] {μ : MeasureZ α} {f : K → α → KC}

theorem slow_integralZ_finite [μ.Finite]
    (ha : ∀ x ∈ μ.set, Slow ℓ (fun t => f t x)) (hi : ∀ t ∈ domain ℓ, LiftsOn (f t) μ.set) :
    Slow ℓ (fun t => integralZ μ (f t)) := by
  obtain ⟨q, hq⟩ := exists_price μ.mass
  refine slow_of_linear (fun x : μ.set => ha x x.2) ?_ ?_
  · intro t ht
    obtain ⟨p, hp⟩ := μ.compact_set.exists_price_image (hi t ht)
    exact ⟨p, fun x => hp x x.2⟩
  · intro p
    refine ⟨p-q, fun n t u c ht hu _ h => ?_⟩
    have hl (j) := (LiftsOn.const (c j)).smul (hi _ (hu j))
    have hp := price_integralZ_finite hq ((hi _ ht).sub
      (LiftsOn.sum (s := Finset.univ) (fun j _ => hl j))) (fun x hx => h ⟨x, hx⟩)
    rw [add_sub_cancel, integralZ_sub, integralZ_sum] at hp
    simpa only [integralZ_smul] using hp

theorem slow_integralZ [μ.Local] [he : μ.Exhaust]
    (ha : ∀ x ∈ μ.set, Slow ℓ (fun t => f t x)) (hi : ∀ t ∈ domain ℓ, IntegrableZ (f t) μ) :
    Slow ℓ (fun t => integralZ μ (f t)) := by
  obtain ⟨s, hs, hs'⟩ := he.witness
  let S (n : ℕ) := ⋃ i : Fin (n+1), s i
  choose ν hν using fun n => μ.crop (t := S n) (CompactZ.iUnion (fun i => (hs i).1))
    (iUnion_subset (fun i => (hs i).2))
  refine slow_of_convs (a := fun n t => integralZ (ν n) (f t)) ?_ ?_
  · intro n
    let := (hν n).finite
    exact slow_integralZ_finite (fun _ hx => ha _ ((hν n).subset hx))
      (fun t ht => (hi t ht).lifts.mono (hν n).subset)
  · intro t ht
    obtain ⟨hh, u, hu, hu', h⟩ := hi t ht
    obtain ⟨n, hn⟩ := hs' u hu hu'
    intro p
    filter_upwards [eventually_ge_atTop n] with m hm
    have e := (hν m).integral hh fun x hx hne =>
      mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hm⟩, hn (h x hx hne)⟩
    simp only [e, sub_self]
    exact .zero

end

/-! ## Phases -/

theorem Slow.price_sub (hf : Slow ℓ f) (hℓ : 0 < ℓ)
    (hb : ∀ t ∈ domain ℓ, Price p (f t))
    {t u} (ht : t ∈ domain ℓ) (hu : u ∈ domain ℓ) (hd : Price q (t-u)) :
    Price (p+q+ℓ) (f t - f u) := by
  obtain ⟨g, hg, e⟩ := hf
  have hp (v) (hv : v ∈ disc (-ℓ) (0 : K)) : Price p (g v) := by
    rw [mem_disc, sub_zero] at hv
    obtain ⟨r, hr, hr', hv⟩ := find_disc hℓ hv
    obtain ⟨w, hw, -, h⟩ := rounded_test (fun _ : Unit => hg) hr hr'
    exact h () p (by rw [← e hw]; exact hb w hw) v hv
  rw [e ht, e hu, ← sub_neg_eq_add]
  exact hg.price_sub_disc hp (mem_disc.mpr (by rw [sub_zero]; exact ht.2))
    (mem_disc.mpr (by rw [sub_zero]; exact hu.2)) hd

variable {a : K}

omit [ArcTheory] in
theorem price_wave_sub_one_iff :
    Price p (KC.wave a - 1) ↔ ∃ z, IntK z ∧ Price p (a-z) := by
  constructor
  · intro h
    obtain ⟨z, hz, hn⟩ := IntK.exists_nearest a
    refine ⟨z, hz, (price_norm_iff.mpr h).of_abs_le ?_⟩
    have d := KC.wave_lower hn
    rw [KC.wave_sub_int a hz] at d
    exact d.trans (le_abs_self _)
  · rintro ⟨z, hz, hp⟩
    simpa only [hz.wave_eq_one] using hp.wave_sub

theorem slow_wave_iff [ElemTheory] (hℓ : 0 < ℓ) :
    Slow ℓ (fun t => KC.wave (t*a)) ↔ ∃ z, IntK z ∧ Price ℓ (a-z) := by
  constructor
  · intro h
    apply price_wave_sub_one_iff.mp
    have h1 : (1 : K) ∈ domain ℓ := ⟨.one, Price.one.high (neg_neg_of_pos hℓ)⟩
    have hd : Price 0 ((1 : K)-0) := by rw [sub_zero]; exact .one
    simpa using h.price_sub hℓ (fun _ _ => .wave _) h1 Slow.zero_mem_domain hd
  · rintro ⟨z, hz, hp⟩
    refine ⟨fun t => KC.wave (t*(a-z)), ?_, ?_⟩
    · intro v hv d
      have hx (t) (ht : t ∈ delta) : Price 0 (v t*(a-z)) := by
        have h := mem_disc.mp (d ht)
        rw [sub_zero] at h
        simpa only [neg_add_cancel] using h.price.mul hp
      exact (hv.mul (.const _)).wave (fun t ht => (hx _ ht).sub (hx _ zero_mem_delta))
    · intro t ht
      dsimp only
      rw [mul_sub, KC.wave_sub_int _ (ht.1.mul hz)]

/-! ## Shear ↔ satellite constraint -/

section
variable [GenericTheory] [IntegrationTheory] [FourierTheory]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem slow_synthZ_iff {f : K → A → KC}
    (hf : ∀ t ∈ domain ℓ, LiftsOn (f t) gridZ.set)
    (hs : ∀ t ∈ domain ℓ, GridSupportZ (f t)) :
    (∀ x, Slow ℓ (fun t => synthZ (f t) x)) ↔
    ∀ j, CartInt j → Slow ℓ (fun t => f t j) := by
  constructor
  · intro h j hj
    have h1 : Slow ℓ (fun t => fourierCoeffZ (synthZ (f t)) j) := by
      simp only [fourierCoeffZ_apply, smul_eq_mul]
      refine slow_integralZ_finite (fun x _ => .mul (.const _) (h x)) ?_
      exact fun t ht => .mul ((LiftsOn.const _).pairZ .id).wave
        ((lifts_synthZ (hf _ ht) (hs _ ht)).mono (subset_univ _))
    exact h1.congr fun _ ht => fourierCoeffZ_synthZ (hf _ ht) (hs _ ht) hj
  · intro h x
    simp only [synthZ_apply, smul_eq_mul]
    refine slow_integralZ (fun j hj => .mul (.const _) (h j hj)) ?_
    intro t ht
    obtain ⟨p, hp⟩ := hs t ht
    exact integrableZ_gridZ.mpr
      ⟨.mul (LiftsOn.id.pairZ (.const _)).wave (hf _ ht),
       p, fun _ hj hn => hp _ hj (right_ne_zero_of_mul hn)⟩

theorem slow_shift_iff [ElemTheory] {f : A → KC} {a : A} {u : K}
    (hℓ : 0 < ℓ) (hf : LiftsOn f gridZ.set) (hs : GridSupportZ f) (ha : CartInt a) :
    (∀ j, CartInt j → Slow ℓ (fun t => KC.wave (t*u) * f (j+t•a))) ↔
    ∀ x, synthZ f x ≠ 0 → Price ℓ (KC.wave (pairZ a x - u) - 1) := by
  have hi (t) (ht : t ∈ domain ℓ) : CartInt (t • a) := by
    intro i
    rw [map_smul, Pi.smul_apply]
    exact ht.1.mul (ha i)
  let g t j := KC.wave (t*u) * f (j+t•a)
  have hg (t) (ht : t ∈ domain ℓ) : LiftsOn (g t) gridZ.set :=
    .mul (.const _) (hf.comp (.add .id (.const _))
      (fun _ hj => CartInt.add hj (hi _ ht)))
  have hg' (t) (ht : t ∈ domain ℓ) : GridSupportZ (g t) := by
    obtain ⟨p, hp⟩ := hs
    obtain ⟨q, hq⟩ := exists_price (t • a)
    refine ⟨min p q, fun j hj hn => ?_⟩
    have h := hp _ (hj.add (hi _ ht)) (right_ne_zero_of_mul hn)
    simpa only [add_sub_cancel_right] using
      (h.mono (min_le_left p q)).sub (hq.mono (min_le_right p q))
  rw [← slow_synthZ_iff hg hg']
  refine forall_congr' fun x => ?_
  rw [price_wave_sub_one_iff, ← slow_wave_iff hℓ]
  have e (t) (ht : t ∈ domain ℓ) :
      synthZ (g t) x = conj (KC.wave (t*(pairZ a x-u))) * synthZ f x := by
    change synthZ (fun j => KC.wave (t*u) • f (j+t•a)) x = _
    rw [synthZ_smul, synthZ_translate hf hs (hi _ ht), smul_eq_mul, smul_eq_mul,
      ← mul_assoc, waveZ, ← KC.wave_add, KC.conj_wave, pairZ_neg_left, pairZ_smul_left,
      mul_sub, neg_sub, sub_eq_add_neg]
  constructor
  · intro h hn
    refine (h.mul (.const (synthZ f x)⁻¹)).conj.congr ?_
    intro t ht
    dsimp only
    rw [e _ ht, mul_inv_cancel_right₀ hn, starRingEnd_self_apply]
  · intro h
    by_cases hz : synthZ f x = 0
    · exact (Slow.const 0).congr fun t ht => by dsimp only; rw [e _ ht, hz, mul_zero]
    · exact ((h hz).conj.mul (.const _)).congr fun _ ht => (e _ ht).symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
