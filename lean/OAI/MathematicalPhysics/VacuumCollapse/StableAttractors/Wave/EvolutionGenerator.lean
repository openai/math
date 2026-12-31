module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Gen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bounds for wave generators

The tame comparison results use A4 (Sob.Products). In particular at high s,
true minus para gains a derivative at the price of a low norm times
a high coefficient bound.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Gen -- internal

open Set MeasureTheory Torus

namespace Mode

theorem one_le_cost (m : Mode) (n : ℕ) : 1 ≤ m.cost n := /-impl-/ cost_one m n

/-- Level up to which we have spatial coefficient bounds. -/
@[expose] def band (m : Mode) (s : ℝ) : ℝ :=
  match m with
  | .raw => max 5 (s-1)
  | .para .. => 5

theorem band_low (m : Mode) (s : ℝ) : 5 ≤ m.band s := by
  cases m
  · exact le_max_left ..
  · exact le_rfl

end Mode

namespace LinearEq
open scoped Price

variable {ι : Type} [Fintype ι]

theorem Bounds.band {a : LinearEq ι} {I : Set ℝ} {m : Mode} {s M N t : ℝ}
    (h : a.Bounds m I s M N) (ht : t ∈ I) :
    Torus.Bd (m.band s) (slice a t) (M+N) := /-impl-/ by
  have lo := (h.low.bd t ht).mono (le_add_of_nonneg_right h.nonneg)
  cases m with
  | para => exact lo
  | raw =>
    simp only [Mode.band]
    rcases le_total 5 (s-1) with hs | hs
    · rw [max_eq_right hs]
      exact (h.high rfl t ht).mono (le_add_of_nonneg_left (zero_le_one.trans h.low.one))
    · rwa [max_eq_left hs]

section Estimates
variable (ι)

/-- Order one. -/
theorem op_gen (s d : ℝ) (hd : 1.5 < d) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {a : LinearEq ι} {t M} (m : Mode),
      (m = .raw → |s-2| ≤ d) → Torus.Bd d (slice a t) M →
      (Y ι).Op s (Y ι) (s-1) (a.gen m t)
        (C * m.cost n ^ n * (1+M)) := /-impl-/ by
  obtain ⟨n, C, hC, h⟩ := op_acc ι s d hd
  refine ⟨n, max 1 C, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro a t M m hm ha
  have H := h m hm ha
  refine (hom_gen ha.has (fun e => by linarith only [(abs_le.mp (hm e)).1])).op ?_
  intro x R hx
  have h₁ := Y.snd_bd hx
  have h₂ := H.bd hx
  rw [show s-2 = s-1-1 by ring] at h₂
  refine (h₁.prod ((HScale.shift_bd (c := -1)).mpr h₂)).mono ?_
  have hp := one_le_pow₀ (cost_one m n) (n := n)
  have := zero_le_one.trans hp
  have := hx.nonneg
  have := ha.nonneg
  rw [mul_add, add_mul, mul_one]
  apply add_le_add (le_mul_of_one_le_left hx.nonneg
    (one_le_mul_of_one_le_of_one_le (le_max_left ..) hp))
  gcongr
  exact le_max_right ..

/-- Dependence on coefficients. -/
theorem op_gen_sub (s d : ℝ) (hd : 1.5 < d) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {a b : LinearEq ι} {t r δ} (m : Mode),
      (m = .raw → |s-2| ≤ d) → Torus.Has d (slice a t) → Torus.Has d (slice b r) →
      Torus.Bd d (slice a t - slice b r) δ →
      (Y ι).Op s (Y ι) (s-1) (fun y => a.gen m t y - b.gen m r y)
        (C * m.cost n ^ n * δ) := /-impl-/ by
  obtain ⟨n, C, hC, h⟩ := op_acc ι s d hd
  refine ⟨n, C, hC, ?_⟩
  intro a b t r δ m hm ha hb he
  have hp : m = .raw → 0 ≤ d + (s-2) := fun e => by price [hm e]
  refine ((hom_gen ha hp).sub (hom_gen hb hp)).op ?_
  intro x R hx
  apply vel (sub_self _)
  rw [show s-1-1 = s-2 by ring]
  have k := (h m hm he).bd hx
  rw [sub_acc ha hb hx.has hp] at k
  exact k

-- begin internal

private theorem rem_core (s d : ℝ) (hl : -2 ≤ s) (hd : max 5 (s-1) ≤ d) :
    ∃ n : ℕ, ∃ C > (0 : ℝ), ∀ {a : LinearEq ι} {t M},
      Torus.Bd d (slice a t) M → ∀ (c : ConeCover 3) (b : ℕ),
      (Y ι).Op (s-1) (Y ι) s (fun y => a.gen .raw t y - a.gen (.para c b) t y)
        (C * c.cost n ^ n * M) := by
  have hp : 0 ≤ d + (s-1-2) := by price
  obtain ⟨n, C, hC, h⟩ := bd_acc_rem ι (s-1) (s-1) d (by price) (by price) (by price) hp
  refine ⟨n, C, hC, ?_⟩
  intro a t M ha c b
  refine ((hom_gen ha.has (fun _ => hp)).sub (hom_gen ha.has (fun _ => hp))).op ?_
  exact fun {_ _} hx => vel (sub_self _) (h c b ha hx)

-- end internal

/-- Remainder gains one derivative. -/
theorem op_rem (s : ℝ) (hl : -2 ≤ s) (hu : s ≤ 6) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {a : LinearEq ι} {t M},
      Torus.Bd 5 (slice a t) M → ∀ (c : ConeCover 3) (b : ℕ),
      (Y ι).Op (s-1) (Y ι) s (fun y => a.gen .raw t y - a.gen (.para c b) t y)
        (C * c.cost n ^ n * M) := /-impl-/ by
  exact rem_core ι s 5 hl (by price)

/-- Remainder at any valid level. -/
theorem op_gen_gain (s : ℝ) (hl : -1 ≤ s) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {a : LinearEq ι} {I M N},
      a.Bounds .raw I s M N → ∀ (c : ConeCover 3) (b : ℕ), ∀ t ∈ I,
      (Y ι).Op (s-1) (Y ι) s (fun x => a.gen .raw t x - a.gen (.para c b) t x)
        (C * c.cost n ^ n * (M+N)) := /-impl-/ by
  obtain ⟨n, C, hC, h⟩ := rem_core ι s _ (by price) le_rfl
  exact ⟨n, C, hC, fun ha c b _ ht => h (ha.band ht) c b⟩

/-- Tame bound: for the high norm of x pay only a low coefficient norm. -/
theorem bd_rem (s : ℝ) (hs : 6 ≤ s) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {a : LinearEq ι} {t M N},
      Torus.Bd 5 (slice a t) M → Torus.Bd (s-1) (slice a t) N →
      ∀ {x R P}, (Y ι).Bd (s-1) x R → (Y ι).Bd 5 x P → ∀ (c : ConeCover 3) (b : ℕ),
      (Y ι).Bd s (a.gen .raw t x - a.gen (.para c b) t x)
        (C * c.cost n ^ n * (M*R+N*P)) := /-impl-/ by
  obtain ⟨n, C, hC, h⟩ := bd_mulD_sub_para_mixed 3 5 (s-1-2) (s-1) (5-2) (s-1)
    (by norm_num) (by norm_num) le_rfl (by linarith) (by norm_num)
  refine ⟨n, factor ι * C, mul_pos (factor_pos ι) hC, ?_⟩
  intro a t M N ha ha' x R P hx hx' c b
  apply vel (sub_self _)
  have := zero_le_one.trans (c.one_le_cost n)
  have := ha.nonneg
  have := ha'.nonneg
  have := hx.nonneg
  have := hx'.nonneg
  rw [mul_assoc (factor ι), mul_assoc (factor ι)]
  exact collect _ (by positivity) (acc_diff_sum .raw (.para c b) (slice a t) x)
    (fun i p => h c b (bd_freq ha i p) (bd_diff hx i p) (bd_freq ha' i p) (bd_diff hx' i p))

end Estimates

variable {a b : LinearEq ι} {t r s : ℝ} {x y : State ι}
variable {I : Set ℝ} {m : Mode}

theorem bar_gen : (Y ι).bar (a.gen m t x) = a.gen m t ((Y ι).bar x) := /-impl-/ by
  refine Prod.ext rfl (funext fun i => ?_)
  change (tor 3).bar (m.acc (slice a t) x i) = m.acc (slice a t) (x.map conjD) i
  rw [acc_sum, acc_sum, HScale.bar_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [diff_map _ (fun j v => (conjD_dp j v).symm)]
  change conjD (m.mul _ _) = _
  have he : ∀ u v : D 3, conjD (m.mul u v) = m.mul (conjD u) (conjD v) := by
    cases m with
    | raw => exact fun _ _ => conjD_mulD ..
    | para => exact fun _ _ => conjD_para ..
  rw [he, freq, conjD_fcr]

theorem local_gen {d : Set (X 3)} (hl : m = .raw → -1 ≤ s)
    (ha : Torus.Has 5 (slice a t)) (hb : Torus.Has 5 (slice b r))
    (he : EqOn (slice a t) (slice b r) (cell d))
    (hx : (Y ι).Has s x) (hy : (Y ι).Has s y) (he' : x.EqIn y d)
    (hm : m.Local d) :
    (a.gen m t x).EqIn (b.gen m r y) d := /-impl-/ by
  refine ⟨he'.2, fun i => ?_⟩
  change EqIn (m.acc _ _ _) (m.acc _ _ _) _
  rw [acc_sum, acc_sum]
  have hs : m = .raw → 0 ≤ 5 + (s-2) := fun e => by linarith [hl e]
  have slow {u v : D 3} (hu : (tor 3).Has 5 u) (hv : (tor 3).Has (s-2) v) :
      Slow (m.mul u v) := by
    cases m with
    | raw => exact hu.slow_mulD hv (hs rfl)
    | para c b => exact Slow.paraproduct c b hu.slow hv.slow
  refine EqIn.sum _ ?_
    (fun p _ => slow (has_freq ha i p) ((diff_op s i p).has hx))
    (fun p _ => slow (has_freq hb i p) ((diff_op s i p).has hy))
  intro p _
  have hc := Complex.continuous_ofReal.comp (weight i p).continuous
  have hf : EqIn (freq i p (slice a t)) (freq i p (slice b r)) d :=
    (eqIn_fc_cont_iff (ha.per.comp _) (hc.comp ha.cont)
      (hb.per.comp _) (hc.comp hb.cont)).mpr
        (fun _ hz => congrArg _ (he (interior_subset_cell _ hz)))
  have hv := diff_rel (EqIn · · d) (fun h j => h.dp j) he'.1 he'.2 i p
  have hf₁ := has_freq ha i p
  have hf₂ := has_freq hb i p
  have hv₁ := (diff_op s i p).has hx
  have hv₂ := (diff_op s i p).has hy
  cases m with
  | raw => exact hf.mulD_sob hv hf₁ hv₁ hf₂ hv₂ (hs rfl) (hs rfl)
  | para => exact EqIn.paraproduct _ hm hf₁.slow hf₂.slow hv₁.slow hv₂.slow hf hv

-- begin internal

open Filter Topology in
private theorem regular (h : a.Valid m I s) :
    (∃ C, ∀ t ∈ I, (Y ι).Op s (Y ι) (s-1) (a.gen m t) C) ∧
    (∀ x, (Y ι).Has s x → (Y ι).ContOn (s-1) (fun t => a.gen m t x) I) := by
  obtain ⟨M, N, h⟩ := h
  -- Leave one spare level in the coefficient bound for compactness.
  let d := m.band s - 1
  have hd : 1.5 < d := by unfold d; price [m.band_low s]
  have hm : m = .raw → |s-2| ≤ d := by
    rintro rfl
    change _ ≤ max 5 (s-1) - 1
    price [h.level rfl]
  have low t ht : Torus.Bd d (slice a t) (M+N) := (h.band ht).lower (sub_le_self _ zero_le_one)
  obtain ⟨n, C, _, hop⟩ := op_gen ι s d hd
  refine ⟨⟨_, fun t ht => hop m hm (low t ht)⟩, ?_⟩
  intro x hx t ht
  obtain ⟨n', C', _, hdiff⟩ := op_gen_sub ι s d hd
  have hf (y : X 3) : ContinuousOn (fun r => slice a r y) I :=
    h.low.cont.comp (X.continuous_cons.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hr => hr)
  have hl : Tendsto (fun r => hnorm d (slice a r - slice a t)) (𝓝[I] t) (𝓝 0) :=
    tendsto_of_pointwise (by price [m.band_low s]) (sub_lt_self _ zero_lt_one)
      (eventually_mem_nhdsWithin.mono (fun _ hp => h.band hp)) (fun y => hf y _ ht)
  have hl' := (hl.const_mul (C' * m.cost n' ^ n')).mul_const ((Y ι).norm s x)
  rw [mul_zero, zero_mul] at hl'
  refine ((hop m hm (low t ht)).has hx).lim_const.of_close ?_ hl'
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have ha := (low r hr).has
  have hb := (low t ht).has
  exact (hdiff m hm ha hb (ha.sub hb).bd).bd hx.bd

-- end internal

namespace Valid

variable (h : a.Valid m I s)
include h

theorem op_gen : ∃ C, ∀ t ∈ I, (Y ι).Op s (Y ι) (s-1) (a.gen m t) C := /-impl-/ (regular h).1

theorem cont_gen {u : ℝ → State ι} (hu : (Y ι).ContOn s u I) :
    (Y ι).ContOn (s-1) (fun p => a.gen m p (u p)) I := /-impl-/ by
  obtain ⟨⟨_, ho⟩, hc⟩ := regular h
  exact hu.op_apply ho hc

theorem intble_gen {u : ℝ → State ι} (hu : (Y ι).Intble s u (volume.restrict I)) :
    (Y ι).Intble (s-1) (fun p => a.gen m p (u p)) (volume.restrict I) := /-impl-/ by
  obtain ⟨⟨_, ho⟩, hc⟩ := regular h
  obtain ⟨_, _, h⟩ := h
  have hi := h.compact.measurableSet
  exact hu.op_apply ((ae_restrict_mem hi).mono ho) (fun x hx => (hc x hx).mble hi)

end LinearEq.Valid

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
