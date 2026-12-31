module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitRail

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Real.Cardinality

/-!
# Polynomial approximation on rails

Auxiliary to exterior soft synthesis (F.D8): provider of RailTheory.
 Elements of the reasoning are similar to Slow
(Band.Slow.Base), but here the approximation has to hold right up to the
boundary. In particular we use Z-compactness (countable saturation) rather
than analytic bounds to show uniform approximation for integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false

noncomputable section

open ZoomCalc Ultra Polynomial Set

namespace Rail

variable [Zoom] (r : Rail) {p : ℝ} {t : K}

def pt : ℝ → K := r.dense.choose

theorem pt_mem (i) : r.pt i ∈ r.set := r.dense.choose_spec.1 i

theorem pt_low {i j} (h : i ≠ j) :
    Low (-r.wage) ((r.pt i : KC) - ↑(r.pt j)) := by
  rw [← KC.ofK_sub, low_ofK_iff]
  exact r.dense.choose_spec.2 h

theorem pt_inj : Function.Injective (fun i => (r.pt i : KC)) :=
  fun _ _ e => by_contra fun h => (r.pt_low h).ne_zero (sub_eq_zero.mpr e)

variable (s : Finset ℝ) (f : K → KC)

def interp : KC[X] :=
  Lagrange.interpolate s (fun i => ↑(r.pt i)) (fun i => f (r.pt i))

theorem degree_interp : (r.interp s f).degree < s.card :=
  Lagrange.degree_interpolate_lt _ r.pt_inj.injOn

def basis (t : K) (i : ℝ) : KC := (Lagrange.basis s (fun j => (r.pt j : KC)) i).eval ↑t

theorem eval_interp (t : K) :
    (r.interp s f).eval ↑t = ∑ i ∈ s, f (r.pt i) * r.basis s t i := by
  rw [interp, Lagrange.interpolate_apply, eval_finsetSum]
  simp only [eval_mul, eval_C, basis]

theorem basis_price (ht : t ∈ r.set) (i) :
    Price 0 (r.basis s t i) := by
  rw [basis, Lagrange.basis, eval_prod, ← Finset.sum_const_zero (s := s.erase i)]
  refine Price.prod fun j hj => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    ← neg_add_cancel (-r.wage)]
  refine (r.pt_low (Finset.mem_erase.mp hj).1.symm).inv.mul ?_
  rw [← KC.ofK_sub, price_ofK_iff]
  exact (r.bound ht).sub (r.bound (r.pt_mem j))

variable {r s f}

theorem price_interp (h : ∀ i ∈ s, Price p (f (r.pt i))) (ht : t ∈ r.set) :
    Price p ((r.interp s f).eval ↑t) := by
  rw [eval_interp, ← add_zero p]
  exact Price.sum fun i hi => (h i hi).mul (r.basis_price s ht i)

/-- If there is a low-degree approximation, interpolation is one. -/
theorem error_interp {g : KC[X]} (d : g.degree < s.card)
    (h : ∀ t ∈ r.set, Price p (f t - g.eval ↑t)) (ht : t ∈ r.set) :
    Price p (f t - (r.interp s f).eval ↑t) := by
  have e : r.interp s (fun x => f x - g.eval ↑x) = r.interp s f - g :=
    (map_sub (Lagrange.interpolate s (fun i => (r.pt i : KC))) (fun i => f (r.pt i))
      (fun i => g.eval ↑(r.pt i))).trans (congrArg (_ - ·)
        (Lagrange.eq_interpolate r.pt_inj.injOn d).symm)
  have a := price_interp (s := s) (f := fun x => f x - g.eval ↑x)
    (fun _ _ => h _ (r.pt_mem _)) ht
  rw [e, eval_sub] at a
  exact (h t ht).sub_trans a.sub_symm

theorem of_infinite (hf : r.ok f)
    (h : {i | Price p (f (r.pt i))}.Infinite) :
    ∀ t ∈ r.set, Price p (f t) := by
  obtain ⟨g, hg⟩ := hf p
  obtain ⟨s, hs, e⟩ := h.exists_subset_card_eq (g.natDegree + 1)
  have d : g.degree < s.card :=
    degree_le_natDegree.trans_lt (by rw [e]; exact_mod_cast Nat.lt_succ_self _)
  intro t ht
  have a := error_interp d (f := f) hg ht
  simpa only [sub_add_cancel] using a.add (price_interp (fun _ hi => hs hi) ht)

public theorem uniform_price {ι : Type} (r : Rail) (f : ι → K → KC)
    (slow : ∀ i, r.ok (f i))
    (pt : ∀ t ∈ r.set, ∃ q, ∀ i, Price q (f i t)) :
    ∃ q, ∀ t ∈ r.set, ∀ i, Price q (f i t) := by
  let S (n : ℤ) := {a | ∀ i, Price n (f i (r.pt a))}
  have cover : univ ⊆ ⋃ n, S n := by
    intro a _
    obtain ⟨q, h⟩ := pt _ (r.pt_mem a)
    exact mem_iUnion.mpr ⟨⌊q⌋, fun i => (h i).mono (Int.floor_le q)⟩
  have hn : ¬ ∀ n, (S n).Finite :=
    fun h => not_countable_univ ((countable_iUnion fun n => (h n).countable).mono cover)
  obtain ⟨n, h⟩ := not_forall.mp hn
  exact ⟨n, fun t ht i => of_infinite (slow i)
    (Set.Infinite.mono (fun a (ha : a ∈ S n) => ha i) h) t ht⟩

/-- A simultaneous generic test. -/
theorem test {ι : Type} [Countable ι] {f : ι → K → KC}
    (hf : ∀ i, r.ok (f i)) (p : ℝ) :
    ∃ t ∈ r.set, ∀ i, Price p (f i t) → ∀ x ∈ r.set, Price p (f i x) := by
  let I := {i | ¬ ∀ x ∈ r.set, Price p (f i x)}
  let bad (i : I) := {a | Price p (f i (r.pt a))}
  have h (i : I) : (bad i).Finite := by
    by_contra hn
    exact i.2 (of_infinite (hf i) hn)
  have hn : ¬ univ ⊆ ⋃ i, bad i :=
    fun g => not_countable_univ ((countable_iUnion fun i => (h i).countable).mono g)
  obtain ⟨a, -, ha⟩ := not_subset.mp hn
  refine ⟨_, r.pt_mem a, fun i hi => by_contra fun h => ha ?_⟩
  exact mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩

theorem sub {g} (hf : r.ok f) (hg : r.ok g) :
    r.ok (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

open Filter

theorem of_convs {g : ℕ → K → KC} (hg : ∀ n, r.ok (g n))
    (h : ∀ t ∈ r.set, Convs (fun n => g n t) (f t)) : r.ok f := by
  refine Trolley.close fun p => ?_
  obtain ⟨t, ht, k⟩ := test (fun i : ℕ × ℕ => sub (hg i.1) (hg i.2)) p
  obtain ⟨n, hn⟩ := (h t ht).cauchy p
  refine ⟨_, hg n, fun x hx => ?_⟩
  obtain ⟨m, hm, a⟩ := ((eventually_ge_atTop n).and (h x hx p)).exists
  exact a.sub_symm.sub_trans (k (m, n) (hn m hm n le_rfl) x hx)

theorem inv (hf : r.ok f) (c : KC) (h : ∀ t ∈ r.set, High 0 (c * f t - 1)) :
    r.ok (fun t => (f t)⁻¹) := by
  let d t := c * f t - 1
  have hd : r.ok d := sub (ok.mul (.const c) hf) (.const _)
  let g (n : ℕ) : K → KC :=
    Nat.rec (fun _ => 0) (fun _ g t => c - d t * g t) n
  refine of_convs (g := g) ?_ ?_
  · intro n
    induction n with
    | zero => exact Trolley.const 0
    | succ n ih => exact sub (Trolley.const c) (hd.mul ih)
  intro t ht p
  have ne : f t ≠ 0 :=
    right_ne_zero_of_mul (a := c) (by
      simpa using (ExactPrice.one.low.add (h t ht)).ne_zero)
  obtain ⟨q, hq, a⟩ := h t ht
  obtain ⟨v, b⟩ := exists_price (g 0 t - (f t)⁻¹)
  have k (n : ℕ) : Price (n * q + v) (g n t - (f t)⁻¹) := by
    induction n with
    | zero => simpa using b
    | succ n ih =>
      have e : d t * (f t)⁻¹ = c - (f t)⁻¹ := by
        unfold d
        rw [sub_mul, mul_assoc, mul_inv_cancel₀ ne, mul_one, one_mul]
      change Price _ (c - d t * g n t - _)
      rw [sub_right_comm, ← e, ← mul_sub,
        Nat.cast_succ, add_mul, one_mul, add_comm _ q, add_assoc]
      exact a.mul ih.sub_symm
  obtain ⟨n, hn⟩ := Archimedean.arch (p - v) hq
  rw [nsmul_eq_mul] at hn
  refine (eventually_ge_atTop n).mono fun m hm => (k m).mono ?_
  exact sub_le_iff_le_add.mp (hn.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hq.le))

/-! ## Integration -/

variable {α R : Type} [Reps α R] {U : Set α}

omit [Zoom] in
theorem cover (hU : CompactZ U)
    {P : ℕ → α → Prop} (h : ∀ i, DetectOn U (P i)) (c : ∀ a ∈ U, ∃ i, P i a) :
    ∃ n, ∀ a ∈ U, ∃ i ≤ n, P i a := by
  choose d hd hm using fun i => (h i).tests_mono
  obtain ⟨w, hw⟩ := hU
  obtain ⟨n, hn⟩ := uniformize (fun n x => x ∈ w → ∃ i ≤ n, d i n x) (by
    refine .of_forall (fun x _ _ le a xm => ?_)
    obtain ⟨i, hi, hd⟩ := a xm
    exact ⟨i, hi.trans le, hm _ _ le hd⟩) (by
      intro x
      by_cases hx : Ev (x ∈ w)
      · obtain ⟨a, ha, r⟩ := hw.sound hx
        obtain ⟨i, hp⟩ := c _ ha
        obtain ⟨m, hd⟩ := (hd i ha r).mp hp
        exact ⟨max i m, hd.mono fun h _ =>
          ⟨i, le_max_left .., hm _ _ (le_max_right ..) h⟩⟩
      · exact ⟨0, ev_imp.mpr fun h => (hx h).elim⟩)
  refine ⟨n, fun a ha => ?_⟩
  obtain ⟨x, hx, r⟩ := hw.complete ha
  by_contra! k
  have bad : Ev (∀ i ≤ n, ¬ d i n x) :=
    (eventually_all_finite (finite_Iic n)).mpr fun i hi =>
      ev_not.mpr fun e => k i hi ((hd i ha r).mpr ⟨n, e⟩)
  obtain ⟨_, h, g, b⟩ := (hn.and (hx.and bad)).exists_point
  obtain ⟨i, hi, d⟩ := h _ g
  exact b i hi d

def residual (r : Rail) (s : Finset ℝ) (g : α → K → KC) (a : α) (t : K) :=
  g a t - (r.interp s (g a)).eval ↑t

variable {g : α → K → KC}

theorem lifts_residual (l : ∀ t ∈ r.set, LiftsOn (g · t) U) (ht : t ∈ r.set) :
    LiftsOn (fun a => r.residual s g a t) U := by
  simp only [residual, eval_interp]
  exact (l _ ht).sub (.sum fun i _ => (l _ (r.pt_mem i)).mul (.const _))

/-- Uniformity of polynomial approximation in lifted families. -/
theorem uniform (hU : CompactZ U)
    (hg : ∀ a ∈ U, r.ok (g a)) (l : ∀ t ∈ r.set, LiftsOn (g · t) U) (p : ℝ) :
    ∃ s, ∀ a ∈ U, ∀ t ∈ r.set, Price p (r.residual s g a t) := by
  by_contra! h
  choose s _ card using infinite_univ (α := ℝ) |>.exists_subset_card_eq
  choose a ha x hx bad using fun n => h (s n)
  -- Test all failures on a common parameter value.
  obtain ⟨t, ht, test⟩ := test (f := fun i : ℕ × ℕ => r.residual (s i.2) g (a i.1))
    (fun i => sub (hg _ (ha _)) (Trolley.eval _)) p
  -- Succeeding to strictly above price p at t is detectable. Compactness!
  obtain ⟨n, hn⟩ := cover hU (fun m =>
    DetectOn.high (lifts_residual (s := s m) l ht) p) (by
      intro b hb
      obtain ⟨q, hq⟩ := exists_gt p
      obtain ⟨P, hp⟩ := hg b hb q
      refine ⟨P.natDegree + 1, Price.high (error_interp ?_ hp ht) hq⟩
      rw [card]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  obtain ⟨m, hm, high⟩ := hn _ (ha n)
  -- Pass from m nodes to n nodes using the generic test.
  refine bad n (error_interp ?_ (test (n, m) high.price) (hx n))
  refine (degree_interp ..).trans_le ?_
  rw [card, card]
  exact_mod_cast hm

variable [GenericTheory] {μ : MeasureZ α}

theorem integral_finite [μ.Finite]
    (ha : ∀ a ∈ μ.set, r.ok (g a)) (hi : ∀ t ∈ r.set, LiftsOn (g · t) μ.set) :
    r.ok (fun t => ∫ᶻ a, g a t ∂μ) := by
  intro p
  obtain ⟨q, hq⟩ := exists_price μ.mass
  obtain ⟨s, hs⟩ := uniform μ.compact_set ha hi (p - q)
  refine ⟨r.interp s (fun t => ∫ᶻ a, g a t ∂μ), fun t ht => ?_⟩
  have h := price_integralZ_finite hq (lifts_residual hi ht) (fun a ha => hs a ha t ht)
  simpa only [id_eq, residual, eval_interp, integralZ_sub, integralZ_sum,
    integralZ_mul_const_c, add_sub_cancel] using h

-- Exhaustion argument as in Band.Slow.Base's slow_integralZ.

theorem integral [μ.Local] [he : μ.Exhaust] {f : K → α → KC}
    (ha : ∀ x ∈ μ.set, r.ok (fun t => f t x)) (hi : ∀ t ∈ r.set, IntegrableZ (f t) μ) :
    r.ok (fun t => integralZ μ (f t)) := by
  obtain ⟨s, hs, hs'⟩ := he.witness
  let S (n : ℕ) := ⋃ i : Fin (n + 1), s i
  choose ν hν using fun n => μ.crop (t := S n) (CompactZ.iUnion (fun i => (hs i).1))
    (iUnion_subset (fun i => (hs i).2))
  refine of_convs (g := fun n t => integralZ (ν n) (f t)) ?_ ?_
  · intro n
    let := (hν n).finite
    exact integral_finite (fun _ hx => ha _ ((hν n).subset hx))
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

end Rail

public theorem makeRailTheory [GenericTheory] : RailTheory where
  limit := Rail.of_convs
  integral := Rail.integral
  inv := Rail.inv

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.makeRailTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
