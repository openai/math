module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Lagrange

/-!
# Proof of the analytic arc calculus

Key device: given countably many arcs there is a **single** test
parameter realizing the Gauss maximum for every arc simultaneously.
Indeed by Lagrange interpolation a generic real multiple of `mon r`
works. This gives a very strong closure property: pointwise sequential
limits of arcs are arcs!

For example, to divide by the variable, take a sequence of approximating
polynomials, divide those first (after subtracting the constants), then
the results are pointwise Cauchy off zero; hence also at zero and the
limit is the arc we want. Iterating leads to Taylor expansions in one
variable.

In two variables, separate analyticity suffices: Taylor coefficients
in the second variable are arcs in the first (pointwise limits again).
Thus evaluating on the diagonal gives a pointwise limit of arcs.
This principle also helps with derivative identities; e.g. mixed
derivatives agree by taking double difference quotients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

noncomputable section

section
open scoped FastAdd
open Filter Set

section
variable [Zoom] {p q r : ℝ}
variable {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-! ## Lagrange interpolation -/

def node (r a : ℝ) := mon r * K.real a

theorem price_node (r a : ℝ) : Price r (node r a) := by
  simpa only [add_zero, node] using (Price.mon r).mul (.real a)

theorem exact_node {a : ℝ} (ha : a ≠ 0) : ExactPrice r (node r a) := by
  simpa only [add_zero, node] using (ExactPrice.mon r).mul (.real ha)

theorem exact_node_sub {a b : ℝ} (ha : a ≠ b) :
    ExactPrice r (node r a - node r b) := by
  simpa only [node, map_sub, mul_sub] using exact_node (r := r) (sub_ne_zero.mpr ha)

section
open Polynomial
variable {n : ℕ} {a : Fin n → ℝ}

def basisPoly (r : ℝ) (a : Fin n → ℝ) :=
  Lagrange.basis Finset.univ (fun i => node r (a i))

theorem basis_price (ha : Function.Injective a) (i : Fin n) {t} (ht : Price r t) :
    Price 0 ((basisPoly r a i).eval t) := by
  rw [basisPoly, Lagrange.basis, eval_prod]
  rw [← Finset.sum_const_zero (s := Finset.univ.erase i)]
  apply Price.prod
  intro j hj
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C]
  have hij := ha.ne (Finset.mem_erase.mp hj).1.symm
  simpa only [neg_add_cancel] using
    (exact_node_sub (r := r) hij).low.inv.mul (ht.sub (price_node _ _))

theorem basis_eval (r : ℝ) (ha : Function.Injective a)
    {P : Polynomial K} (hd : P.degree < n) (t) :
    P.eval t = ∑ i, P.eval (node r (a i)) * (basisPoly r a i).eval t := by
  have hi : InjOn (fun i => node r (a i)) ↑(Finset.univ : Finset (Fin n)) := by
    intro i _ j _ e
    by_contra h
    exact (exact_node_sub (ha.ne h)).ne_zero (sub_eq_zero.mpr e)
  have e := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate (f := P) hi (by simpa using hd))
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, basisPoly] using e

end

/-- If the bound holds at infinitely many nodes it holds everywhere on the
closed disc. -/
theorem nodes_bound {f : K → A} (h : Arc f) (hr : 0 < r)
    (hp : {a | Price p (f (node r a))}.Infinite)
    (t) (ht : Price r t) : Price p (f t) := by
  refine Cart.price_iff.mpr fun j => ?_
  obtain ⟨P, hP⟩ := Cart.arc_iff.mp h j r hr p
  let n := P.natDegree + 1
  have hd : P.degree < n := Polynomial.degree_le_natDegree.trans_lt
    (by exact_mod_cast Nat.lt_succ_self _)
  let e := hp.natEmbedding _
  let a : Fin n → ℝ := fun i => e i
  have ha : Function.Injective a :=
    Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  have hn (i) : Price p (P.eval (node r (a i))) := by
    have hn : Price p (f (node r (a i))) := (e i).2
    simpa only [sub_add_cancel] using
      (hP _ (price_node _ (a i))).sub_symm.add (Cart.price_iff.mp hn j)
  have hb : Price p (P.eval t) := by
    rw [basis_eval r ha hd]
    refine .sum fun i _ => ?_
    simpa only [add_zero] using (hn i).mul (basis_price ha i ht)
  simpa only [sub_add_cancel] using (hP _ ht).add hb

/-! ## Maximum principle and pointwise limits -/

theorem arc_test {ι : Type} [Countable ι] {f : ι → K → A} (h : ∀ i, Arc (f i))
    (hr : 0 < r) :
    ∃ t, ExactPrice r t ∧ ∀ i p, Price p (f i t) → ∀ u, Price r u → Price p (f i u) := by
  let G (i : ι) (q : ℚ) := {a | Price q (f i (node r a))}
  -- Avoid all the countable sets in this family.
  let U := ⋃ i, ⋃ q, ⋃ (_ : (G i q).Countable), G i q
  have hc : U.Countable :=
    countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun hc => hc
  obtain ⟨a, ha⟩ : ∃ a, a ∉ insert 0 U := by
    by_contra! hn
    exact not_countable_univ ((hc.insert 0).mono fun a _ => hn a)
  refine ⟨_, exact_node (a := a) (fun e => ha (.inl e)), fun i p ht u hu => ?_⟩
  by_contra hn
  obtain ⟨s, hs, hn⟩ := not_price_iff.mp hn
  obtain ⟨q, hs, hq⟩ := exists_rat_btwn hs
  have hinf : (G i q).Infinite := fun hf => ha (.inr
    (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hf.countable, ht.mono hq.le⟩⟩⟩))
  exact hn ((nodes_bound (h i) hr hinf u hu).high hs)

theorem arc_uniform {ι : Type} {f : ι → K → A} (h : ∀ i, Arc (f i))
    (hb : ∀ t ∈ delta, ∃ p, ∀ i, Price p (f i t)) (hr : 0 < r) :
    ∃ p, ∀ t, Price r t → ∀ i, Price p (f i t) := by
  by_contra! hn
  choose t ht i hn using fun n : ℕ => hn (-n)
  obtain ⟨u, hu, e⟩ := arc_test (fun n => h (i n)) hr
  obtain ⟨p, hp⟩ := hb u (hu.price.high hr)
  obtain ⟨n, hneg⟩ := exists_nat_gt (-p)
  exact hn n ((e n p (hp _) _ (ht n)).mono (neg_lt.mp hneg).le)

theorem uniform_cauchy {g : ℕ → K → A} (hg : ∀ n, Arc (g n))
    (hc : ∀ t ∈ delta, t ≠ 0 → PriceCauchy (fun n => g n t)) (hr : 0 < r) (p : ℝ) :
    ∃ n, ∀ i ≥ n, ∀ j ≥ n, ∀ u, Price r u → Price p (g i u - g j u) := by
  obtain ⟨t, ht, h⟩ := arc_test (fun z : ℕ × ℕ => (hg z.1).sub (hg z.2)) hr
  obtain ⟨n, hc⟩ := hc t (ht.price.high hr) ht.ne_zero p
  exact ⟨n, fun i hi j hj => h (i,j) p (hc i hi j hj)⟩

section
variable {f : K → A}

theorem arc_seq {g : ℕ → K → A} (hg : ∀ n, Arc (g n))
    (h : ∀ t ∈ delta, Convs (fun n => g n t) (f t)) : Arc f := by
  apply arc_of_approx
  intro r hr p
  obtain ⟨n, hc⟩ := uniform_cauchy hg (fun t ht _ => (h t ht).cauchy) hr p
  refine ⟨_, hg n, fun t ht => (h t (ht.high hr)).sub_price ?_⟩
  exact eventually_atTop.mpr ⟨n, fun i hi => hc i hi n le_rfl t ht⟩

theorem arc_lim {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {g : ι → K → A} (hg : ∀ᶠ i in l, Arc (g i))
    (h : ∀ t ∈ delta, LimZ l (fun i => g i t) (f t)) : Arc f := by
  obtain ⟨u, hu, hg⟩ := exists_seq_forall_of_frequently hg.frequently
  exact arc_seq hg fun t ht => (h t ht).comp hu

end

/-! ## Composition and division by variable -/

section
open Polynomial

theorem poly_seq {f : K → K} (hf : Arc f) :
    ∃ P : ℕ → Polynomial K, ∀ t ∈ delta, LimZ atTop (fun n => (P n).eval t) (f t) := by
  choose P hP using fun n : ℕ => hf (1 / (n+1)) (by positivity) n
  refine ⟨P, ?_⟩
  rintro t ⟨r, hr, ht⟩ p
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hr),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p)] with n hr hp
  exact (hP n t (ht.mono hr)).sub_symm.mono hp

theorem arc_hol {f : K → A} (hf : Arc f) : Hol f delta := by
  intro g hg d
  refine Cart.arc_iff.mpr fun i => ?_
  obtain ⟨P, hP⟩ := poly_seq (Cart.arc_iff.mp hf i)
  refine arc_seq (g := fun n t => (P n).eval (g t)) ?_ (fun _ ht => hP _ (d ht))
  intro n
  simp only [eval_eq_sum_range]
  exact .sum fun _ _ => .mul (.const _) (hg.pow _)

/-- Divide scalar arcs. -/
theorem divide_k {f : K → K} (hf : Arc f) :
    ∃ g : K → K, Arc g ∧ ∀ t, t * g t = f t - f 0 := by
  classical
  obtain ⟨P, hP⟩ := poly_seq hf
  let G n t := (P n).divX.eval t
  have hg : ∀ n, Arc (G n) := fun n => .poly _
  have h (t) (ht : t ∈ delta) (hne : t ≠ 0) :
      LimZ atTop (fun n => G n t) (t⁻¹ * (f t - f 0)) := by
    refine (LimZ.mul (.const t⁻¹) ((hP t ht).sub (hP _ zero_mem_delta))).congr
      (Eventually.of_forall fun n => ?_)
    have e (u) : (P n).eval u = G n u * u + (P n).coeff 0 := by
      simpa only [eval_add, eval_mul, eval_X, eval_C]
        using congrArg (eval u) (P n).divX_mul_X_add.symm
    dsimp only
    rw [e, e 0, mul_zero, zero_add, add_sub_cancel_right, mul_comm _ t,
      inv_mul_cancel_left₀ hne]
  have hc : PriceCauchy (fun n => G n 0) := by
    intro p
    obtain ⟨n, hc⟩ := uniform_cauchy hg (fun t ht hne => Convs.cauchy (h t ht hne)) one_pos p
    exact ⟨n, fun i hi j hj => hc i hi j hj _ .zero⟩
  obtain ⟨z, hz⟩ := hc.complete
  refine ⟨fun t => if t = 0 then z else t⁻¹ * (f t - f 0), arc_seq hg ?_, ?_⟩
  · intro t ht
    split
    · subst t
      exact hz
    · exact h t ht ‹_›
  · intro t
    dsimp only
    split
    · subst t
      rw [zero_mul, sub_self]
    · exact mul_inv_cancel_left₀ ‹_› _

end

section
variable {f : K → A}

theorem divide (hf : Arc f) :
    ∃ g, Arc g ∧ ∀ t, t • g t = f t - f 0 := by
  choose g hg e using fun i => divide_k (Cart.arc_iff.mp hf i)
  refine ⟨fun t => Cart.coord.symm (fun i => g i t), Cart.arc_iff.mpr ?_, ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply]
  · intro t
    apply Cart.coord.injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, map_sub]
    exact funext fun i => e i t

theorem arc_cont (hf : Arc f) :
    LimZ (puncturedZ 0) f (f 0) := by
  obtain ⟨g, hg, e⟩ := divide hf
  obtain ⟨p, hp⟩ := hg.exists_price one_pos
  intro q
  refine eventually_puncturedZ_zero_iff.mpr ⟨max 1 (q-p), fun t ht _ => ?_⟩
  simpa only [e, sub_add_cancel] using
    (ht.mono (le_max_right ..)).smul (hp t (ht.mono (le_max_left ..)))

theorem arc_start (hf : Arc f) :
    Arc (shiftZ f) ∧ HasDifZ f 0 1 (difZ f 0 1) := by
  obtain ⟨g, hg, e⟩ := divide hf
  have hd : HasDifZ f 0 1 (g 0) := by
    rw [hasDifZ_iff_limZ]
    simp only [smul_eq_mul, mul_one, zero_add]
    refine (arc_cont hg).congr ?_
    filter_upwards [eventually_ne_puncturedZ] with t ht
    rw [← e, inv_smul_smul₀ ht]
  refine ⟨hg.congr ?_, hd.difZ.symm ▸ hd⟩
  intro t _
  unfold shiftZ
  by_cases h : t = 0
  · rw [h, slopeZ_zero, hd.difZ]
  rw [slopeZ_of_ne _ _ _ h, smul_eq_mul, mul_one, zero_add, ← e, inv_smul_smul₀ h]

theorem price_shift_bound (hf : Arc f) (hr : 0 < r)
    (hp : ∀ t, Price r t → Price p (f t)) :
    ∀ t, Price r t → Price (p-r) (shiftZ f t) := by
  obtain ⟨t, ht, h⟩ := arc_test (fun _ : Unit => (arc_start hf).1) hr
  refine h () (p-r) ?_
  have e := ht.low.inv.smul ((hp _ ht.price).sub (hp _ .zero))
  rwa [← smul_shiftZ, inv_smul_smul₀ ht.ne_zero, add_comm, ← sub_eq_add_neg] at e

theorem price_shift_delta (hf : Arc f) (hp : ∀ t ∈ delta, Price p (f t)) :
    ∀ t ∈ delta, Price p (shiftZ f t) := by
  rintro t ⟨s, hs, ht⟩
  by_contra hn
  obtain ⟨q, hq, hn⟩ := not_price_iff.mp hn
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hs (sub_pos.mpr hq))
  obtain ⟨hrs, hrq⟩ := lt_min_iff.mp hr'
  exact hn ((price_shift_bound hf hr (fun t ht => hp _ (ht.high hr)) t
    (ht.mono hrs.le)).high (lt_sub_comm.mp hrq))

end

/-! ## Taylor expansion -/

omit [Cart A] [Arcs A] [Prices A] in
theorem hasDir {f : A → B} {x v : A} (h : Arc (fun t => f (x + t • v))) :
    HasDifZ f x v (difZ f x v) := by
  have e := (arc_start h).2
  rwa [difZ_line, hasDifZ_line_iff] at e

section
variable {f : K → A} {t : K}

theorem d1_exists (h : Arc f) (ht : t ∈ delta) :
    HasDifZ f t 1 (difZ f t 1) :=
  hasDir (arc_hol h (.line ..) fun _ hu => by
    rw [smul_eq_mul, mul_one]
    exact (mem_delta.mp ht).add hu)

theorem d1_arc (h : Arc f) : Arc (fun t => difZ f t 1) := by
  refine arc_lim ?_ (fun t ht => (d1_exists h ht).limZ)
  have e : delta ∈ puncturedZ 0 :=
    puncturedZ_le (mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta))
  filter_upwards [e] with u hu
  simp only [smul_eq_mul, mul_one]
  exact .smul (.const _) ((arc_hol h (.add .id (.const _)) (fun _ ht =>
    (mem_delta.mp ht).add hu)).sub h)

def dN (f : K → A) (n : ℕ) (t : K) := iterZ n f t (fun _ => 1)

omit [Cart A] [Arcs A] in
theorem dN_zero (f : K → A) : dN f 0 = f := funext fun _ => iterZ_zero ..

omit [Cart A] [Arcs A] in
theorem dN_step (f : K → A) (n : ℕ) (t) : dN f (n+1) t = difZ (dN f n) t 1 :=
  iterZ_succ ..

theorem dN_deriv (h : Arc f) (n : ℕ) (ht : t ∈ delta) :
    HasDifZ (dN f n) t 1 (dN f (n+1) t) := by
  have ha : Arc (dN f n) := by
    induction n with
    | zero => rwa [dN_zero]
    | succ n ih => exact (d1_arc ih).congr fun _ _ => (dN_step ..).symm
  rw [dN_step]
  exact d1_exists ha ht

-- Differentiating f = t g + constant iteratively.

theorem coeff_shift (h : Arc f) (n : ℕ) :
    coeffZ (shiftZ f) n = coeffZ f (n+1) := by
  let g := shiftZ f
  have hg : Arc g := (arc_start h).1
  have key (t) (ht : t ∈ delta) : dN f (n+1) t =
      (n+1 : K) • dN g n t + t • dN g (n+1) t := by
    induction n generalizing t with
    | zero =>
      rw [dN_step, dN_zero]
      have hd := (HasDifZ.id.smul (dN_deriv hg 0 ht)).add (.const (f 0))
      rw [dN_zero, add_zero] at hd
      rw [dN_zero, Nat.cast_zero, zero_add]
      refine (hd.congr (Eventually.of_forall fun u => ?_)).difZ
      dsimp only [g]
      rw [smul_shiftZ, sub_add_cancel]
    | succ n ih =>
      rw [dN_step]
      have hd := ((dN_deriv hg n ht).const_smul (n+1 : K)).add
        (HasDifZ.id.smul (dN_deriv hg (n+1) ht))
      rw [← add_assoc, ← add_smul] at hd
      rw [Nat.cast_succ]
      refine (hd.congr ?_).difZ
      filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near ht)] with u hu
      exact (ih u hu).symm
  change (n.factorial : K)⁻¹ • dN g n 0 = ((n+1).factorial : K)⁻¹ • dN f (n+1) 0
  have hn : (n+1 : K) ≠ 0 := by positivity
  rw [key 0 zero_mem_delta, zero_smul, add_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, mul_inv_rev, mul_smul, inv_smul_smul₀ hn]

theorem price_taylor {s : ℝ} (h : Arc f) (hr : 0 < r)
    (hp : ∀ t, Price r t → Price p (f t)) (hs : r ≤ s) (ht : Price s t)
    (n : ℕ) :
    Price (p + n*(s-r)) (f t - ∑ i ∈ Finset.range n, t^i • coeffZ f i) := by
  induction n generalizing f p with
  | zero => simpa using hp t (ht.mono hs)
  | succ n ih =>
    have e := ht.smul (ih (arc_start h).1 (price_shift_bound h hr hp))
    rw [smul_sub, smul_shiftZ, Finset.smul_sum] at e
    rw [Finset.sum_range_succ', pow_zero, one_smul, coeffZ_zero, add_comm _ (f 0),
      ← sub_sub, Nat.cast_succ, add_mul, one_mul,
      show p + (n*(s-r) + (s-r)) = s + (p-r + n*(s-r)) from by abel]
    simpa only [coeff_shift h, pow_succ', mul_smul] using e

theorem convs_taylor (h : Arc f) (ht : t ∈ delta) :
    Convs (fun n => ∑ i ∈ Finset.range n, t^i • coeffZ f i) (f t) := by
  obtain ⟨s, hs, ht⟩ := mem_delta.mp ht
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  obtain ⟨p, hp⟩ := h.exists_price hr
  intro q
  have e : Tendsto (fun n : ℕ => (n : ℝ) * (s-r)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hrs)
  filter_upwards [e.eventually (eventually_ge_atTop (q-p))] with n hn
  exact (price_taylor h hr hp hrs.le ht n).sub_symm.mono (sub_le_iff_le_add'.mp hn)

end

section

def partialSum (f : K → A) (n : ℕ) (t : K) :=
  ∑ i ∈ Finset.range n, t^i • coeffZ f i

open Polynomial in
omit [Cart A] [Arcs A] in
theorem partial_interp (f : K → A) (n : ℕ) (r : ℝ)
    {a : Fin n → ℝ} (ha : Function.Injective a) (t : K) :
    partialSum f n t =
      ∑ i, (basisPoly r a i).eval t • partialSum f n (node r (a i)) := by
  simp only [partialSum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hd : ((X : Polynomial K)^j).degree < n := by
    rw [degree_X_pow]
    exact_mod_cast Finset.mem_range.mp hj
  have e := basis_eval r ha hd t
  simp only [eval_pow, eval_X] at e
  rw [e, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul]

theorem interp {ι : Type} {f : ι → K → A} (h : ∀ i, Arc (f i))
    (hb : ∀ t ∈ delta, ∃ p, ∀ i, Price p (f i t)) (hr : 0 < r) (p : ℝ) :
    ∃ (n : ℕ) (u : Fin n → K) (P : Fin n → Polynomial K),
      (∀ j, Price r (u j)) ∧
      (∀ j t, Price r t → Price 0 ((P j).eval t)) ∧
      ∀ i t, Price r t → Price p (f i t - ∑ j, (P j).eval t • f i (u j)) := by
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  obtain ⟨q, hq⟩ := arc_uniform h hb hs
  obtain ⟨n, hn⟩ := Archimedean.arch (p-q) (sub_pos.mpr hsr)
  rw [nsmul_eq_mul] at hn
  let a : Fin n → ℝ := fun j => j.val
  have ha : Function.Injective a := CharZero.cast_injective.comp Fin.val_injective
  refine ⟨n, fun j => node r (a j), basisPoly r a,
    fun _ => price_node .., fun j _ ht => basis_price ha j ht, ?_⟩
  intro i
  have e (t) (ht : Price r t) : Price p (f i t - partialSum (f i) n t) :=
    (price_taylor (h i) hs (fun t ht => hq t ht i) hsr.le ht n).mono
      (sub_le_iff_le_add'.mp hn)
  intro t ht
  apply (e t ht).sub_trans
  rw [partial_interp _ n r ha, ← Finset.sum_sub_distrib]
  refine Price.sum fun j _ => ?_
  rw [← smul_sub, ← zero_add p]
  exact (basis_price ha j ht).smul (e _ (price_node ..)).sub_symm

end

/-! ## Separate analyticity -/

structure BiArc (F : K → K → A) : Prop where
  right : ∀ t ∈ delta, Arc (F t)
  left : ∀ u ∈ delta, Arc (fun t => F t u)

namespace BiArc
variable {F : K → K → A}

omit [Cart A] [Prices A] [Module K A] [AddCommGroup A] in
theorem swap (h : BiArc F) : BiArc (fun u t => F t u) :=
  ⟨h.left, h.right⟩

theorem shift (h : BiArc F) : BiArc (fun t => shiftZ (F t)) := by
  refine ⟨fun t ht => (arc_start (h.right t ht)).1, ?_⟩
  intro u hu
  by_cases he : u = 0
  · simp only [he, shiftZ, slopeZ_zero]
    refine arc_lim ?_ (fun t ht => (arc_start (h.right t ht)).2.limZ)
    have hd : delta ∈ puncturedZ 0 :=
      puncturedZ_le (mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta))
    filter_upwards [hd] with v hv
    simp only [zero_add, smul_eq_mul, mul_one]
    exact .smul (.const _) ((h.left v hv).sub (h.left 0 zero_mem_delta))
  · simp only [shiftZ, slopeZ_of_ne _ _ _ he, zero_add, smul_eq_mul, mul_one]
    exact .smul (.const _) ((h.left u hu).sub (h.left 0 zero_mem_delta))

theorem coeff (h : BiArc F) (n : ℕ) : Arc (fun t => coeffZ (F t) n) := by
  induction n generalizing F with
  | zero =>
    simpa only [coeffZ_zero] using h.left 0 zero_mem_delta
  | succ n ih => exact (ih h.shift).congr fun t ht => coeff_shift (h.right t ht) n

theorem diag (h : BiArc F) : Arc (fun t => F t t) :=
  arc_seq (g := fun n t => ∑ i ∈ Finset.range n, t^i • coeffZ (F t) i)
    (fun _ => .sum fun i _ => .smul (.pow .id i) (h.coeff i))
    (fun t ht => convs_taylor (h.right t ht) ht)

-- Work on a smaller parameter width later, using unscaled identities.

theorem add_diag (h : BiArc F) :
    difZ (fun t => F t t) 0 1 =
      difZ (fun t => F t 0) 0 1 + difZ (F 0) 0 1 := by
  have hd := ((arc_start (h.left 0 zero_mem_delta)).2.add
    (HasDifZ.id.smul (arc_start h.shift.diag).2)).difZ
  simpa only [smul_shiftZ, add_sub_cancel, zero_smul, add_zero, one_smul,
    show shiftZ (F 0) 0 = difZ (F 0) 0 1 from slopeZ_zero ..] using hd

theorem comm (h : BiArc F) :
    difZ (fun t => difZ (F t) 0 1) 0 1 =
      difZ (fun u => difZ (fun t => F t u) 0 1) 0 1 := by
  have h₁ := arc_cont h.shift.swap.shift.diag
  have h₂ := arc_cont h.swap.shift.swap.shift.diag
  have he : (fun u => shiftZ (fun t => shiftZ (F t) u) u) =ᶠ[puncturedZ 0]
      (fun t => shiftZ (fun u => shiftZ (fun s => F s u) t) t) := by
    filter_upwards [eventually_ne_puncturedZ] with t ht
    simp only [shiftZ, slopeZ_of_ne _ _ _ ht, zero_add, smul_eq_mul, mul_one, ← smul_sub,
      sub_sub_sub_comm]
  simpa only [shiftZ, slopeZ_zero] using (h₁.congr he).uniq h₂

end BiArc

/-! ## Directions and their symmetry -/

section
variable {f : A → B} {x v w : A}

omit [AddCommGroup B] [Module K B] [Prices B] [Cart B] in
theorem bi_line (h : Hol f (disc r x)) (hv : Price r v) (hw : Price r w) :
    BiArc (fun t u => f (x + t • v + u • w)) := by
  constructor
  · exact fun t ht => (h.center (mapsTo_line_disc x hv ht)).line hw
  · intro u hu
    simp only [add_right_comm _ _ (u • w)]
    exact (h.center (mapsTo_line_disc x hw hu)).line hv

theorem scale_out (h : Hol f (disc r x)) (hv : Price r v) (c : K) :
    HasDifZ f x (c • v) (c • difZ f x v) :=
  (hasDir (h.line hv)).dir_smul c

-- Common scalar.

theorem vectors (v w : A) (r : ℝ) :
    ∃ (c : K) (v' w' : A), Price r v' ∧ Price r w' ∧ v = c • v' ∧ w = c • w' := by
  obtain ⟨p, hp⟩ := exists_price (v,w)
  have e := (Price.mon (r-p)).smul hp
  rw [sub_add_cancel] at e
  exact ⟨(mon (r-p))⁻¹, mon (r-p) • v, mon (r-p) • w, e.fst, e.snd,
    (inv_smul_smul₀ (mon_pos _).ne' _).symm, (inv_smul_smul₀ (mon_pos _).ne' _).symm⟩

theorem has_dir (h : HolAt f x) (v : A) :
    HasDifZ f x v (difZ f x v) := by
  obtain ⟨r, h⟩ := h
  obtain ⟨c, v, _, hv, _, rfl, _⟩ := vectors v 0 r
  rw [(scale_out h hv c).difZ]
  exact scale_out h hv c

theorem dir_add (h : HolAt f x) (v w : A) :
    difZ f x (v+w) = difZ f x v + difZ f x w := by
  obtain ⟨r, h⟩ := h
  obtain ⟨c, v, w, hv, hw, rfl, rfl⟩ := vectors v w r
  have e := (bi_line h hv hw).add_diag
  simp only [add_assoc, ← smul_add, zero_smul, add_zero, difZ_line] at e
  rw [← smul_add, (scale_out h (hv.add hw) c).difZ, (scale_out h hv c).difZ,
    (scale_out h hw c).difZ, e, smul_add]

theorem mixed (h : Hol f (disc r x)) (hv : Price r v) (hw : Price r w) (c : K) :
    difZ (fun y => difZ f y (c • w)) x (c • v) =
      c • c • difZ (fun t : K => difZ (fun u : K => f (x + t • v + u • w)) 0 1) 0 1 := by
  apply HasDifZ.difZ
  apply HasDifZ.dir_smul
  rw [← hasDifZ_line_iff]
  have ha := (bi_line h hv hw).shift.left 0 zero_mem_delta
  simp only [shiftZ, slopeZ_zero] at ha
  apply ((arc_start ha).2.const_smul c).congr
  filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] with t ht
  rw [difZ_line]
  exact (scale_out (h.center (mapsTo_line_disc x hv ht)) hw c).difZ.symm

theorem dir_comm (h : HolAt f x) (v w : A) :
    difZ (fun y => difZ f y w) x v = difZ (fun y => difZ f y v) x w := by
  obtain ⟨r, h⟩ := h
  obtain ⟨c, v, w, hv, hw, rfl, rfl⟩ := vectors v w r
  rw [mixed h hv hw, mixed h hw hv, (bi_line h hv hw).comm]
  simp only [add_right_comm _ _ (_ • w)]

end

/-! ## Finite dimensions -/

section
variable {f : A → B} {x : A} {ι : Type}

theorem arcs_sum (h : ∀ y ∈ disc r x, ∀ v, Price r v → Arc (fun t => f (y+t • v)))
    {a : ι → A} (ha : ∀ i, Price r (a i)) {g : ι → K → K}
    (hg : ∀ i, Arc (g i)) (hd : ∀ i, MapsTo (g i) delta delta) (s : Finset ι) :
    ∀ y ∈ disc r x, Arc (fun t => f (y + ∑ i ∈ s, g i t • a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ _ => .const _
  | insert i s hi ih =>
    intro y hy
    simp only [Finset.sum_insert hi]
    let w t := ∑ j ∈ s, g j t • a j
    refine BiArc.diag (F := fun t u => f (y + (g i t • a i + w u))) ⟨?_, ?_⟩
    · simp only [← add_assoc]
      exact fun t ht => ih _ (disc_subset hy (mapsTo_line_disc _ (ha i) (hd i ht)))
    · intro u hu
      have hw : High r (w u) := .sum fun j _ => by
        simpa only [zero_add] using (mem_delta.mp (hd j hu)).smul_price (ha j)
      simp only [add_comm (_ • a i), ← add_assoc]
      exact arc_hol (h _ (disc_subset hy (add_mem_disc hw)) _ (ha i)) (hg i) (hd i)

theorem bound_sum (h : Hol f (disc r x)) (hq : 0 < q)
    {a : ι → A} (ha : ∀ i, Price r (a i))
    {X : Type} {g : ι → X → K}
    (hd : ∀ i z, Price q (g i z)) (s : Finset ι) :
    ∀ y ∈ disc r x, ∃ p, ∀ z, Price p (f (y + ∑ i ∈ s, g i z • a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y _
    simp only [Finset.sum_empty, add_zero]
    obtain ⟨p, hp⟩ := exists_price (f y)
    exact ⟨p, fun _ => hp⟩
  | insert i s hi ih =>
    intro y hy
    simp only [Finset.sum_insert hi]
    let w z := ∑ j ∈ s, g j z • a j
    have ha' (z) : Arc (fun t => f (y + (t • a i + w z))) := by
      have hw : Price (q+r) (w z) := .sum fun j _ => (hd j z).smul (ha j)
      have e := disc_subset hy (add_mem_disc (hw.high (lt_add_of_pos_left _ hq)))
      simp only [add_comm (_ • a i), ← add_assoc]
      exact (h.center e).line (ha i)
    have hb (t) (ht : t ∈ delta) :
        ∃ p, ∀ z, Price p (f (y + (t • a i + w z))) := by
      simp only [← add_assoc]
      exact ih _ (disc_subset hy (mapsTo_line_disc y (ha i) ht))
    obtain ⟨p, hp⟩ := arc_uniform ha' hb hq
    exact ⟨p, fun z => hp _ (hd i z) z⟩

def scaledUnit (r : ℝ) (i : Cart.Index A) := mon r • Cart.unit i

theorem scaled_price (r : ℝ) (i : Cart.Index A) : Price r (scaledUnit r i) := by
  simpa only [scaledUnit, add_zero] using (Price.mon r).smul (Cart.price_unit i)

theorem sum_scaled [Fintype (Cart.Index A)] (r : ℝ) (v : A) :
    ∑ i, (Cart.coord v i / mon r) • scaledUnit r i = v := by
  simp only [scaledUnit, ← mul_smul, div_mul_cancel₀ _ (mon_pos r).ne', Cart.sum_coord]

theorem hol_test
    (h : ∀ y ∈ disc r x, ∀ v, Price r v → Arc (fun t => f (y+t • v))) :
    Hol f (disc r x) := by
  intro z hz d
  let := Fintype.ofFinite (Cart.Index A)
  let g i t := Cart.coord (z t - x) i / mon r
  have hg (i) : Arc (g i) := by
    simp only [g, div_eq_mul_inv]
    exact (Cart.arc_iff.mp (hz.sub (.const x)) i).mul (.const _)
  have hd (i) : MapsTo (g i) delta delta := by
    intro t ht
    obtain ⟨p, hp, hp'⟩ := mem_disc.mp (d ht)
    exact ((Cart.price_iff.mp hp' i).div (ExactPrice.mon _).low).high (sub_pos.mpr hp)
  simpa only [g, sum_scaled, add_sub_cancel] using
    arcs_sum h (scaled_price r) hg hd Finset.univ x mem_disc_self

theorem hol_bound (h : Hol f (disc r x)) (hq : r < q) :
    ∃ p, ∀ y, Price q (y-x) → Price p (f y) := by
  let := Fintype.ofFinite (Cart.Index A)
  let g i (y : {y | Price q (y-x)}) := Cart.coord (y.1 - x) i / mon r
  have hd (i y) : Price (q-r) (g i y) :=
    (Cart.price_iff.mp y.2 i).div (ExactPrice.mon _).low
  obtain ⟨p, hp⟩ :=
    bound_sum h (sub_pos.mpr hq) (scaled_price r) hd Finset.univ x mem_disc_self
  simp only [g, sum_scaled, add_sub_cancel] at hp
  exact ⟨p, fun y hy => hp ⟨y, hy⟩⟩

end

/-! ## Lipschitz and chain rule -/

section
variable {f : A → B} {x y z : A}

theorem lip (h : Hol f (disc r x)) (hp : ∀ y ∈ disc r x, Price p (f y))
    (hy : y ∈ disc r x) (hz : z ∈ disc r x) (hd : Price q (y-z)) :
    Price (p+q-r) (f y - f z) := by
  rw [add_sub_assoc, add_comm]
  rcases le_or_gt q r with hq | hq
  · exact ((hp _ hy).sub (hp _ hz)).mono (add_le_of_nonpos_left (sub_nonpos.mpr hq))
  let t := mon (q-r)
  let v := t⁻¹ • (y-z)
  have hv : Price r v := by
    have e := (ExactPrice.mon (q-r)).low.inv.smul hd
    rw [neg_sub, sub_add_cancel] at e
    exact e
  have e := price_shift_delta ((h.center hz).line hv)
    (fun _ ht => hp _ (disc_subset hz (mapsTo_line_disc z hv ht)))
    t ((Price.mon _).high (sub_pos.mpr hq))
  have ht : Price (q-r) t := .mon _
  have e := ht.smul e
  rw [smul_shiftZ, zero_smul, add_zero] at e
  simpa only [v, t, smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel] using e

theorem local_lip (h : HolAt f x) :
    ∃ s l, ∀ y ∈ disc s x, ∀ z ∈ disc s x, ∀ q, Price q (y-z) → Price (q+l) (f y - f z) := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, hs⟩ := exists_gt r
  obtain ⟨p, hp⟩ := hol_bound h hs
  refine ⟨s, p-s, fun y hy z hz q hd => ?_⟩
  rw [← add_sub_assoc, add_comm q]
  exact lip (h.mono (disc_anti hs.le)) (fun _ hu => hp _ (mem_disc.mp hu).price) hy hz hd

theorem cont (h : HolAt f x) : ContAtZ f x := by
  obtain ⟨s, l, h⟩ := local_lip h
  intro p
  refine ⟨max s (p-l), fun y hy => ?_⟩
  obtain ⟨q, hq, hy'⟩ := mem_disc.mp (disc_anti (le_max_right ..) hy)
  exact (h y (disc_anti (le_max_left ..) hy) x mem_disc_self q hy').high
    (sub_lt_iff_lt_add.mp hq)

end

theorem chain {X : Type} [Add X] [SMul K X] {f : X → A} {g : A → B} {x v : X} {a : A}
    (hg : HolAt g (f x)) (hf : HasDifZ f x v a) :
    HasDifZ (fun x => g (f x)) x v (difZ g (f x) a) := by
  obtain ⟨s, l, h⟩ := local_lip hg
  apply hasDifZ_iff_limZ.mpr
  intro p
  filter_upwards [eventually_ne_puncturedZ, (has_dir hg a).limZ p, hf.limZ (p-l),
    hf.limZ_value.high s, ((limZ_line (f x) a).mono puncturedZ_le).high s]
    with t ht hg hf hy hz
  obtain ⟨q, hq⟩ := exists_exact ht
  have e := hq.price.smul hf
  rw [smul_sub, smul_inv_smul₀ ht, sub_sub] at e
  have e := hq.low.inv.smul (h _ hy _ hz _ e)
  rw [add_assoc, sub_add_cancel, neg_add_cancel_left] at e
  refine Price.sub_trans ?_ hg
  rwa [← smul_sub, sub_sub_sub_cancel_right]

end

/-! ## Provider -/

public theorem makeArcTheory : ArcTheory where
  arc_exists_test := arc_test
  arc_uniform_price := arc_uniform
  arc_of_limZ := arc_lim
  hol := arc_hol
  shift := fun h => (arc_start h).1
  price_shift_of_bound := price_shift_bound
  price_shift := price_shift_delta
  coeffZ_shift := coeff_shift
  price_sub_sum_range_of_bound := price_taylor
  convs_sum_range := convs_taylor
  arc_interp := interp
  arc_diag := fun f h g => BiArc.diag (F := f) ⟨h, g⟩
  hol_of_line := hol_test
  exists_price := hol_bound
  price_sub_disc := lip
  contAtZ := cont
  hasDifZ := has_dir
  difZ_dir_add := dir_add
  difZ_comm := dir_comm
  hasDifZ_comp := chain

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.makeArcTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
