module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Theory

/-!
# Closed-disc functions and rigidity of Laurent expansions

Proof of `TateTheory`. Characterization by power series; differential and
indicial calculus.

Proof of `ExpansionTheory`. Our coefficient-extraction method is intrinsic to
the Laurent algebra: it uses the action of the Euler derivative on log
coefficients. In particular we obtain sharp bounds, even with local data.
The key estimate concerns the log coefficients weighted at one relative
disc (`Decodes.window`).
Proof of `NeckTheory`: completeness, multiplication and other operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck

set_option autoImplicit false

noncomputable section

section
open ZoomCalc Filter

variable {A B : Type} {p q : ℝ}

/-! ## Estimate helpers -/

public section

section
variable [Prices A] {a b : A}

theorem finite_bound {ι : Type} [Finite ι] [PriceFinite A] (f : ι → A) :
    ∃ p, ∀ i, Price p (f i) := by
  choose r hr using fun i => exists_price (f i)
  obtain ⟨p,h⟩ := (Set.finite_range r).bddBelow
  exact ⟨p, fun i => (hr i).mono (h (Set.mem_range_self _))⟩

variable [AddCommGroup A] [PriceGroup A]

theorem absorb (h : Price p (a - b)) (hb : Price p b) : Price p a := by
  simpa only [sub_add_cancel] using h.add hb

theorem tail_price {u : ℕ → A} {n : ℕ}
    (h : ∀ i ≥ n, Price p (u (i+1) - u i)) :
    ∀ i ≥ n, Price p (u i - u n) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact .zero
  | succ i hi ih =>
    exact (h i hi).sub_trans ih

theorem limit_of_steps [PriceComplete A] {u : ℕ → A}
    (h : ∀ p, ∀ᶠ i in atTop, Price p (u (i+1) - u i)) :
    ∃ a, Convs u a := by
  apply PriceCauchy.complete
  intro p
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h p)
  exact ⟨n, fun i hi j hj =>
    (tail_price hn i hi).sub_trans (tail_price hn j hj).sub_symm⟩

end

theorem smul_left [Zoom] [SMul K A] [Prices A] [PriceSMul K A]
    {c : K} {a : A} (hc : Price 0 c) (ha : Price p a) : Price p (c • a) := by
  simpa only [zero_add] using hc.smul ha

theorem pow_unit [Zoom] {c : K} (hc : Price 0 c) (n : ℕ) : Price 0 (c ^ n) := by
  simpa only [mul_zero] using hc.pow n

theorem linear_bound [Zoom]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (L : A →ₗ[K] B) :
    ∃ r : ℝ, ∀ {p : ℝ} {x : A}, Price p x → Price (p+r) (L x) := by
  let := Fintype.ofFinite (Cart.Index A)
  obtain ⟨r,h⟩ := finite_bound (fun i => L (Cart.unit i))
  refine ⟨r, fun {_ x} hx => ?_⟩
  rw [← Cart.sum_coord x, map_sum]
  refine .sum fun i _ => ?_
  rw [map_smul]
  exact (Cart.price_iff.mp hx i).smul (h i)

/-- Coefficient of a derivative. -/
theorem coeffZ_prime [Zoom]
    [AddCommGroup A] [Module K A] [Prices A]
    (f : K → A) (n : ℕ) :
    coeffZ (prime f) n = ((n+1 : ℕ) : K) • coeffZ f (n+1) := by
  rw [coeffZ, coeffZ, iterZ_succ', smul_smul, Nat.factorial_succ, Nat.cast_mul,
    mul_inv, mul_inv_cancel_left₀ (by positivity)]

end

/-! ## Polynomials -/

variable [Zoom] [AddCommGroup A] [Module K A]

@[expose] public def poly (n : ℕ) (a : ℕ → A) (z : K) : A :=
  ∑ k ∈ Finset.range n, z ^ k • a k

theorem poly_zero (a : ℕ → A) : poly 0 a = fun _ => 0 := by
  funext z
  rw [poly, Finset.range_zero, Finset.sum_empty]

theorem poly_step (n : ℕ) (a : ℕ → A) :
    poly (n+1) a = fun z => a 0 + z • poly n (fun i => a (i+1)) z := by
  funext z
  rw [poly, Finset.sum_range_succ', pow_zero, one_smul, add_comm, poly, Finset.smul_sum]
  simp_rw [pow_succ', smul_smul]

variable [Prices A] [Arcs A] [Cart A] {z : K} {f g : K → A}

public theorem tate_poly (n : ℕ) (a : ℕ → A) : Tate (poly n a) :=
  fun _ => ⟨n, a, fun _ _ => by rw [poly, sub_self]; exact .zero⟩

theorem poly_price {a : ℕ → A} {n : ℕ}
    (h : ∀ k < n, Price p (a k)) (hz : Price 0 z) : Price p (poly n a z) :=
  .sum fun k hk => smul_left (pow_unit hz k) (h k (Finset.mem_range.mp hk))

theorem closed
    (h : ∀ p, ∃ g, Tate g ∧ ∀ z : K, Price 0 z → Price p (f z - g z)) : Tate f :=
  fun p =>
    let ⟨_,hg,h⟩ := h p
    let ⟨n,a,ha⟩ := hg p
    ⟨n,a,fun _ hz => (h _ hz).sub_trans (ha _ hz)⟩

theorem bound (hf : Tate f) : ∃ p, ∀ z : K, Price 0 z → Price p (f z) := by
  obtain ⟨n,a,h⟩ := hf 0
  obtain ⟨p,hp⟩ := finite_bound (fun k : Fin n => a k)
  exact ⟨min 0 p, fun _ hz => absorb ((h _ hz).mono (min_le_left ..))
    ((poly_price (fun k hk => hp ⟨k,hk⟩) hz).mono (min_le_right ..))⟩

variable [ArcTheory]

theorem hol (hf : Tate f) : Hol f logDisk := by
  intro u hu hum
  choose n a h using fun i : ℕ => hf i
  apply arc_of_convs (g := fun i t => poly (n i) (a i) (u t))
  · intro i
    exact .sum fun _ _ => (hu.pow _).smul (.const _)
  · intro t ht p
    filter_upwards [eventually_ge_atTop ⌈p⌉₊] with i hi
    exact (h i _ (hum ht)).sub_symm.mono (Nat.le_ceil p |>.trans (Nat.cast_le.mpr hi))

theorem arc (hf : Tate f) : Arc f :=
  hol hf .id fun _ ht => delta_subset_logDisk ht

theorem atZ (hf : Tate f) (hz : Price 0 z) : HolAt f z :=
  ⟨0, (hol hf).mono (disc_subset_logDisk hz)⟩

theorem shift_step (hf : Arc f) (b : A) :
    shiftZ (fun z => b + z • f z) = f := by
  funext z
  obtain rfl|hz := eq_or_ne z 0
  · rw [shiftZ, slopeZ_zero]
    have hf' := hf.atZ zero_mem_delta
    rw [HolAt.difZ_add (.const _) (HolAt.id.smul hf'),
      difZ_const, HolAt.id.difZ_smul hf', difZ_id,
      one_smul, zero_smul, add_zero, zero_add]
  apply smul_right_injective A hz
  beta_reduce
  rw [smul_shiftZ, zero_smul, add_zero, add_sub_cancel_left]

public theorem coeffZ_poly (n : ℕ) (a : ℕ → A) (k : ℕ) :
    coeffZ (poly n a) k = if k < n then a k else 0 := by
  induction n generalizing k a with
  | zero =>
    rw [poly_zero, coeffZ_const_zero, ite_eq_right (Nat.not_lt_zero _)]
  | succ n ih =>
    cases k with
    | zero =>
      rw [coeffZ_zero, poly_step]
      beta_reduce
      rw [zero_smul, add_zero, ite_eq_left (Nat.zero_lt_succ _)]
    | succ k =>
      rw [← (arc (tate_poly _ _)).coeffZ_shift, poly_step,
        shift_step (arc (tate_poly _ _)), ih]
      simp only [Nat.succ_lt_succ_iff]

theorem poly_extends (a : ℕ → A) {n m : ℕ} (h : n ≤ m) (z : K) :
    poly m (coeffZ (poly n a)) z = poly n a z := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [poly, poly]
    exact Finset.sum_congr rfl fun _ hk => by rw [coeffZ_poly, ite_eq_left (Finset.mem_range.mp hk)]
  | succ m hm ih =>
    rw [poly, Finset.sum_range_succ, coeffZ_poly n a m, ite_eq_right (not_lt.mpr hm),
      smul_zero, add_zero]
    exact ih

theorem price_coeff_diff (hf : Tate f) (hg : Tate g)
    (h : ∀ z, Price 0 z → Price p (f z - g z)) (k : ℕ) :
    Price p (coeffZ f k - coeffZ g k) := by
  rw [← (arc hf).coeffZ_sub (arc hg)]
  exact ((arc hf).sub (arc hg)).price_coeffZ
    (fun _ ht => h _ (delta_subset_logDisk ht)) k

/-! ## Characterization -/

theorem taylor (hf : Tate f) (p : ℝ) :
    ∀ᶠ m in atTop, ∀ z, Price 0 z → Price p (f z - poly m (coeffZ f) z) := by
  obtain ⟨n,a,h⟩ := hf p
  filter_upwards [eventually_ge_atTop n] with m hm z hz
  refine Price.sub_trans (b := poly n a z) (h z hz) (Price.sub_symm ?_)
  rw [← poly_extends a hm z, poly, poly, ← Finset.sum_sub_distrib]
  refine .sum fun k _ => ?_
  rw [← smul_sub]
  exact smul_left (pow_unit hz k) (price_coeff_diff hf (tate_poly _ _) h k)

theorem vanishes (hf : Tate f) (p : ℝ) :
    ∀ᶠ k in atTop, Price p (coeffZ f k) := by
  obtain ⟨n,a,h⟩ := hf p
  filter_upwards [eventually_ge_atTop n] with k hk
  have H := price_coeff_diff hf (tate_poly n a) h k
  rwa [coeffZ_poly, ite_eq_right (not_lt.mpr hk), sub_zero] at H

theorem price_values (hf : Tate f) (h : ∀ k, Price p (coeffZ f k)) :
    ∀ z, Price 0 z → Price p (f z) :=
  let ⟨_,hm⟩ := (taylor hf p).exists
  fun z hz => absorb (hm z hz) (poly_price (fun k _ => h k) hz)

theorem sentinel (hf : Tate f) (h : ∀ z ∈ delta, Price p (f z)) :
    ∀ z, Price 0 z → Price p (f z) :=
  price_values hf ((arc hf).price_coeffZ h)

theorem tate_ext (hf : Tate f) (hg : Tate g) (h : ∀ k, coeffZ f k = coeffZ g k) :
    Set.EqOn f g logDisk := by
  intro z hz
  refine eq_of_price fun p => ?_
  obtain ⟨n,h₁,h₂⟩ := ((taylor hf p).and (taylor hg p)).exists
  rw [funext h] at h₁
  exact (h₁ z hz).sub_trans (h₂ z hz).sub_symm

theorem of_series {a : ℕ → A} (h : ∀ p, ∀ᶠ k in atTop, Price p (a k)) :
    ∃ f : K → A, Tate f ∧ coeffZ f = a := by
  let f := fun z : K => Classical.epsilon (Convs (fun n => poly n a z))
  have step {p : ℝ} {z : K} (hz : Price 0 z) {k : ℕ} (hk : Price p (a k)) :
      Price p (poly (k+1) a z - poly k a z) := by
    rw [poly, poly, Finset.sum_range_succ, add_sub_cancel_left]
    exact smul_left (pow_unit hz k) hk
  have cv (z : K) (hz : Price 0 z) : Convs (fun n => poly n a z) (f z) :=
    Classical.epsilon_spec (limit_of_steps (fun p => (h p).mono fun _ hi => step hz hi))
  have approx (p : ℝ) : ∀ᶠ n in atTop, ∀ z, Price 0 z → Price p (f z - poly n a z) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h p)
    filter_upwards [eventually_ge_atTop N] with n hn z hz
    apply (cv z hz).sub_price
    exact eventually_atTop.mpr ⟨n, tail_price (fun i hi => step hz (hN i (hn.trans hi)))⟩
  have hf : Tate f := fun p => let ⟨n,hn⟩ := (approx p).exists; ⟨n,a,hn⟩
  refine ⟨f, hf, funext fun k => eq_of_price fun p => ?_⟩
  obtain ⟨n,h₁,h₂⟩ := ((approx p).and (eventually_gt_atTop k)).exists
  have e := price_coeff_diff hf (tate_poly n a) h₁ k
  rwa [coeffZ_poly, ite_eq_left h₂] at e

/-! ## Algebra -/

theorem add (hf : Tate f) (hg : Tate g) : Tate (fun z => f z + g z) := by
  intro p
  obtain ⟨n,h₁,h₂⟩ := ((taylor hf p).and (taylor hg p)).exists
  refine ⟨n, fun k => coeffZ f k + coeffZ g k, fun z hz => ?_⟩
  simp_rw [smul_add, Finset.sum_add_distrib, add_sub_add_comm]
  exact (h₁ z hz).add (h₂ z hz)

omit [ArcTheory] in
theorem linear [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (hf : Tate f) (L : A →ₗ[K] B) : Tate (fun z => L (f z)) := by
  obtain ⟨r,h⟩ := linear_bound L
  intro p
  obtain ⟨n,a,ha⟩ := hf (p-r)
  refine ⟨n, fun k => L (a k), fun z hz => ?_⟩
  simpa only [map_sub, map_sum, map_smul, sub_add_cancel] using h (ha z hz)

omit [ArcTheory] in
theorem step (hf : Tate f) : Tate (fun z => z • f z) := by
  intro p
  obtain ⟨n,a,ha⟩ := hf p
  let b : ℕ → A := fun k => Nat.casesOn k 0 a
  refine ⟨n+1,b,fun z hz => ?_⟩
  change Price p (_ - poly (n+1) b z)
  rw [poly_step]
  change Price p (z • f z - (0 + z • poly n a z))
  rw [zero_add, ← smul_sub]
  exact smul_left hz (ha z hz)

omit [ArcTheory] in
theorem tate_id : Tate (fun z : K => z) :=
  (step (Tate.const (1 : K))).congr fun _ _ => mul_one _

theorem poly_smul (n : ℕ) (a : ℕ → K) (hf : Tate f) :
    Tate (fun z => poly n a z • f z) := by
  induction n generalizing a with
  | zero =>
    simp_rw [poly_zero, zero_smul]
    exact .const _
  | succ n ih =>
    simp_rw [poly_step, add_smul, smul_assoc]
    exact add (linear hf (a 0 • LinearMap.id)) (step (ih _))

theorem smul {u : K → K} (hu : Tate u) (hf : Tate f) :
    Tate (fun z => u z • f z) := by
  obtain ⟨r,h⟩ := bound hf
  refine closed fun p => ?_
  obtain ⟨n,a,ha⟩ := hu (p-r)
  refine ⟨_, poly_smul n a hf, fun z hz => ?_⟩
  rw [← sub_smul]
  simpa only [poly, sub_add_cancel] using (ha z hz).smul (h z hz)

theorem poly_comp (n : ℕ) (a : ℕ → A) {u : K → K} (hu : Tate u) :
    Tate (fun z => poly n a (u z)) := by
  induction n generalizing a with
  | zero =>
    rw [poly_zero]
    exact .const _
  | succ n ih =>
    rw [poly_step]
    exact add (.const _) (smul hu (ih _))

theorem comp {u : K → K} (hf : Tate f) (hu : Tate u) (hm : Set.MapsTo u logDisk logDisk) :
    Tate (fun z => f (u z)) :=
  closed fun p =>
    let ⟨n,a,ha⟩ := hf p
    ⟨_, poly_comp n a hu, fun _ hz => ha _ (hm hz)⟩

/-! ## Derivatives -/

theorem price_deriv (hf : Tate f) (hp : ∀ z, Price 0 z → Price p (f z)) :
    ∀ z, Price 0 z → Price p (prime f z) :=
  fun _ hz => (hol hf).price_difZ_line hp fun _ ht =>
    hz.add (smul_left (delta_subset_logDisk ht) .one)

theorem poly_deriv (n : ℕ) (a : ℕ → A) : Tate (prime (poly n a)) := by
  induction n generalizing a with
  | zero =>
    rw [poly_zero]
    exact (Tate.const _).congr fun _ _ => (difZ_const ..).symm
  | succ n ih =>
    rw [poly_step]
    let b := fun k => a (k+1)
    refine (add (tate_poly n b) (step (ih b))).congr fun z hz => ?_
    have h := atZ (tate_poly n b) hz
    rw [prime, prime, HolAt.difZ_add (.const _) (HolAt.id.smul h), difZ_const,
      HolAt.id.difZ_smul h, difZ_id, one_smul, zero_add]

theorem deriv (hf : Tate f) : Tate (prime f) := by
  refine closed fun p => ?_
  obtain ⟨n,a,ha⟩ := hf p
  refine ⟨_, poly_deriv n a, fun z hz => ?_⟩
  unfold prime
  rw [← (atZ hf hz).difZ_sub (atZ (tate_poly _ _) hz)]
  exact ((hol hf).sub (hol (tate_poly _ _))).price_difZ_line ha fun _ ht =>
    hz.add (smul_left (delta_subset_logDisk ht) .one)

theorem nil_aux (hf : Tate f) (n : ℕ) (h : ∀ k ≥ n, Price p (coeffZ f k)) :
    ∀ z, Price 0 z → Price p (prime^[n] f z) := by
  induction n generalizing f with
  | zero =>
    exact price_values hf (fun _ => h _ (Nat.zero_le _))
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih (deriv hf) fun k hk => ?_
    rw [coeffZ_prime]
    exact smul_left (.natCast _) (h _ (Nat.succ_le_succ hk))

theorem nil (hf : Tate f) (p : ℝ) :
    ∀ᶠ n in atTop, ∀ z, Price 0 z → Price p (prime^[n] f z) :=
  let ⟨N,hN⟩ := eventually_atTop.mp (vanishes hf p)
  (eventually_ge_atTop N).mono fun n hn => nil_aux hf n fun _ hk => hN _ (hn.trans hk)

/-! ## Indicial equations on coefficients

For a unit root, the recurrence solves *backwards* with no price loss.
In other words, invert using a Neumann series; the backward shift
is topologically nilpotent on sequences tending to zero.
-/

section
omit [ArcTheory]

theorem int_root (k : ℤ) : RootOK k :=
  ⟨.intCast _, by simpa only [map_inv₀, map_intCast] using Price.real (k : ℝ)⁻¹⟩

theorem nat_inv (n : ℕ) : Price 0 (n : K)⁻¹ := by
  simpa only [map_inv₀, map_natCast] using Price.real (n : ℝ)⁻¹

variable {k : K}

theorem coeff_estimate (a : ℕ → A) (hk : RootOK k)
    (ha : ∀ᶠ n in atTop, Price p (a n))
    (hp : ∀ n : ℕ, Price p (k • a n + ((n+1 : ℕ) : K) • a (n+1)))
    (h0 : k = 0 → Price p (a 0)) (n : ℕ) : Price p (a n) := by
  rcases eq_or_ne k 0 with rfl|hk0
  · cases n with
    | zero => exact h0 rfl
    | succ n =>
      have e := smul_left (nat_inv (n+1)) (hp n)
      rwa [zero_smul, zero_add, inv_smul_smul₀ (by positivity)] at e
  obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop n).and ha).exists
  induction hm using Nat.decreasingInduction with
  | self => exact hm'
  | @of_succ n hn ih =>
    have e := smul_left hk.2 ((hp n).sub (smul_left (.natCast (n+1)) ih))
    rwa [add_sub_cancel_right, inv_smul_smul₀ hk0] at e

theorem coeff_solve (b : ℕ → A) (hk : RootOK k)
    (hb : ∀ p, ∀ᶠ n in atTop, Price p (b n)) :
    ∃ a : ℕ → A, (∀ p, ∀ᶠ n in atTop, Price p (a n)) ∧
      (∀ n : ℕ, k • a n + ((n+1 : ℕ) : K) • a (n+1) = b n) ∧
      (k = 0 → a 0 = 0) := by
  rcases eq_or_ne k 0 with rfl|hk0
  · refine ⟨fun n => Nat.casesOn n 0 (fun j => ((j+1 : ℕ) : K)⁻¹ • b j), ?_, ?_, fun _ => rfl⟩
    · intro p
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hb p)
      filter_upwards [eventually_ge_atTop (N+1)] with n hn
      cases n with
      | zero => exact .zero
      | succ n =>
        exact smul_left (nat_inv _) (hN n (Nat.le_of_succ_le_succ hn))
    · intro n
      rw [zero_smul, zero_add]
      exact smul_inv_smul₀ (by positivity) _
  let step := fun (x : ℕ → A) (n : ℕ) =>
    k⁻¹ • (b n - ((n+1 : ℕ) : K) • x (n+1))
  let s := fun i => step^[i] (fun _ => 0)
  have step_diff {x y : ℕ → A} {n : ℕ} {p : ℝ} (h : Price p (x (n+1) - y (n+1))) :
      Price p (step x n - step y n) := by
    rw [← smul_sub, sub_sub_sub_cancel_left, ← smul_sub]
    exact smul_left hk.2 (smul_left (.natCast _) h.sub_symm)
  have next (i : ℕ) : s (i+1) = step (s i) := Function.iterate_succ_apply' ..
  have diff (n i : ℕ) {p : ℝ} (h : Price p (b (n+i))) :
      Price p (s (i+1) n - s i n) := by
    induction i generalizing n with
    | zero =>
      change Price p (k⁻¹ • (b n - ((n+1 : ℕ) : K) • (0 : A)) - 0)
      rw [smul_zero, sub_zero, sub_zero]
      exact smul_left hk.2 h
    | succ i ih =>
      rw [next]
      conv => arg 2; rhs; rw [next]
      apply step_diff
      apply ih
      rwa [Nat.add_right_comm, Nat.add_assoc]
  have ex (n : ℕ) : ∃ v, Convs (fun i => s i n) v := by
    refine limit_of_steps fun p => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hb p)
    filter_upwards [eventually_ge_atTop N] with i hi
    exact diff n i (hN _ (hi.trans (Nat.le_add_left ..)))
  choose a ha using ex
  refine ⟨a, ?_, ?_, fun h => (hk0 h).elim⟩
  · intro p
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hb p)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (ha n).price (.of_forall fun i => ?_)
    apply absorb (tail_price (u := fun i => s i n) (n := 0) ?_ i (Nat.zero_le _)) .zero
    exact fun j _ => diff n j (hN _ (hn.trans (Nat.le_add_right ..)))
  · intro n
    have h : a n = step a n := by
      refine eq_of_price fun p => ?_
      obtain ⟨N,hN⟩ := eventually_atTop.mp (ha n p)
      obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop N).and (ha (n+1) p)).exists
      refine (hN (i+1) (Nat.le.step hi)).sub_symm.sub_trans ?_
      beta_reduce
      rw [next]
      exact step_diff hi'
    rw [h]
    unfold step
    rw [smul_inv_smul₀ hk0, sub_add_cancel]

end

/-! ## Inversion -/

variable {k : K}

theorem slope (hf : Tate f) (k : K) : Tate (indicial k f) :=
  add (linear hf (k • LinearMap.id)) (deriv hf)

theorem coeff_slope (hf : Tate f) (k : K) (n : ℕ) :
    coeffZ (indicial k f) n = k • coeffZ f n + ((n+1 : ℕ) : K) • coeffZ f (n+1) := by
  change coeffZ (fun z => k • f z + prime f z) n = _
  rw [(Arc.smul (.const k) (arc hf)).coeffZ_add (arc (deriv hf)),
    (arc hf).coeffZ_const_smul, coeffZ_prime]

theorem estimate (hf : Tate f) (hk : RootOK k)
    (hp : ∀ z, Price 0 z → Price p (indicial k f z))
    (h0 : k = 0 → Price p (f 0)) :
    ∀ z, Price 0 z → Price p (f z) := by
  refine price_values hf (coeff_estimate _ hk (vanishes hf p) ?_ ?_)
  · intro n
    rw [← coeff_slope hf]
    exact (arc (slope hf k)).price_coeffZ (fun _ ht => hp _ (delta_subset_logDisk ht)) n
  · rw [coeffZ_zero]
    exact h0

theorem solution (hf : Tate f) (hk : RootOK k) :
    Tate (unslope k f) ∧ Set.EqOn (indicial k (unslope k f)) f logDisk ∧
      (k = 0 → unslope k f 0 = 0) := by
  have ex : ∃ g, Tate g ∧ Set.EqOn (indicial k g) f logDisk ∧ (k = 0 → g 0 = 0) := by
    obtain ⟨a,ha,he,h0⟩ := coeff_solve _ hk (vanishes hf)
    obtain ⟨g,hg,rfl⟩ := of_series ha
    refine ⟨g,hg,tate_ext (slope hg k) hf fun n => ?_, ?_⟩
    · rw [coeff_slope hg]
      exact he n
    · rwa [coeffZ_zero] at h0
  obtain ⟨g,⟨hg,he,h0⟩,h⟩ := unslope_spec ex
  refine ⟨hg.congr (fun _ hz => (h hz).symm), ?_,
    fun hv => (h (mem_logDisk.mpr .zero)).trans (h0 hv)⟩
  intro z hz
  have e : unslope k f =ᶠ[nhdsZ z] g :=
    mem_nhdsZ.mpr ⟨0, fun _ hz' => h (disc_subset_logDisk hz hz')⟩
  rw [indicial, h hz, difZ_congr e]
  exact he hz

omit [Zoom] in
public theorem makeTateTheory : TateTheory where
  bound h := bound h
  hol h := hol h
  taylor h := taylor h
  sentinel h := sentinel h
  of_series h := of_series fun p => by simpa only [sub_zero] using h p
  of_approx h := closed h
  id := tate_id
  add h := add h
  smul h := smul h
  linear h := linear h
  comp h := comp h
  deriv h := deriv h
  price_deriv h := price_deriv h
  nil h := nil h
  intCast := int_root
  price_of_indicial h := estimate h
  tate_unslope h hk := (solution h hk).1
  indicial_unslope h hk := (solution h hk).2.1
  unslope_zero_zero h := (solution h ⟨.zero, by rw [inv_zero]; exact .zero⟩).2.2 rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Neck.makeTateTheory

end

/-! ## Geometry of a neck -/

section
open ZoomCalc Filter

variable [Zoom] {A B : Type} {e x y z : K} {p q r : ℝ} {j : ℤ}

public section

theorem disc_exact (hx : ExactPrice q x) (hy : y ∈ disc q x) : ExactPrice q y := by
  simpa only [add_sub_cancel] using hx.add hy

theorem window_of_disc (hx : ExactPrice q x) (hy : y ∈ disc q x) :
    ∃ t ∈ delta, y = x * (1+t) := by
  refine ⟨(y-x)/x, ?_, ?_⟩
  · rw [mem_delta]; exact sub_self q ▸ (mem_disc.mp hy).div hx.low
  · rw [mul_add, mul_one, mul_div_cancel₀ _ hx.ne_zero, add_sub_cancel]

theorem window_in_disc (hx : Price q x) {t : K} (ht : t ∈ delta) :
    x * (1+t) ∈ disc q x := by
  rw [mem_disc, mul_add, mul_one, add_sub_cancel_left]
  simpa only [add_zero] using hx.mul_high (mem_delta.mp ht)

theorem disc_belt (hb : x ∈ belt e) (hx : ExactPrice q x) : disc q x ⊆ belt e := by
  intro _ hy
  obtain ⟨_,ht,rfl⟩ := window_of_disc hx hy
  exact belt_window hb ht

/-- In the closed subannulus of width parameter `r`. -/
@[expose] def Deep (e : K) (r : ℝ) (x : K) : Prop :=
  Price r x ∧ Price r (e/x)

theorem flat_deep (h : x ∈ belt e) : Deep e 0 x :=
  ⟨h.2.1.price, h.2.2.price⟩

theorem exists_deep (h : x ∈ belt e) : ∃ r > 0, Deep e r x :=
  let ⟨r,hr,hx⟩ := h.2.1
  let ⟨s,hs,hy⟩ := h.2.2
  ⟨min r s, lt_min hr hs, hx.mono (min_le_left ..), hy.mono (min_le_right ..)⟩

theorem Deep.mono (h : Deep e r x) (hqr : q ≤ r) : Deep e q x :=
  ⟨h.1.mono hqr, h.2.mono hqr⟩

theorem window_prices (x e : K) {t : K} (ht : t ∈ delta) :
    (Price r (x*(1+t)) ↔ Price r x) ∧
    (Price r (e/(x*(1+t))) ↔ Price r (e/x)) := by
  have hu : ExactPrice 0 (1+t) := ExactPrice.one.add ht
  rw [← div_div]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa only [sub_zero, mul_div_cancel_right₀ _ hu.ne_zero] using h.div hu.low
  · simpa only [add_zero] using h.mul hu.price
  · simpa only [add_zero, div_mul_cancel₀ _ hu.ne_zero] using h.mul hu.price
  · simpa only [sub_zero] using h.div hu.low

theorem Deep.window (h : Deep e r x) {t : K} (ht : t ∈ delta) : Deep e r (x*(1+t)) :=
  ⟨(window_prices _ e ht).1.mpr h.1, (window_prices _ _ ht).2.mpr h.2⟩

/-- Relevant Laurent order; the monomial is present. -/
abbrev Seen (e : K) (j : ℤ) := 0 ≤ j ∨ e ≠ 0

theorem unseen (h : ¬Seen e j) : j < 0 ∧ e = 0 :=
  ⟨lt_of_not_ge (fun hj => h (.inl hj)), not_not.mp (fun he => h (.inr he))⟩

theorem missing (h : ¬Seen e j) (x : K) : monom e x j = 0 := by
  obtain ⟨hj,rfl⟩ := unseen h
  rw [monom_neg hj, zero_div, zero_pow (by omega)]

theorem present (h : Seen e j) (hx : x ≠ 0) : monom e x j ≠ 0 := by
  rcases le_or_gt 0 j with hj|hj
  · rw [monom_nonneg hj]
    exact pow_ne_zero _ hx
  · rw [monom_neg hj]
    exact pow_ne_zero _ (div_ne_zero (h.resolve_left (not_le.mpr hj)) hx)

/-- Index set for truncation. -/
abbrev orders (n : ℕ) := Finset.Ioo (-(n:ℤ)) (n:ℤ)

omit [Zoom] in
theorem orders_mono : Monotone orders :=
  fun _ _ h => Finset.Ioo_subset_Ioo (neg_le_neg (Int.ofNat_le.mpr h)) (Int.ofNat_le.mpr h)

omit [Zoom] in
theorem in_orders (j : ℤ) : ∀ᶠ n in atTop, j ∈ orders n := by
  filter_upwards [eventually_gt_atTop j.natAbs] with n hn
  exact Finset.mem_Ioo.mpr (by omega)

theorem term_drop (h : Deep e r x) (hr : 0 ≤ r) {n : ℕ} (hj : j ∉ orders n) :
    Price (n*r) (monom e x j) := by
  rw [orders, Finset.mem_Ioo] at hj
  rcases le_or_gt 0 j with h'|h'
  · rw [monom_nonneg h']
    exact (h.1.pow _).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hr)
  · rw [monom_neg h']
    exact (h.2.pow _).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hr)

theorem monom_bound (h : x ∈ belt e) (j : ℤ) : Price 0 (monom e x j) := by
  rcases le_or_gt 0 j with hj|hj
  · rw [monom_nonneg hj]
    exact pow_unit (flat_deep h).1 _
  · rw [monom_neg hj]
    exact pow_unit (flat_deep h).2 _

omit [Zoom] in
theorem eventually_growth (p : ℝ) (hr : 0 < r) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, q ≤ p + n*r := by
  filter_upwards [eventually_ge_atTop ⌈(q-p)/r⌉₊] with n hn
  exact sub_le_iff_le_add'.mp ((div_le_iff₀ hr).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))

end

/-! ## Synthesis and estimates -/

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {a b : ℤ → K → A} {f g : K → A}

public section

/-- A bound on log coefficients. -/
@[expose] def Rates (p : ℝ) (a : ℤ → K → A) : Prop :=
  ∀ (j : ℤ) (z : K), Price 0 z → Price p (a j z)

/-- A bound with monomial weights. -/
@[expose] def Weighted (e x : K) (p : ℝ) (a : ℤ → K → A) : Prop :=
  ∀ (j : ℤ) (z : K), Price 0 z → Price p (monom e x j • a j z)

/-- Estimate giving a geometric remainder bound. -/
@[expose] def Fast (e x : K) (p r : ℝ) (a : ℤ → K → A) : Prop :=
  ∀ (n : ℕ) (j : ℤ), j ∉ orders n → Price (p+n*r) (monom e x j • a j (K.log x))

omit [Arcs A] [Cart A] in
theorem Table.rates (ha : Table a) : ∃ p, Rates p a := ha.bound

theorem Rates.weighted (h : Rates p a) (hx : x ∈ belt e) : Weighted e x p a :=
  fun j _ hz => smul_left (monom_bound hx j) (h _ _ hz)

theorem Rates.fast (h : Rates p a) (hx : Deep e r x) (hr : 0 ≤ r) : Fast e x p r a := by
  intro n j hj
  rw [add_comm]
  exact (term_drop hx hr hj).smul (h _ _ (.log _))

theorem Weighted.trunc_price (h : Weighted e x p a) (n : ℕ) :
    Price p (trunc e a n x) :=
  .sum fun _ _ => h _ _ (.log _)

theorem Fast.sub_price (h : Fast e x p r a) {m n : ℕ} (hm : n ≤ m) :
    Price (p+n*r) (trunc e a m x - trunc e a n x) := by
  rw [trunc, trunc, ← Finset.sum_sdiff_eq_sub (orders_mono hm)]
  exact .sum fun _ hj => h _ _ (Finset.mem_sdiff.mp hj).2

theorem Fast.convs (h : Fast e x p r a) (hr : 0 < r) :
    Convs (fun n => trunc e a n x) (synth e a x) := by
  refine synth_spec (limit_of_steps (fun q => ?_))
  filter_upwards [eventually_growth p hr q] with n hn
  exact (h.sub_price (Nat.le_succ n)).mono hn

theorem Fast.remainder (h : Fast e x p r a) {v : A}
    (hv : Convs (fun n => trunc e a n x) v) (n : ℕ) :
    Price (p+n*r) (v - trunc e a n x) :=
  hv.sub_price ((eventually_ge_atTop n).mono fun _ hm => h.sub_price hm)

theorem Rates.convs (h : Rates p a) (hx : x ∈ belt e) :
    Convs (fun n => trunc e a n x) (synth e a x) :=
  let ⟨_,hr,hx⟩ := exists_deep hx
  (h.fast hx hr.le).convs hr

omit [Arcs A] [Cart A] in
theorem coeff_missing (h : ¬Seen e j) : coeff e f j = 0 := by
  obtain ⟨hj,rfl⟩ := unseen h
  exact coeff_neg_zero hj

/-- Expansion with specified coefficients. -/
structure Decodes (e : K) (a : ℤ → K → A) (f : K → A) : Prop where
  gap : Gap e
  table : Table a
  convs {x : K} : x ∈ belt e → Convs (fun n => trunc e a n x) (f x)

theorem Table.decode (ha : Table a) (he : Gap e) : Decodes e a (synth e a) :=
  let ⟨_,h⟩ := ha.rates
  ⟨he,ha,fun hx => h.convs hx⟩

omit [Arcs A] [Cart A] in
theorem Decodes.congr (h : Decodes e a f) (heq : Set.EqOn f g (belt e)) : Decodes e a g :=
  ⟨h.gap,h.table,fun hx => heq hx ▸ h.convs hx⟩

theorem Decodes.eq (h : Decodes e a f) : Set.EqOn (synth e a) f (belt e) :=
  fun _ hx => ((h.table.decode h.gap).convs hx).uniq (h.convs hx)

theorem Decodes.both (h : Decodes e a f) : Both e f :=
  ⟨h.gap, _, h.table, h.eq⟩

theorem Decodes.price (h : Decodes e a f) (hx : x ∈ belt e) (hp : Weighted e x p a) :
    Price p (f x) :=
  (h.convs hx).price (.of_forall hp.trunc_price)

theorem Decodes.remainder (h : Decodes e a f) (hp : Rates p a) (hx : x ∈ belt e)
    (hd : Deep e r x) (n : ℕ) : Price (p+n*r) (f x - trunc e a n x) := by
  rcases le_total 0 r with hr|hr
  · exact (hp.fast hd hr).remainder (h.convs hx) _
  · refine ((hp.fast (flat_deep hx) le_rfl).remainder (h.convs hx) _).mono ?_
    gcongr

theorem Both.decode (h : Both e f) : Decodes e (coeff e f) f := by
  obtain ⟨a,ha,he,hc⟩ := coeff_spec h
  obtain ⟨p,hp⟩ := ha.rates
  refine ⟨h.gap, ⟨?_, p, ?_⟩, ?_⟩
  · intro j
    by_cases hj : Seen e j
    · exact (ha.tate j).congr fun _ hz => (hc _ _ hz hj).symm
    · rw [coeff_missing hj]
      exact .const _
  · intro j z hz
    by_cases hj : Seen e j
    · rw [hc _ _ hz hj]
      exact hp _ _ hz
    · rw [coeff_missing hj]
      exact .zero
  · intro x hx
    have t (n : ℕ) : trunc e (coeff e f) n x = trunc e a n x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : Seen e j
      · rw [hc _ _ (.log _) hj]
      · rw [missing hj, zero_smul, zero_smul]
    simp_rw [t]
    exact ((ha.decode h.gap).congr he).convs hx

end

/-! ## Linear operations -/

variable [TateTheory]

public section

theorem Decodes.add (ha : Decodes e a f) (hb : Decodes e b g) :
    Decodes e (fun j z => a j z + b j z) (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := ha.table.rates
  obtain ⟨q,hq⟩ := hb.table.rates
  refine ⟨ha.gap, ⟨fun _ => (ha.table.tate _).add (hb.table.tate _),
    min p q, fun _ _ hz => ((hp _ _ hz).mono (min_le_left ..)).add
      ((hq _ _ hz).mono (min_le_right ..))⟩, ?_⟩
  intro x hx
  simp_rw [trunc, smul_add, Finset.sum_add_distrib]
  exact ((ha.convs hx).limZ.add (hb.convs hx).limZ).convs

theorem Decodes.linear [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (ha : Decodes e a f) (L : A →ₗ[K] B) :
    Decodes e (fun j z => L (a j z)) (fun x => L (f x)) := by
  obtain ⟨p,hp⟩ := ha.table.rates
  obtain ⟨q,hq⟩ := linear_bound L
  refine ⟨ha.gap, ⟨fun _ => (ha.table.tate _).linear L, p+q, fun _ _ hz => hq (hp _ _ hz)⟩, ?_⟩
  intro x hx
  simp_rw [trunc, ← map_smul, ← map_sum]
  exact ((ha.convs hx).limZ.linear L).convs

theorem Decodes.smul (ha : Decodes e a f) (c : K) :
    Decodes e (fun j z => c • a j z) (fun x => c • f x) :=
  ha.linear (c • LinearMap.id)

theorem Decodes.sub (ha : Decodes e a f) (hb : Decodes e b g) :
    Decodes e (fun j z => a j z - b j z) (fun x => f x - g x) := by
  simp_rw [sub_eq_add_neg]
  exact ha.add (hb.linear (-LinearMap.id))

theorem Tate.decode_term (h : Tate g) (he : Gap e) (i : ℤ) :
    Decodes e (fun j z => if j = i then g z else 0)
      (fun x => monom e x i • g (K.log x)) := by
  obtain ⟨p,hp⟩ := h.bound
  refine ⟨he, ⟨?_, p, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j = i
    · simpa only [ite_eq_left hj]
    · simp_rw [ite_eq_right hj]
      exact .const _
  · intro j z hz
    split
    · exact hp z hz
    · exact .zero
  · intro x _ q
    filter_upwards [in_orders i] with n hn
    rw [trunc, Finset.sum_eq_single_of_mem i hn, ite_eq_left rfl, sub_self]
    · exact .zero
    · intro _ _ hj
      rw [ite_eq_right hj, smul_zero]

end

/-! ## Termwise differentiation -/

omit [TateTheory] in
theorem term_dif (hx : x ≠ 0) (e : K) (j : ℤ) :
    HasDifZ (fun y => monom e y j) x x ((j : K)*monom e x j) := by
  have power (y : K) (n : ℕ) :
      n * y^(n-1) * y = n * y^n := by
    cases n with
    | zero => rw [Nat.cast_zero, zero_mul, zero_mul]
    | succ n => rw [Nat.succ_sub_one, mul_assoc, pow_succ]
  have h : HasDifZ (fun x => x) x x x := .id
  rcases le_or_gt 0 j with hj|hj
  · simp_rw [monom_nonneg hj]
    apply (h.pow j.toNat).congr_value
    rw [power, ← Int.cast_natCast, Int.toNat_of_nonneg hj]
  · have hd : HasDifZ (fun y => e/y) x x (-(e/x)) := by
      apply ((HasDifZ.const e).div h hx).congr_value
      rw [zero_mul, zero_sub, sq, neg_div, mul_div_mul_right _ _ hx]
    simp_rw [monom_neg hj]
    apply (hd.pow (-j).toNat).congr_value
    rw [mul_neg, power, ← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr hj.le),
      Int.cast_neg, neg_mul, neg_neg]

theorem diff_rates (h : Table a) : Table (fun j => indicial j (a j)) := by
  obtain ⟨p,hp⟩ := h.rates
  exact ⟨fun j => (h.tate j).indicial_closed _, p,
    fun j => (h.tate j).price_indicial (.intCast _) (hp j)⟩

variable [ArcTheory] [ElemTheory]

omit [ElemTheory] [TateTheory] in
public theorem monom_hol (hx : ExactPrice q x) (e : K) (j : ℤ) :
    Hol (fun y => monom e y j) (disc q x) := by
  rcases le_or_gt 0 j with hj|hj
  · simp_rw [monom_nonneg hj]
    exact .pow .id _
  · simp_rw [monom_neg hj]
    exact ((Hol.const _).div .id (fun _ hy => disc_exact hx hy)).pow _

public theorem Table.hol_trunc (h : Table a) (hx : ExactPrice q x) (e : K) (n : ℕ) :
    Hol (trunc e a n) (disc q x) :=
  .sum fun j _ => (monom_hol hx _ _).smul
    ((h.tate j).hol.comp (hol_log hx.low) (fun _ _ => mem_logDisk.mpr (.log _)))

public theorem Decodes.hol (h : Decodes e a f) (hx : x ∈ belt e) (hp : ExactPrice q x) :
    Hol f (disc q x) :=
  fun u hu hm => arc_of_convs
    (g := fun n t => trunc e a n (u t))
    (fun n => h.table.hol_trunc hp e n hu hm)
    (fun _ ht => h.convs (disc_belt hx hp (hm ht)))

theorem diff_trunc (h : Table a) (hx : x ≠ 0) (e : K) (n : ℕ) :
    HasDifZ (trunc e a n) x x (trunc e (fun j => indicial j (a j)) n x) := by
  refine .sum fun j _ => ?_
  have inner := hasDifZ_log hx x
  rw [div_self hx] at inner
  apply ((term_dif hx _ _).smul (((h.tate j).holAt (.log x)).hasDifZ_comp inner)).congr_value
  beta_reduce
  rw [indicial, smul_add, smul_smul, mul_comm]

public theorem Decodes.deriv (h : Decodes e a f) :
    Decodes e (fun j => indicial j (a j)) (euler f) := by
  refine ⟨h.gap, diff_rates h.table, ?_⟩
  intro x hx p
  obtain ⟨q,hq⟩ := exists_exact hx.1.ne'
  obtain ⟨b,hb⟩ := h.table.rates
  obtain ⟨r,hr,hd⟩ := exists_deep hx
  filter_upwards [eventually_growth b hr p] with n hn
  have hf := h.hol hx hq
  have ht := h.table.hol_trunc hq e n
  rw [euler, ← (diff_trunc h.table hx.1.ne' _ n).difZ,
    ← HolAt.difZ_sub ⟨q,ht⟩ ⟨q,hf⟩]
  apply (ht.sub hf).price_difZ_line
  · intro y hy
    obtain ⟨t,hu,rfl⟩ := window_of_disc hq hy
    exact (h.remainder hb (belt_window hx hu) (hd.window hu) n).sub_symm.mono hn
  · exact fun _ hu => mapsTo_line_disc x hq.price hu

theorem Decodes.cut (h : Decodes e a f) (k : ℤ) :
    Decodes e (fun j => indicial (j-k : ℤ) (a j))
      (fun x => euler f x - (k : K) • f x) := by
  have t (j : ℤ) : indicial (j-k : ℤ) (a j) =
      fun z => indicial j (a j) z - (k : K) • a j z := by
    funext z
    rw [indicial, indicial, Int.cast_sub, sub_smul, sub_add_eq_add_sub]
  simp_rw [t]
  exact h.deriv.sub (h.smul _)

/-! ## Rigidity

On a relative disc we can repeatedly apply Euler minus an integer k
without degrading the price. On the coefficient of order k this operator
acts by differentiation, nilpotent up to price errors. At every other
order it is an isometry. This separates orders.
-/

section Weight
omit [ElemTheory]

/-- The coefficient passes its price test, with weight w. -/
def Good (p : ℝ) (w : K) (g : K → A) : Prop :=
  ∀ z : K, Price 0 z → Price p (w • g z)

variable {w : K}

theorem weight_slope (hg : Tate g) (j w : K) (hz : Price 0 z) :
    indicial j (fun z => w • g z) z = w • indicial j g z := by
  rw [indicial, indicial, smul_add, (hg.holAt hz).difZ_const_smul, smul_comm j]

theorem Good.cut (hp : Good p w g) (hg : Tate g) (j : ℤ) :
    Good p w (indicial j g) := by
  intro z hz
  rw [← weight_slope hg _ _ hz]
  exact (hg.const_smul w).price_indicial (.intCast _) hp z hz

theorem Good.uncut (hg : Tate g) (hj : j ≠ 0) (hp : Good p w (indicial j g)) :
    Good p w g := by
  refine (hg.const_smul w).price_of_indicial (RootOK.intCast j) ?_
    (fun h => (hj (Int.cast_eq_zero.mp h)).elim)
  intro z hz
  rw [weight_slope hg _ _ hz]
  exact hp z hz

theorem constant_mod (hg : Tate g) (hp : ∀ z, Price 0 z → Price p (indicial 0 g z))
    (z : K) (hz : Price 0 z) : Price p (g z - g 0) := by
  have h0 : RootOK 0 := ⟨.zero, by rw [inv_zero]; exact .zero⟩
  refine (hg.sub (.const (g 0))).price_of_indicial h0 ?_ ?_ z hz
  · intro u hu
    rw [hg.indicial_sub (.const _) 0 hu]
    have c : indicial 0 (fun _ => g 0) u = 0 := by rw [indicial, zero_smul, difZ_const, add_zero]
    rw [c, sub_zero]
    exact hp u hu
  · intro _
    rw [sub_self]
    exact .zero

theorem Good.uncut_zero (hg : Tate g) (hp : Good p w (indicial 0 g)) (hz : Price 0 z)
    (hv : Price p (w • g z)) : Good p w g := by
  have c := constant_mod (p := p) (hg.const_smul w)
    (fun u hu => by rw [weight_slope hg _ _ hu]; exact hp u hu)
  exact fun u hu => absorb ((c u hu).sub_trans (c z hz).sub_symm) hv

end Weight

omit [ArcTheory] [TateTheory] [ElemTheory] in
theorem last_term (hx : x ∈ belt e) (h : Decodes e a f) (hp : Price p (f x)) (k : ℤ)
    (hk : ∀ j ≠ k, Good p (monom e x j) (a j)) : Price p (monom e x k • a k (K.log x)) := by
  obtain ⟨n,h₁,h₂⟩ := ((in_orders k).and (h.convs hx p)).exists
  have ht : Price p (trunc e a n x) := absorb h₂ hp
  rw [trunc, ← Finset.add_sum_erase _ _ h₁] at ht
  apply absorb (b := -∑ j ∈ (orders n).erase k, monom e x j • a j (K.log x))
  · rw [sub_neg_eq_add]
    exact ht
  · exact .neg (.sum fun j hj => hk j (Finset.mem_erase.mp hj).1 _ (.log _))

omit [ElemTheory] in
theorem undo (hx : x ∈ belt e) (h : Decodes e a f) (hp : Price p (f x)) (k : ℤ)
    (hk : Weighted e x p (fun j => indicial (j-k : ℤ) (a j))) : Weighted e x p a := by
  have other (j) (hj : j ≠ k) : Good p (monom e x j) (a j) :=
    Good.uncut (h.table.tate _) (sub_ne_zero.mpr hj) (hk j)
  intro j
  rcases eq_or_ne j k with rfl|hj
  · have h₀ : Good p (monom e x j) (indicial (j-j : ℤ) (a j)) := hk j
    rw [sub_self, Int.cast_zero] at h₀
    exact Good.uncut_zero (h.table.tate _) h₀ (.log _) (last_term hx h hp j other)
  · exact other j hj

theorem rigid_aux (hx : x ∈ belt e) (hq : ExactPrice q x)
    (s : Finset ℤ) (h : Decodes e a f) (hp : ∀ y ∈ disc q x, Price p (f y))
    (hok : ∀ j ∉ s, Good p (monom e x j) (a j)) :
    Weighted e x p a := by
  induction s using Finset.induction_on generalizing a f with
  | empty => exact fun j => hok j (Finset.notMem_empty j)
  | @insert k s _ ih =>
    -- Reduce to s by induction on nilpotence order in the k slot.
    have hn : ∃ n, Good p (monom e x k) (prime^[n] (a k)) :=
      let ⟨n,hh⟩ := ((h.table.tate k).nil p).exists
      ⟨n, fun z hz => smul_left (monom_bound hx k) (hh z hz)⟩
    obtain ⟨n,hn⟩ := hn
    induction n generalizing a f with
    | zero =>
      refine ih h hp fun j hj => ?_
      rcases eq_or_ne j k with rfl|hjk
      · exact hn
      exact hok j (mt Finset.mem_insert.mp (not_or_intro hjk hj))
    | succ n ihn =>
      refine undo hx h (hp x mem_disc_self) k (ihn (h.cut k) ?_ ?_ ?_)
      · intro y hy
        refine Price.sub ?_ (smul_left (.intCast _) (hp y hy))
        have u := (h.hol hx hq).price_difZ_disc hp hy (disc_exact hq hy).price
        rw [add_sub_cancel_right] at u
        exact u
      · exact fun j hj => (hok j hj).cut (h.table.tate j) _
      · have d : indicial (k-k : ℤ) (a k) = prime (a k) := by
          funext z
          rw [indicial, sub_self, Int.cast_zero, zero_smul, zero_add, prime]
        rw [d]
        exact hn

public theorem Decodes.window (h : Decodes e a f) (hx : x ∈ belt e)
    (hp : ∀ t ∈ delta, Price p (f (x*(1+t)))) : Weighted e x p a := by
  obtain ⟨q,hq⟩ := exists_exact hx.1.ne'
  obtain ⟨r,hr,hd⟩ := exists_deep hx
  obtain ⟨b,hb⟩ := h.table.rates
  obtain ⟨n,hn⟩ := (eventually_growth b hr p).exists
  refine rigid_aux hx hq (orders n) h ?_ ?_
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := window_of_disc hq hy
    exact hp t ht
  · intro j hj z hz
    rw [add_comm] at hn
    exact ((term_drop hd hr.le hj).smul (hb _ _ hz)).mono hn

/-! ## Removing the monomial weight -/

public section
omit [ArcTheory] [TateTheory] [ElemTheory]

/-- If the powered value passes for bases of sufficiently low valuation,
we can unweight. -/
theorem unweight (v : A) (m : ℕ) (h : ∀ q < p, ∀ r : ℝ, 0 < r →
    ∃ u : K, Low r u ∧ Price q (u ^ m • v)) :
    Price p v := by
  apply Price.close
  intro b hb
  obtain ⟨q,hbq,hq⟩ := exists_between hb
  obtain ⟨r,hr,hbr⟩ : ∃ r : ℝ, 0 < r ∧ b ≤ -(m*r)+q := by
    by_cases hm : m = 0
    · subst m
      exact ⟨1, one_pos, by simpa only [Nat.cast_zero, zero_mul, neg_zero, zero_add] using hbq.le⟩
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    exact ⟨(q-b)/m, div_pos (sub_pos.mpr hbq) hm', by rw [mul_div_cancel₀ _ hm'.ne']; linarith only⟩
  obtain ⟨u,hu,hv⟩ := h q hq r hr
  have hlow := hu.pow m
  have h' := hlow.inv.smul hv
  rw [inv_smul_smul₀ hlow.ne_zero] at h'
  exact h'.mono hbr

theorem remove_forward (he : Gap e) (hj : 0 ≤ j) (v : A)
    (h : ∀ q < p, ∃ s > 0, ∀ x ∈ belt e, ¬Price s x → Price q (monom e x j • v)) :
    Price p v := by
  apply unweight v j.toNat
  intro q hq r hr
  obtain ⟨s,hs,h⟩ := h q hq
  obtain ⟨x,hx,hl⟩ := he.exists_belt_low (lt_min hr hs)
  refine ⟨x,(Low.of_not hl).mono (min_le_left ..), ?_⟩
  simpa only [monom_nonneg hj] using h x hx (fun hh => hl (hh.mono (min_le_right ..)))

theorem remove_backward (he : Gap e) (hj : j < 0) (he0 : e ≠ 0) (v : A)
    (h : ∀ q < p, ∃ s > 0, ∀ x ∈ belt e, ¬Price s (e/x) → Price q (monom e x j • v)) :
    Price p v := by
  apply unweight v (-j).toNat
  intro q hq r hr
  obtain ⟨s,hs,h⟩ := h q hq
  obtain ⟨y,hy,hl⟩ := he.exists_belt_low (lt_min hr hs)
  refine ⟨y,(Low.of_not hl).mono (min_le_left ..), ?_⟩
  specialize h _ (belt_reflect (lt_of_le_of_ne he.nonneg (Ne.symm he0)) hy)
  rw [monom_neg hj, div_div_eq_mul_div, mul_div_cancel_left₀ _ he0] at h
  exact h (fun hh => hl (hh.mono (min_le_right ..)))

theorem remove_weight (he : Gap e) (hs : Seen e j) (v : A)
    (h : ∀ x ∈ belt e, Price p (monom e x j • v)) : Price p v := by
  rcases le_or_gt 0 j with hj|hj
  · exact remove_forward he hj v fun _ hq => ⟨1, one_pos, fun _ hx _ => (h _ hx).mono hq.le⟩
  · exact remove_backward he hj (hs.resolve_left (not_le.mpr hj)) v
      fun _ hq => ⟨1, one_pos, fun _ hx _ => (h _ hx).mono hq.le⟩

end

/-! ## Bijection -/

public theorem Decodes.coeff_eq (h : Decodes e a f) (hs : Seen e j) :
    Set.EqOn (coeff e f j) (a j) logDisk := by
  intro z hz
  refine eq_of_price fun p => remove_weight h.gap hs _ fun x hx => ?_
  exact (h.both.decode.sub h).window hx
    (fun _ _ => by rw [sub_self]; exact .zero) j z hz

omit [TateTheory] [ArcTheory] [ElemTheory] [Arcs A] [Cart A] in
public theorem coeff_dead (h : ¬(Seen e j ∧ Price 0 z)) : coeff e f j z = 0 := by
  rcases not_and_or.mp h with h|h
  · rw [coeff_missing h]
    rfl
  · exact coeff_off h

theorem Decodes.coeff_all (h : Decodes e a f)
    (h0 : ¬(Seen e j ∧ Price 0 z) → a j z = 0) :
    coeff e f j z = a j z := by
  by_cases he : Seen e j ∧ Price 0 z
  · exact h.coeff_eq he.1 he.2
  · rw [coeff_dead he, h0 he]

theorem Decodes.coeff_deriv (h : Both e f) (j : ℤ) :
    Set.EqOn (coeff e (euler f) j) (indicial j (coeff e f j)) logDisk := by
  by_cases hj : Seen e j
  · exact h.decode.deriv.coeff_eq hj
  rw [coeff_missing hj, coeff_missing hj]
  intro _ _
  change 0 = indicial _ (fun _ => 0) _
  rw [indicial, smul_zero, difZ_const, add_zero]

theorem price_forward (h : Both e f) (hp : OuterCheck e p f) (hj : 0 ≤ j) (z : K) :
    Price p (coeff e f j z) := by
  by_cases hz : Price 0 z
  · apply remove_forward h.gap hj
    intro q hq
    obtain ⟨s,hs,hq⟩ := hp q hq
    refine ⟨s,hs,fun x hx hl => h.decode.window hx ?_ j z hz⟩
    exact fun _ ht => hq _ (belt_window hx ht) (mt (window_prices x e ht).1.mp hl)
  · rw [coeff_off hz]
    exact .zero

theorem price_backward (h : Both e f) (hp : InnerCheck e p f) (hj : j < 0) (z : K) :
    Price p (coeff e f j z) := by
  by_cases hs : Seen e j ∧ Price 0 z
  · apply remove_backward h.gap hj (hs.1.resolve_left (not_le.mpr hj))
    intro q hq
    obtain ⟨s,hs',hq⟩ := hp q hq
    refine ⟨s,hs',fun x hx hl => h.decode.window hx ?_ j z hs.2⟩
    exact fun _ ht => hq _ (belt_window hx ht) (mt (window_prices x e ht).2.mp hl)
  · rw [coeff_dead hs]
    exact .zero

public theorem weighted_all (h : Both e f) (hx : x ∈ belt e)
    (hp : ∀ t ∈ delta, Price p (f (x*(1+t)))) (j : ℤ) (z : K) :
    Price p (monom e x j • coeff e f j z) := by
  by_cases hz : Price 0 z
  · exact h.decode.window hx hp j z hz
  · rw [coeff_off hz, smul_zero]
    exact .zero

public theorem price_iff (h : Both e f) :
    (∀ x ∈ belt e, Price p (f x)) ↔ ∀ j z, Price p (coeff e f j z) := by
  constructor
  · intro hp j z
    by_cases hs : Seen e j
    · exact remove_weight h.gap hs _ fun _ hx =>
        weighted_all h hx (fun _ ht => hp _ (belt_window hx ht)) _ _
    rw [coeff_missing hs]
    exact .zero
  · intro hp x hx
    have hb : Rates p (coeff e f) := fun _ _ _ => hp _ _
    exact h.decode.price hx (hb.weighted hx)

theorem estimate_remainder (h : Both e f) (hp : ∀ x ∈ belt e, Price p (f x)) (hx : x ∈ belt e)
    (h₁ : Price r x) (h₂ : Price r (e/x)) (n : ℕ) :
    Price (p+n*r) (f x - trunc e (coeff e f) n x) :=
  h.decode.remainder (fun j z _ => (price_iff h).mp hp j z) hx ⟨h₁,h₂⟩ n

omit [Zoom] in
public theorem makeExpansionTheory : ExpansionTheory where
  convs_trunc h hx := let ⟨_,hb⟩ := h.rates; hb.convs hx
  table h := h.decode.table
  synth_coeff h := h.decode.eq
  coeff_synth h he _ hj := (h.decode he).coeff_eq hj
  coeff_congr h he := by
    funext j z
    exact ((h.decode.congr he).coeff_all coeff_dead).symm
  bound h := let ⟨p,hp⟩ := h.decode.table.rates; ⟨p, fun _ hx => h.decode.price hx (hp.weighted hx)⟩
  price_iff h := price_iff h
  price_outer_coeff h hp _ hj := price_forward h hp hj
  price_inner_coeff h hp _ hj := price_backward h hp hj
  window h := weighted_all h
  price_sub_trunc h hp := fun hx _ h₁ h₂ => estimate_remainder h hp hx h₁ h₂
  arc h hx := by
    obtain ⟨q,hq⟩ := exists_exact hx.1.ne'
    exact h.decode.hol hx hq ((Arc.const _).mul ((Arc.const _).add .id))
      (fun _ ht => window_in_disc hq.price ht)
  holAt h hx := let ⟨q,hq⟩ := exists_exact hx.1.ne'; ⟨q,h.decode.hol hx hq⟩
  both_euler h := h.decode.deriv.both
  coeff_euler h := Decodes.coeff_deriv h
  add hf hg := (hf.decode.add hg.decode).both
  coeff_add hf hg j z :=
    (hf.decode.add hg.decode).coeff_all fun hn => by rw [coeff_dead hn, coeff_dead hn, add_zero]
  linear h L := (h.decode.linear L).both
  coeff_linear h L j z :=
    (h.decode.linear L).coeff_all fun hn => by rw [coeff_dead hn, map_zero]
  term h he j := (h.decode_term he j).both
  coeff_term h he j := fun hk _ hz => (h.decode_term he j).coeff_eq hk hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Neck.makeExpansionTheory

end

/-! ## Completeness and algebra -/

open ZoomCalc Filter

variable [Zoom] {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {e x y z : K} {p q r : ℝ} {j : ℤ} {a : ℤ → K → A} {f g : K → A}

public theorem Decodes.read [ExpansionTheory] (h : Decodes e a f) (hs : Seen e j)
    (hz : Price 0 z) : coeff e f j z = a j z :=
  h.table.coeff_eq h.gap h.eq hs hz

/-! ## Closure -/

namespace Approximation

/-- Uniform convergence in each relative disc. -/
def Close (e : K) (f : K → A) (u : ℕ → K → A) : Prop :=
  ∀ x ∈ belt e, ∀ p, ∀ᶠ n in atTop, ∀ t ∈ delta, Price p (f (x*(1+t)) - u n (x*(1+t)))

variable [ExpansionTheory] {u : ℕ → K → A}

theorem weighted_cauchy (hu : ∀ n, Both e (u n)) (hl : Close e f u)
    (hx : x ∈ belt e) (p : ℝ) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ j z,
      Price p (monom e x j • (coeff e (u m) j z - coeff e (u n) j z)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl _ hx p)
  refine ⟨N, fun m hm n hn j z => ?_⟩
  rw [← (hu m).coeff_sub (hu n)]
  exact ((hu m).sub (hu n)).window hx
    (fun _ ht => (hN _ hm _ ht).sub_symm.sub_trans (hN _ hn _ ht)) j z

theorem row_cauchy (hu : ∀ n, Both e (u n)) (hl : Close e f u) (j : ℤ) (p : ℝ) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z, Price p (coeff e (u m) j z - coeff e (u n) j z) := by
  by_cases hs : Seen e j
  · obtain ⟨x,hx⟩ := (hu 0).gap.belt_nonempty
    obtain ⟨r,hr⟩ := exists_price (monom e x j)⁻¹
    obtain ⟨N,hN⟩ := weighted_cauchy hu hl hx (p-r)
    refine ⟨N, fun m hm n hn z => ?_⟩
    have w := hr.smul (hN _ hm _ hn j z)
    rwa [inv_smul_smul₀ (present hs hx.1.ne'), add_sub_cancel] at w
  exact ⟨0, fun _ _ _ _ _ => by rw [coeff_missing hs, coeff_missing hs, sub_self]; exact .zero⟩

variable [TateTheory]

theorem closed (hu : ∀ n, Both e (u n)) (hl : Close e f u)
    (hp : ∀ x ∈ belt e, Price p (f x)) : Both e f := by
  have he := (hu 0).gap
  -- Take the coefficient limit.
  have ex (j z) : ∃ v, Convs (fun n => coeff e (u n) j z) v :=
    PriceCauchy.complete fun q =>
      let ⟨N,hN⟩ := row_cauchy hu hl j q
      ⟨N, fun _ hm _ hn => hN _ hm _ hn z⟩
  choose a ha using ex
  have ht (j) : Tate (a j) := by
    refine Tate.of_approx fun q => ?_
    obtain ⟨N,hN⟩ := row_cauchy hu hl j q
    refine ⟨_, (hu N).tate_coeff j, fun z _ => (ha j z).sub_price ?_⟩
    exact eventually_atTop.mpr ⟨N, fun _ hm => hN _ hm _ le_rfl z⟩
  -- Bound from window rigidity.
  have hb : Rates p a := by
    intro j z _
    by_cases hs : Seen e j
    · refine remove_weight he hs _ fun x hx => ?_
      apply ((ha j z).limZ.const_smul _).price
      filter_upwards [hl x hx p] with n hn
      exact (hu n).window hx
        (fun _ h => absorb (hn _ h).sub_symm (hp _ (belt_window hx h))) j z
    exact (ha j z).price (.of_forall fun _ => by rw [coeff_missing hs]; exact .zero)
  have ta : Table a := ⟨ht,p,hb⟩
  refine ⟨he,a,ta,fun x hx => eq_of_price fun q => ?_⟩
  -- Compare the limit with a good approximant. The *weighted* estimate
  -- gives a comparison sharp simultaneously for all orders.
  obtain ⟨N,hN⟩ := weighted_cauchy hu hl hx q
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop N).and (hl _ hx q)).exists
  have near := h 0 zero_mem_delta
  rw [add_zero, mul_one] at near
  refine Price.sub_trans ?_ near.sub_symm
  refine ((ta.decode he).sub (hu n).decode).price hx fun j z _ => ?_
  apply ((((ha j z).limZ.sub (.const _)).const_smul _).price)
  exact eventually_atTop.mpr ⟨N, fun _ hm => hN _ hm _ hn _ _⟩

theorem of_approx (hp : ∃ p, ∀ x ∈ belt e, Price p (f x))
    (h : ∀ r : ℝ, 0 < r → ∀ q : ℝ, ∃ g, Both e g ∧
      ∀ x ∈ belt e, Price r x → Price r (e/x) → Price q (f x - g x)) : Both e f := by
  obtain ⟨p,hp⟩ := hp
  choose u hu hl using fun n : ℕ => h (1/(n+1)) (by positivity) n
  refine closed hu ?_ hp
  intro x hx q
  obtain ⟨r,hr,hd⟩ := exists_deep hx
  filter_upwards [eventually_growth 0 hr 1, eventually_ge_atTop ⌈q⌉₊] with n hn hn' t ht
  have le : (1 : ℝ)/(n+1) ≤ r := (div_le_iff₀ (by positivity)).mpr (by linarith only [hn,hr])
  have hw := (hd.window ht).mono le
  exact (hl n _ (belt_window hx ht) hw.1 hw.2).mono ((Nat.le_ceil q).trans (Nat.cast_le.mpr hn'))

end Approximation

/-! ## Multiplication -/

namespace Product

theorem monom_minus (e x : K) (n : ℕ) : monom e x (-(n:ℤ)) = (e/x)^n := by
  cases n with
  | zero =>
    rw [Int.natCast_zero, neg_zero, monom_zero, pow_zero]
  | succ n =>
    rw [monom_neg (by omega), neg_neg, Int.toNat_natCast]

theorem factors (e : K) (j : ℤ) :
    ∃ m n : ℕ, ∀ x, monom e x j = x^m * (e/x)^n := by
  rcases le_or_gt 0 j with h|h
  · exact ⟨j.toNat,0,fun x => by rw [monom_nonneg h, pow_zero, mul_one]⟩
  · exact ⟨0,(-j).toNat,fun x => by rw [monom_neg h, pow_zero, one_mul]⟩

variable [ExpansionTheory]

theorem powers (he : Gap e) (hg : Tate g) (m n : ℕ) :
    Both e (fun x => (x^m * (e/x)^n) • g (K.log x)) := by
  induction m generalizing n with
  | zero =>
    simpa only [monom_minus, pow_zero, one_mul] using hg.term he (-(n:ℤ))
  | succ m ih =>
    cases n with
    | zero =>
      simpa only [monom_nat, pow_zero, mul_one] using hg.term he ((m+1 : ℕ):ℤ)
    | succ n =>
      refine ((ih n).const_smul e).congr fun x hx => ?_
      beta_reduce
      rw [smul_smul, pow_succ', pow_succ', mul_mul_mul_comm x,
        mul_div_cancel₀ _ hx.1.ne']

variable [TateTheory]

theorem trunc_prod {b : ℤ → K → K}
    (ha : Table a) (hb : Table b) (he : Gap e) (n : ℕ) :
    Both e (fun x => trunc e b n x • trunc e a n x) := by
  simp_rw [trunc, Finset.sum_smul, Finset.smul_sum]
  refine Both.sum he fun i _ => Both.sum he fun j _ => ?_
  obtain ⟨m,s,hm⟩ := factors e i
  obtain ⟨k,t,hk⟩ := factors e j
  refine (powers he ((hb.tate i).smul (ha.tate j)) (m+k) (s+t)).congr fun x _ => ?_
  beta_reduce
  rw [pow_add, pow_add, mul_mul_mul_comm (x^m), ← hm, ← hk, smul_smul, smul_smul,
    smul_eq_mul, mul_right_comm (monom e x i)]

theorem smul {u : K → K} (hu : Both e u) (hf : Both e f) :
    Both e (fun x => u x • f x) := by
  obtain ⟨p,hp⟩ := hu.table.rates
  obtain ⟨q,hq⟩ := hf.table.rates
  have bu := hu.price_of_coeff hp
  have bf := hf.price_of_coeff hq
  refine Approximation.of_approx ⟨p+q, fun x hx => (bu x hx).smul (bf x hx)⟩ fun r hr b => ?_
  obtain ⟨n,hn⟩ := (eventually_growth (p+q) hr b).exists
  refine ⟨_, trunc_prod hf.table hu.table hf.gap n, fun x hx h₁ h₂ => Price.mono ?_ hn⟩
  apply Price.sub_trans (b := trunc e (coeff e u) n x • f x)
  · rw [← sub_smul, add_right_comm]
    exact (hu.price_sub_trunc bu hx h₁ h₂ n).smul (bf x hx)
  · rw [← smul_sub, add_assoc]
    exact ((hp.weighted hx).trunc_price n).smul (hf.price_sub_trunc bf hx h₁ h₂ n)

end Product

/-! ## Scaling and reflection -/

variable {u v d : K}

namespace Scaling

def factor (u v : K) (j : ℤ) := if 0 ≤ j then u ^ j.toNat else v ^ (-j).toNat

theorem monom_scale (he : e = u*v*d) (hu : 0 < u) (x : K) (j : ℤ) :
    monom d x j * factor u v j = monom e (u*x) j := by
  rw [monom, monom, factor, mul_comm, scale_inner he hu]
  split <;> rw [mul_pow]

variable [TateTheory] [ExpansionTheory]

theorem scale (hf : Both e f) (hd : Gap d) (he : e = u*v*d) (hu : 0 < u)
    (hpu : Price 0 u) (hpv : Price 0 v) :
    Decodes d (fun j z => factor u v j • coeff e f j (K.log u + z)) (fun x => f (u*x)) := by
  obtain ⟨p,hp⟩ := hf.table.rates
  refine ⟨hd, ⟨?_, p, ?_⟩, ?_⟩
  · intro j
    exact ((hf.tate_coeff j).comp ((Tate.const _).add .id)
      (fun _ hz => (Price.log u).add hz)).const_smul _
  · intro j z hz
    refine smul_left ?_ (hp j _ ((Price.log _).add hz))
    unfold factor
    split
    · exact pow_unit hpu _
    · exact pow_unit hpv _
  · intro x hx
    simp_rw [trunc, smul_smul, monom_scale he hu, ← K.log_mul hu.ne' hx.1.ne']
    exact hf.convs (belt_scale he hu hpu hpv hx)

theorem coeff_scale (hf : Both e f) (hd : Gap d) (he : e = u*v*d) (hu : 0 < u)
    (hpu : Price 0 u) (hpv : Price 0 v) (j : ℤ) (hz : Price 0 z) :
    coeff d (fun x => f (u*x)) j z = factor u v j • coeff e f j (K.log u + z) := by
  by_cases hj : Seen d j
  · exact (scale hf hd he hu hpu hpv).read hj hz
  obtain ⟨hlt,rfl⟩ := unseen hj
  rw [he, mul_zero, coeff_neg_zero hlt, coeff_neg_zero hlt]
  exact (smul_zero _).symm

end Scaling

omit [Zoom] [Module K A] [Prices A] [Arcs A] [Cart A] in
theorem sum_flip (n : ℕ) (F : ℤ → A) :
    ∑ j ∈ orders n, F j = ∑ j ∈ orders n, F (-j) := by
  have h (j) (hj : j ∈ orders n) : -j ∈ orders n := by
    rw [orders, Finset.mem_Ioo] at *
    omega
  exact Finset.sum_nbij' (-·) (-·) h h (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
    (fun _ _ => by rw [neg_neg])

theorem flip_flip (he : 0 < e) (x : K) : e / (e/x) = x := by
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ he.ne']

theorem monom_flip (he : 0 < e) (x : K) (j : ℤ) :
    monom e x (-j) = monom e (e/x) j := by
  rcases lt_trichotomy j 0 with hj|rfl|hj
  · rw [monom_nonneg (neg_nonneg.mpr hj.le), monom_neg hj, flip_flip he]
  · rw [neg_zero, monom_zero, monom_zero]
  · rw [monom_neg (neg_lt_zero.mpr hj), neg_neg, monom_nonneg hj.le]

theorem decode_flip [TateTheory] [ExpansionTheory] (hf : Both e f) (he : 0 < e) :
    Decodes e (fun j z => coeff e f (-j) (K.log e - z)) (fun x => f (e/x)) := by
  obtain ⟨p,hp⟩ := hf.table.rates
  refine ⟨hf.gap, ⟨?_, p, fun _ _ hz => hp _ _ ((Price.log e).sub hz)⟩, ?_⟩
  · exact fun j => (hf.tate_coeff (-j)).comp ((Tate.const _).sub .id)
      (fun _ hz => (Price.log e).sub hz)
  · intro x hx
    refine ((hf.convs (belt_reflect he hx)).limZ.congr ?_).convs
    refine .of_forall fun n => ?_
    unfold trunc
    beta_reduce
    rw [← K.log_div he.ne' hx.1.ne']
    symm
    rw [sum_flip]
    simp only [neg_neg, monom_flip he]

/-! ## Profiles -/

public abbrev innerOnly (e : K) (f : K → A) (j : ℤ) :=
  if 0 ≤ j then (0 : K → A) else coeff e f j

public theorem Rates.inner (hp : Rates p (coeff e f)) (h : Price r (e/x)) (hr : 0 ≤ r) :
    Fast e x p r (innerOnly e f) := by
  intro n j hj
  unfold innerOnly
  split
  · rw [Pi.zero_apply, smul_zero]
    exact .zero
  next hj' =>
    rw [monom_neg (lt_of_not_ge hj'), add_comm]
    rw [orders, Finset.mem_Ioo] at hj
    exact ((h.pow _).mono
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hr)).smul (hp _ _ (.log _))

section Profiles

variable [ExpansionTheory]

public theorem Both.convs_inner (hf : Both e f) (h : High 0 (e/x)) :
    Convs (fun n => trunc e (innerOnly e f) n x) (innerTail e f x) :=
  let ⟨_,hr,h⟩ := h
  let ⟨_,hp⟩ := hf.table.rates
  (hp.inner h hr.le).convs hr

public theorem Both.decode_outer (hf : Both e f) : Decodes 0 (coeff e f) (outer e f) :=
  (hf.table.decode Gap.zero).congr fun _ hx => by rw [outer, ite_eq_left hx.2.1]

theorem split_tail (hf : Both e f) (hx : 0 < x) (hy : High 0 (e/x)) :
    f x = outer e f x + innerTail e f x := by
  by_cases h : High 0 x
  · have co := hf.decode_outer.convs (mem_belt_zero.mpr ⟨hx,h⟩)
    refine (hf.convs ⟨hx,h,hy⟩).uniq
      (((co.limZ.add (hf.convs_inner hy).limZ).congr ?_).convs)
    refine .of_forall fun n => ?_
    unfold trunc
    beta_reduce
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_or_gt 0 j with hj|hj
    · rw [innerOnly, ite_eq_left hj, Pi.zero_apply, smul_zero, add_zero, monom_nonneg hj, monom_nonneg hj]
    · rw [innerOnly, ite_eq_right (not_le.mpr hj), monom_neg hj, zero_div, zero_pow (by omega),
        zero_smul, zero_add]
  rw [outer, ite_eq_right h, sub_add_cancel]

theorem price_sub_outer (hf : Both e f) (hp : ∀ x ∈ belt e, Price p (f x))
    (hx : 0 < x) (hy : High 0 (e/x)) (hr : Price r (e/x)) :
    Price (p+r) (f x - outer e f x) := by
  rw [split_tail hf hx hy, add_sub_cancel_left]
  apply (hf.convs_inner hy).price
  refine .of_forall fun n => Price.sum fun j _ => ?_
  rcases le_or_gt 0 j with hj|hj
  · rw [innerOnly, ite_eq_left hj, Pi.zero_apply, smul_zero]
    exact .zero
  rw [innerOnly, ite_eq_right (not_le.mpr hj), monom_neg hj, add_comm]
  apply Price.smul _ (hf.price_coeff hp _ _)
  obtain ⟨m,hm⟩ : ∃ m, (-j).toNat = m + 1 := ⟨(-j).toNat - 1, by omega⟩
  rw [hm, pow_succ]
  simpa only [zero_add] using (pow_unit hy.price m).mul hr

variable [TateTheory]

theorem profile_flip (hf : Both e f) (he : 0 < e) (hx : 0 < x) (hy : High 0 (e/x)) :
    outer e (fun z => f (e/z)) (e/x) = innerTail e f x + coeff e f 0 (K.log x) := by
  have flip := decode_flip hf he
  have co := flip.both.decode_outer.convs
    (mem_belt_zero.mpr ⟨div_pos he hx,hy⟩)
  refine ((co.limZ.congr ?_).convs.uniq
    (((hf.convs_inner hy).limZ.add (.const _)).convs))
  filter_upwards [in_orders 0] with n hn
  rw [trunc, sum_flip]
  apply sub_eq_iff_eq_add'.mp
  rw [trunc, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem 0 hn]
  · rw [neg_zero, innerOnly, ite_eq_left le_rfl, Pi.zero_apply, smul_zero, sub_zero,
      monom_zero, one_smul, flip.read (.inr he.ne') (.log _),
      neg_zero, K.log_div he.ne' hx.ne', sub_sub_cancel]
  · intro j _ hj
    rw [flip.read (.inr he.ne') (.log _), neg_neg, K.log_div he.ne' hx.ne', sub_sub_cancel]
    rcases lt_or_gt_of_ne hj with hj|hj
    · rw [innerOnly, ite_eq_right (not_le.mpr hj),
        monom_nonneg (neg_nonneg.mpr hj.le), monom_neg hj, sub_self]
    · rw [innerOnly, ite_eq_left hj.le, Pi.zero_apply, smul_zero,
        monom_neg (neg_lt_zero.mpr hj), zero_div, zero_pow (by omega), zero_smul, sub_self]

theorem split_profiles (hf : Both e f) (he : 0 < e) (hx : 0 < x) :
    f x = outer e f x + outer e (fun z => f (e/z)) (e/x) - coeff e f 0 (K.log x) := by
  rcases hf.gap.high_or x with h|h
  · have flip := decode_flip hf he
    have hy : High 0 (e/(e/x)) := by rwa [flip_flip he]
    have hp := profile_flip flip.both he (div_pos he hx) hy
    have ht := split_tail flip.both (div_pos he hx) hy
    simp only [flip_flip he] at hp ht
    rw [flip.read (.inr he.ne') (.log _), neg_zero, K.log_div he.ne' hx.ne', sub_sub_cancel] at hp
    rw [hp, ht]
    abel
  · rw [profile_flip hf he hx h, ← add_assoc, add_sub_cancel_right]
    exact split_tail hf hx h

-- Scaling also works outside the expansion range.

theorem outer_scale (hf : Both e f) (hd : Gap d) (he : e = u*v*d) (hu : 0 < u)
    (hpu : Price 0 u) (hpv : Price 0 v) (hx : 0 < x) :
    outer d (fun z => f (u*z)) x = outer e f (u*x) := by
  have hs := (Scaling.scale hf hd he hu hpu hpv).both
  rcases hd.high_or x with h|h
  · have hm : High 0 (u*x) := by simpa only [add_zero] using hpu.mul_high h
    refine (hs.decode_outer.convs (mem_belt_zero.mpr ⟨hx,h⟩)).uniq
      (((hf.decode_outer.convs (mem_belt_zero.mpr ⟨mul_pos hu hx,hm⟩)).limZ.congr ?_).convs)
    refine .of_forall fun _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Scaling.coeff_scale hf hd he hu hpu hpv _ (.log _), K.log_mul hu.ne' hx.ne',
      smul_smul, Scaling.monom_scale (e := 0) (by rw [mul_zero]) hu]
  · have hm : High 0 (e/(u*x)) := by simpa only [scale_inner he hu, add_zero] using hpv.mul_high h
    rw [eq_sub_of_add_eq (split_tail hs hx h).symm,
      eq_sub_of_add_eq (split_tail hf (mul_pos hu hx) hm).symm]
    refine congrArg (fun s => f (u*x) - s) ?_
    refine (hs.convs_inner h).uniq (((hf.convs_inner hm).limZ.congr ?_).convs)
    refine .of_forall fun _ => Finset.sum_congr rfl fun j _ => ?_
    rcases le_or_gt 0 j with hj|hj
    · rw [innerOnly, innerOnly, ite_eq_left hj, ite_eq_left hj, Pi.zero_apply, Pi.zero_apply,
        smul_zero, smul_zero]
    · rw [innerOnly, innerOnly, ite_eq_right (not_le.mpr hj), ite_eq_right (not_le.mpr hj),
        Scaling.coeff_scale hf hd he hu hpu hpv _ (.log _), K.log_mul hu.ne' hx.ne',
        smul_smul, Scaling.monom_scale he hu]

end Profiles

/-! ## Single end -/

omit [Prices A] [Arcs A] [Cart A] in
public theorem trunc_zero (a : ℤ → K → A) (n : ℕ) (x : K) :
    trunc 0 a n x = ∑ i ∈ Finset.range n, x^i • a i (K.log x) := by
  rw [trunc]
  have e : Finset.Ico (0:ℤ) (n:ℤ) ⊆ orders n := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_Ioo.mpr (by omega)
  rw [← Finset.sum_subset e]
  · refine Finset.sum_nbij' Int.toNat Nat.cast ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_Ico.mpr (by omega)
    · exact fun _ hi => Int.toNat_of_nonneg (Finset.mem_Ico.mp hi).1
    · exact fun _ _ => Int.toNat_natCast _
    · intro i hi
      have h := (Finset.mem_Ico.mp hi).1
      rw [monom_nonneg h, Int.toNat_of_nonneg h]
  · intro i hi hlo
    rw [orders, Finset.mem_Ioo] at hi
    rw [Finset.mem_Ico] at hlo
    rw [monom_neg (by omega), zero_div, zero_pow (by omega), zero_smul]

theorem arc_decode [ArcTheory] (hf : Arc f)
    (hp : ∃ p, ∀ x ∈ delta, Price p (f x)) :
    Decodes 0 (fun j _ => coeffZ f j.toNat) f := by
  obtain ⟨p,hp⟩ := hp
  refine ⟨Gap.zero, ⟨fun _ => .const _, p, fun _ _ _ => hf.price_coeffZ hp _⟩, ?_⟩
  intro x hx
  simp_rw [trunc_zero, Int.toNat_natCast]
  exact hf.convs_sum_range hx.2.1

variable [ExpansionTheory]

theorem shift_decode (hf : End f) :
    Decodes 0 (fun j => coeff 0 f (j+1))
      (fun x => x⁻¹ • (f x - coeff 0 f 0 (K.log x))) := by
  obtain ⟨p,hp⟩ := hf.table.rates
  refine ⟨Gap.zero, ⟨fun _ => hf.tate_coeff _, p, fun _ => hp _⟩, ?_⟩
  intro x hx
  have hf' : LimZ atTop (fun n => trunc 0 (coeff 0 f) (n+1) x) (f x) :=
    (hf.convs hx).limZ.comp (tendsto_add_atTop_nat 1)
  refine (((hf'.sub (.const _)).const_smul _).congr ?_).convs
  refine .of_forall fun n => ?_
  beta_reduce
  rw [trunc_zero, trunc_zero, Finset.sum_range_succ', pow_zero, one_smul, Nat.cast_zero,
    add_sub_cancel_right, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [pow_succ', smul_smul, inv_mul_cancel_left₀ hx.1.ne', Nat.cast_add, Nat.cast_one]

public theorem end_constant_zero (hf : End f)
    (h : ∀ p, ∃ r, ∀ x ∈ belt (0:K), Price r x → Price p (f x)) :
    coeff 0 f 0 = 0 := by
  funext z
  refine zero_of_price fun p => ?_
  obtain ⟨r,h⟩ := h p
  let x := mon (max 1 r)
  have hx : x ∈ belt 0 :=
    mem_belt_zero.mpr ⟨mon_pos _, (Price.mon _).high (one_pos.trans_le (le_max_left ..))⟩
  have w (t) (ht : t ∈ delta) : Price p (f (x*(1+t))) :=
    h _ (belt_window hx ht)
      ((window_prices x 0 ht).1.mpr ((Price.mon _).mono (le_max_right ..)))
  simpa only [monom_zero, one_smul] using hf.window hx w 0 z

variable [TateTheory] [ArcTheory]

omit [ArcTheory] in
theorem constant_product {f : K → K} (hf : End f) (hg : End g) (z : K) :
    coeff 0 (fun x => f x • g x) 0 z = coeff 0 f 0 z • coeff 0 g 0 z := by
  obtain ⟨p,hp⟩ := hf.bound
  obtain ⟨q,hq⟩ := hg.bound
  have h := Product.smul hf hg
  have b := (hf.tate_coeff 0).smul (hg.tate_coeff 0)
  have hb := b.both_log Gap.zero
  by_cases hz : Price 0 z
  · have e := b.coeff_log Gap.zero 0 hz
    rw [ite_eq_left rfl] at e
    rw [← e, ← sub_eq_zero, ← h.coeff_sub hb]
    suffices hh : ∀ s, ∃ r, ∀ x ∈ belt 0, Price r x →
        Price s (f x • g x - coeff 0 f 0 (K.log x) • coeff 0 g 0 (K.log x)) by
      rw [end_constant_zero (h.sub hb) hh]; rfl
    refine fun s => ⟨s-(p+q), fun x hx hr => ?_⟩
    apply Price.sub_trans (b := coeff 0 f 0 (K.log x) • g x)
    · rw [← sub_smul]
      exact ((hf.price_sub_log_end hp hx hr).smul (hq x hx)).mono (by linarith only)
    · rw [← smul_sub]
      exact ((hf.price_coeff hp _ _).smul (hg.price_sub_log_end hq hx hr)).mono (by linarith only)
  · rw [coeff_off hz, coeff_off hz, zero_smul]

omit [Zoom] in
public theorem makeNeckTheory : NeckTheory where
  of_approx hp := Approximation.of_approx hp
  smul h := Product.smul h
  scale hf hd he hu hpu hpv := (Scaling.scale hf hd he hu hpu hpv).both
  coeff_scale hf hd he hu hpu hpv j := fun hz => Scaling.coeff_scale hf hd he hu hpu hpv j hz
  reflect hf he := (decode_flip hf he).both
  coeff_reflect hf he j := fun hz => (decode_flip hf he).read (.inr he.ne') hz
  end_outer hf := hf.decode_outer.both
  coeff_outer hf _ hj := by
    funext z
    by_cases hz : Price 0 z
    · exact hf.decode_outer.read (.inl hj) hz
    · rw [coeff_off hz, coeff_off hz]
  split_tail hf := fun hx hy => split_tail hf hx hy
  split hf he := fun hx => split_profiles hf he hx
  price_sub_outer hf hp := fun hx hy hr => price_sub_outer hf hp hx hy hr
  outer_scale hf hd he hu hpu hpv := fun hx => outer_scale hf hd he hu hpu hpv hx
  of_arc hf hp := (arc_decode hf hp).both
  coeff_of_arc hf hp j := fun hz => by
    rw [(arc_decode hf hp).read (.inl (Int.natCast_nonneg _)) hz, Int.toNat_natCast]
  end_shift hf := (shift_decode hf).both
  coeff_shift hf _ hj := by
    funext z
    by_cases hz : Price 0 z
    · exact (shift_decode hf).read (.inl hj) hz
    · rw [coeff_off hz, coeff_off hz]
  coeff_zero_smul hf := constant_product hf

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Neck.makeNeckTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck
