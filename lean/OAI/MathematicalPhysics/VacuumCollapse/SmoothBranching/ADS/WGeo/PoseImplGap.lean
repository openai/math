module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Arithmetic gaps at a weighted algebraically independent point

Primary pose tool. A finite list of design coordinates is algebraically
independent over ℤ. We observe it up to an infinitesimal tolerance, and
with each variable scaled by its own power of a small parameter (`slip`,
exact price zero). All this is in the Robinson field `K`.

We produce a cap, slower than any power of the reciprocal parameter. Up to
the cap (or any fixed power of it) we allow hyper-integer coefficients and
still have power lower bounds for nonzero polynomials at the observed point.
This gives both small-denominator control and algebraic independence of
residues over a short coefficient field.

Then apply this theorem to prove `PoseTheory`, including the canopy,
noncancellation, separation, and third-plane test. See ADS qecho and
hmem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Pose.Arith

open ZoomCalc Wave

open Filter
open scoped Topology
open Wave.Mem (slip)

variable {ι : Type} [Fintype ι]

/-- Weight of a monomial. -/
def wt (w : ι → ℕ) (e : ι →₀ ℕ) : ℕ := ∑ i, w i * e i

/-! ### Real stability

Factoring out the weight, the terms of minimal weight are stable
and higher weights are small. -/

variable {κ : Type} [Fintype κ] {E : κ → ι →₀ ℕ} {v : ι → ℝ} {k : κ}

open MvPolynomial in
private theorem nonvanish (hv : AlgebraicIndependent ℤ v) (hE : Function.Injective E)
    (c : κ → ℤ) (hc : c k ≠ 0) :
    ∑ j, (c j : ℝ) * ∏ i, v i ^ E j i ≠ 0 := by
  classical
  let p := ∑ j, monomial (E j) (c j)
  intro h
  have hp : p = 0 := by
    apply algebraicIndependent_iff.mp hv
    dsimp only [p]
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  apply hc
  calc
    _ = p.coeff (E k) := by
      dsimp only [p]
      simp only [coeff_sum, coeff_monomial, hE.eq_iff]
      rw [Finset.sum_ite_eq' _ _, ite_eq_left (Finset.mem_univ k)]
    _ = 0 := by rw [hp]; rfl

private theorem stable (hv : AlgebraicIndependent ℤ v) (w : ι → ℕ)
    (hE : Function.Injective E) (c : κ → ℤ) (hc : c k ≠ 0) :
    ∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 (0, v), 0 ≤ z.1 →
      z.1 ^ (wt w (E k) + 1) ≤
        |∑ j, (c j : ℝ) * ∏ i, (z.1 ^ w i * z.2 i) ^ E j i| := by
  have mem {j} (h : c j ≠ 0) : j ∈ Finset.univ.filter (c · ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image _ (fun j => wt w (E j)) ⟨k, mem hc⟩
  let m := wt w (E l)
  let a j := wt w (E j) - m
  let f (z : ℝ × (ι → ℝ)) :=
    ∑ j, ((c j : ℝ) * z.1 ^ a j) * ∏ i, z.2 i ^ E j i
  have hf : Continuous f := by
    refine continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (continuous_fst.pow _)).mul
        (continuous_finsetProd _ fun i _ => ?_)
    exact ((continuous_apply i).comp continuous_snd).pow _
  have hn : f (0, v) ≠ 0 := by
    have h : c l * 0 ^ a l ≠ 0 := by
      rw [show a l = 0 from Nat.sub_self _, pow_zero, mul_one]
      exact (Finset.mem_filter.mp hl).2
    simpa only [f, Int.cast_mul, Int.cast_pow, Int.cast_zero] using
      nonvanish hv hE (fun j => c j * 0 ^ a j) h
  have am {j} (h : c j ≠ 0) : m + a j = wt w (E j) :=
    Nat.add_sub_of_le (hmin j (mem h))
  have ev : ∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 (0, v),
      z.1 ^ (a k + 1) < |f z| :=
    (continuous_fst.pow _).continuousAt.eventually_lt hf.abs.continuousAt (by
      change (0 : ℝ) ^ (a k + 1) < _
      rw [pow_succ, mul_zero]
      exact abs_pos.mpr hn)
  filter_upwards [ev] with z hz
  intro h
  rw [← am hc, add_assoc, pow_add]
  have h0 := pow_nonneg h m
  apply (mul_le_mul_of_nonneg_left hz.le h0).trans_eq
  rw [← abs_of_nonneg h0, ← abs_mul]
  dsimp only [f]
  rw [Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  by_cases hj : c j = 0
  · rw [hj, Int.cast_zero, zero_mul, zero_mul, zero_mul, mul_zero]
  · simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [← wt, ← am hj, pow_add, ← mul_assoc, mul_left_comm, mul_assoc]

open Ultra

/-! ### Overspill

First secure the inequality simultaneously up to any fixed integer height,
then apply countable saturation (there are countably many monomial lists).
-/

private theorem spill {α : Type} [Nonempty α] [Countable α] (p : Hy (α → ℕ → Prop))
    (h : ∀ a (n : ℕ), Ev (p a n)) :
    ∃ N : Hy ℕ, Near atTop N ∧ ∀ a, Ev (p a N) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat α
  obtain ⟨N, hN, hp⟩ := overspill (fun n => ∀ k ∈ Set.Iic n, p (f k) n)
    (fun n => (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ => h (f k) n)
  refine ⟨N, hN, fun a => ?_⟩
  obtain ⟨k, rfl⟩ := hf a
  exact (hp.and (near_atTop.mp hN k)).mono fun e => e.1 k e.2

private def Test (w : ι → ℕ) (v : ι → ℝ) (E : κ → ι →₀ ℕ)
    (N : ℕ) (s h : ℝ) : Prop :=
  Function.Injective E →
  ∀ c ∈ {c : κ → ℤ | ∀ j, |c j| < N},
  ∀ k, c k ≠ 0 →
  ∀ y : ι → ℝ, (∀ i, |y i - v i| < h) →
    s ^ (wt w (E k) + 1) ≤
      |∑ j, (c j : ℝ) * ∏ i, (s ^ w i * y i) ^ E j i|

private theorem test_ev (hv : AlgebraicIndependent ℤ v) {s h : Hy ℝ}
    (hs : Near (𝓝 0) s) (hp : Ev (0 < s))
    (hh : ∀ r : ℝ, 0 < r → Ev (h < r))
    (w : ι → ℕ) (E : κ → ι →₀ ℕ) (N : ℕ) :
    Ev (Test w v E N s h) := by
  have finite : Set.Finite {c : κ → ℤ | ∀ j, |c j| < N} :=
    (Set.Finite.pi fun _ : κ => Set.finite_Ioo (-(N : ℤ)) N).subset
      fun _ hc j _ => abs_lt.mp (hc j)
  refine ev_imp.mpr fun hE =>
    (eventually_all_finite finite).mpr fun c _ =>
    eventually_all.mpr fun k =>
    ev_imp.mpr fun hc =>
    ev_forall.mpr fun y =>
    ev_imp.mpr fun hy => ?_
  have hy' : Near (𝓝 v) y := by
    refine tendsto_pi_nhds.mpr fun i =>
      Metric.tendsto_nhds.mpr fun r hr =>
      (hy.and (hh r hr)).mono fun g => ?_
    rw [Real.dist_eq]
    exact (g.1 i).trans g.2
  have hz : Near (𝓝 (0, v)) (s, y) := hs.tendsto.prodMk_nhds hy'.tendsto
  exact ev_imp.mp (hz.ev (stable hv w (ev_const.mp hE) c (ev_const.mp hc)))
    (hp.mono fun g => g.le)

variable [Zoom]

theorem slip_lt (r : ℝ) (hr : 0 < r) : slip < K.real r := by
  have e := Mem.slip_large r⁻¹
  rw [map_inv₀] at e
  exact (inv_lt_inv₀ ((map_zero K.real) ▸ K.real_strictMono hr) Mem.slip_pos).mp e

/-- Infinite but slower than the reciprocal slip. -/
structure Slow (b : K) : Prop where
  large (r : ℝ) : K.real r < b
  pow (n : ℕ) : b ^ n ≤ slip⁻¹

private theorem overshoot (hv : AlgebraicIndependent ℤ v) (w : ι → ℕ) {h : K}
    (hh : ∀ r : ℝ, 0 < r → h < K.real r) :
    ∃ b, Slow b ∧ ∃ N : Hy ℕ, Reads b (Nat.cast N) ∧
      ∀ m (E : Fin m → ι →₀ ℕ) (n : ℕ), Ev (Test w v E (N^n) (rep slip) (rep h)) := by
  have hs := (Reads.rep _).ev_pos Mem.slip_pos
  have hsn : Near (𝓝 0) (rep slip) := by
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    have upper := (Reads.rep _).ev_lt (.real _) (slip_lt r hr)
    exact (hs.and upper).mono fun e => by
      rw [Real.dist_eq, sub_zero, abs_of_pos e.1]
      exact e.2
  let A := (m : ℕ) × (Fin m → ι →₀ ℕ)
  have : Countable (ι →₀ ℕ) := DFunLike.coe_injective.countable
  obtain ⟨N, hN, ht⟩ := spill (fun an : A × ℕ => fun B =>
      (B : ℝ) ^ an.2 ≤ rep (slip⁻¹) ∧ Test w v an.1.2 (B ^ an.2) (rep slip) (rep h))
    (fun an B => Ev.and
      (Ev.mono ((Reads.real _).ev_lt (.rep _) (Mem.slip_large _)) le_of_lt)
      (test_ev hv hsn hs (fun r hr => (Reads.rep h).ev_lt (.real _) (hh r hr)) w _ _))
  have hp (n : ℕ) : Ev ((N : ℝ) ^ n ≤ rep (slip⁻¹)) := (ht (default, n)).left
  have hr := Reads.rep (slip⁻¹)
  have hmod : Moderate (Nat.cast N) := by
    refine hr.moderate.of_bound (.of_abs_le ((hp 1).mono fun e => ?_))
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    rw [pow_one] at e
    exact e.trans (le_abs_self _)
  obtain ⟨b, hb⟩ := hmod.exists_value
  refine ⟨b, ⟨fun r => ?_, fun n => (hb.pow n).le hr (hp n)⟩, N, hb,
    fun m E n => (ht (⟨m, E⟩, n)).right⟩
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact (K.real_strictMono hn).trans_le
    ((Reads.real _).le hb ((near_atTop.mp hN n).mono fun e => Nat.cast_le.mpr e))

/-! ### Reading the gap in K -/

/-- Coefficient of bounded height. -/
structure Small (b x : K) : Prop where
  int : IntK x
  height : ∃ n : ℕ, |x| < b ^ n

/-- Power bound for evaluations. -/
def Gap (b : K) (w : ι → ℕ) (X : ι → K) : Prop :=
  ∀ {κ : Type} [Fintype κ] {E : κ → ι →₀ ℕ}, Function.Injective E →
  ∀ {c : κ → K}, (∀ j, Small b (c j)) →
  ∀ {k}, c k ≠ 0 →
    slip ^ (wt w (E k) + 1) ≤ |∑ j, c j * ∏ i, X i ^ E j i|

variable {b : K} {w : ι → ℕ} {X : ι → K}

theorem Slow.two (hb : Slow b) : 2 < b := by simpa only [map_ofNat] using hb.large 2

theorem Slow.one (hb : Slow b) : 1 < b := one_lt_two.trans hb.two

omit [Fintype κ] in
private theorem reads_prod {s : Finset κ} {c : κ → K} {u : Hy (κ → ℝ)}
    (h : ∀ j, Reads (c j) (u j)) :
    Reads (∏ j ∈ s, c j) (∏ j ∈ s, u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (Reads.one (A := K))
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j).mul ih

private theorem transfer {N : Hy ℕ} (hN : Reads b (Nat.cast N)) (hb : Slow b)
    (hE : Function.Injective E) {h : K}
    (ht : ∀ n : ℕ, Ev (Test w v E (N^n) (rep slip) (rep h)))
    (hX : ∀ i, |X i / slip ^ w i - K.real (v i)| < h)
    {c : κ → K} (hc : ∀ j, Small b (c j)) (hk : c k ≠ 0) :
    slip ^ (wt w (E k) + 1) ≤ |∑ j, c j * ∏ i, X i ^ E j i| := by
  choose z hz using fun j => (hc j).int
  choose m hm using fun j => (hc j).height
  let n := Finset.univ.sup m
  have hheight : Ev (∀ j, |z j| < (↑(N^n : ℕ) : ℤ)) := by
    refine eventually_all.mpr fun j => ?_
    have hgt : |c j| < b ^ n :=
      (hm j).trans_le (pow_le_pow_right₀ hb.one.le (Finset.le_sup (Finset.mem_univ _)))
    refine ((hz j).abs.ev_lt (hN.pow n) hgt).mono fun g => ?_
    rw [← Nat.cast_pow] at g
    exact_mod_cast g
  have hne : Ev (z k ≠ 0) :=
    ((hz k).abs.ev_pos (abs_pos.mpr hk)).mono fun g =>
      Int.cast_ne_zero.mp (abs_pos.mp g)
  let y : Hy (ι → ℝ) := fun i => rep (X i / slip ^ w i)
  have hy : Ev (∀ i, |y i - v i| < rep h) := eventually_all.mpr fun i =>
    ((Reads.rep _).sub (.real _)).abs.ev_lt (.rep h) (hX i)
  have hs := Reads.rep slip
  have hx (i) : Reads (X i) (rep slip ^ w i * y i) := by
    have hxy := (hs.pow (w i)).mul (.rep (X i / slip ^ w i))
    rwa [mul_div_cancel₀ _ (pow_ne_zero _ Mem.slip_pos.ne')] at hxy
  have hsum : Reads (∑ j, c j * ∏ i, X i ^ E j i)
      (∑ j, (z j : ℝ) * ∏ i, (rep slip ^ w i * y i) ^ E j i) :=
    Reads.sum fun j _ => (hz j).mul (reads_prod fun i => (hx i).pow _)
  refine (hs.pow _).le hsum.abs ?_
  filter_upwards [ht n, hheight, hne, hy] with _ test height ne near
  exact test hE (fun j => z j) height k ne y near

/-- A cap working uniformly for observed coordinates. -/
theorem cap (hv : AlgebraicIndependent ℤ v) (w : ι → ℕ) {h : K}
    (hh : ∀ r : ℝ, 0 < r → h < K.real r) :
    ∃ b, Slow b ∧ ∀ X : ι → K, (∀ i, |X i / slip ^ w i - K.real (v i)| < h) →
      Gap b w X := by
  obtain ⟨b, hb, N, hN, ht⟩ := overshoot hv w hh
  refine ⟨b, hb, ?_⟩
  intro X hX κ' _ E hE c hc k hk
  let e := (Fintype.equivFin κ').symm
  obtain ⟨l, rfl⟩ := e.surjective k
  rw [← e.sum_comp (fun j => c j * ∏ i, X i ^ E j i)]
  exact transfer (c := c ∘ e) (k := l) hN hb (hE.comp e.injective)
    (ht _ _) hX (fun j => hc (e j)) hk

/-! ### Coefficients and linear gaps -/

variable {x y : K}

theorem Small.mono (hx : Small b x) (hb : Slow b) {b' : K} (h : b ≤ b') :
    Small b' x :=
  ⟨hx.int, hx.height.imp fun _ ht =>
    ht.trans_le (pow_le_pow_left₀ (zero_lt_one.trans hb.one).le h _)⟩

theorem Gap.mono {b' : K} (hg : Gap b w X) (hb : Slow b') (h : b' ≤ b) :
    Gap b' w X :=
  fun hE _ hc _ hk => hg hE (fun j => (hc j).mono hb h) hk

theorem small (hx : IntK x) (hlt : |x| < b) : Small b x :=
  ⟨hx, 1, (pow_one b).symm ▸ hlt⟩

theorem Small.zero : Small b 0 :=
  ⟨.zero, 0, by rw [abs_zero, pow_zero]; exact zero_lt_one⟩

private theorem Small.one (hb : Slow b) : Small b 1 :=
  small .one (by rw [abs_one]; exact hb.one)

theorem Small.neg (hx : Small b x) : Small b (-x) :=
  ⟨hx.int.neg, by rw [abs_neg]; exact hx.height⟩

theorem Small.add (hb : Slow b) (hx : Small b x) (hy : Small b y) : Small b (x + y) := by
  obtain ⟨m, hm⟩ := hx.height
  obtain ⟨n, hn⟩ := hy.height
  let l := max m n
  refine ⟨hx.int.add hy.int, l + 1, (abs_add_le _ _).trans_lt ?_⟩
  have hp : 0 < b ^ l := pow_pos (zero_lt_one.trans hb.one) _
  calc
    _ < b ^ l + b ^ l := add_lt_add
      (hm.trans_le (pow_le_pow_right₀ hb.one.le (le_max_left _ _)))
      (hn.trans_le (pow_le_pow_right₀ hb.one.le (le_max_right _ _)))
    _ < _ := by
      rw [← mul_two, pow_succ]
      exact mul_lt_mul_of_pos_left hb.two hp

private theorem Small.mul (hx : Small b x) (hy : Small b y) : Small b (x * y) := by
  obtain ⟨m, hm⟩ := hx.height
  obtain ⟨n, hn⟩ := hy.height
  refine ⟨hx.int.mul hy.int, m + n, ?_⟩
  rw [abs_mul, pow_add]
  exact mul_lt_mul'' hm hn (abs_nonneg _) (abs_nonneg _)

theorem Small.price (hb : Slow b) (hx : Small b x) : Price 0 x := by
  obtain ⟨m, hm⟩ := hx.height
  have hp := Mem.slip_price.inv.price
  rw [neg_zero] at hp
  exact hp.of_abs_le ((hm.le.trans (hb.pow m)).trans (le_abs_self _))

/-- Linear specialization on a subset of variables. -/
theorem Gap.linear (hg : Gap b w X) {u : κ → ι} (hu : Function.Injective u)
    {c : κ → K} (hc : ∀ j, Small b (c j)) (hk : c k ≠ 0) :
    slip ^ (w (u k) + 1) ≤ |∑ j, c j * X (u j)| := by
  classical
  have hE : Function.Injective (fun j => Finsupp.single (u j) (1 : ℕ)) :=
    (Finsupp.single_left_injective one_ne_zero).comp hu
  simpa only [wt, Finsupp.single_apply, pow_ite, pow_one, pow_zero,
    mul_ite, mul_one, mul_zero, Finset.prod_ite_eq, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using hg hE hc hk

/-! ### Residue independence

Integer-height bounds pass through reduction; the power lower bound
guarantees that any polynomial with nonzero coefficients (lifting with
controlled height) evaluates to a nonzero residue. This gives independence
first over a subring. Then pass to its fraction field.
-/

private theorem res_nonvanish (hg : Gap b w X) (hb : Slow b)
    (hX : ∀ i, Price 0 (X i)) (hE : Function.Injective E)
    {c : κ → K} (hc : ∀ j, Small b (c j)) (hk : c k ≠ 0) :
    ∑ j, res (c j) * ∏ i, res (X i) ^ E j i ≠ 0 := by
  have hp j i : Price 0 (X i ^ E j i) :=
    ((hX i).pow _).mono (mul_zero _).ge
  have hprod j : Price 0 (∏ i, X i ^ E j i) :=
    (Price.prod (fun i _ => hp j i)).mono Finset.sum_const_zero.ge
  have hterm j : Price 0 (c j * ∏ i, X i ^ E j i) :=
    (((hc j).price hb).mul (hprod j)).mono (zero_add _).ge
  have hn : res (∑ j, c j * ∏ i, X i ^ E j i) ≠ 0 := by
    refine RF.res_ne_zero.mpr ⟨.sum fun j _ => hterm j, ?_⟩
    have hl := (Mem.slip_price.pow (wt w (E k) + 1)).low
    rw [mul_zero] at hl
    apply hl.of_abs_le
    rw [abs_of_pos (pow_pos Mem.slip_pos _)]
    exact hg hE hc hk
  rw [RF.res_sum (fun j _ => hterm j)] at hn
  intro he
  apply hn
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
  rw [RF.res_mul ((hc j).price hb) (hprod j), RF.res_prod (fun i _ => hp j i)]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => RF.res_pow (hX i) _)

open MvPolynomial in
private theorem ring_independent (hg : Gap b w X) (hb : Slow b)
    (hX : ∀ i, Price 0 (X i)) {R : Subring RF}
    (hR : ∀ z ∈ R, ∃ x, Small b x ∧ res x = z) :
    AlgebraicIndependent R (fun i => res (X i)) := by
  refine algebraicIndependent_iff.mpr fun p he => ?_
  by_contra hne
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hne)
  choose c hc hr using fun j : p.support => hR _ (p.coeff j).property
  have hk : c ⟨l, hl⟩ ≠ 0 := by
    intro hz
    apply mem_support_iff.mp hl
    exact Subtype.ext ((hr ⟨l, hl⟩).symm.trans (by rw [hz]; exact RF.res_zero))
  apply res_nonvanish hg hb hX Subtype.val_injective hc hk
  rw [p.as_sum, map_sum, ← Finset.sum_coe_sort] at he
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
  rw [hr, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

omit [Fintype ι] [Zoom] in
private theorem to_field {F : Type} [Field F] {f : ι → F} {s : Set F}
    (h : AlgebraicIndependent (Subring.closure s) f) :
    AlgebraicIndependent (Subfield.closure s) f := by
  let R := Subring.closure s
  let S := Subfield.closure s
  have hle : R ≤ S.toSubring := Subring.closure_le.mpr Subfield.subset_closure
  let : Algebra R S := (show R →+* S from Subring.inclusion hle).toAlgebra
  have : IsScalarTower R S F := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic R S := ⟨by
    rintro ⟨z, hz⟩
    apply (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom R S F)
      (show Function.Injective (fun x : S => x.val) from Subtype.val_injective)).mp
    change IsAlgebraic R z
    induction hz using Subfield.closure_induction with
    | mem x hx =>
      exact isAlgebraic_algebraMap (A := F) (⟨x, Subring.subset_closure hx⟩ : R)
    | one => exact isAlgebraic_one
    | add _ _ _ _ hx hy => exact hx.add hy
    | neg _ _ hx => exact hx.neg
    | inv _ _ hx => exact hx.inv
    | mul _ _ _ _ hx hy => exact hx.mul hy⟩
  exact h.extendScalars S

/-- Arithmetic genericity in residue, allowing short coefficients. -/
theorem Gap.independent (hg : Gap b w X) (hb : Slow b)
    (hX : ∀ i, Price 0 (X i)) {L : K} (hL : L < b) :
    AlgebraicIndependent (RF.short L) (fun i => res (X i)) := by
  refine to_field (ring_independent hg hb hX fun z hz => ?_)
  induction hz using Subring.closure_induction with
  | mem _ hx =>
    obtain ⟨a, hi, ha, rfl⟩ := hx
    exact ⟨a, small hi (ha.trans_lt hL), rfl⟩
  | zero => exact ⟨_, .zero, RF.res_zero⟩
  | one => exact ⟨_, .one hb, RF.res_one⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨_, hx, rfl⟩ := hx
    obtain ⟨_, hy, rfl⟩ := hy
    exact ⟨_, hx.add hb hy, RF.res_add (hx.price hb) (hy.price hb)⟩
  | neg _ _ hx =>
    obtain ⟨_, hx, rfl⟩ := hx
    exact ⟨_, hx.neg, RF.res_neg _⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨_, hx, rfl⟩ := hx
    obtain ⟨_, hy, rfl⟩ := hy
    exact ⟨_, hx.mul hy, RF.res_mul (hx.price hb) (hy.price hb)⟩

end Pose.Arith
end

/-! ## Parameters at the primary pose -/

open ZoomCalc Wave
open Wave.Mem (plume slip)

namespace Pose.Arith

section

variable [Zoom] {x y : K}

theorem exact_mul (hx : ExactPrice 0 x) (hy : ExactPrice 0 y) : ExactPrice 0 (x*y) := by
  simpa only [zero_add] using hx.mul hy

theorem exact_div {r : ℝ} (hx : ExactPrice r x) (hy : ExactPrice r y) :
    ExactPrice 0 (x/y) := by simpa only [sub_self] using hx.div hy

theorem slip_units (n : ℕ) : ExactPrice 0 (slip ^ n) := by
  simpa only [mul_zero] using Mem.slip_price.pow n

theorem low_of_le {r : ℝ} (hx : Low r x) (hp : 0 < x) (h : x ≤ y) : Low r y :=
  hx.of_abs_le ((abs_of_pos hp).le.trans (h.trans (le_abs_self _)))

theorem real_pos {r : ℝ} (hr : 0 < r) : 0 < K.real r :=
  (map_zero K.real).symm.trans_lt (K.real_strictMono hr)

end

variable [Request] [Design]

theorem wide : 1.5 ≤ 2 * (1-a₀) := by
  have h4 : 4 ≤ 2^(4096:ℕ) := show (2:ℕ)^2 ≤ _ from pow_le_pow_right₀ (by decide) (by decide)
  have h : 4 ≤ c 20 := le_trans h4
    ((Slot.base_step _).le.trans (c_start (by decide)))
  have g : a₀ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  linarith only [g]

theorem width_pos : 0 < 1-a₀ := by linarith only [wide]

variable [Block]

/-! ### Prices and rounding -/

theorem plume_sq : ExactPrice (2*(1-a₀)) (plume ^ 2) := by
  simpa only [Nat.cast_ofNat] using Mem.plume_price.pow 2

theorem logPlume_eq : logPlume = K.real (1-a₀) * K.logSize := by
  rw [logPlume, Mem.plume, K.log_mon, neg_mul, neg_neg]

theorem slip_one : slip < 1 := by simpa using slip_lt 1 zero_lt_one

private theorem hazy : ExpOK (K.log slip / 1024) ∧ slip ≤ haze := by
  have hn := K.log_lt_log Mem.slip_pos slip_one
  rw [K.log_one] at hn
  have he := ExpOK.zero.of_le (div_nonpos_of_nonpos_of_nonneg hn.le
    (show (0 : K) ≤ 1024 by norm_num))
  refine ⟨he, (K.exp_log Mem.slip_pos).symm.trans_le (K.exp_le_exp he ?_)⟩
  rw [le_div_iff₀ (by norm_num)]
  exact le_trans (mul_le_mul_of_nonpos_left (by norm_num) hn.le) (mul_one _).le

theorem haze_pos : 0 < haze := Mem.slip_pos.trans_le hazy.2

theorem haze_pow : haze ^ 1024 = slip := by
  have hl : K.log haze = K.log slip / 1024 := K.log_exp hazy.1 haze_pos
  have hp : K.log (haze ^ 1024) = K.log slip := by
    rw [K.log_pow, hl, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]
  exact (K.exp_log (pow_pos haze_pos _)).symm.trans
    ((congrArg K.exp hp).trans (K.exp_log Mem.slip_pos))

theorem haze_small (x : ℝ) (hx : 0 < x) : haze < K.real x := by
  refine lt_of_not_ge fun h => ?_
  have h' := pow_le_pow_left₀ (real_pos hx).le h 1024
  rw [haze_pow, ← map_pow] at h'
  exact (slip_lt _ (pow_pos hx _)).not_ge h'

theorem haze_price : ExactPrice 0 haze := by
  have h : haze < 1 := by simpa using haze_small 1 zero_lt_one
  refine ⟨Price.one.of_abs_le ?_, low_of_le Mem.slip_price.low Mem.slip_pos hazy.2⟩
  rw [abs_of_pos haze_pos, abs_one]
  exact h.le

variable [Book]

theorem R_pos (i : Chamber) : 0 < R i := real_pos (book_good.R_pos i)

theorem R_price (i : Chamber) : ExactPrice 0 (R i) := .real (book_good.R_pos i).ne'

theorem beta_price (e) : ExactPrice 0 (beta e) := by
  rw [beta]
  split
  · exact (R_price _).neg
  · exact R_price _

theorem f_eq (e) : beta e * (f e / plume^2) = omega e := by
  rw [← mul_div_assoc, f, mul_div_cancel₀ _ (beta_price e).ne_zero,
    mul_div_cancel_right₀ _ plume_sq.ne_zero]

theorem f_err (e) : Price (2*(1-a₀)) (f e - aim e) := by
  let D := 2 * plume^2
  let x := beta e * aim e / D
  have hD : ExactPrice (2*(1-a₀)) D := by
    have h2 : ExactPrice 0 (2:K) := by
      simpa only [map_ofNat] using ExactPrice.real (show (2:ℝ) ≠ 0 by norm_num)
    simpa only [zero_add] using h2.mul plume_sq
  have hx : Price 0 (x.floor - x) := by
    refine Price.one.of_abs_le ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (K.floor_le x)), abs_one]
    exact sub_le_iff_le_add'.mpr (K.lt_floor_add_one x).le
  have h : f e - aim e = (x.floor - x) * D / beta e := by
    have hxD : x * D = beta e * aim e := div_mul_cancel₀ _ hD.ne_zero
    rw [sub_mul, hxD, sub_div, mul_div_cancel_left₀ _ (beta_price e).ne_zero]
    change (2 * x.floor) * plume^2 / _ - _ = _
    rw [mul_comm 2, mul_assoc]
  rw [h]
  simpa only [zero_add, sub_zero] using (hx.mul hD.price).div (beta_price e).low

private theorem f_high (e) : High 0 (f e - aim e) :=
  (f_err e).high (mul_pos zero_lt_two width_pos)

theorem omega_even (e) : IntK (omega e / 2) := by
  rw [omega, mul_div_cancel_left₀ _ (show (2 : K) ≠ 0 by norm_num)]
  exact .floor _

theorem omega_int (e) : IntK (omega e) :=
  IntK.mul (by simpa only [Nat.cast_ofNat] using IntK.natCast 2) (.floor _)

private theorem aim_unit (e) : 0 < aim e ∧ ExactPrice 0 (aim e) := by
  rw [aim]
  split
  · have hm := book_good.fm_pos e.1
    exact ⟨mul_pos (pow_pos Mem.slip_pos _) (real_pos hm),
      exact_mul (slip_units _) (.real hm.ne')⟩
  · have hp : 0 < book.fp e.1 :=
      div_pos (pow_pos (book_good.ip_pos _) _) (book_good.R_pos _)
    exact ⟨real_pos hp, .real hp.ne'⟩

theorem f_pos (e) : 0 < f e := by
  have h := (f_high e).abs_lt (aim_unit e).2.low
  rw [abs_of_pos (aim_unit e).1] at h
  have h' := (abs_lt.mp h).1
  rwa [lt_sub_iff_add_lt, neg_add_cancel] at h'

theorem f_price (e) : ExactPrice 0 (f e) := by
  have h := (aim_unit e).2.add (f_high e)
  rwa [add_sub_cancel] at h

theorem T_price {p : Pose} (hp : p.Valid) (i) : Price 0 (p.T i) := by
  have he := haze_price.price.of_abs_le ((hp.time i).trans (le_abs_self _))
  have h := he.add (.real (book.T i))
  rwa [sub_add_cancel] at h

/-! ### Mass and minority fraction -/

private def bval (i : Chamber) : ℝ := book.lock i / (2 * book.m i)

omit [Block] in
private theorem bval_pos (i) : 0 < bval i :=
  div_pos (book_good.lock_pos i) (mul_pos zero_lt_two (book_good.m_pos i))

theorem mass_pos (i) : 0 < mass i :=
  real_pos (mul_pos factor_pos (book_good.m_pos i))

theorem mass_price (i) : ExactPrice 0 (mass i) :=
  .real (mul_pos factor_pos (book_good.m_pos i)).ne'

theorem easy (p : Pose)
    (ht : ∀ i, |p.T i - K.real (book.T i)| ≤ haze)
    (hb : ∀ i, |p.b i - targetB i| ≤ haze) :
    p.Valid := by
  have h i : |p.b i - targetB i| < targetB i / 20 := by
    have g := haze_small _ (div_pos (bval_pos i) (show (0:ℝ) < 20 by norm_num))
    rw [map_div₀, map_ofNat] at g
    exact (hb i).trans_lt g
  exact ⟨ht, fun i => by linarith only [(abs_lt.mp (h i)).1],
    fun i => by linarith only [(abs_lt.mp (h i)).2]⟩

theorem posed : ∃ p : Pose, p.Valid := by
  let p : Pose := ((fun i => K.real (book.T i)), targetB)
  have h (x : K) : |x - x| ≤ haze := by rw [sub_self, abs_zero]; exact haze_pos.le
  exact ⟨p, easy p (fun _ => h _) (fun _ => h _)⟩

omit [Book] in
private theorem between_real {l r : ℝ} {x : K} (hl : 0 < l) (h : K.real l ≤ x)
    (h' : x ≤ K.real r) : 0 < x ∧ ExactPrice 0 x := by
  have hp := (real_pos hl).trans_le h
  exact ⟨hp, (Price.real r).of_abs_le
      ((abs_of_pos hp).le.trans (h'.trans (le_abs_self _))),
    low_of_le (ExactPrice.real hl.ne').low (real_pos hl) h⟩

omit [Book] in
private theorem log_large (x) : K.real x < logPlume := by
  have h := K.real_lt_logSize (x / (1-a₀))
  rwa [map_div₀, div_lt_iff₀' (real_pos width_pos), ← logPlume_eq] at h

private theorem fraction {p : Pose} (hp : p.Valid) (i) :
    0 < p.b i / logPlume ∧ ExactPrice 0 (p.b i / logPlume) ∧
      p.b i / logPlume < 1/2 := by
  have hb : 0 < targetB i := real_pos (bval_pos i)
  have h₁ : K.real ((1/2) * bval i) ≤ p.b i := by
    rw [map_mul, map_div₀, map_one, map_ofNat]
    exact (mul_le_mul_of_nonneg_right (by norm_num) hb.le).trans (hp.lo i)
  have h₂ : p.b i ≤ K.real (2 * bval i) := by
    rw [map_mul, map_ofNat]
    exact (hp.hi i).trans (mul_le_mul_of_nonneg_right (by norm_num) hb.le)
  obtain ⟨pos, unit⟩ := between_real (mul_pos (by norm_num) (bval_pos i)) h₁ h₂
  have hl : 0 < logPlume := by simpa using log_large 0
  have he : ExactPrice 0 logPlume := by
    rw [logPlume_eq]
    exact exact_mul (.real width_pos.ne') .logSize
  refine ⟨div_pos pos hl, exact_div unit he, ?_⟩
  rw [div_lt_div_iff₀ hl zero_lt_two, one_mul]
  have h := log_large ((2 * bval i) * 2)
  rw [map_mul, map_ofNat] at h
  exact (mul_le_mul_of_nonneg_right h₂ zero_lt_two.le).trans_lt h

theorem energy_good {p : Pose} (hp : p.Valid) (e) :
    0 < p.energy e ∧ ExactPrice 0 (p.energy e) := by
  obtain ⟨pos, unit, hi⟩ := fraction hp e.1
  have lo : K.real (1/2) ≤ 1 - p.b e.1 / logPlume := by
    rw [map_div₀, map_one, map_ofNat, le_sub_comm]
    exact hi.le.trans_eq (by norm_num)
  have upper : 1 - p.b e.1 / logPlume ≤ K.real 1 := by
    rw [map_one]
    exact sub_le_self _ pos.le
  obtain ⟨pos', unit'⟩ := between_real (by norm_num) lo upper
  dsimp only [energy]
  split
  · exact ⟨mul_pos (mass_pos _) pos, exact_mul (mass_price _) unit⟩
  · exact ⟨mul_pos (mass_pos _) pos', exact_mul (mass_price _) unit'⟩

theorem energy_total (p : Pose) (i) :
    p.energy (major i) + p.energy (minor i) = mass i := by
  change mass i * (1 - p.b i / logPlume) + mass i * (p.b i / logPlume) = _
  rw [← mul_add, sub_add_cancel, mul_one]

theorem total (p : Pose) : ∑ e, p.energy e = K.real p₀ := by
  rw [Fintype.sum_prod_type]
  have chamber i : ∑ b : Bool, p.energy (i, b) = mass i := by
    rw [Fintype.sum_bool, add_comm]
    exact energy_total p i
  simp only [chamber, mass, ← map_sum, ← Finset.mul_sum]
  rw [← Pattern.total, Pattern.factor, div_mul_cancel₀ _ total_pos.ne']

/-! ### Applying the arithmetic gap

Delete one majority frequency as in `Plan.Good.generic`. For each deletion
we have algebraic independence in the original design (`book.freqs`).
Actual variables vary slightly with the pose; minority frequencies carry
weight two. -/

def vars (p : Pose) (a : Chamber) : Plan.Tags a → K :=
  Sum.elim (Sum.elim p.T R)
    (Sum.elim (fun j => f (major j.1)) (fun i => f (minor i)))

def weights (a : Chamber) : Plan.Tags a → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 2))

theorem vars_price {p : Pose} (hp : p.Valid) (a : Chamber) (i) :
    Price 0 (vars p a i) := by
  rcases i with (i|i)|(i|i)
  · exact T_price hp _
  · exact (R_price _).price
  · exact (f_price _).price
  · exact (f_price _).price

private theorem close {p : Pose} (hp : p.Valid) (a : Chamber) (i) :
    |vars p a i / slip ^ weights a i - K.real (book.freqs a i)| ≤ haze := by
  have freq (e) (x : ℝ) (n : ℕ) (he : aim e = slip^n * K.real x) :
      |f e / slip^n - K.real x| ≤ haze := by
    have h := (f_high e).div (slip_units n).low
    rw [sub_zero, he, sub_div, mul_div_cancel_left₀ _ (slip_units n).ne_zero] at h
    exact (h.abs_lt haze_price.low).le.trans_eq (abs_of_pos haze_pos)
  rcases i with (i|i)|(i|i)
  · change |p.T i / slip^0 - _| ≤ _
    rw [pow_zero, div_one]
    exact hp.time i
  · change |R i / slip^0 - R i| ≤ _
    rw [pow_zero, div_one, sub_self, abs_zero]
    exact haze_pos.le
  · exact freq (major i) (book.fp i) 0 (by rw [pow_zero, one_mul]; rfl)
  · exact freq (minor i) (book.fm i) 2 rfl

structure GoodCap (b : K) : Prop where
  slow : Slow b
  gap (p : Pose) (hp : p.Valid) (a : Chamber) : Gap b (weights a) (vars p a)

private theorem choose_cap : ∃ b, GoodCap b := by
  have h (x : ℝ) (hx : 0 < x) : haze + haze < K.real x := by
    have h' := haze_small _ (half_pos hx)
    rw [map_div₀, map_ofNat] at h'
    exact (add_lt_add h' h').trans_eq (add_halves _)
  choose b slow gap using fun a => cap (book_good.generic a) (weights a) h
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image b Finset.univ_nonempty
  exact ⟨b i, slow i, fun p hp a =>
    Gap.mono (gap a (vars p a)
      (fun j => (close hp a j).trans_lt (lt_add_of_pos_right _ haze_pos)))
      (slow i) (hi a (Finset.mem_univ _))⟩

end Pose.Arith

variable [Request] [Design] [Book] [Block]

/-- Certificate that `Fence.cap` suffices for the gap tests. -/
class Fuel [Fence] : Prop where
  good : Pose.Arith.GoodCap Fence.cap

namespace Pose.Arith

@[no_expose, instance_reducible]
def fence : Fence where
  cap := choose_cap.choose
  large := choose_cap.choose_spec.slow.large

theorem fuel : @Fuel _ _ _ _ fence :=
  letI := fence
  ⟨choose_cap.choose_spec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Pose.Arith.fence SmoothBranching.ADS.WGeo.Pose.Arith.fuel

omit [Block] in
theorem delete (s : Finset Chamber) (hs : s.card ≤ 3) : ∃ a, a ∉ s := by
  have h : s.card < (Finset.univ : Finset Chamber).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hs.trans_lt ((show 3 < 7 by decide).trans_le book_good.many)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨a, ha⟩

omit [Block] in
theorem delete3 (i j k : Chamber) : ∃ a, i ≠ a ∧ j ≠ a ∧ k ≠ a := by
  have h : ({i,j,k} : Finset Chamber).card ≤ 3 :=
    have h' : ({j,k} : Finset Chamber).card ≤ 2 :=
      (Finset.card_insert_le j {k}).trans (by rw [Finset.card_singleton])
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right h' 1)
  obtain ⟨a, ha⟩ := delete _ h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨a, Ne.symm ha.1, Ne.symm ha.2.1, Ne.symm ha.2.2⟩

abbrev FTag (a : Chamber) := {i : Chamber // i ≠ a} ⊕ Chamber

def side {a : Chamber} : FTag a → Side := Sum.elim (fun i => major i.1) minor

def tag {a : Chamber} (i : Side) (hi : i.1 ≠ a) : FTag a :=
  if i.2 then .inr i.1 else .inl ⟨i.1, hi⟩

omit [Block] in
theorem side_tag {a : Chamber} (i : Side) (hi : i.1 ≠ a) : side (tag i hi) = i := by
  rcases i with ⟨_, _|_⟩ <;> rfl

omit [Block] in
theorem tag_inj {a : Chamber} {i j : Side} {hi : i.1 ≠ a} {hj : j.1 ≠ a}
    (e : tag i hi = tag j hj) : i = j :=
  (side_tag _ _).symm.trans ((congrArg side e).trans (side_tag _ _))

theorem vars_tag (p : Pose) {a : Chamber} (i : Side) (hi : i.1 ≠ a) :
    vars p a (.inr (tag i hi)) = f i := by
  rcases i with ⟨_, _|_⟩ <;> rfl

/-! ### Specialization tests, including third-plane exclusion

After deletion of one frequency we can treat the variables as indeterminates
(in residue). Test nonvanishing by specializing to distinct positive integers
for both radii and times; frequencies specialize to 1 except a distinguished
frequency set to zero.
-/

private def num (i : Chamber) : RF := i.val + 1

private theorem num_pos (i) : 0 < num i :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

private theorem num_inj : Function.Injective num :=
  fun _ _ h => Fin.ext (Nat.cast_injective (add_right_cancel h))

private def signed (i : Side) : RF := if i.2 then -num i.1 else num i.1

private theorem signed_ne (i) : signed i ≠ 0 := by
  rw [signed]
  split
  · exact neg_ne_zero.mpr (num_pos _).ne'
  · exact (num_pos _).ne'

private theorem signed_inj : Function.Injective signed := by
  rintro ⟨i, _|_⟩ ⟨j, _|_⟩ h
  · exact Prod.ext (num_inj h) rfl
  · exact False.elim (((neg_neg_of_pos (num_pos j)).trans (num_pos i)).ne' h)
  · exact False.elim (((neg_neg_of_pos (num_pos i)).trans (num_pos j)).ne h)
  · exact Prod.ext (num_inj (neg_injective h)) rfl

private def distSq (i j : Side) : RF :=
  (num i.1 - num j.1)^2 + (signed i - signed j)^2

private theorem dist_ne {i j : Side} (h : i ≠ j) : distSq i j ≠ 0 :=
  (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (signed_inj.ne h)))).ne'

private def test (a : Chamber) (d : Side) : Plan.Tags a → RF :=
  Sum.elim (Sum.elim num num) (fun i => if side i = d then 0 else 1)

variable [Loom]

open MvPolynomial

private def Check (p : Pose) (a : Chamber) (d : Side) (x : K) (z : RF) : Prop :=
  Price 0 x ∧ ∃ q : MvPolynomial (Plan.Tags a) (RF.short Loom.L),
    aeval (fun i => res (vars p a i)) q = res x ∧ aeval (test a d) q = z

variable {p : Pose} {a : Chamber} {d : Side} {x y : K} {z t : RF}

private theorem Check.add (hx : Check p a d x z) (hy : Check p a d y t) :
    Check p a d (x+y) (z+t) := by
  obtain ⟨hx, q, hq, rfl⟩ := hx
  obtain ⟨hy, r, hr, rfl⟩ := hy
  exact ⟨hx.add hy, q+r, by rw [map_add, hq, hr, RF.res_add hx hy], map_add ..⟩

private theorem Check.neg (hx : Check p a d x z) : Check p a d (-x) (-z) := by
  obtain ⟨hx, q, hq, rfl⟩ := hx
  exact ⟨hx.neg, -q, by rw [map_neg, hq, RF.res_neg], map_neg ..⟩

private theorem Check.sub (hx : Check p a d x z) (hy : Check p a d y t) :
    Check p a d (x-y) (z-t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

private theorem Check.mul (hx : Check p a d x z) (hy : Check p a d y t) :
    Check p a d (x*y) (z*t) := by
  obtain ⟨hx, q, hq, rfl⟩ := hx
  obtain ⟨hy, r, hr, rfl⟩ := hy
  exact ⟨(hx.mul hy).mono (zero_add _).ge, q*r,
    by rw [map_mul, hq, hr, RF.res_mul hx hy], map_mul ..⟩

private theorem Check.sq (hx : Check p a d x z) : Check p a d (x^2) (z^2) := by
  rw [pow_two, pow_two]
  exact hx.mul hx

section
variable (hp : p.Valid) (a : Chamber) (d : Side)
include hp

private theorem check_vars (i) : Check p a d (vars p a i) (test a d i) :=
  ⟨vars_price hp a i, X i, aeval_X _ _, aeval_X _ _⟩

private theorem check_T (i) : Check p a d (p.T i) (num i) :=
  check_vars hp a d (.inl (.inl i))

private theorem check_beta (i) : Check p a d (beta i) (signed i) := by
  rw [beta, signed]
  have h : Check p a d (R i.1) (num i.1) := check_vars hp a d (.inl (.inr i.1))
  split
  · exact h.neg
  · exact h

private theorem check_dist (i j) : Check p a d (p.apart i j) (distSq i j) :=
  ((check_T hp a d _).sub (check_T hp a d _)).sq.add
    ((check_beta hp a d i).sub (check_beta hp a d j)).sq

private theorem check_freq (i : Side) (hi : i.1 ≠ a) :
    Check p a d (f i) (if i = d then 0 else 1) := by
  have h := check_vars hp a d (.inr (tag i hi))
  rw [vars_tag] at h
  change Check _ _ _ _ (if side (tag i hi) = d then 0 else 1) at h
  rwa [side_tag] at h

end

variable [Fence] [fuelOK : Fuel] [fenced : Fenced]
include fuelOK fenced

theorem loom_short (n : ℕ) : Loom.L ^ n < slip⁻¹ := by
  have hb := Fuel.good.slow
  exact lt_of_le_of_lt (pow_le_pow_left₀ Loom.L_pos.le Fenced.lt.le n)
    ((pow_lt_pow_right₀ hb.one (Nat.lt_succ_self n)).trans_le (hb.pow _))

theorem independent (hp : p.Valid) (a : Chamber) :
    AlgebraicIndependent (RF.short Loom.L) (fun i => res (vars p a i)) :=
  Gap.independent (Fuel.good.gap p hp a) Fuel.good.slow (vars_price hp a) Fenced.lt

private theorem Check.unit (hx : Check p a d x z) (hp : p.Valid) (hz : z ≠ 0) :
    ExactPrice 0 x := by
  obtain ⟨_, q, hq, rfl⟩ := hx
  refine RF.res_ne_zero.mp fun he => ?_
  have h := algebraicIndependent_iff.mp (independent hp a) q (hq.trans he)
  exact hz (by rw [h, map_zero])

theorem T_exact (hp : p.Valid) (i) : ExactPrice 0 (p.T i) :=
  (check_T hp 0 (major 0) i).unit hp (num_pos _).ne'

theorem T_apart (hp : p.Valid) {i j} (h : i ≠ j) : ExactPrice 0 (p.T i - p.T j) :=
  ((check_T hp 0 (major 0) i).sub (check_T hp 0 (major 0) j)).unit hp
    (sub_ne_zero.mpr (num_inj.ne h))

variable {i j k : Side}

theorem apart_price (hp : p.Valid) (h : i ≠ j) : ExactPrice 0 (p.apart i j) :=
  (check_dist hp 0 i i j).unit hp (dist_ne h)

theorem beta_apart (h : i ≠ j) : ExactPrice 0 (beta i - beta j) := by
  obtain ⟨_, hp⟩ := posed
  exact ((check_beta hp 0 i i).sub (check_beta hp 0 i j)).unit hp
    (sub_ne_zero.mpr (signed_inj.ne h))

theorem f_apart (h : i ≠ j) : ExactPrice 0 (f i - f j) := by
  obtain ⟨_, hp⟩ := posed
  obtain ⟨a, hi, hj, _⟩ := delete3 i.1 j.1 j.1
  apply ((check_freq hp a j i hi).sub (check_freq hp a j j hj)).unit hp
  rw [ite_eq_right h, ite_eq_left rfl, sub_zero]
  exact one_ne_zero

theorem omega_apart (h : i ≠ j) : ExactPrice (-2*(1-a₀)) (omega i - omega j) := by
  obtain ⟨_, hp⟩ := posed
  obtain ⟨a, hi, hj, _⟩ := delete3 i.1 j.1 j.1
  have hi' := (check_beta hp a j i).mul (check_freq hp a j i hi)
  have hj' := (check_beta hp a j j).mul (check_freq hp a j j hj)
  rw [← f_eq, ← f_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, neg_mul, ← zero_sub]
  refine ((hi'.sub hj').unit hp ?_).div plume_sq
  rw [ite_eq_right h, ite_eq_left rfl, mul_one, mul_zero, sub_zero]
  exact signed_ne i

theorem omega_injective : Function.Injective omega :=
  fun _ _ e => by_contradiction fun h => (omega_apart h).ne_zero (sub_eq_zero.mpr e)

theorem exclude (hp : p.Valid) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ExactPrice 0 (p.apart i j - f k * (p.apart k j / f i + p.apart k i / f j)) := by
  have den := exact_mul (f_price i) (f_price j)
  rw [div_add_div _ _ (f_price i).ne_zero (f_price j).ne_zero,
    ← mul_div_assoc, sub_div' den.ne_zero]
  refine exact_div ?_ den
  -- Check the numerator at fᵢ=fⱼ=1, fₖ=0.
  obtain ⟨a, hi, hj, hk⟩ := delete3 i.1 j.1 k.1
  have fi := check_freq hp a k i hi
  have fj := check_freq hp a k j hj
  have fk := check_freq hp a k k hk
  rw [ite_eq_right hik] at fi
  rw [ite_eq_right hjk] at fj
  rw [ite_eq_left rfl] at fk
  have left := (check_dist hp a k i j).mul (fi.mul fj)
  have right := fk.mul (((check_dist hp a k k j).mul fj).add (fi.mul (check_dist hp a k k i)))
  apply (left.sub right).unit hp
  rw [zero_mul, sub_zero, mul_one, mul_one]
  exact dist_ne hij

end Pose.Arith

namespace Pose.Arith

/-! ## Colors and canopy -/

variable [Loom]

theorem color_off (g) (i) (hi : i ∉ Set.range clr) : color g i = 0 :=
  Finset.sum_eq_zero fun e _ => ite_eq_right (fun he => hi ⟨e, he.symm⟩)

theorem sum_color (g) : ∑ i, color g i = ∑ e, g e := by
  unfold color
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem ears_total (p : Pose) : ∑ i, p.ears i = K.real p₀ :=
  (sum_color p.energy).trans (total p)

variable [Fence] [fenced : Fenced]
include fenced

theorem clr_val (e : Side) :
    (clr e).val = 2 * e.1.val + if e.2 then 2 else 1 := by
  apply Nat.mod_eq_of_lt
  have h := e.1.isLt
  apply lt_of_le_of_lt _ Fenced.size
  split <;> omega

theorem clr_injective : Function.Injective clr := by
  rintro ⟨i, b⟩ ⟨j, c⟩ e
  have h := congrArg Fin.val e
  rw [clr_val, clr_val] at h
  cases b <;> cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · rw [show i = j from Fin.ext (by omega)]
  · omega
  · omega
  · rw [show i = j from Fin.ext (by omega)]

private theorem clr_pos (e) : 0 < (clr e).val := by
  rw [clr_val]
  split <;> omega

theorem clr_ne_zero (e) : clr e ≠ 0 :=
  fun h => (clr_pos e).ne' (by rw [h, Fin.val_zero])

theorem first_clr : clr (major 0) = 1 := by
  rw [Fin.ext_iff, clr_val]
  change 2 * (0 : Chamber).val + 1 = 1 % _
  rw [Fin.val_zero, mul_zero, zero_add]
  exact (Nat.mod_eq_of_lt ((show 1 < 8 by decide).trans_le Loom.nclr_ge)).symm

theorem color_clr (g e) : color g (clr e) = g e := by
  simp only [color, clr_injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem wind_even (i) : IntK (wind i / 2) := by
  by_cases h : i ∈ Set.range clr
  · obtain ⟨e, rfl⟩ := h
    rw [wind, color_clr]
    exact omega_even _
  · rw [wind, color_off _ _ h, zero_div]
    exact .zero

private def badge (i : Chamber) : K := ((clr (major i)).val : K)

private theorem badge_pos (i) : 0 < badge i := Nat.cast_pos.mpr (clr_pos _)

private theorem badge_inj : Function.Injective badge := by
  intro i j h
  have e : major i = major j := clr_injective (Fin.ext (Nat.cast_injective h))
  exact congrArg Prod.fst e

variable (p : Pose)

private theorem flag_eq (e) :
    p.can.flag (clr e) = if e.2 then -badge e.1 else badge e.1 :=
  color_clr (fun e => if e.2 then -badge e.1 else badge e.1) e

private theorem flag (e) : |p.can.flag (clr e)| = badge e.1 := by
  rw [flag_eq]
  split
  · rw [abs_neg, abs_of_pos (badge_pos _)]
  · exact abs_of_pos (badge_pos _)

private theorem clr_active (e) : p.can.flag (clr e) ≠ 0 := by
  rw [← abs_ne_zero, flag]
  exact (badge_pos _).ne'

theorem active (i) : p.can.flag i ≠ 0 ↔ i ∈ Set.range clr := by
  constructor
  · exact fun hi => by_contradiction fun h => hi (color_off _ _ h)
  · rintro ⟨e, rfl⟩
    exact clr_active p e

theorem pin (i) : p.can.flag i ≠ 0 ∧ |p.can.flag i| = (i.val : K) ↔
    ∃ j, i = clr (major j) := by
  constructor
  · rintro ⟨hi, he⟩
    obtain ⟨e, rfl⟩ := (active p _).mp hi
    rw [flag] at he
    exact ⟨e.1, Fin.ext (Nat.cast_injective he.symm)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨clr_active p _, flag p _⟩

private theorem flag_neg (e) : p.can.flag (clr e) < 0 ↔ e.2 := by
  rw [flag_eq]
  split
  · exact iff_of_true (neg_neg_of_pos (badge_pos _)) ‹_›
  · exact iff_of_false (badge_pos _).not_gt ‹_›

private theorem time (e) : p.can.τ (clr e) = p.T e.1 := color_clr (fun e => p.T e.1) _

private theorem radius (e) : p.can.b (clr e) = R e.1 := color_clr (fun e => R e.1) _

private theorem freq (e) : p.can.f (clr e) 0 = f e / plume^2 :=
  color_clr (fun e => f e / plume^2) _

theorem impact (e) : p.can.impact (clr e) = beta e := by
  rw [Canopy.impact, radius, beta]
  simp only [flag_neg]
  split
  · exact mul_neg_one _
  · exact mul_one _

private theorem same (e u) :
    |p.can.flag (clr e)| = |p.can.flag (clr u)| ↔ e.1 = u.1 := by
  rw [flag, flag]
  exact badge_inj.eq_iff

private theorem single (i j) (hi : p.can.flag i ≠ 0)
    (h : p.can.flag i = p.can.flag j) : i = j := by
  obtain ⟨e, rfl⟩ := (active p _).mp hi
  obtain ⟨u, rfl⟩ := (active p _).mp (show p.can.flag j ≠ 0 from h ▸ hi)
  refine congrArg _ (Prod.ext ((same p _ _).mp (congrArg _ h)) ?_)
  rw [Bool.eq_iff_iff, ← flag_neg p, ← flag_neg p, h]

private def back : Clr → Side := Function.invFun clr
private def chamber (i : Clr) : Chamber := (back i).1

variable {p} {i j : Clr}

private theorem back_spec (hi : p.can.flag i ≠ 0) : clr (back i) = i :=
  Function.invFun_eq ((active p i).mp hi)

private theorem back_inj (hi : p.can.flag i ≠ 0) (hj : p.can.flag j ≠ 0)
    (e : back i = back j) : i = j :=
  (back_spec hi).symm.trans ((congrArg clr e).trans (back_spec hj))

private theorem chamber_iff (hi : p.can.flag i ≠ 0) (hj : p.can.flag j ≠ 0) :
    chamber i = chamber j ↔ |p.can.flag i| = |p.can.flag j| := by
  rw [chamber, chamber, ← same p, back_spec hi, back_spec hj]

private theorem chamber_T (hi : p.can.flag i ≠ 0) : p.can.τ i = p.T (chamber i) :=
  (congrArg _ (back_spec hi)).symm.trans (time p _)

private theorem chamber_R (hi : p.can.flag i ≠ 0) : p.can.b i = R (chamber i) :=
  (congrArg _ (back_spec hi)).symm.trans (radius p _)

private theorem scaled (hi : p.can.flag i ≠ 0) : p.can.f i 0 * plume^2 = f (back i) := by
  have h := freq p (back i)
  rw [back_spec hi] at h
  exact (eq_div_iff plume_sq.ne_zero).mp h

/-! ### Genericity on three chambers -/

private theorem generic [Fuel] (hp : p.Valid) : p.can.Generic := by
  refine ⟨(plume^2)⁻¹, ?_, ?_⟩
  · intro i hi
    rw [div_inv_eq_mul, scaled hi]
    exact f_price _
  intro s hs ha hj
  obtain ⟨a, hdel⟩ := delete (s.image chamber) (Finset.card_image_le.trans hs)
  let S := {j : Clr // ∃ i ∈ s, |p.can.flag j| = |p.can.flag i|}
  have act (j : S) : p.can.flag j ≠ 0 := by
    obtain ⟨i, hi, e⟩ := j.prop
    exact abs_ne_zero.mp (e ▸ abs_ne_zero.mpr (ha i hi))
  have avoid (j : S) : chamber j ≠ a := by
    obtain ⟨i, hi, e⟩ := j.prop
    intro h
    have he := (chamber_iff (act j) (ha i hi)).mpr e
    exact hdel (Finset.mem_image.mpr ⟨i, hi, he.symm.trans h⟩)
  let u : s → Chamber := fun i => chamber i
  let v : S → FTag a := fun j => tag (back j) (avoid j)
  have hu : Function.Injective u := fun i j e => Subtype.ext (hj i.prop j.prop
    ((chamber_iff (ha _ i.prop) (ha _ j.prop)).mp e))
  have hv : Function.Injective v := fun i j e => Subtype.ext (back_inj (act i) (act j) (tag_inj e))
  let g : p.can.Param s → Plan.Tags a :=
    Sum.map (Sum.map u u) v ∘ (Equiv.sumAssoc _ _ _).symm
  have hg : Function.Injective g :=
    (Sum.map_injective.mpr ⟨Sum.map_injective.mpr ⟨hu, hu⟩, hv⟩).comp (Equiv.injective _)
  have eq : p.can.param (plume^2)⁻¹ s = (fun i => res (vars p a i)) ∘ g := by
    funext l
    rcases l with i|i|j
    · exact congrArg res (chamber_T (ha _ i.prop))
    · exact congrArg res (chamber_R (ha _ i.prop))
    · change res (p.can.f j 0 / _) = res (vars p a (.inr (tag (back j) (avoid j))))
      erw [div_inv_eq_mul, scaled (act j), vars_tag]
  rw [eq]
  exact (independent hp a).comp g hg

/-! ### Separation for short labels -/

variable {w v : Word}

private theorem support (hw : p.can.Shot w) :
    ∃ r, ∀ i, w i ≠ 0 → p.can.flag i ≠ 0 ∧ chamber i = r := by
  obtain ⟨j, hj⟩ := hw.2
  refine ⟨chamber j, fun i hi => ?_⟩
  have act := (hw.uses hi).2.1
  exact ⟨act, (chamber_iff act hj.2.1).mpr (hj.2.2 i hi)⟩

private theorem lower [Fuel] (hw : Short w) (hne : w ≠ 0) (a : Chamber)
    (h : ∀ i, w i ≠ 0 → p.can.flag i ≠ 0 ∧ chamber i ≠ a) :
    slip^3 ≤ |p.can.F w 0 * plume^2| := by
  let s := Finset.univ.filter (fun i => w i ≠ 0)
  have good (i : s) := h i (Finset.mem_filter.mp i.prop).2
  let u : s → Plan.Tags a := fun i => .inr (tag (back i) (good i).2)
  have hu : Function.Injective u := fun i j e =>
    Subtype.ext (back_inj (good i).1 (good j).1 (tag_inj (Sum.inr.inj e)))
  have small' (i : s) : Small Fence.cap (w i) :=
    small (hw.int i) ((hw.lt i).trans Fenced.lt)
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := not_forall.mp fun e => hne (funext e)
  let l : s := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have wt' (g) : weights a (.inr g) + 1 ≤ 3 := by
    rcases g with _|_
    · exact (show 1 ≤ 3 by decide)
    · exact le_rfl
  obtain ⟨q, hq⟩ := posed
  calc
    _ ≤ slip ^ (weights a (u l) + 1) :=
      pow_le_pow_of_le_one Mem.slip_pos.le slip_one.le (wt' _)
    _ ≤ |∑ i : s, w i * vars q a (u i)| :=
      Gap.linear (k := l) (c := fun i : s => w i) (Fuel.good.gap q hq a) hu small' hk
    _ = _ := by
      rw [Canopy.F, Finset.sum_mul]
      congr 1
      calc
        _ = ∑ i : s, w i * p.can.f i 0 * plume^2 := Finset.sum_congr rfl fun i _ => by
          dsimp only [u]
          erw [vars_tag, mul_assoc, scaled (good i).1]
        _ = ∑ i ∈ s, w i * p.can.f i 0 * plume^2 :=
          Finset.sum_coe_sort s (fun i => w i * p.can.f i 0 * plume^2)
        _ = _ := by
          refine Finset.sum_subset (Finset.subset_univ _) fun i hi hn => ?_
          have e : w i = 0 := by_contradiction fun e => hn (Finset.mem_filter.mpr ⟨hi, e⟩)
          rw [e, zero_mul, zero_mul]

private theorem F_lower [Fuel] (hw : p.can.Shot w) : slip^3 ≤ |p.can.F w 0 * plume^2| := by
  obtain ⟨r, hr⟩ := support hw
  obtain ⟨a, ha, _⟩ := delete3 r r r
  exact lower hw.1 hw.ne_zero a fun i hi =>
    ⟨(hr i hi).1, (hr i hi).2.symm ▸ ha⟩

theorem sep [Fuel] (hw : p.can.Shot w) (hv : p.can.Shot v ∨ v = 0) (hne : w ≠ v) :
    slip^3 ≤ |(p.can.F w 0 - p.can.F v 0) * plume^2| := by
  rcases hv with hv|rfl
  · have e : p.can.F w 0 - p.can.F v 0 = p.can.F (w-v) 0 := by
      simp only [Canopy.F, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [e]
    obtain ⟨r, hr⟩ := support hw
    obtain ⟨s, hs⟩ := support hv
    obtain ⟨a, ha, ha', _⟩ := delete3 r s s
    refine lower (hw.1.sub hv.1) (sub_ne_zero.mpr hne) a fun i hi => ?_
    by_cases h : w i = 0
    · have h' : v i ≠ 0 := fun e => hi (sub_eq_zero.mpr (h.trans e.symm))
      exact ⟨(hs i h').1, (hs i h').2.symm ▸ ha'⟩
    · exact ⟨(hr i h).1, (hr i h).2.symm ▸ ha⟩
  · have e : p.can.F 0 0 = 0 := by
      simp only [Canopy.F, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [e, sub_zero]
    exact F_lower hw

private abbrev rate : ℝ := -(2*(1-a₀))

private theorem freq_unit (hi : p.can.flag i ≠ 0) : ExactPrice rate (p.can.f i 0) := by
  obtain ⟨e, rfl⟩ := (active p _).mp hi
  rw [freq, rate, ← zero_sub]
  exact (f_price e).div plume_sq

private theorem term_price (hw : p.can.Shot w) (i) :
    Price rate (w i * p.can.f i 0) := by
  by_cases hi : w i = 0
  · rw [hi, zero_mul]
    exact .zero
  · exact ((hw.1.price i).mul (freq_unit (hw.uses hi).2.1).price).mono (zero_add _).ge

private theorem F_exact [Fuel] (hw : p.can.Shot w) : ExactPrice rate (p.can.F w 0) := by
  refine ⟨.sum fun i _ => term_price hw i, fun h => ?_⟩
  have high : High 0 (p.can.F w 0 * plume^2) :=
    (h.mul_price plume_sq.price).mono (neg_add_cancel _).ge
  have lt := high.abs_lt (slip_units 3).low
  rw [abs_of_pos (pow_pos Mem.slip_pos _)] at lt
  exact lt.not_ge (F_lower hw)

private theorem span_exact [Fuel] (hw : p.can.Shot w) : ExactPrice rate (p.can.span w) :=
  ⟨.sum fun i _ => (term_price hw i).abs,
    (F_exact hw).low.of_abs_le ((Finset.abs_sum_le_sum_abs _ _).trans (le_abs_self _))⟩

private theorem G_exact [Fuel] (hw : p.can.Shot w) : ExactPrice rate (p.can.G w 0) := by
  -- Same frequency test, after flipping the minority coefficient.
  let v : Word := fun i => if p.can.flag i < 0 then -w i else w i
  have av (i) : |v i| = |w i| := by
    dsimp only [v]
    split
    · exact abs_neg _
    · rfl
  have nv (i) : v i ≠ 0 ↔ w i ≠ 0 := by rw [← abs_ne_zero, av, abs_ne_zero]
  have hv : p.can.Shot v := by
    obtain ⟨j, hj⟩ := hw.2
    refine ⟨⟨fun i => ?_, fun i n => ?_⟩,
      j, (nv j).mpr hj.1, hj.2.1, fun i hi => hj.2.2 i ((nv i).mp hi)⟩
    · dsimp only [v]
      split
      · exact (hw.1.int i).neg
      · exact hw.1.int i
    · rw [av]
      exact hw.1.bound i n
  obtain ⟨r, hr⟩ := support hw
  have e : p.can.G w 0 = R r * p.can.F v 0 := by
    rw [Canopy.G, Canopy.F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    refine congrArg (· * _) ?_
    by_cases hi : w i = 0
    · rw [hi, not_ne_iff.mp (mt (nv i).mp (not_ne_iff.mpr hi)), zero_mul, mul_zero]
    rw [Canopy.impact, chamber_R (hr i hi).1, (hr i hi).2, mul_left_comm]
    dsimp only [v]
    split
    · rw [mul_neg_one]
    · rw [mul_one]
  rw [e]
  simpa only [zero_add] using (R_price r).mul (F_exact hv)

/-! ### Canopy and assembly -/

variable [usable : Fuel]
include usable

private theorem basic (hp : p.Valid) : p.can.Basic true where
  flag_int i := by
    by_cases hi : p.can.flag i = 0
    · rw [hi]
      exact .zero
    obtain ⟨e, rfl⟩ := (active p _).mp hi
    have int : IntK (badge e.1) := .natCast _
    rw [flag_eq]
    split
    · exact int.neg
    · exact int
  b_pos hi := by rw [chamber_R hi]; exact R_pos _
  b_price hi := by rw [chamber_R hi]; exact R_price _
  τ_price hi := by rw [chamber_T hi]; exact T_price hp _
  chamber {i j} hi h := by
    have hj : p.can.flag j ≠ 0 := abs_ne_zero.mp (h ▸ abs_ne_zero.mpr hi)
    have e := (chamber_iff hi hj).mpr h
    exact ⟨by rw [chamber_T hi, chamber_T hj, e], by rw [chamber_R hi, chamber_R hj, e]⟩
  f_pos hi _ := by
    obtain ⟨e, rfl⟩ := (active p _).mp hi
    change 0 < p.can.f (clr e) 0
    rw [freq]
    exact div_pos (f_pos e) (pow_pos Mem.plume_pos _)
  f_period _ _ _ _ := rfl
  f_ratio hi _ := exact_div (freq_unit hi) (freq_unit hi)
  f_lip {i} _ x y := by
    rw [show p.can.f i x = p.can.f i y from rfl, sub_self, zero_div, zero_div]
    exact .zero
  F_ratio {w} hw _ := by
    change 0 < p.can.F w 0 / _
    rw [div_self (F_exact hw).ne_zero]
    exact zero_lt_one
  F_span hw _ := exact_div (F_exact hw) (span_exact hw)
  G_span hw _ := exact_div (G_exact hw) (span_exact hw)
  one_chamber h := by cases h
  f_const _ _ _ _ := rfl
  same_scale _ _ _ hi hj := (exact_div (freq_unit hi) (freq_unit hj)).price
  single _ := single p
  τ_exact _ _ hi := by rw [chamber_T hi]; exact T_exact hp _
  τ_apart _ _ _ hi hj h := by
    rw [chamber_T hi, chamber_T hj]
    exact T_apart hp (mt (chamber_iff hi hj).mp h)

private theorem valid (hp : p.Valid) : p.can.Valid true (1-a₀) where
  basic := basic hp
  fits := {
    upper := fun hi => (freq_unit hi).price.mono (neg_mul _ _).le
    lower := fun hi => (freq_unit hi).inv.price.mono (wide.trans_eq (neg_neg _).symm) }
  generic _ := generic hp

theorem theory : PoseTheory where
  clr_val := clr_val
  clr_injective := clr_injective
  clr_ne_zero := clr_ne_zero
  first := first_clr
  color_clr := color_clr
  color_off := color_off
  sum_color := sum_color
  loom_short := loom_short
  mass_pos := mass_pos
  mass_price := mass_price
  logPlume_eq := logPlume_eq
  haze_pos := haze_pos
  haze_price := haze_price
  haze_pow := haze_pow
  haze_small := haze_small
  easy := easy
  energy_pos := fun hp e => (energy_good hp e).1
  energy_price := fun hp e => (energy_good hp e).2
  energy_total := energy_total
  ears_total := ears_total
  beta_price := beta_price
  beta_apart := beta_apart
  T_apart := T_apart
  f_err := f_err
  f_eq := f_eq
  f_pos := f_pos
  f_price := f_price
  f_apart := f_apart
  omega_apart := omega_apart
  omega_injective := omega_injective
  omega_int := omega_int
  omega_even := omega_even
  wind_even := wind_even
  active := active
  pin := pin
  flag := flag
  impact := impact
  valid := valid
  apart hp _ _ h := apart_price hp h
  exclude hp _ _ _ hij hik hjk := exclude hp hij hik hjk
  sep := fun _ => sep

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Pose.Arith.theory

end Pose.Arith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
