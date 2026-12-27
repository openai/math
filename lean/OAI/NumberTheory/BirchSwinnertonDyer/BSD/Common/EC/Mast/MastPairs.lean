module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Tinsel.Tinsel
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Tate uniformization: transfer engine

Pair a complex function germ in the q-parameter with a value in
the algebraic closure of ℚp by specialization of common convergent
power series. This transfers identities of products, sums and quotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mast

set_option autoImplicit false

open BSD.Modular.GF Ell.Tate
open Filter Topology UpperHalfPlane
open scoped LocalNorm

variable {p : Nat.Primes}

local notation "Ω" => AlgebraicClosure ℚ_[p]

/-- Parameters for archimedean comparison. No relation between ψ and Q is needed. -/
structure Bridge (p : Nat.Primes) where
  Q : AlgebraicClosure ℚ_[p]
  small : ‖Q‖ < 1
  ne : Q ≠ 0
  fixed (g : GalAbs ℚ_[p]) : g Q = Q
  ψ : AlgebraicClosure ℚ_[p] →+* ℂ

namespace Bridge

variable (b : Bridge p)

section Series

variable {K : Type} [NormedField K]

def Sums {I : Type} (c : I → K) (x : K) : Prop :=
  HasSum c x ∧ Summable (fun n => ‖c n‖)

variable {c d : ℕ → K} {x y : K}

lemma Sums.add (h : Sums c x) (k : Sums d y) : Sums (fun n => c n + d n) (x+y) :=
  ⟨h.1.add k.1, (h.2.add k.2).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le ..)⟩

private def conv {A : Type} [Field A] (c d : ℕ → A) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), c i * d (n-i)

private lemma Sums.mul (h : Sums c x) (k : Sums d y) : Sums (conv c d) (x * y) := by
  refine ⟨?_, summable_norm_sum_mul_range_of_summable_norm h.2 k.2⟩
  rw [← h.1.tsum_eq, ← k.1.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm' h.2 h.1.summable k.2 k.1.summable

end Series

section Read

variable {K : Type} [NormedField K] {R : Type} [Field R]

def Read (φ : R →+* K) (z : K) (c : ℕ → R) : K → Prop :=
  Sums (fun n => φ (c n) * z^n)

variable {φ : R →+* K} {z x y : K} {c d : ℕ → R}

lemma Read.const (a : R) : Read φ z (fun n => if n = 0 then a else 0) (φ a) := by
  constructor
  · convert hasSum_single 0 _ using 1
    · simp
    · intro n h; simp [h]
  · exact (hasSum_single 0 (fun n h => by simp [h])).summable

lemma Read.add (h : Read φ z c x) (k : Read φ z d y) :
    Read φ z (fun n => c n + d n) (x+y) := by
  simpa [Read, add_mul] using Sums.add h k

private lemma Read.mul (h : Read φ z c x) (k : Read φ z d y) :
    Read φ z (conv c d) (x*y) := by
  unfold Read
  convert! Sums.mul h k using 1
  ext n
  rw [conv, conv, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [map_mul, mul_mul_mul_comm _ (z^i), ← pow_add,
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

end Read

def Raw (f : ℍ → ℂ) (x : Ω) :=
  ∃ c, Read (RingHom.id _) b.Q c x ∧ ∀ᶠ τ in atImInfty, Read b.ψ (q τ) c (f τ)

lemma Raw.const (a : Ω) : b.Raw (fun _ => b.ψ a) a :=
  ⟨_, Read.const a, .of_forall fun _ => Read.const a⟩

/-- Transfer after clearing a denominator that specializes to a nonzero value. -/
def Pair (f : ℍ → ℂ) (x : Ω) : Prop :=
  ∃ (d : ℍ → ℂ) (y : Ω), b.Raw d y ∧ y ≠ 0 ∧ b.Raw (fun τ => f τ * d τ) (x*y)

variable {b} {f g : ℍ → ℂ} {x y : AlgebraicClosure ℚ_[p]}

lemma Raw.add (h : b.Raw f x) (k : b.Raw g y) :
    b.Raw (fun τ => f τ + g τ) (x+y) :=
  let ⟨_, h, h'⟩ := h
  let ⟨_, k, k'⟩ := k
  ⟨_, h.add k, (h'.and k').mono fun _ e => e.1.add e.2⟩

lemma Raw.mul (h : b.Raw f x) (k : b.Raw g y) :
    b.Raw (fun τ => f τ * g τ) (x*y) :=
  let ⟨_, h, h'⟩ := h
  let ⟨_, k, k'⟩ := k
  ⟨_, h.mul k, (h'.and k').mono fun _ e => e.1.mul e.2⟩

lemma Raw.congr (h : b.Raw f x) (e : f =ᶠ[atImInfty] g) : b.Raw g x :=
  let ⟨_, h, h'⟩ := h
  ⟨_, h, (h'.and e).mono fun _ k => k.2 ▸ k.1⟩

lemma qp_one (τ : ℍ) : qp 1 τ = q τ := by
  simp [qp, Function.Periodic.qParam, q, v, rho]

lemma Raw.ne (h : b.Raw f x) (hx : x ≠ 0) : ∀ᶠ τ in atImInfty, f τ ≠ 0 := by
  obtain ⟨c, hp, ha⟩ := h
  let s : LaurentSeries ℂ := ↑(PowerSeries.mk fun n => b.ψ (c n))
  have ns : s ≠ 0 := by
    intro hs
    have hc (n : ℕ) : c n = 0 := by
      have : s.coeff n = 0 := by simp [hs]
      simpa [s, LaurentSeries.coeff_coe_powerSeries] using this
    exact hx (hp.1.unique (by simp [hc]))
  have t := Reads.tending (s := s) (f := f) (qp_lim zero_lt_one)
    (ha.mono fun τ hτ => by
      rw [qp_one, Reads.powerSeries]
      simpa using hτ.1)
  filter_upwards [t.eventually_ne (HahnSeries.leadingCoeff_ne_zero.mpr ns)] with τ e
  exact fun h => e (by rw [h, zero_div])

lemma Raw.pair (h : b.Raw f x) : b.Pair f x :=
  ⟨_, _, Raw.const b 1, one_ne_zero, h.mul (Raw.const b 1)⟩

namespace Pair

lemma const (b : Bridge p) (x : Ω) : b.Pair (fun _ => b.ψ x) x :=
  (Raw.const b x).pair

lemma one (b : Bridge p) : b.Pair (fun _ => 1) 1 := by simpa using const b 1

lemma num (b : Bridge p) (n : ℕ) [n.AtLeastTwo] :
    b.Pair (fun _ => ofNat(n)) ofNat(n) := by
  change b.Pair (fun _ => (n : ℂ)) (n : Ω)
  simpa using const b (n : Ω)

lemma add (h : b.Pair f x) (k : b.Pair g y) :
    b.Pair (fun τ => f τ + g τ) (x+y) := by
  obtain ⟨d, a, hd, ha, h⟩ := h
  obtain ⟨e, c, he, hc, k⟩ := k
  refine ⟨_, _, hd.mul he, mul_ne_zero ha hc, ?_⟩
  simp only [add_mul]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using (h.mul he).add (k.mul hd)

lemma mul (h : b.Pair f x) (k : b.Pair g y) :
    b.Pair (fun τ => f τ * g τ) (x*y) := by
  obtain ⟨d, a, hd, ha, h⟩ := h
  obtain ⟨e, c, he, hc, k⟩ := k
  refine ⟨_, _, hd.mul he, mul_ne_zero ha hc, ?_⟩
  simpa [mul_assoc, mul_left_comm, mul_comm] using h.mul k

lemma pow (h : b.Pair f x) (n : ℕ) : b.Pair (fun τ => f τ ^ n) (x^n) := by
  induction n with
  | zero => simpa using one b
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma neg (h : b.Pair f x) : b.Pair (fun τ => -f τ) (-x) := by
  simpa using (const b (-1)).mul h

lemma sub (h : b.Pair f x) (k : b.Pair g y) :
    b.Pair (fun τ => f τ - g τ) (x-y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma congr (h : b.Pair f x) (e : f =ᶠ[atImInfty] g) : b.Pair g x :=
  let ⟨_, _, d, n, h⟩ := h
  ⟨_, _, d, n, h.congr (e.mono fun _ e => by dsimp; rw [e])⟩

lemma ne (h : b.Pair f x) (hx : x ≠ 0) : ∀ᶠ τ in atImInfty, f τ ≠ 0 :=
  let ⟨_, _, _, n, h⟩ := h
  (h.ne (mul_ne_zero hx n)).mono fun _ e => left_ne_zero_of_mul e

lemma eq (h : b.Pair f x) (k : b.Pair g y) (e : f =ᶠ[atImInfty] g) : x = y := by
  by_contra hn
  obtain ⟨_, a, u⟩ := (((h.sub k).ne (sub_ne_zero.mpr hn)).and e).exists
  exact a (sub_eq_zero.mpr u)

lemma inv (h : b.Pair f x) (hx : x ≠ 0) :
    b.Pair (fun τ => (f τ)⁻¹) x⁻¹ := by
  have t := h.ne hx
  obtain ⟨_, _, k, n, h⟩ := h
  exact ⟨_, _, h, mul_ne_zero hx n, by
    rw [inv_mul_cancel_left₀ hx]
    exact k.congr (t.mono fun _ e => (inv_mul_cancel_left₀ e _).symm)⟩

lemma div (h : b.Pair f x) (k : b.Pair g y) (hy : y ≠ 0) :
    b.Pair (fun τ => f τ / g τ) (x / y) := by
  simp only [div_eq_mul_inv]; exact h.mul (k.inv hy)

end Pair

/-! ## Product expansion, in either absolute value -/

section

variable {K R : Type} [NormedField K] [Field R]

private lemma expand {f : ℕ → K} (s : Summable fun i => ‖f i‖)
    {x} (h : HasProd (fun i => 1 + f i) x) :
    Sums (fun A : Finset ℕ => ∏ i ∈ A, f i) x := by
  have hs : Summable (fun A : Finset ℕ => ‖∏ i ∈ A, f i‖) := by
    simp only [norm_prod]
    exact summable_finsetProd_of_summable_nonneg (fun _ => norm_nonneg _) s
  exact ⟨hasSum_of_subseq_of_summable hs tendsto_finset_powerset_atTop_atTop
    (by simp only [← Finset.prod_one_add]; exact h), hs⟩

private lemma group {I : Type} (w : I → ℕ) [∀ n, Fintype {i // w i = n}]
    {f : I → K} {x} (h : Sums f x) :
    Sums (fun n => ∑ i : {i // w i = n}, f i) x := by
  let e := Equiv.sigmaFiberEquiv w
  refine ⟨(e.hasSum_iff.mpr h.1).sigma (fun n => hasSum_fintype _), ?_⟩
  have t : Summable (fun n => ∑ i : {i // w i = n}, ‖f i‖) :=
    ((e.hasSum_iff.mpr h.2.hasSum).sigma (fun n => hasSum_fintype _)).summable
  exact t.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le ..)

private def wt (k : ℕ) (A : Finset ℕ) := ∑ i ∈ A, (i+k)

private local instance (k n : ℕ) : Fintype {A // wt k A = n} := by
  have : ({A | wt k A = n} : Set (Finset ℕ)).Finite := by
    refine (Finset.range (n+1)).powerset.finite_toSet.subset ?_
    rintro A (h : wt k A = n)
    refine Finset.mem_powerset.mpr fun i hi => Finset.mem_range.mpr ?_
    have : i + k ≤ wt k A := Finset.single_le_sum
      (f := fun i => i+k) (fun _ _ => Nat.zero_le _) hi
    omega
  exact this.fintype

private def coeff (k : ℕ) (a : R) (n : ℕ) : R :=
  ∑ A : {A // wt k A = n}, (-a)^A.val.card

private lemma read_veil (φ : R →+* K) {z : K} (hz : ‖z‖ < 1) (k : ℕ) (a : R)
    {x} (h : HasProd (fun i : ℕ => 1 - z^i * (z^k * φ a)) x) :
    Read φ z (coeff k a) x := by
  have s : Summable (fun i : ℕ => ‖-(z^i * (z^k * φ a))‖) := by
    simpa using (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right ‖z^k * φ a‖
  unfold Read
  simp only [sub_eq_add_neg] at h
  convert! group (wt k) (expand s h) using 1
  ext n
  rw [coeff, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [map_pow, map_neg, show z^n = z^(wt k A) by rw [A.property], wt,
    ← Finset.prod_const, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [pow_add]; ring)

end

variable (b)

private lemma veil (k : ℕ) (a : Ω) :
    b.Pair (fun τ => Tinsel.veil (q τ) (q τ ^ k * b.ψ a))
      (Capstan.veil b.Q (b.Q^k * a)) :=
  Raw.pair ⟨_, read_veil _ b.small k a (Capstan.hasProd b.small _),
    .of_forall fun τ => read_veil _ (qnorm τ) k a (Tinsel.veil_prod (qnorm τ) _)⟩

def V := Capstan.veil b.Q b.Q

def F := Capstan.fan b.Q

lemma pair_V : b.Pair (fun τ => Tinsel.veil (q τ) (q τ)) b.V := by
  simpa [V] using b.veil 1 1

lemma pair_F (u : Ω) :
    b.Pair (fun τ => Tinsel.fan (q τ) (b.ψ u)) (b.F u) := by
  simpa [F, Capstan.fan, Tinsel.fan] using (b.veil 0 u).mul (b.veil 1 u⁻¹)

lemma V_ne : b.V ≠ 0 := by
  rw [V, Ne, Capstan.veil_eq_zero b.small]
  rintro ⟨n, e⟩
  have t := pow_lt_one₀ (norm_nonneg _) b.small (Nat.succ_ne_zero n)
  rw [← norm_pow, pow_succ, e, norm_one] at t
  exact t.false

lemma F_zero {u : Ω} (hu : u ≠ 0) : b.F u = 0 ↔ ∃ n : ℤ, u = b.Q^n :=
  Capstan.fan_eq_zero b.small b.ne hu

private lemma gal_veil (g : GalAbs ℚ_[p]) (u : Ω) :
    g (Capstan.veil b.Q u) = Capstan.veil b.Q (g u) := by
  have : Isometry g := AddMonoidHomClass.isometry_of_norm _ g.norm_apply
  apply HasProd.unique _ (Capstan.hasProd b.small _)
  simpa [Function.comp_def, b.fixed] using (Capstan.hasProd b.small u).map g this.continuous

lemma gal_V (g : GalAbs ℚ_[p]) : g b.V = b.V := by
  simp [V, b.gal_veil, b.fixed]

lemma gal_F (g : GalAbs ℚ_[p]) (u : Ω) : g (b.F u) = b.F (g u) := by
  simp [F, Capstan.fan, b.gal_veil, b.fixed]

end Bridge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mast
