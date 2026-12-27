module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mast.MastPairs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-!
# Prescribing j

Use level-one integral q-series. On the open unit disc of ℚp,
the reciprocal j series is of the form x times a 1-Lipschitz unit.
Thus we can prescribe its value.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mast

set_option autoImplicit false

open BSD.Modular.GF Ell.Tate
open Filter Topology UpperHalfPlane
open scoped LocalNorm

variable {p : Nat.Primes}

local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "ι" => algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])

open scoped LaurentSeries
open WeierstrassCurve Bridge

section IntegralSeries

variable {x y : ℚ_[p]} (c : ℕ → ℤ)

private def val (c : ℕ → ℤ) (x : ℚ_[p]) : ℚ_[p] :=
  ∑' n, (c n : ℚ_[p]) * x^n

private lemma sums (hx : ‖x‖ < 1) :
    Sums (fun n => (c n : ℚ_[p]) * x^n) (val c x) := by
  have s : Summable (fun n => ‖(c n : ℚ_[p]) * x^n‖) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hx).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _))
  exact ⟨s.of_norm.hasSum, s⟩

private lemma val_add (hx : ‖x‖ < 1) :
    val c x = c 0 + val (fun n => c (n+1)) x * x := by
  rw [val, (sums c hx).1.summable.tsum_eq_zero_add]
  simp [val, pow_succ, ← mul_assoc, tsum_mul_right]

open IsUltrametricDist

private lemma val_lip (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖val c x - val c y‖ ≤ ‖x - y‖ := by
  have l (n : ℕ) : ‖x^n - y^n‖ ≤ ‖x-y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show x^(n+1)-y^(n+1) = x^n*(x-y) + y*(x^n-y^n) by ring]
      refine (norm_add_le_max ..).trans ?_
      rw [norm_mul, norm_mul, norm_pow]
      exact max_le (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.le))
        ((mul_le_of_le_one_left (norm_nonneg _) hy.le).trans ih)
  rw [← ((sums c hx).1.sub (sums c hy).1).tsum_eq]
  refine (norm_tsum_le _).trans (ciSup_le fun n => ?_)
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)).trans (l n)

private lemma val_unit (hx : ‖x‖ < 1) (h : c 0 = 1) :
    ‖val c x‖ = 1 := by
  have e := val_lip c hx (y := 0) (by simp)
  rw [val_add c (x := 0) (by simp), h, Int.cast_one, mul_zero, add_zero, sub_zero] at e
  suffices ‖val c x‖ = ‖(-1 : ℚ_[p])‖ by simpa
  exact norm_eq_of_add_norm_lt_max <| lt_max_of_lt_right
    (by simpa [sub_eq_add_neg] using e.trans_lt hx)

private lemma val_onto (cz : c 0 = 0) (co : c 1 = 1) (hy : ‖y‖ < 1) :
    ∃ x : ℚ_[p], ‖x‖ = ‖y‖ ∧ val c x = y := by
  let d n := c (n+1)
  let s := Metric.closedBall (0 : ℚ_[p]) ‖y‖
  have e {x} : x ∈ s ↔ ‖x‖ ≤ ‖y‖ := by simp [s]
  have h {x} (xs : x ∈ s) : ‖x‖ < 1 := (e.mp xs).trans_lt hy
  have f {x} (xs : x ∈ s) : val c x = val d x * x := by
    rw [val_add c (h xs), cz, Int.cast_zero, zero_add]
  have l : LipschitzOnWith 1 (val c) s := .of_dist_le_mul (fun x hx z hz => by
    simpa [dist_eq_norm] using val_lip c (h hx) (h hz))
  -- Minimize the error. If nonzero, improve by a fixed-point step.
  obtain ⟨x, xs, m⟩ := (isCompact_closedBall ..).exists_isMinOn ⟨y, e.mpr le_rfl⟩
    (l.continuousOn.sub (continuousOn_const (c := y))).norm
  have u := val_unit d (h xs) co
  have n : val d x ≠ 0 := norm_pos_iff.mp (by rw [u]; exact zero_lt_one)
  let z := y / val d x
  have v : ‖z‖ = ‖y‖ := by unfold z; rw [norm_div, u, div_one]
  have zs := e.mpr v.le
  have yz : y = val d x * z := (mul_div_cancel₀ y n).symm
  have t : ‖val c x - y‖ ≤ ‖val c z - y‖ := m zs
  rw [f xs, f zs, yz, ← mul_sub, ← sub_mul, norm_mul, u, one_mul,
    norm_sub_rev x, norm_mul] at t
  have zx : z = x := by
    by_contra hn
    exact (t.trans (mul_le_mul_of_nonneg_right (val_lip d (h zs) (h xs)) (norm_nonneg _))).not_gt
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (h zs))
  exact ⟨z, v, (f zs).trans (by rw [yz, zx])⟩

end IntegralSeries

section

variable {s : ℂ⸨X⸩} {i : ℤ} {f : Mer}

private def coeff (h : Good s i) (n : ℕ) : ℤ := (h.int n).choose

private lemma coeff_cast (h : Good s i) (n : ℕ) :
    (coeff h n : ℂ) = s.coeff n := (h.int n).choose_spec

private lemma coeff_eq (h : Good s i) (n : ℕ) (e : ↑n = i) : coeff h n = 1 := by
  have t : (coeff h n : ℂ) = 1 := by rw [coeff_cast]; exact e.symm ▸ h.coeff
  exact_mod_cast t

private lemma coeff_zero (h : Good s 1) : coeff h 0 = 0 := by
  have t : (coeff h 0 : ℂ) = 0 := by rw [coeff_cast]; exact h.zero (by decide)
  exact_mod_cast t

private lemma cast_sums {K R : Type} [NontriviallyNormedField K] [NormedField R]
    [NormedAlgebra K R] (c : ℕ → ℤ) {x y : K}
    (h : Sums (fun n => (c n : K) * x^n) y) :
    Read (RingHom.id R) (algebraMap K R x) (fun n => (c n : R)) (algebraMap K R y) := by
  constructor
  · simpa [Function.comp_def] using h.1.map (algebraMap K R) (continuous_algebraMap ..)
  · refine h.2.congr (fun n => ?_)
    dsimp only
    rw [RingHom.id_apply, ← norm_algebraMap' R ((c n : K) * x ^ n),
      map_mul, map_pow, map_intCast]

private lemma pair_series (h : Good s i) (hi : 0 ≤ i) (k : f.HasQ 1 s)
    {x : ℚ_[p]} (hx : ‖x‖ < 1) {b : Bridge p} (eq : b.Q = ι x) :
    b.Pair f (ι (val (coeff h) x)) := by
  refine Raw.pair ⟨fun n => (coeff h n : Ω), ?_, k.reads.mono ?_⟩
  · rw [eq]
    exact cast_sums _ (sums _ hx)
  · intro τ ht
    rw [qp_one] at ht
    suffices H : HasSum (fun n => b.ψ (coeff h n) * q τ ^ n) (f τ) from
      ⟨H, H.summable.norm⟩
    have hi' : Function.Injective ((↑) : ℕ → ℤ) := Int.ofNat_injective
    have t := (hi'.hasSum_iff (f := fun j => s.coeff j * q τ ^ j) <| by
      intro j hj
      have e : j < 0 := lt_of_not_ge fun g => hj ⟨_, Int.toNat_of_nonneg g⟩
      rw [h.zero (e.trans_le hi), zero_mul]).mpr ht
    simpa [Function.comp_def, coeff_cast] using t

private lemma pair_unit (h : Good s 0) (k : f.HasQ 1 s)
    {x : ℚ_[p]} (hx : ‖x‖ < 1) {b : Bridge p} (eq : b.Q = ι x) :
    ∃ a : Ω, b.Pair f a ∧ a ≠ 0 ∧ ∀ g : GalAbs ℚ_[p], g a = a := by
  have t := val_unit _ hx (coeff_eq h 0 rfl)
  exact ⟨_, pair_series h le_rfl k hx eq,
    (map_ne_zero _).mpr (norm_ne_zero_iff.mp (t.trans_ne one_ne_zero)), fun g => g.commutes _⟩

end

/-- The requested short model. -/
structure Spar (p : Nat.Primes) where
  b : Bridge p
  W : WeierstrassCurve (AlgebraicClosure ℚ_[p])
  [short : W.IsShortNF]
  [ell : W.IsElliptic]
  A : b.Pair Ell.A W.a₄
  B : b.Pair Ell.B W.a₆
  ne_A : W.a₄ ≠ 0
  ne_B : W.a₆ ≠ 0
  fix_A (g : GalAbs ℚ_[p]) : g W.a₄ = W.a₄
  fix_B (g : GalAbs ℚ_[p]) : g W.a₆ = W.a₆

attribute [instance] Spar.short Spar.ell

private def reciprocal : Mer := delta / e4^3

private lemma reciprocal_eq :
    ∀ᶠ τ in atImInfty, reciprocal τ = delta τ / e4 τ ^ 3 :=
  (q_e4.nz e4_ne).mono fun τ h =>
    ((hol_delta τ).spec.div ((hol_e4 τ).spec.pow 3) (pow_ne_zero _ h)).eq

private lemma bridge {r : ℚ_[p]} (hr : r ≠ 0) (lt : ‖r‖ < 1) :
    ∃ (b : Bridge p) (x : ℚ_[p]), ‖x‖ < 1 ∧ b.Q = ι x ∧ ‖b.Q‖ = ‖r‖ ∧
      b.Pair reciprocal (ι r) := by
  have good : Good (deltaQ / e4q ^ 3) 1 := good_delta.div (good_e4.pow 3)
  have k : reciprocal.HasQ 1 (deltaQ / e4q ^ 3) := q_delta.div (q_e4.pow 3)
  obtain ⟨x, e, t⟩ := val_onto _ (coeff_zero good) (coeff_eq good 1 rfl) lt
  have E : ‖ι x‖ = ‖r‖ := by rw [norm_algebraMap', e]
  let b : Bridge p := {
    Q := ι x
    small := E.trans_lt lt
    ne := norm_ne_zero_iff.mp (E.trans_ne (norm_ne_zero_iff.mpr hr))
    fixed := fun g => g.commutes _
    ψ := (exists_equivComplex ℚ_[p]).some.toRingHom }
  refine ⟨b, x, e.trans_lt lt, rfl, E, ?_⟩
  simpa [t] using pair_series good (by decide) k (e.trans_lt lt) (b := b) rfl

private lemma prescribed {J : Ω} (hJ : J ≠ 0) {b : Bridge p} (hr : b.Pair reciprocal J⁻¹)
    (W : WeierstrassCurve Ω) [W.IsShortNF] (a : b.Pair Ell.A W.a₄)
    (c : b.Pair Ell.B W.a₆) (na : W.a₄ ≠ 0) :
    ∃ _ : W.IsElliptic, W.j = J := by
  have d : b.Pair delta W.Δ := by
    rw [Δ_of_isShortNF]
    refine ((Pair.num b 16).neg.mul (((Pair.num b 4).mul (a.pow 3)).add
      ((Pair.num b 27).mul (c.pow 2)))).congr (.of_forall fun τ => ?_)
    rw [← Ell.disc, Δ_of_isShortNF]
    rfl
  have e : b.Pair e4 W.c₄ := by
    rw [c₄_of_isShortNF]
    refine ((Pair.num b 48).neg.mul a).congr (.of_forall fun τ => ?_)
    rw [← Ell.c4, c₄_of_isShortNF]
    rfl
  have n : W.c₄ ^ 3 ≠ 0 := by
    rw [c₄_of_isShortNF]; exact pow_ne_zero _ (mul_ne_zero (by norm_num) na)
  have k : J⁻¹ = W.Δ / W.c₄ ^ 3 := hr.eq (d.div (e.pow 3) n) reciprocal_eq
  have u : W.c₄ ^ 3 = J * W.Δ :=
    (inv_mul_eq_iff_eq_mul₀ hJ).mp ((eq_div_iff n).mp k)
  have ne : W.Δ ≠ 0 := right_ne_zero_of_mul (u ▸ n)
  have t : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr ne⟩
  exact ⟨t, by rw [j, u, mul_comm J]; exact Units.inv_mul_cancel_left W.Δ' J⟩

lemma exists_spar {J : ℚ_[p]} (h : 1 < ‖J‖) :
    ∃ s : Spar p, ‖s.b.Q‖ = ‖J‖⁻¹ ∧ s.W.j = ι J := by
  have hn : J ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
  obtain ⟨b, x, hx, e, n, r⟩ := bridge (inv_ne_zero hn)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)
  obtain ⟨f, hf, nf, gf⟩ := pair_unit good_e4 q_e4 hx e
  obtain ⟨l, hl, nl, gl⟩ := pair_unit good_e6 q_e6 hx e
  let W : WeierstrassCurve Ω := ⟨0, 0, 0, -f / 48, l / 864⟩
  have : W.IsShortNF := ⟨rfl, rfl, rfl⟩
  have A : b.Pair Ell.A W.a₄ := (hf.neg.div (Pair.num b 48) (by norm_num)).congr
    (.of_forall fun τ => (Ell.A_spec τ).eq.symm)
  have B : b.Pair Ell.B W.a₆ := (hl.div (Pair.num b 864) (by norm_num)).congr
    (.of_forall fun τ => (Ell.B_spec τ).eq.symm)
  have na : W.a₄ ≠ 0 := div_ne_zero (neg_ne_zero.mpr nf) (by norm_num)
  rw [norm_inv] at n
  rw [map_inv₀] at r
  obtain ⟨t, w⟩ := prescribed ((map_ne_zero _).mpr hn) r W A B na
  refine ⟨⟨b, W, A, B, na, div_ne_zero nl (by norm_num), ?_, ?_⟩, n, w⟩
  · simp [W, map_ofNat, gf]
  · simp [W, map_ofNat, gl]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mast
