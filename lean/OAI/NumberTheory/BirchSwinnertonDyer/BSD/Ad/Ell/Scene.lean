module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Shannon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Rare

/-!
## Entropy at knot exits

Common setup for two arguments constructing seeds by the exit envelope principle
(Ad F.6, F.13). `SkyModel.simulate` gives simultaneous control of the exit
distance and phase-test cost.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open Info Metric
open scoped UpperHalfPlane

/-- The data for a knot-exit argument.
`k`: scale; `L`: bound, fixed as k→∞;
`X`: exit variables; `D`: labels.
The query `q` is the target one at start. -/
structure Scene (k : ℕ) (L : ℝ) (X D : Type) where
  τ : ℍ
  P : ℕ
  var : D → X
  step : D → Z
  start : X → ℂ
  q : D → ℂ
  ell_bound : Bounded τ L
  pos : 1 ≤ P
  lower : P^2 ≤ k
  upper : k ≤ 4*P^2
  uniform (c : X → ℝ) : avg (fun d => c (var d)) = avg c
  start_le (x) : ‖start x‖ ≤ L * P
  q_le (d) : ‖q d‖ ≤ L

namespace Scene

variable {k : ℕ} {L : ℝ} {X D : Type}
  (s : Scene k L X D)

lemma P_ge : 1 ≤ (s.P : ℝ) := by exact_mod_cast s.pos
lemma P_pos : 0 < (s.P : ℝ) := zero_lt_one.trans_le s.P_ge

include s in
lemma k_ge : 1 ≤ (k:ℝ) := by
  calc
    1 ≤ (s.P:ℝ)^2 := one_le_pow₀ s.P_ge
    _ ≤ k := by exact_mod_cast s.lower

include s in
lemma k_pos : 0 < (k:ℝ) := zero_lt_one.trans_le s.k_ge

lemma start_sq (x : X) : ‖s.start x‖^2 ≤ L^2 * k := by
  apply (sq_le_sq' (by linarith [s.start_le x, norm_nonneg (s.start x)]) (s.start_le x)).trans
  rw [mul_pow]
  gcongr
  exact_mod_cast s.lower

abbrev arena := Exit.Arena k (lattice s.τ) s.start

@[expose] def query (z : X → ℂ) (d : D) : ℂ :=
  s.q d + (s.P:ℝ)⁻¹ • (z (s.var d) - s.start (s.var d))

@[simp] lemma query_start : s.query s.start = s.q := by ext; simp [query]

lemma norm_query (z : X → ℂ) (d : D) :
    ‖s.query z d‖ ≤ 2*L + ‖z (s.var d)‖ / s.P := by
  unfold query
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.P_pos.le]
  apply (add_le_add (s.q_le _) (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity))).trans
  calc L + _ ≤ L + (s.P:ℝ)⁻¹ * (‖z (s.var d)‖ + L*s.P) := by
            gcongr
            apply s.start_le
       _ = _ := by field_simp [s.P_pos.ne']; ring

@[fun_prop] lemma differentiable_query (z : ℂ → X → ℂ) (d : D)
    (hz : ∀ x, Differentiable ℂ (fun ζ => z ζ x)) :
    Differentiable ℂ (fun ζ => s.query (z ζ) d) := by
  unfold query
  fun_prop

@[fun_prop] lemma continuous_query : Continuous s.query := by unfold query; fun_prop


@[expose] def knot (n : X → Z) (x : X) : ℂ := ell s.τ (zcast (n x))

@[expose] def T (n : X → Z) (d : D) : V :=
  (ell s.τ).symm (s.query (s.knot n) d)

lemma T_mul (n : X → Z) (d : D) :
    (s.P:ℝ) • s.T n d = (s.P:ℝ) • (ell s.τ).symm (s.q d) +
      (zcast (n (s.var d)) - (ell s.τ).symm (s.start (s.var d))) := by
  unfold T query knot
  rw [map_add, map_smul, map_sub, ContinuousLinearEquiv.symm_apply_apply,
    smul_add, smul_inv_smul₀ s.P_pos.ne']

/-- Criterion on statistic for knot. -/
structure Good {A : Type} (n : X → Z) (f : D → A) : Prop where
  size : shannon f ≤ shannon s.step + Real.log k
  label : Determines f (fun d => frac (s.T n d))
  step : Determines (both f (s.T n)) s.step

@[expose] def Near (z : X → ℂ) (n : X → Z) : Prop :=
  ∀ x, ‖z x - s.knot n x‖ ≤ Exit.hole k

lemma exists_near (z : X → ℂ)
    (hh : ∀ x, infDist (z x) (lattice s.τ) ≤ Exit.hole k) :
    ∃ n, s.Near z n := by
  choose n hn using fun x => lattice_attain s.τ (z x)
  exact ⟨n,fun x => (hn x).le.trans (hh x)⟩

lemma Near.query {z : X → ℂ} {n} (h : s.Near z n) (d : D) :
    ‖s.query z d - s.query (s.knot n) d‖ ≤ Exit.hole k := by
  unfold Scene.query
  rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    norm_inv, Real.norm_of_nonneg s.P_pos.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ s.P_ge)).trans (h _)


@[expose] def mass (k : ℕ) (z : X → ℂ) := 1 + avg (fun x => ‖z x‖^2) / k

lemma mass_one_le [Finite X] (z : X → ℂ) : 1 ≤ mass k z := by
  have := avg_nonneg (fun x => sq_nonneg ‖z x‖)
  exact le_add_of_nonneg_right (by positivity)

private lemma Near.point {z : X → ℂ} {n} (h : s.Near z n) (d : D) :
    ‖s.query (s.knot n) d‖^2 ≤
      18*L^2 * (1 + ‖z (s.var d)‖^2 / k) := by
  have hL := s.ell_bound.one_le
  have h' : ‖s.query (s.knot n) d‖ ≤ 3*L + ‖z (s.var d)‖ / s.P := by
    have hd := norm_sub_norm_le (s.query (s.knot n) d) (s.query z d)
    rw [norm_sub_rev] at hd
    linarith [s.norm_query z d, (h.query s d).trans (Exit.hole_le_one s.k_pos.le)]
  set Z := ‖z (s.var d)‖
  calc
    _ ≤ (3*L + Z / s.P)^2 := by gcongr
    _ ≤ 18*L^2 + 2*(Z / s.P)^2 := by nlinarith only [sq_nonneg (3*L - Z/s.P)]
    _ ≤ 18*L^2 + 8*(Z^2 / k) := by
      gcongr _ + ?_
      rw [div_pow, ← mul_div_assoc, ← mul_div_assoc,
        div_le_div_iff₀ (pow_pos s.P_pos _) s.k_pos]
      have hu : (k:ℝ) ≤ 4*(s.P:ℝ)^2 := by exact_mod_cast s.upper
      nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg Z)]
    _ ≤ _ := by rw [mul_add, mul_one]; gcongr; nlinarith

variable {s}

lemma Near.moment [Finite D] [Nonempty D] {z : X → ℂ} {n} (h : s.Near z n) :
    avg (fun d => ‖s.query (s.knot n) d‖^2) ≤ 18 * L^2 * mass k z := by
  apply (avg_mono (h.point s)).trans
  rw [avg_mul, avg_add, avg_const, avg_div, s.uniform (fun x => ‖z x‖^2)]
  exact le_rfl

variable [Finite X] [Finite D] [Nonempty D] {n : X → Z} {z : X → ℂ}

lemma shannon_floors_le (v : D → V) :
    shannon (fun d => floors (v d)) ≤ 7 + avg (fun d => ‖v d‖^2) := by
  have h (d) (i) : |((floors (v d) i):ℝ)| ≤ ‖v d‖ + 1 := by
    rw [← zcast_apply, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (norm_floors_le _)
  have h' (d) : ∑ i, |((floors (v d) i):ℝ)| ≤ 3 + ‖v d‖^2 := by
    rw [Fin.sum_univ_two]
    linarith [h d 0, h d 1, sq_nonneg (‖v d‖ - 1)]
  apply (shannon_ints _).trans
  have h'' := avg_mono h'
  rw [avg_add, avg_const] at h''
  rw [Fintype.card_fin]
  push_cast
  linarith

lemma Near.shannon_le (h : s.Near z n) :
    shannon (fun d => floors (s.T n d)) ≤ (7 + 18*L^4) * mass k z := by
  have h' (d) : ‖s.T n d‖^2 ≤ L^2 * ‖s.query (s.knot n) d‖^2 := by
    rw [← mul_pow]
    gcongr
    exact s.ell_bound.symm_bound _
  apply (shannon_floors_le _).trans
  rw [add_mul]
  apply add_le_add
  · exact le_mul_of_one_le_right (by norm_num) (mass_one_le z)
  apply (avg_mono h').trans
  rw [avg_mul]
  exact (mul_le_mul_of_nonneg_left h.moment (sq_nonneg L)).trans (by ring_nf; exact le_rfl)

variable {A : Type} {f : D → A}

lemma Good.T_le (g : s.Good n f) (h : s.Near z n) :
    given (s.T n) f ≤ (7 + 18*L^4) * mass k z := by
  refine (given_via _ _ ?_).trans ((given_le _ _).trans h.shannon_le)
  intro d e hd
  simp only [both_apply, Prod.mk.injEq] at hd
  exact eq_of_frac_of_floors (g.label hd.2) hd.1

lemma Good.query_le (g : s.Good n f) (h : s.Near z n) :
    given (s.query (s.knot n)) f ≤ (7 + 18*L^4) * mass k z := by
  have hd : Determines (s.T n) (s.query (s.knot n)) :=
    fun _ _ h => (ell s.τ).symm.injective h
  exact (hd.given_le _).trans (g.T_le h)


lemma Good.step_le (g : s.Good n f) (h : s.Near z n) :
    given s.step f ≤ (7 + 18*L^4) * mass k z := by
  refine (given_via _ _ ?_).trans (g.T_le h)
  exact (Determines.right.pair .left).trans g.step

lemma Good.given_step_le (g : s.Good n f) (h : s.Near z n) :
    given f s.step ≤ Real.log k + (7 + 18*L^4) * mass k z := by
  linarith [g.size, chain s.step f, chain f s.step, shannon_swap s.step f, g.step_le h]

end Scene

/-! ## Basic exit for bounded queries (non-theta) -/

section

variable {k : ℕ} {L : ℝ} {X : Type}



/-- The basic scene. At each knot use the statistic of residues mod P. -/
lemma exists_simple [Finite X] [Nonempty X]
    {τ : ℍ} (hτ : Bounded τ L) (hk : 1 ≤ k) (q : X → ℂ) (hq : ∀ x, ‖q x‖ ≤ L) :
    ∃ s : Scene k L X X, s.q = q ∧ s.step = (fun _ => 0) ∧
      ∀ n, ∃ (A : Type) (f : X → A), s.Good n f := by
  let P := k.sqrt
  have hp : 1 ≤ P := Nat.sqrt_pos.mpr hk
  let s : Scene k L X X := {
    τ := τ
    P := P
    var := id
    step := fun _ => 0
    start := fun x => (P:ℝ) • q x
    q := q
    ell_bound := hτ
    pos := hp
    lower := by rw [sq]; exact Nat.sqrt_le k
    upper := by
      calc
        k ≤ (P+1)*(P+1) := (Nat.lt_succ_sqrt k).le
        _ ≤ (2*P)*(2*P) := by gcongr <;> omega
        _ = _ := by ring
    uniform := fun _ => rfl
    start_le := fun x => by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg P), mul_comm]
      gcongr
      apply hq
    q_le := hq
  }
  refine ⟨s,rfl,rfl,fun n => ⟨Sq s.P, fun x => res s.P (n x), ?_⟩⟩
  have ht (x) : (s.P:ℝ) • s.T n x = zcast (n x) := by
    rw [Scene.T_mul]
    dsimp only [s, id]
    rw [map_smul]
    abel
  have : NeZero s.P := ⟨Nat.ne_of_gt s.pos⟩
  constructor
  · apply (shannon_le_bits _).trans
    apply le_add_of_nonneg_of_le (shannon_nonneg _)
    unfold bits
    apply Real.log_le_log (Info.card_pos _)
    rw [nat_card_sq]
    exact_mod_cast s.lower
  · intro x y h
    obtain ⟨w,hw⟩ := (res_real_eq ..).mp h
    apply frac_eq.mpr
    refine ⟨w,smul_right_injective _ s.P_pos.ne' ?_⟩
    dsimp only
    rw [smul_add, ht, ht]
    exact hw
  · exact fun _ _ _ => rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
