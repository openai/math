module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Perfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt


noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind

open BSDSpec.P8.VII Polynomial

@[expose] public section

open IsLocalRing

section

variable {K : Type} [NormedField K] [IsUltrametricDist K]

local notation "O" => LocalInt K

def inc : O →+* K := (localSubring K).subtype

theorem inc_inj : Function.Injective (⇑(inc (K := K))) := Subtype.val_injective

local notation "ρ" => residue O

lemma lift_square {u : K} {a : O} (h : u ^ 2 = inc a) :
    ∃ z : O, inc z = u ∧ z ^ 2 = a := by
  have : ‖u‖ ≤ 1 := by
    by_contra! hf
    have he : 1 < ‖inc a‖ := by rw [← h, norm_pow]; exact one_lt_pow₀ hf (by decide)
    exact he.not_ge a.property
  exact ⟨⟨_, this⟩, rfl, inc_inj (by rw [map_pow]; exact h)⟩

lemma lift (P : Cpt K) (h : ‖P.x‖ ≤ 1) :
    ∃ Q : Cpt O, Q.map inc = P := by
  let x : O := ⟨_, h⟩
  have : P.y ^ 2 = inc ((quintic O).eval x) := by
    rw [P.eqn, ← eval_map_apply, quintic_map]
    rfl
  obtain ⟨y, hy, e⟩ := lift_square this
  exact ⟨⟨x, y, e⟩, Cpt.ext rfl hy⟩

lemma lift_recip {x : K} (hx : 1 < ‖x‖) :
    x ≠ 0 ∧ ∃ t : O, inc t = x⁻¹ ∧ ρ t = 0 := by
  have : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
  exact ⟨norm_pos_iff.mp (zero_lt_one.trans hx), ⟨_, this.le⟩, rfl,
    LocalInt.residue_eq_zero.mpr this⟩

/-- A tail polynomial; used with e reducing to 1. -/
def five (a b d e : O) : K[X] :=
  X + C (inc a) * X ^ 2 + C (inc b) * X ^ 3 + C (inc d) * X ^ 4 + C (inc e) * X ^ 5

lemma five_integral {a b d e : O} (he : ρ e = 1) {x : K}
    (hx : (five a b d e).eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra! hf
  obtain ⟨hn, t, ht, ht'⟩ := lift_recip hf
  have : t ^ 4 + a * t ^ 3 + b * t ^ 2 + d * t + e = 0 := by
    apply inc_inj
    simp only [five, eval_add, eval_X, eval_C, eval_mul, eval_pow] at hx
    simp only [map_add, map_mul, map_pow, map_zero, ht]
    field_simp
    apply mul_left_cancel₀ hn
    linear_combination hx
  have := congrArg ρ this
  simp [ht', he] at this

def cubic (c : O) : K[X] := 1 + C (inc c) * X ^ 3

/-- Cubic through a point near infinity, with residual intersection
integral and reducing into the line y = 1. -/
lemma through (P : Cpt K) (hx : 1 < ‖P.x‖) :
    ∃ c a b d e : O, ρ c = 0 ∧ ρ e = 1 ∧ (cubic c).eval P.x = P.y ∧
      quintic K - cubic c ^ 2 =
        C (-P.x⁻¹) * (X - C P.x) * five a b d e := by
  obtain ⟨hn, t, ht, ht'⟩ := lift_recip hx
  have : (P.y * inc t ^ 3) ^ 2 = inc (t + t ^ 3 + t ^ 4 + t ^ 5 + t ^ 6) := by
    rw [mul_pow, P.eqn]
    simp [quintic, ht]
    field_simp
  obtain ⟨z, hz, f⟩ := lift_square this
  have z0 : ρ z = 0 := by simpa [ht'] using congrArg ρ f
  let c := z - t ^ 3
  let a := 1 + t
  let b := 1 - 2 * c + t * a
  let d := t * b
  let e := 1 + t * d
  refine ⟨c, a, b, d, e, by simp [c, z0, ht'], by simp [e, ht'], ?_, ?_⟩
  · simp [cubic, c, hz, ht]
    field_simp
    ring
  · have : C (-P.x⁻¹) * (X - C P.x) = 1 - C (inc t) * X := by
      rw [ht, mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ hn, map_neg, map_neg, map_one]
      ring
    rw [this]
    have f' := congrArg (fun u => C (inc u)) f
    simp only [quintic, cubic, five, a, b, c, d, e, map_add, map_sub, map_pow, map_mul,
      map_one, map_ofNat] at f' ⊢
    linear_combination -X ^ 6 * f'

end

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]

namespace Deep

local notation "K" => AlgebraicClosure F

scoped instance : NormedField K := spectralNorm.normedField F _
scoped instance : NormedAlgebra F K := spectralNorm.normedAlgebra F _
scoped instance : IsUltrametricDist K :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm («K» := F))

open scoped LocalIntAlgebra

local notation "O" => LocalInt K
local notation "ρ" => residue O
local notation "S" => LocalInt F
local notation "k" => LocalRes F
local notation "red" => mapRingHom (residue S)
local notation "i" => algebraMap F K

omit [CompleteSpace F] in
private lemma scale (V : F[X]) :
    ∃ (A : S[X]) (c : S), inc c ≠ 0 ∧ A.map inc = C (inc c) * V ∧
      (c = 1 ∨ (residue S) c = 0 ∧ red A ≠ 0) := by
  by_cases h : ∀ n₀, ‖V.coeff n₀‖ ≤ 1
  · have : V ∈ lifts inc :=
      (lifts_iff_coeff_lifts _).mpr fun n₀ => ⟨⟨_, h n₀⟩, rfl⟩
    obtain ⟨A, hA⟩ := this
    exact ⟨A, 1, by simp, by simpa using hA, .inl rfl⟩
  push Not at h
  obtain ⟨n₀, hi⟩ := h
  let s := insert n₀ V.support
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image s (fun n => ‖V.coeff n‖) ⟨n₀, by simp [s]⟩
  have h' : 1 < ‖V.coeff j‖ := lt_of_lt_of_le hi (hj _ (by simp [s]))
  have hc : ‖(V.coeff j)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h'
  let c : S := ⟨_, hc.le⟩
  have cj : inc c = (V.coeff j)⁻¹ := rfl
  have pos := zero_lt_one.trans h'
  have hn := norm_pos_iff.mp pos
  have : C (inc c) * V ∈ lifts inc := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨(C (inc c) * V).coeff n, ?_⟩, rfl⟩
    change ‖(C (inc c) * V).coeff n‖ ≤ 1
    rw [coeff_C_mul, cj, norm_mul, norm_inv, inv_mul_le_iff₀ pos, mul_one]
    by_cases he : V.coeff n = 0
    · simp [he]
    · exact hj n (by simp [s, he])
  obtain ⟨A, hA⟩ := this
  change A.map inc = _ at hA
  refine ⟨A, c, inv_ne_zero hn, hA, .inr ⟨?_, ?_⟩⟩
  · exact LocalInt.residue_eq_zero.mpr hc
  · intro hf
    change A.map (residue S) = 0 at hf
    have ht : A.coeff j = 1 := inc_inj (by
      rw [← coeff_map, hA, coeff_C_mul, cj, inv_mul_cancel₀ hn, map_one])
    have : (1 : k) = 0 := by
      rw [← map_one (residue S), ← ht, ← coeff_map, hf, coeff_zero]
    exact one_ne_zero this

lemma peel (x : O) :
    ∃ U : S[X], U.Monic ∧ 0 < U.natDegree ∧
      ∀ V : F[X], (V.map i).eval (inc x) = 0 → U.map inc ∣ V := by
  -- Minpoly integral as in [QuotClosed](../../../QuotClosed.lean).
  have hx : spectralNorm F K (inc x) ≤ 1 := x.property
  have ix : IsIntegral F (inc x) := Algebra.IsIntegral.isIntegral _
  have hm := minpoly.monic ix
  rw [spectralNorm, spectralValue_le_one_iff hm] at hx
  obtain ⟨U, hU, hd, hm'⟩ :=
    lifts_and_natDegree_eq_and_monic (f := inc) (p := minpoly F (inc x))
      ((lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hx n⟩, rfl⟩) hm
  refine ⟨U, hm', hd.symm ▸ minpoly.natDegree_pos ix, ?_⟩
  intro V hv
  rw [eval_map] at hv
  rw [hU]
  exact minpoly.dvd F (inc x) hv

variable {A : BSDSpec.Abelian.Points F} {G : Type} [AddCommGroup G]

/-- Mod out by all clean-reducing differences. -/
structure Test (p : ℕ) (j : Abel A) (q : A.pt i →+ G) : Prop where
  exact_p : Exact p S
  jac : j.IsJac
  clean (P : Cpt O) : Clean k (P.map ρ) →
    q (j.app i (P.map inc)) = q (j.app i (Cpt.seed K))

variable {j : Abel A} {q : A.pt (algebraMap F (AlgebraicClosure F)) →+ G}
variable {p : ℕ} [Fact p.Prime]

omit [IsUltrametricDist F] [CompleteSpace F] in
lemma mum_constant {U V : K[X]} (h : U ∣ quintic K - V ^ 2)
    (g : G) (hg : ∀ P : Cpt K, U.eval P.x = 0 → V.eval P.x = P.y →
      q (j.app i P) = g) :
    q (j.mum i U V) = U.natDegree • g := by
  classical
  unfold Abel.mum
  rw [map_multiset_sum, Multiset.map_map,
    ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.sum_replicate, ← Multiset.map_const]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  rw [Function.comp_apply, _root_.dite_eq_left (dvd_quintic_eval h (mem_roots'.mp hx).2)]
  exact hg _ (mem_roots'.mp hx).2 rfl

namespace Test

variable (t : Test p j q)
include t

lemma tail {a b d e c : O} (hc : ρ c = 0) (he : ρ e = 1)
    (h : five a b d e ∣ quintic K - cubic c ^ 2) :
    q (j.mum i (five a b d e) (cubic c)) =
      (five a b d e).natDegree • q (j.app i (Cpt.seed K)) := by
  apply mum_constant h
  intro P hx hy
  obtain ⟨P, rfl⟩ := lift P (five_integral he hx)
  have : 1 + c * P.x ^ 3 = P.y := inc_inj (by simpa [cubic] using hy)
  have char := t.exact_p.char
  exact t.clean P (clean_one k p _ (by simp [← this, hc]))

/-- The common class of clean-reducing points vanishes (killed by 2 and by 5). -/
lemma seed : q (j.app i (Cpt.seed K)) = 0 := by
  have two := t.clean (Cpt.seed O).flip
    (by rw [Cpt.map_flip, Cpt.map_seed]; exact clean_minus_seed k)
  rw [Cpt.map_flip, Cpt.map_seed, t.jac.vertical, map_neg] at two

  have e : five (1 : O) 1 0 1 = quintic K - cubic (0 : O) ^ 2 := by
    simp [five, cubic, quintic]
    ring
  have deg : (five (1 : O) 1 0 1).natDegree = 5 := by
    simp [five]
    compute_degree!
  have f := t.tail (map_zero _) (map_one _) (dvd_of_eq e)
  rw [deg, e, t.jac.graph, map_zero] at f
  set x := q (j.app i (Cpt.seed K))
  calc x = (5 : ℕ) • x + (-x - x) + (-x - x) := by abel
       _ = 0 := by rw [← f, two]; abel

lemma infinity (P : Cpt K) (hx : 1 < ‖P.x‖) : q (j.app i P) = 0 := by
  obtain ⟨c, a, b, d, e, hc, he, hy, f⟩ := through P hx
  have hn := quintic_sub_ne (cubic c)
  have hd : five a b d e ∣ quintic K - cubic c ^ 2 := by rw [f]; exact dvd_mul_left ..
  have := congrArg q (t.jac.graph i (cubic c))
  rw [f] at this hn
  rwa [j.mum_mul _ hn, j.mum_mul _ (mul_ne_zero_iff.mp hn).1, j.mum_C, zero_add,
    j.mum_linear _ P hy, map_add, t.tail hc he hd, t.seed, smul_zero, add_zero, map_zero] at this

lemma obstruction {U V : K[X]} (h : U ∣ quintic K - V ^ 2) (hn : q (j.mum i U V) ≠ 0) :
    ∃ P : Cpt O, U.eval (inc P.x) = 0 ∧ V.eval (inc P.x) = inc P.y ∧ ¬ Clean k (P.map ρ) := by
  by_contra! hf
  apply hn
  refine (mum_constant h 0 ?_).trans (smul_zero _)
  intro P hx hy
  rcases lt_or_ge 1 ‖P.x‖ with h' | h'
  · exact t.infinity P h'
  obtain ⟨P, rfl⟩ := lift P h'
  exact (t.clean P (hf P hx hy)).trans t.seed

end Test

local notation "σ" => mapRingHom (RingHom.comp (algebraMap F K) inc)
local notation "k'" => ResidueField O

omit [CompleteSpace F] in
lemma sigma_f : σ (quintic S) = quintic K := quintic_map _

lemma reduce_eval (U : S[X]) (x y : O)
    (hx : (σ U).eval (inc x) = inc y) :
    aeval (ρ x) (red U) = ρ y := by
  have hx' : (U.map (algebraMap S O)).eval x = y := by
    apply inc_inj
    rw [← eval_map_apply, map_map]
    exact hx
  have e : (algebraMap k k').comp (residue S) = (ρ).comp (algebraMap S O) := rfl
  rw [← eval_map_algebraMap, coe_mapRingHom, map_map, e, ← map_map, eval_map_apply, hx']

namespace Test

variable (t : Test p j q)
include t

/-- A nontrivial contribution from a low-degree packet on an integral
polynomial graph forces a singularity on both reduced graph and packet. -/
lemma jam {U B : S[X]} (h : U ∣ quintic S - B ^ 2)
    (hu : red U ≠ 0) (hd : p = 2 ∨ (red U).natDegree < p)
    (hn : q (j.mum i (σ U) (σ B)) ≠ 0) :
    ∃ P : Cpt k', Sing P ∧ aeval P.x (red U) = 0 ∧ aeval P.x (red B) = P.y := by
  have := t.exact_p.char
  obtain ⟨P, hx, hy, hP⟩ := t.obstruction (dvd_quintic_map h _) hn
  have hx' : aeval (ρ P.x) (red U) = 0 := by
    rw [reduce_eval U _ 0 (by rw [map_zero]; exact hx), map_zero]
  have hy' := reduce_eval B _ _ hy
  exact ⟨_, by_contradiction fun hs => hP (clean_graph k p _ hs _ _ hx' hy' hu hd), hx', hy'⟩

omit [Fact p.Prime] in
lemma residual {U W B : K[X]} (c : K) (hc : c ≠ 0)
    (e : U * W = C c * (quintic K - B ^ 2)) (hn : q (j.mum i U B) ≠ 0) :
    W ∣ quintic K - B ^ 2 ∧ q (j.mum i W B) ≠ 0 := by
  have g := (isUnit_iff_ne_zero.mpr hc).map C
  constructor
  · rw [← g.dvd_mul_left, ← e]; exact dvd_mul_left ..
  intro hf
  apply hn
  have ne := mul_ne_zero g.ne_zero (quintic_sub_ne B)
  have ne' : U * W ≠ 0 := by rwa [e]
  have s := congrArg (fun Z => q (j.mum i Z B)) e
  rwa [j.mum_mul _ ne', j.mum_mul _ ne, t.jac.graph, j.mum_C, map_add, hf,
    add_zero, add_zero, map_zero] at s

/-- The residual packet then contributes too, forcing a singularity
on the reduced graph with abscissa *away* from the original packet. -/
lemma twin {U B : S[X]} (h : U ∣ quintic S - B ^ 2)
    (hd : B.natDegree ≤ 2) (hp : p = 2 ∨ p = 2297)
    (hn : q (j.mum i (σ U) (σ B)) ≠ 0) :
    ∃ P : Cpt k', Sing P ∧ aeval P.x (red U) ≠ 0 ∧ aeval P.x (red B) = P.y := by
  obtain ⟨W, e⟩ := h
  have hw : W ∣ quintic S - B ^ 2 := by rw [e]; exact dvd_mul_left ..
  have hw' := (t.residual (W := σ W) 1 one_ne_zero (by
    rw [← map_mul, ← e, map_sub, map_pow, sigma_f, map_one, one_mul]) hn).2
  have hdvd : red W ∣ quintic k - (red B) ^ 2 := dvd_quintic_map hw _
  have hne := dvd_quintic_ne hdvd
  have hd' : p = 2 ∨ (red W).natDegree < p := by
    rcases hp with hp | hp
    · left; exact hp
    right
    refine lt_of_le_of_lt (natDegree_le_of_dvd hdvd (quintic_sub_ne _)) ?_
    refine lt_of_le_of_lt (natDegree_sub_le ..) ?_
    rw [quintic_natDegree, natDegree_pow]
    have : (red B).natDegree ≤ B.natDegree := natDegree_map_le
    omega
  obtain ⟨P, hP, hx, hy⟩ := t.jam hw hne hd' hw'
  exact ⟨P, hP, fun hu => thickness t.exact_p hP e.symm hu hx, hy⟩

/-- Moving the graph by U now gives a contradiction: the two graphs
would need to pass through the same singularity away from U. -/
lemma small {U B : S[X]} (h : U ∣ quintic S - B ^ 2)
    (hu : U.natDegree ≤ 2) (hb : B.natDegree ≤ 2) :
    q (j.mum i (σ U) (σ B)) = 0 := by
  by_contra hn
  have := t.exact_p.char
  have := charP_of_injective_algebraMap (algebraMap k k').injective p
  have hne : red U ≠ 0 := dvd_quintic_ne (dvd_quintic_map h _)
  have hd : p = 2 ∨ (red U).natDegree < p := by
    have : (red U).natDegree ≤ U.natDegree := natDegree_map_le
    have := (Fact.out (p := p.Prime)).two_le
    omega
  obtain ⟨P, hP, hx, -⟩ := t.jam h hne hd hn
  have hp := (hP.at_bad p).imp And.left And.left
  obtain ⟨Q, hQ, hq, y⟩ := t.twin h hb hp hn
  have h' : U ∣ quintic S - (B + U) ^ 2 := by
    rw [show _ - (B + U) ^ 2 = (quintic S - B ^ 2) - U * (2 * B + U) by ring]
    exact dvd_sub h (dvd_mul_right ..)
  have hn' : q (j.mum i (σ U) (σ (B + U))) ≠ 0 := by
    rwa [j.mum_congr i (show σ U ∣ σ (B + U) - σ B by simp)]
  obtain ⟨R, hR, hr, y'⟩ := t.twin h' (natDegree_add_le_of_degree_le hb hu) hp hn'
  obtain ⟨e, -⟩ := hP.twin hQ hR (fun h => hq (by rwa [h])) (fun h => hr (by rwa [h]))
  have d : Q.y = R.y := by
    have d := Q.eqn
    rw [e, ← R.eqn] at d
    rw [← sub_eq_zero, ← sq_eq_zero_iff]
    linear_combination d + (R.y - Q.y) * hR.2
  rw [map_add, map_add, ← e, y, d, add_eq_left] at y'
  exact hq y'

lemma integral_small (U : S[X]) (hu : U.Monic) (hu' : U.natDegree ≤ 2)
    (V : F[X]) (hv : V.degree < U.degree) (h : U.map inc ∣ quintic F - V ^ 2) :
    q (j.mum i ((U.map inc).map i) (V.map i)) = 0 := by
  obtain ⟨B, c, hc, a, ha⟩ := scale V
  have bd : B.degree < U.degree := by
    rwa [← degree_map_eq_of_injective inc_inj B, a, degree_C_mul hc]
  rcases ha with rfl | ⟨c0, a0⟩
  · rw [map_one, map_one, one_mul] at a
    subst V
    have : U ∣ quintic S - B ^ 2 := by
      rwa [← map_dvd_map inc inc_inj hu, Polynomial.map_sub, quintic_map, Polynomial.map_pow]
    rw [map_map, map_map]
    exact t.small this hu' ((natDegree_le_natDegree bd.le).trans hu')
  by_contra hf
  -- Nonintegral graph: clearing denominators kills the leading
  -- terms in the reduction of its intersection polynomial. This
  -- leaves no residual integral point (W reduces to a unit).
  let Y := C (c ^ 2) * quintic S - B ^ 2
  have e : Y.map inc = C (inc c ^ 2) * (quintic F - V ^ 2) := by
    simp [Y, a, mul_pow, mul_sub]
  have : U ∣ Y := by
    rw [← map_dvd_map inc inc_inj hu, e]
    exact dvd_mul_of_dvd_right h _
  obtain ⟨W, hw⟩ := this
  have e' : ((U.map inc).map i) * σ W = C (i (inc c ^ 2)) * (quintic K - (V.map i) ^ 2) := by
    rw [hw] at e
    have := congrArg (Polynomial.map i) e
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_C, Polynomial.map_sub,
      quintic_map, Polynomial.map_pow] at this
    rwa [coe_mapRingHom, ← map_map]
  obtain ⟨hW, hW'⟩ := t.residual _ ((_root_.map_ne_zero _).mpr (pow_ne_zero _ hc)) e' hf
  obtain ⟨P, hx, -⟩ := t.obstruction hW hW'
  have ew : -(red B ^ 2) = red U * red W := by simpa [Y, c0] using congrArg red hw
  have eqd := congrArg natDegree ew
  have en : red U * red W ≠ 0 := by rw [← ew]; simpa using a0
  have hn := mul_ne_zero_iff.mp en
  have ud : (red U).natDegree = U.natDegree := hu.natDegree_map _
  rw [natDegree_neg, natDegree_pow, natDegree_mul hn.1 hn.2, ud] at eqd
  have ad : (red B).natDegree < U.natDegree :=
    natDegree_lt_natDegree a0 (lt_of_le_of_lt degree_map_le bd)
  have wd : (red W).natDegree = 0 := by omega
  have unit : IsUnit (red W) := by
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hn.2, wd, Nat.cast_zero]
  apply (unit.map (aeval (ρ P.x))).ne_zero
  rw [reduce_eval W _ 0 (by rw [hx, map_zero]), map_zero]

lemma integral (U : S[X]) (hu : U.Monic) (hu' : U.natDegree ≤ 2)
    (V : F[X]) (h : U.map inc ∣ quintic F - V ^ 2) :
    q (j.mum i ((U.map inc).map i) (V.map i)) = 0 := by
  let W := V %ₘ U.map inc
  have hv : U.map inc ∣ V - W :=
    ⟨_, sub_eq_iff_eq_add'.mpr (modByMonic_add_div ..).symm⟩
  have hW : U.map inc ∣ quintic F - W ^ 2 := by
    rw [show _ - W ^ 2 = (quintic F - V ^ 2) + (V - W) * (V + W) by ring]
    exact dvd_add h (dvd_mul_of_dvd_left hv _)
  have e : (U.map inc).map i ∣ V.map i - W.map i := by
    rw [← Polynomial.map_sub]
    exact (map_dvd_map' i).mpr hv
  rw [j.mum_congr _ e]
  refine t.integral_small U hu hu' W ?_ hW
  rw [← degree_map_eq_of_injective inc_inj U]
  exact degree_modByMonic_lt _ (hu.map _)

/-- Pass to integral monic factors: for every would-be obstruction
we can peel off the minimal polynomial of an integral x-coordinate. -/
lemma any_packet (U V : F[X]) (h : U ∣ quintic F - V ^ 2) (hd : U.natDegree ≤ 2) :
    q (j.mum i (U.map i) (V.map i)) = 0 := by
  induction hn : U.natDegree using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_contra hf
    obtain ⟨P, hx, -⟩ := t.obstruction (dvd_quintic_map h i) hf
    obtain ⟨Z, hS, hs, hv⟩ := peel P.x
    obtain ⟨T, rfl⟩ := hv U hx
    have hz := mul_ne_zero_iff.mp (dvd_quintic_ne h)
    rw [natDegree_mul hz.1 hz.2, hS.natDegree_map] at hd hn
    have h1 := t.integral Z hS (by omega) V ((dvd_mul_right ..).trans h)
    have h2 := ih T.natDegree (by omega) T ((dvd_mul_left ..).trans h) (by omega) rfl
    have hz' := dvd_quintic_ne (dvd_quintic_map h i)
    rw [Polynomial.map_mul] at hz'
    apply hf
    rw [Polynomial.map_mul, j.mum_mul _ hz', map_add, h1, h2, add_zero]

end Test

/-- After passing to the algebraic closure, all original rational
points are generated by differences with clean reduction. -/
theorem move [CharZero F] {A : Common.GS F} {j : Abel A.spec} (hp : Exact p S) (hj : j.IsJac)
    (H : AddSubgroup (A.pt i))
    (h : ∀ P : Cpt O, Clean k (P.map ρ) →
      j.app i (P.map inc) - j.app i (Cpt.seed K) ∈ H)
    (x : A.pt (.id F)) :
    A.map i rfl x ∈ H := by
  have t : Test p j (QuotientAddGroup.mk' H) := by
    refine ⟨hp, hj, ?_⟩
    intro P hP
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (h P hP)
  obtain ⟨d, rfl⟩ := (hj.rep_canonical _).surjective x
  rw [Abel.map_rep, ← QuotientAddGroup.eq_zero_iff]
  exact t.any_packet _ _ d.dvd d.udeg

end Deep

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind
