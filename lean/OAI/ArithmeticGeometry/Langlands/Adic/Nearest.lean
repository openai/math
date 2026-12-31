module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.BallMap
public import OAI.ArithmeticGeometry.Langlands.Depth
import OAI.ArithmeticGeometry.Langlands.PadicAlg
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Nearest Galois lemma

We compare an approximate map of the unit ball of Cp to itself with a Galois
automorphism. The main estimate has loss one plus log degree on each algebraic
element, simultaneously. Here proved modulo the
monogenic input, an elementary consequence of local field theory.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

open Polynomial

variable {p : ℕ} [Fact p.Prime]
local notation "O" => unitBall (Cp p)
local notation "Z" => unitBall ℚ_[p]

lemma norm_galois (g : Gp p) (x : Cp p) : ‖g • x‖ = ‖x‖ := by
  simpa using (isometry_smul (Cp p) g).dist_eq x 0

def ballGalois (g : Gp p) : O →+* O :=
  unitBall.map (MulSemiringAction.toRingHom _ _ g) (fun _ => (norm_galois _ _).le)

@[simp] lemma val_ballGalois (g : Gp p) (x : O) : (ballGalois g x).val = g • x.val := rfl

def over (f : Polynomial Z) : Polynomial O := f.map (algebraMap Z O)

/-- Input: power basis with split separable relation having controlled derivative. -/
class Monogenic : Prop where
  exists_basis {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (Cp p))
    [FiniteDimensional ℚ_[p] L] :
    ∃ (a : unitBall (Cp p)) (_ : a.val ∈ L) (f : Polynomial (unitBall ℚ_[p])),
      (over f).eval a = 0 ∧
      (∀ x : unitBall (Cp p), x.val ∈ L → ∃ h, (over h).eval a = x) ∧
      (∀ n : ℕ, Module.finrank ℚ_[p] L ≤ p ^ n →
        Shallow p ((derivative (over f)).eval a) (1 + n)) ∧
      ∃ s : Multiset (unitBall (Cp p)), s.Nodup ∧
        (∀ b ∈ s, ∃ g, ballGalois g a = b) ∧
        over f = (s.map (fun b => X - C b)).prod

lemma ball_deep_zero (x : O) : Deep p x 0 := deep_zero_iff.mpr x.2

lemma cp_depth : Depth p (p : Cp p) 1 := by
  rw [Depth, PadicAlg.norm_p, pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]

lemma ball_depth : Depth p (p : O) 1 := cp_depth

variable (p)

/-- Ideal of the given depth or deeper. -/
def notch (D : ℝ) : Ideal O where
  carrier := {x | Deep p x D}
  zero_mem' := deep_zero
  add_mem' := Deep.add
  smul_mem' a _ hx := (ball_deep_zero a).mul_of_zero_left hx

abbrev Cut (D : ℝ) := O ⧸ notch p D

def cut (D : ℝ) : O →+* Cut p D := Ideal.Quotient.mk _

variable {p} {D : ℝ}

lemma cut_eq {x y : O} : cut p D x = cut p D y ↔ Deep p (x - y) D :=
  Ideal.Quotient.eq

lemma cut_eq_zero {x : O} : cut p D x = 0 ↔ Deep p x D :=
  Ideal.Quotient.eq_zero_iff_mem

lemma cut_surjective : Function.Surjective (cut p D) := Ideal.Quotient.mk_surjective

lemma cut_pow_zero {n : ℕ} (hn : D ≤ n) : (p : Cut p D) ^ n = 0 := by
  rw [← map_natCast (cut p D), ← map_pow, cut_eq_zero]
  exact (ball_depth.deep.pow n).mono (by simpa)

private lemma on_Z (r r' : Z →+* Cut p D) : r = r' := by
  obtain ⟨n, hn⟩ := exists_nat_gt D
  apply RingHom.ext
  intro x
  have a (f : Z →+* Cut p D) : f x = PadicInt.appr x n := by
    have h : (p : Z)^n ∣ x - PadicInt.appr x n :=
      Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
    simpa only [map_pow, map_natCast, map_sub, cut_pow_zero hn.le, zero_dvd_iff,
      sub_eq_zero] using map_dvd f h
  exact (a r).trans (a r').symm

private lemma eval_galois (f : Polynomial Z) (g : Gp p) (x : O) :
    (over f).eval (ballGalois g x) = ballGalois g ((over f).eval x) := by
  have c : (ballGalois g).comp (algebraMap Z O) = algebraMap Z O :=
    RingHom.ext fun a => Subtype.ext (Cp.smul_algebraMap_base ..)
  rw [← eval_map_apply, over, map_map, c]

private lemma eval_cut (f : Polynomial Z) (r r' : O →+* Cut p D)
    {x x' : O} (h : r x = r' x') :
    r ((over f).eval x) = r' ((over f).eval x') := by
  rw [← eval_map_apply, ← eval_map_apply, h, over, map_map, map_map]
  rw [on_Z (r.comp _) (r'.comp _)]

private lemma mixed_bound (x y : O) {s : Multiset O} (hn : s.Nodup)
    (hy : ∀ z ∈ s, ‖y - z‖ ≤ ‖x - z‖)
    (A B : Polynomial O) (hv : ∀ z ∈ s, A.eval z * B.eval z = 0) :
    ‖A.eval x * B.eval y‖ ≤ ‖(s.map (fun b => X - C b)).prod.eval x‖ := by
  induction s using Multiset.induction_on generalizing A B with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, eval_one, norm_one]
    exact unitBall.norm_le_one _
  | cons b s ih =>
    obtain ⟨hb, hs⟩ := Multiset.nodup_cons.mp hn
    specialize ih hs (fun z hz => hy z (Multiset.mem_cons_of_mem hz))
    have hn' (z : O) (h : z ∈ s) : z - b ≠ 0 :=
      sub_ne_zero.mpr (by rintro rfl; exact hb h)
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
      norm_mul (x - b)]
    rcases mul_eq_zero.mp (hv b (Multiset.mem_cons_self ..)) with h|h
    · obtain ⟨P, rfl⟩ := dvd_iff_isRoot.mpr h
      rw [eval_mul, eval_sub, eval_X, eval_C, mul_assoc, norm_mul]
      apply mul_le_mul_of_nonneg_left (ih _ _ ?_) (norm_nonneg _)
      intro z hz
      specialize hv z (Multiset.mem_cons_of_mem hz)
      rw [eval_mul, eval_sub, eval_X, eval_C, mul_assoc] at hv
      exact (mul_eq_zero.mp hv).resolve_left (hn' z hz)
    · obtain ⟨P, rfl⟩ := dvd_iff_isRoot.mpr h
      rw [eval_mul, eval_sub, eval_X, eval_C, mul_left_comm, norm_mul]
      refine mul_le_mul (hy b (Multiset.mem_cons_self ..)) (ih _ _ ?_)
        (norm_nonneg _) (norm_nonneg _)
      intro z hz
      specialize hv z (Multiset.mem_cons_of_mem hz)
      rw [eval_mul, eval_sub, eval_X, eval_C, mul_left_comm] at hv
      exact (mul_eq_zero.mp hv).resolve_left (hn' z hz)

private lemma ball_cont (a : O) : Continuous (fun g => ballGalois g a) :=
  continuous_induced_rng.mpr (continuous_id'.smul (continuous_const (y := a.val)))

private lemma exists_nearest (x a : O) :
    ∃ g, ∀ i, ‖ballGalois g a - ballGalois i a‖ ≤ ‖x - ballGalois i a‖ := by
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (((ball_cont a).sub (continuous_const (y := x))).norm.continuousOn)
  refine ⟨g, fun i => ?_⟩
  have h : ‖ballGalois g a - x‖ ≤ ‖x - ballGalois i a‖ :=
    (hg (Set.mem_univ i)).trans (norm_sub_rev ..).le
  rw [← sub_add_sub_cancel (ballGalois g a) x]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h le_rfl)

/-- Contact conclusion tested against one weighted algebraic element. -/
def Contact (g : Gp p) (D : ℝ) (b y : O) (q : Polynomial Z) : Prop :=
  Deep p ((y - ballGalois g b) * (derivative (over q)).eval b) D

private lemma nearest_finite [Monogenic] (r : O →+* Cut p D)
    (L : IntermediateField ℚ_[p] (Cp p)) [FiniteDimensional ℚ_[p] L] :
    ∃ g, ∀ b y : O, b.val ∈ L → cut p D y = r b → ∀ q, (over q).eval b = 0 →
      Contact g D b y q := by
  obtain ⟨a, -, f, hf, he, -, s, hn, hs, hs'⟩ := Monogenic.exists_basis L
  obtain ⟨x, hx⟩ := cut_surjective (r a)
  have hfx : Deep p ((over f).eval x) D := cut_eq_zero.mp (by
    rw [eval_cut _ _ _ hx, hf, map_zero])
  obtain ⟨g, hg⟩ := exists_nearest x a
  refine ⟨g, fun b y hb hy q hq => ?_⟩
  obtain ⟨h, hh⟩ := he b hb
  let z := ballGalois g b
  obtain ⟨Q, hQ⟩ : X - C z ∣ over q := dvd_iff_isRoot.mpr (by
    rw [IsRoot.def, eval_galois, hq, map_zero])
  let A := over h - C z
  let B := Q.comp (over h)
  have hv : ∀ c ∈ s, A.eval c * B.eval c = 0 := by
    intro c hc
    obtain ⟨i, rfl⟩ := hs c hc
    unfold A B
    have hv' : (over q).eval (ballGalois i b) = 0 := by rw [eval_galois, hq, map_zero]
    rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hv'
    rwa [eval_sub, eval_C, eval_comp, eval_galois, hh]
  let d := (derivative (over q)).eval b
  have hd : ballGalois g d = Q.eval z := by
    unfold d
    have de : derivative (over q) = over (derivative q) := derivative_map ..
    rw [de, ← eval_galois, ← de, hQ, derivative_mul]
    change eval z _ = _
    simp
  have h1 := mixed_bound x (ballGalois g a) hn
    (by intro c hc; obtain ⟨i, rfl⟩ := hs c hc; exact hg i) A B hv
  have h2 : Deep p (((over h).eval x - z) * d) D := by
    unfold A B at h1
    have nd : ‖ballGalois g d‖ = ‖d‖ := norm_galois g _
    rw [← hs', eval_sub, eval_C, eval_comp, eval_galois, hh, ← hd, norm_mul,
      nd, ← norm_mul] at h1
    exact hfx.of_norm_le h1
  have h3 : Deep p (y - (over h).eval x) D := cut_eq.mp (by
    rw [hy, eval_cut _ _ _ hx, hh])
  change Deep p ((y - z) * d) D
  simpa only [← add_mul, sub_add_sub_cancel] using (h3.mul_of_zero (ball_deep_zero d)).add h2

def Nearest (r : O →+* Cut p D) (g : Gp p) : Prop :=
  ∀ b y : O, IsIntegral ℚ_[p] b.val → cut p D y = r b →
    ∀ q, (over q).eval b = 0 → Contact g D b y q

theorem nearest [Monogenic] (r : O →+* Cut p D) : ∃ g, Nearest r g := by
  let T := {t : O × O × Polynomial Z //
    IsIntegral ℚ_[p] t.1.val ∧ cut p D t.2.1 = r t.1 ∧ (over t.2.2).eval t.1 = 0}
  let S (t : T) := {g | Contact g D t.1.1 t.1.2.1 t.1.2.2}
  suffices h : (Set.univ ∩ ⋂ t, S t).Nonempty by
    obtain ⟨g, -, hg⟩ := h
    exact ⟨g, fun b y hb hy q hq => Set.mem_iInter.mp hg ⟨⟨b, y, q⟩, hb, hy, hq⟩⟩
  refine isCompact_univ.inter_iInter_nonempty S
    (fun t => isClosed_le
      (((continuous_const.sub (ball_cont t.val.1)).mul continuous_const).norm) continuous_const) ?_
  intro s
  let U := Set.range (fun t : s => t.val.val.1.val)
  have : Finite U := Set.finite_coe_iff.mpr (Set.finite_range _)
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] U) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨t, rfl⟩; exact t.val.2.1)
  obtain ⟨g, hg⟩ := nearest_finite r (IntermediateField.adjoin ℚ_[p] U)
  exact ⟨g, trivial, Set.mem_iInter₂.mpr fun t ht =>
    hg _ _ (IntermediateField.subset_adjoin _ U ⟨⟨t, ht⟩, rfl⟩) t.2.2.1 _ t.2.2.2⟩

open IntermediateField

variable {r : unitBall (Cp p) →+* Cut p D} {g : Gp p} {b y : unitBall (Cp p)}

lemma Nearest.small [Monogenic] (hg : Nearest r g)
    (hb : IsIntegral ℚ_[p] b.val) {n : ℕ}
    (hd : (minpoly ℚ_[p] b.val).natDegree ≤ p ^ n)
    (hy : cut p D y = r b) :
    Deep p (y - ballGalois g b) (D - 1 - n) := by
  let L := ℚ_[p]⟮b.val⟯
  have : FiniteDimensional ℚ_[p] L := adjoin.finiteDimensional hb
  obtain ⟨a, ha, f, hf, he, hd', -⟩ := Monogenic.exists_basis L
  obtain ⟨x, hx⟩ := cut_surjective (r a)
  have hai : IsIntegral ℚ_[p] a.val := (Algebra.IsIntegral.isIntegral
    (R := ℚ_[p]) (⟨_, ha⟩ : L)).map L.val
  have hc := hg a x hai hx f hf
  unfold Contact at hc
  rw [sub_sub]
  have h1 := hc.cancel_right (hd' n ((adjoin.finrank hb).trans_le hd))
  obtain ⟨h, hh⟩ := he b (mem_adjoin_simple_self ℚ_[p] _)
  have h2 : Deep p (y - (over h).eval x) D := cut_eq.mp (by
    rw [hy, eval_cut _ _ _ hx, hh])
  refine (h2.mono (sub_le_self D (by positivity))).trans ?_
  rw [← hh, ← eval_galois]
  exact cut_eq.mp (eval_cut _ _ _ (cut_eq.mpr h1))

lemma Nearest.residue (hg : Nearest r g) {n : ℕ} (hn : 0 < n)
    (hb : b ^ p ^ n = b)
    (hy : cut p D y = r b) :
    Deep p (y - ballGalois g b) D := by
  have hn' : 1 < p ^ n := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
  have hbi : IsIntegral ℚ_[p] b.val := by
    refine ⟨X ^ p ^ n - X, monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X]; exact_mod_cast hn'
    · change aeval b.val _ = 0
      rw [map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
      exact congrArg Subtype.val hb
  have hc := hg b y hbi hy (X ^ p ^ n - X) (by simp [over, hb])
  have hz : Shallow p ((p : O)^n * b ^ (p ^ n - 1) - 1) 0 := by
    apply Shallow.symm
    exact shallow_one.sub ((ball_depth.deep.pow n).mul_of_zero (ball_deep_zero _))
      (by positivity)
  unfold Contact over at hc
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, derivative_sub, derivative_X_pow,
    derivative_X, eval_sub, eval_mul, eval_C, Nat.cast_pow, eval_pow, eval_X, eval_one] at hc
  simpa using hc.cancel_right hz

end OAI.ArithmeticGeometry.Langlands.Adic
