module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination


namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PressureLaw.Scatter.CubeProof

/-!
## The orthogonal pair certificate

Degree-seven relations in x, y, z. Mod cubic multiples of four quartics
(the contracted Newton numerators at orthogonal planes), all moments vanish.
A tiny certificate: first kill the three-variable moments, then two, then one.
-/

section

section

variable {A : Type*} [AddCommGroup A]

structure Relations (L : ℕ → ℕ → ℕ → A) : Prop where
  even (a b c : ℕ) (_ : a + b + c = 3) :
    6 • L (a + 4) b c + 117 • L (a + 2) (b + 2) c - 153 • L (a + 2) b (c + 2) +
    6 • L a (b + 4) c - 153 • L a (b + 2) (c + 2) + 51 • L a b (c + 4) = 0
  yz (a b c : ℕ) (_ : a + b + c = 3) :
    270 • L (a + 2) (b + 1) (c + 1) + 60 • L a (b + 3) (c + 1) - 150 • L a (b + 1) (c + 3) = 0
  xz (a b c : ℕ) (_ : a + b + c = 3) :
    60 • L (a + 3) b (c + 1) + 270 • L (a + 1) (b + 2) (c + 1) - 150 • L (a + 1) b (c + 3) = 0
  xy (a b c : ℕ) (_ : a + b + c = 3) :
    360 • L (a + 1) (b + 1) (c + 2) - 60 • L (a + 3) (b + 1) c - 60 • L (a + 1) (b + 3) c = 0

lemma pair (F : ℕ → ℕ → Prop)
    (h : ∀ a b, a + b = 1 → F (a + 5) (b + 1) ∧ F (a + 3) (b + 3) ∧ F (a + 1) (b + 5))
    (a b : ℕ) (hd : a + b = 5) : F (a + 1) (b + 1) := by
  rcases show 4 ≤ a ∨ (2 ≤ a ∧ 2 ≤ b) ∨ 4 ≤ b by omega with ha | ⟨ha, hb⟩ | hb
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    exact (h a b (by omega)).1
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    exact (h a b (by omega)).2.1
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    exact (h a b (by omega)).2.2

namespace Relations

variable [IsAddTorsionFree A] {L : ℕ → ℕ → ℕ → A} (h : Relations L)
include h

-- xyz times a square: three independent relations
lemma three (a b c : ℕ) (hd : a + b + c = 4) :
    L (a + 1) (b + 1) (c + 1) = 0 := by
  have key (i j k : ℕ) (d : i + j + k = 2) :
      L (i + 3) (j + 1) (k + 1) = 0 ∧ L (i + 1) (j + 3)
        (k + 1) = 0 ∧ L (i + 1) (j + 1) (k + 3) = 0 := by
    have := h.xy i j (k + 1) (by omega)
    have := h.yz (i + 1) j k (by omega)
    have := h.xz i (j + 1) k (by omega)
    grind only
  rcases show 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c by omega with ha | hb | hc
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
    exact (key a b c (by omega)).1
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    exact (key a b c (by omega)).2.1
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
    exact (key a b c (by omega)).2.2

-- xy moments reduce to x⁴, x²y², y⁴ times xy times x or y;
-- three relations: even once, xy twice.
lemma twoXY : ∀ a b, a + b = 5 → L (a + 1) (b + 1) 0 = 0 := by
  refine pair (fun i j => L i j 0 = 0) ?_
  intro a b d
  have := h.even (a + 1) (b + 1) 0 (by omega)
  have := h.xy (a + 2) b 0 (by omega)
  have := h.xy a (b + 2) 0 (by omega)
  have := h.three (a + 2) b 1 (by omega)
  have := h.three a (b + 2) 1 (by omega)
  have := h.three a b 3 (by omega)
  grind only

lemma twoXZ : ∀ a c, a + c = 5 → L (a + 1) 0 (c + 1) = 0 := by
  refine pair (fun i k => L i 0 k = 0) ?_
  intro a c d
  have := h.even (a + 1) 0 (c + 1) (by omega)
  have := h.xz (a + 2) 0 c (by omega)
  have := h.xz a 0 (c + 2) (by omega)
  have := h.three (a + 2) 1 c (by omega)
  have := h.three a 1 (c + 2) (by omega)
  have := h.three a 3 c (by omega)
  grind only

omit [IsAddTorsionFree A] in
lemma flip : Relations (fun b a c => L a b c) := by
  constructor <;> intro b a c d <;> have d' : a + b + c = 3 := by omega
  · have := h.even a b c d'; grind only
  · have := h.xz a b c d'; grind only
  · have := h.yz a b c d'; grind only
  · have := h.xy a b c d'; grind only

lemma pureX : L 7 0 0 = 0 := by
  have := h.even 3 0 0 rfl
  have := h.twoXY 4 1 rfl
  have := h.twoXY 2 3 rfl
  have := h.twoXZ 4 1 rfl
  have := h.twoXZ 2 3 rfl
  have := h.three 2 1 1 rfl
  grind only

lemma pureZ : L 0 0 7 = 0 := by
  have := h.even 0 0 3 rfl
  have := h.twoXZ 1 4 rfl
  have := h.twoXZ 3 2 rfl
  have := h.flip.twoXZ 1 4 rfl
  have := h.flip.twoXZ 3 2 rfl
  have := h.three 1 1 2 rfl
  grind only

lemma all (a b c) (hd : a + b + c = 7) : L a b c = 0 := by
  cases a <;> cases b <;> cases c
  · omega
  · rename_i c
    obtain rfl : c = 6 := by omega
    exact h.pureZ
  · rename_i b
    obtain rfl : b = 6 := by omega
    exact h.flip.pureX
  · rename_i b c
    exact h.flip.twoXZ b c (by omega)
  · rename_i a
    obtain rfl : a = 6 := by omega
    exact h.pureX
  · exact h.twoXZ _ _ (by omega)
  · exact h.twoXY _ _ (by omega)
  · exact h.three _ _ _ (by omega)

end Relations
end

variable {R : Type*} [CommRing R] {S : Subring R} {x y z : R}

open Submodule
open scoped Pointwise

/-- Two station planes whose unit normals have dot product t.
The quartic numerator in adapted coordinates x, y, z,
multiplied by (1−t²)². Mode coefficients (a, b) and (c, d).
See the plane computation. -/
@[expose] public def quartic (x y z t a b c d : R) : R :=
  let h := 1 - t^2
  let ρ := x^2 + 2 * t * x * y + y^2 + h * z^2
  let α := a * x + b * z
  let β := b * x - a * z
  let μ := c * y + d * z
  let ν := d * y - c * z
  105 * h^2 * (x * α + z * β) * (y * μ + z * ν) -
    60 * ρ * h * (β * ν - t * α * μ) +
    6 * ρ^2 * ((1 + t^2) * a * c - 2 * t * b * d)

lemma powers {m : R} {n : ℕ} (h : m ∈ ({x, y, z} : Set R)^n) :
    ∃ a b c : ℕ, a + b + c = n ∧ m = x^a * y^b * z^c := by
  induction n generalizing m with
  | zero => exact ⟨0, 0, 0, rfl, by simpa using h⟩
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨m, hm, v, hv, rfl⟩ := Set.mem_mul.mp h
    obtain ⟨a, b, c, rfl, rfl⟩ := ih hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨a + 1, b, c, by omega, by ring⟩
    · exact ⟨a, b + 1, c, by omega, by ring⟩
    · exact ⟨a, b, c + 1, rfl, by ring⟩

public lemma grade_mul {p q : ℕ} {L : Submodule S R} {u v : R}
    (hu : u ∈ L^p) (hv : v ∈ L^q) : u * v ∈ L^(p + q) := by
  rw [pow_add]
  exact mul_mem_mul hu hv

lemma torsionFree {B : Type*} [CommRing B] (f : ℚ →+* B)
    (A : Type*) [AddCommGroup A] [Module B A] : IsAddTorsionFree A where
  nsmul_right_injective n hn _ _ h := by
    have u : IsUnit (n : B) := by
      simpa only [map_natCast] using
        (show IsUnit (n : ℚ) from isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map f
    exact u.smul_left_cancel.mp (by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact h)

lemma orthogonal (f : ℚ →+* S) (N : Submodule S R)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      ∀ m ∈ (span S {x, y, z})^3, m * quartic x y z 0 a b c d ∈ N) :
    (span S {x, y, z})^7 ≤ N := by
  have hx : x ∈ span S {x, y, z} := subset_span (by simp)
  have hy : y ∈ span S {x, y, z} := subset_span (by simp)
  have hz : z ∈ span S {x, y, z} := subset_span (by simp)
  have hw (a b c : ℕ) (d : a + b + c = 3) : x^a * y^b * z^c ∈ (span S {x, y, z})^3 :=
    d ▸ grade_mul (grade_mul (pow_mem_pow _ hx _) (pow_mem_pow _ hy _)) (pow_mem_pow _ hz _)
  have r : Relations (fun a b c => N.mkQ (x^a * y^b * z^c)) := by
    constructor <;> intro a b c d <;>
      simp only [← map_nsmul, ← map_add, ← map_sub, LinearMap.mem_ker.symm, ker_mkQ]
    · convert h _ S.one_mem _ S.zero_mem _ S.one_mem _ S.zero_mem _ (hw a b c d) using 1
      unfold quartic; simp only [nsmul_eq_mul]; ring
    · convert h _ S.one_mem _ S.zero_mem _ S.zero_mem _ S.one_mem _ (hw a b c d) using 1
      unfold quartic; simp only [nsmul_eq_mul]; ring
    · convert h _ S.zero_mem _ S.one_mem _ S.one_mem _ S.zero_mem _ (hw a b c d) using 1
      unfold quartic; simp only [nsmul_eq_mul]; ring
    · convert h _ S.zero_mem _ S.one_mem _ S.zero_mem _ S.one_mem _ (hw a b c d) using 1
      unfold quartic; simp only [nsmul_eq_mul]; ring
  let := torsionFree f (R ⧸ N)
  rw [span_pow, span_le]
  intro m hm
  obtain ⟨a, b, c, d, rfl⟩ := powers hm
  exact (Quotient.mk_eq_zero N).mp (r.all a b c d)

/-! ### Deform over a parameter subring -/

/-- Homogeneous pieces congruent mod t times that same homogeneous piece. -/
def Same (L : Submodule S R) (t : R) (d : ℕ) (u v : R) : Prop :=
  u ∈ L^d ∧ v ∈ L^d ∧ ∃ r ∈ L^d, v - u = t * r

namespace Same

variable {L : Submodule S R} {t u v u' v' : R} {d e : ℕ}

lemma refl (h : u ∈ L^d) : Same L t d u u :=
  ⟨h, h, 0, zero_mem _, by ring⟩

lemma coeff (h : u ∈ S) : Same L t 0 u u := by
  apply refl
  rw [pow_zero]
  exact algebraMap_mem (⟨u, h⟩ : S)

lemma linear (h : u ∈ L) : Same L t 1 u u := .refl (by rwa [pow_one])

lemma param (h : t ∈ S) : Same L t 0 t 0 :=
  ⟨(coeff h (L := L) (t := t)).1, zero_mem _, -1,
    (coeff (S.neg_mem S.one_mem) (t := t)).1, by ring⟩

lemma add (h : Same L t d u v) (h' : Same L t d u' v') :
    Same L t d (u + u') (v + v') := by
  obtain ⟨r, hr, er⟩ := h.2.2
  obtain ⟨s, hs, es⟩ := h'.2.2
  exact ⟨add_mem h.1 h'.1, add_mem h.2.1 h'.2.1, r + s, add_mem hr hs,
    by rw [mul_add, ← er, ← es]; ring⟩

lemma sub (h : Same L t d u v) (h' : Same L t d u' v') :
    Same L t d (u - u') (v - v') := by
  obtain ⟨r, hr, er⟩ := h.2.2
  obtain ⟨s, hs, es⟩ := h'.2.2
  exact ⟨sub_mem h.1 h'.1, sub_mem h.2.1 h'.2.1, r - s, sub_mem hr hs,
    by rw [mul_sub, ← er, ← es]; ring⟩

lemma mul (h : Same L t d u v) (h' : Same L t e u' v') :
    Same L t (d + e) (u * u') (v * v') := by
  obtain ⟨r, hr, er⟩ := h.2.2
  obtain ⟨s, hs, es⟩ := h'.2.2
  rw [sub_eq_iff_eq_add] at er es
  exact ⟨grade_mul h.1 h'.1, grade_mul h.2.1 h'.2.1, r * u' + v * s,
    add_mem (grade_mul hr h'.1) (grade_mul h.2.1 hs), by rw [er, es]; ring⟩

lemma square (h : Same L t d u v) : Same L t (d + d) (u^2) (v^2) := by
  rw [sq, sq]
  exact h.mul h

lemma quartic_same (ht : t ∈ S) (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
    {a b c d : R} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    Same L t 4 (quartic x y z t a b c d) (quartic x y z 0 a b c d) := by
  have X := linear hx (t := t)
  have Y := linear hy (t := t)
  have Z := linear hz (t := t)
  have T := param ht (L := L)
  have A := coeff ha (L := L) (t := t)
  have B := coeff hb (L := L) (t := t)
  have C := coeff hc (L := L) (t := t)
  have D := coeff hd (L := L) (t := t)
  have one := coeff S.one_mem (L := L) (t := t)
  have two := coeff (ofNat_mem S 2) (L := L) (t := t)
  have h := one.sub T.square
  have ρ := ((X.square.add (((two.mul T).mul X).mul Y)).add Y.square).add (h.mul Z.square)
  have α := (A.mul X).add (B.mul Z)
  have β := (B.mul X).sub (A.mul Z)
  have μ := (C.mul Y).add (D.mul Z)
  have ν := (D.mul Y).sub (C.mul Z)
  have k := (((coeff (ofNat_mem S 105)).mul h.square).mul
    ((X.mul α).add (Z.mul β))).mul ((Y.mul μ).add (Z.mul ν))
  have l := (((coeff (ofNat_mem S 60)).mul ρ).mul h).mul
    ((β.mul ν).sub ((T.mul α).mul μ))
  have m := ((coeff (ofNat_mem S 6)).mul ρ.square).mul
    ((((one.add T.square).mul A).mul C).sub (((two.mul T).mul B).mul D))
  exact (k.sub l).add m

end Same

/-- The orthogonal certificate deforms: the fourth-degree numerators
times cubics still cover degree seven up to a factor 1 mod t.
Important to apply this over just the parameter ring ℚ[t]. -/
lemma deform (f : ℚ →+* S) (N : Submodule S R) (t : S)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      ∀ m ∈ (span S {x, y, z})^3, m * quartic x y z t a b c d ∈ N) :
    ∃ p : S, t ∣ p - 1 ∧ ∀ m ∈ (span S {x, y, z})^7, (p : R) * m ∈ N := by
  let L := span S {x, y, z}
  have hx : x ∈ L := subset_span (by simp)
  have hy : y ∈ L := subset_span (by simp)
  have hz : z ∈ L := subset_span (by simp)
  have finite : L.FG := fg_span (by simp)
  have cover : L^7 ≤ N ⊔ Ideal.span {t} • (L^7) := by
    refine orthogonal f _ fun a ha b hb c hc d hd m hm => ?_
    obtain ⟨r, hr, er⟩ := ((Same.refl hm).mul
      (Same.quartic_same t.2 hx hy hz ha hb hc hd)).2.2
    rw [sub_eq_iff_eq_add.mp er]
    exact add_mem (mem_sup_right (smul_mem_smul (Ideal.subset_span (by simp) (a := t)) hr))
      (mem_sup_left (h a ha b hb c hc d hd m hm))
  obtain ⟨p, hp, kill⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (finite.pow 7) le_rfl cover
  exact ⟨p, Ideal.mem_span_singleton.mp hp,
    fun m hm => kill (smul_mem_pointwise_smul m p _ hm)⟩

end

/-!
## Generic angles

Scalar degree-seven generation in adapted coordinates after saturating
at a field point of the coefficient ring. Only need an angle whose cosine
avoids countably many levels at that point.
-/

section

open Submodule
open scoped Pointwise

/-! ### Saturate at a field point -/

universe u

section

variable {B : Type u} [CommRing B] {A : Type*} [AddCommGroup A] [Module B A]
  {K : Type*} [Field K]

@[expose] public def Saturated (χ : B →+* K) (N : Submodule B A) : Prop :=
  ∀ (s : B), χ s ≠ 0 → ∀ {x}, s • x ∈ N → x ∈ N

def thicken (χ : B →+* K) (N : Submodule B A) : Submodule B A where
  carrier := {x | ∃ s : B, χ s ≠ 0 ∧ s • x ∈ N}
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, by rw [map_mul]; exact mul_ne_zero hs ht, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm s t x]
    exact add_mem (N.smul_mem t hx) (N.smul_mem s hy)
  zero_mem' := ⟨1, by simp, by simp⟩
  smul_mem' := by
    rintro a x ⟨s, hs, hx⟩
    exact ⟨s, hs, by rw [smul_comm]; exact N.smul_mem a hx⟩

lemma saturated_thicken (χ : B →+* K) (N : Submodule B A) :
    Saturated χ (thicken χ N) := by
  rintro s hs x ⟨t, ht, hx⟩
  exact ⟨t * s, by rw [map_mul]; exact mul_ne_zero ht hs, by rwa [mul_smul]⟩

/-- To put an element in a submodule it suffices to do so
after saturating at every field point. -/
public lemma of_saturated {N : Submodule B A} {x : A}
    (h : ∀ (F : Type u) [Field F] (χ : B →+* F) (M : Submodule B A),
       Saturated χ M → N ≤ M → x ∈ M) : x ∈ N := by
  by_contra hn
  let I : Ideal B := N.comap (LinearMap.toSpanSingleton B A x)
  have ho : I ≠ ⊤ := by
    intro he
    have h1 : 1 ∈ I := by rw [he]; trivial
    exact hn (by simpa using (show (1 : B) • x ∈ N from h1))
  obtain ⟨J, _, le⟩ := Ideal.exists_le_maximal I ho
  let := Ideal.Quotient.field J
  obtain ⟨s, hs, hx⟩ := h _ (Ideal.Quotient.mk J) _ (saturated_thicken _ N)
    (fun y hy => ⟨1, by simp, by rwa [one_smul]⟩)
  exact hs (Ideal.Quotient.eq_zero_iff_mem.mpr (le hx))

end

variable {R : Type*} [CommRing R] {S : Subring R} {K : Type*} [Field K]

/-- Test membership up to a fixed multiplier. -/
@[expose] public def test (N : Submodule S R) (b : R) : Submodule S R :=
  N.comap (LinearMap.mulRight S b)

public lemma mem_test {N : Submodule S R} {v b : R} :
    v ∈ test N b ↔ v * b ∈ N := .rfl

public lemma Saturated.test {χ : S →+* K} {N : Submodule S R}
    (h : Saturated χ N) (b : R) : Saturated χ (test N b) := by
  intro s hs x hx
  refine h s hs (x := x * b) ?_
  rw [← smul_mul_assoc]
  exact hx

public lemma stage_le {U V : Submodule S R} (h : U ≤ V) (n : ℕ) :
    U^n ≤ V^n := pow_le_pow_left' h n

public lemma Saturated.change {χ : S →+* K} {N U V : Submodule S R} {n : ℕ}
    (h : Saturated χ N) {s : S} (hs : χ s ≠ 0) (e : U ≤ CubeProof.test V s) (g : V^n ≤ N) :
    U^n ≤ N := by
  have le : s • U ≤ V := by
    rintro _ ⟨x, hx, rfl⟩
    change (s : R) * x ∈ V
    rw [mul_comm]
    exact e hx
  have hp : s^n • (U^n) ≤ N := by
    rw [← smul_pow]
    exact (pow_le_pow_left' le n).trans g
  intro x hx
  exact h (s^n) (by rw [map_pow]; exact pow_ne_zero _ hs)
    (hp (smul_mem_pointwise_smul x (s^n) _ hx))

/-! ### Choose angles -/

open Polynomial

section

@[expose] public def weight (s : ℝ) := (Real.sqrt (1 + s^2))⁻¹

public lemma weight_pos (s : ℝ) : 0 < weight s := by
  unfold weight
  positivity

public lemma weight_eq (s : ℝ) : weight s ^ 2 * (1 + s^2) = 1 := by
  rw [weight, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- Residual cosine avoids the roots of every polynomial 1+X*q(X). -/
@[expose] public def Good (f : ℚ →+* K) (t : K) : Prop :=
  ∀ q : ℚ[X], 1 + t * eval₂ f t q ≠ 0

public lemma Good.ne {f : ℚ →+* K} {χ : R →+* K} {t} (h : Good f (χ t)) :
    χ (1 - t^2) ≠ 0 := by
  rw [map_sub, map_one, map_pow]
  simpa [sub_eq_add_neg, sq] using h (-X)

lemma good_zero (f : ℚ →+* K) : Good f 0 := by intro; simp

lemma bad_countable (f : ℚ →+* K) : {t | ¬ Good f t}.Countable := by
  let : Countable ℚ[X] :=
    (AddMonoidAlgebra.coeff_injective.comp toFinsupp_injective).countable
  let P (q : ℚ[X]) := 1 + X * q.map f
  have hp q : P q ≠ 0 := by
    intro e
    simpa [P] using congrArg (eval (0 : K)) e
  refine (Set.countable_iUnion fun q => (finite_setOfPred_isRoot (hp q)).countable).mono ?_
  rintro t (h : ¬ Good f t)
  obtain ⟨q, hq⟩ := not_forall.mp h
  refine Set.mem_iUnion.mpr ⟨q, ?_⟩
  change eval t (P q) = 0
  simpa [P, eval₂_eq_eval_map] using hq

lemma level (j : ℝ →+* K) (a b z : K) (hz : z ≠ 0) :
    {s | j (weight s) * (a + j s * b) = z}.Countable := by
  let P := C (a^2 - z^2) + C (2 * a * b) * X + C (b^2 - z^2) * X^2
  have hp : P ≠ 0 := by
    intro e
    have h (n : ℕ) : P.coeff n = 0 := by rw [e]; simp
    simp only [P, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at h
    have h₀ : a^2 = z^2 := sub_eq_zero.mp (by simpa using h 0)
    have h₁ : 2 * a * b = 0 := by simpa using h 1
    have h₂ : b^2 = z^2 := sub_eq_zero.mp
      (by simpa using h 2)
    have ha : a ≠ 0 := fun ha => pow_ne_zero 2 hz (by rw [← h₀, ha]; simp)
    have hb : b ≠ 0 := fun hb => pow_ne_zero 2 hz (by rw [← h₂, hb]; simp)
    have ht : (2 : K) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using j.injective.ne (show (2 : ℝ) ≠ 0 by norm_num)
    exact mul_ne_zero (mul_ne_zero ht ha) hb h₁
  refine ((finite_setOfPred_isRoot hp).countable.preimage j.injective).mono ?_
  rintro s (h : _ = z)
  change eval (j s) P = 0
  simp only [P, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have w := congrArg j (weight_eq s)
  simp only [map_mul, map_pow, map_add, map_one] at w
  rw [← h]
  linear_combination - (a + j s * b)^2 * w

public lemma slopes (f : ℚ →+* K) (j : ℝ →+* K) (a b : K) :
    ∃ s : Fin 3 → ℝ, Function.Injective s ∧
      ∀ i, Good f (j (weight (s i)) * (a + j (s i) * b)) := by
  let val s := j (weight s) * (a + j s * b)
  let T := {s | Good f (val s)}
  have c : Tᶜ.Countable := by
    have c' := (bad_countable f).biUnion (fun z hz => level j a b z
      (fun e => hz (by rw [e]; exact good_zero f)))
    exact c'.mono (fun s hs => Set.mem_iUnion₂.mpr ⟨val s, hs, rfl⟩)
  have h : T.Infinite := by
    intro h
    exact Set.not_countable_univ (Set.union_compl_self T ▸ h.countable.union c)
  let g := h.natEmbedding T
  exact ⟨_, Subtype.val_injective.comp (g.injective.comp Fin.val_injective), fun i => (g i).2⟩

end

/-! ### Deform over the image of ℚ[X] -/

def shrink {T : Subring R} (h : T ≤ S) (M : Submodule S R) : Submodule T R where
  carrier := M
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' t _ hm := M.smul_mem ⟨t, h t.2⟩ hm

lemma shrink_span_pow {T : Subring R} (h : T ≤ S) (s : Set R) (n : ℕ) :
    (span T s)^n ≤ shrink h ((span S s)^n) := by
  rw [span_pow, span_pow, span_le]
  exact subset_span

/-- Orthogonal generation persists at good residual angles.
Crucial: apply deformation first over the subring generated by the
cosine, then extend scalars, so only invert rational polynomials in t. -/
public lemma generic (f : ℚ →+* S) {χ : S →+* K} {N : Submodule S R}
    (hs : Saturated χ N) {x y z : R} {t : S} (ht : Good (χ.comp f) (χ t))
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      ∀ m ∈ (span S {x, y, z})^3, m * quartic x y z t a b c d ∈ N) :
    (span S {x, y, z})^7 ≤ N := by
  let E := eval₂RingHom f t
  let G := S.subtype.comp E
  let T := G.range
  have le : T ≤ S := by
    rintro _ ⟨q, rfl⟩
    exact (E q).2
  let u : T := ⟨t, X, congrArg Subtype.val (eval₂_X ..)⟩
  obtain ⟨p, ⟨r, e⟩, hp⟩ := deform (G.rangeRestrict.comp C) (shrink le N) u
    (x := x) (y := y) (z := z)
    (fun a ha b hb c hc d hd m hm => h a (le ha) b (le hb) c (le hc) d (le hd) m
      (shrink_span_pow le _ _ hm))
  let i := Subring.inclusion le
  have ne : χ (i p) ≠ 0 := by
    obtain ⟨q, hq⟩ := r.2
    have hr : i r = E q := Subtype.ext hq.symm
    have hu : i u = t := rfl
    rw [sub_eq_iff_eq_add.mp e, add_comm, map_add,
      map_one, map_mul, hr, hu, map_add, map_one, map_mul]
    change 1 + χ t * χ (eval₂ f t q) ≠ 0
    rw [hom_eval₂]
    exact ht q
  rw [span_pow, span_le]
  intro m hm
  exact hs (i p) ne (hp m (by rw [span_pow]; exact subset_span hm))

end

/-!
## Two uses of Vandermonde

Extend station access by binary form interpolation; polarize the chord powers.
-/

section

open Submodule
open scoped Pointwise

variable {R : Type*} [CommRing R] {S : Subring R}

public lemma times_mem (N : Submodule S R) {x y : R}
    (hx : x ∈ S) (hy : y ∈ N) : x * y ∈ N :=
  N.smul_mem ⟨x, hx⟩ hy

public lemma cancel (j : ℝ →+* S) {N : Submodule S R}
    {r : ℝ} (hr : r ≠ 0) {x : R} (h : (j r : R) * x ∈ N) : x ∈ N := by
  have hm := N.smul_mem (j r⁻¹) (show j r • x ∈ N from h)
  rwa [← mul_smul, ← map_mul, inv_mul_cancel₀ hr, map_one, one_smul] at hm

lemma coefficients (j : ℝ →+* S) {N : Submodule S R}
    {n : ℕ} {s : Fin n → ℝ} (hs : Function.Injective s)
    (c : Fin n → R) (h : ∀ i, ∑ k, (j (s i) : R)^k.val * c k ∈ N)
    (a : Fin n) : c a ∈ N := by
  let M := Matrix.vandermonde s
  have inv : M⁻¹ * M = 1 :=
    M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hs))
  let J := S.subtype.comp j
  have hi i : ∑ k, J (M i k) * c k ∈ N := by
    simp only [M, Matrix.vandermonde_apply, map_pow]; exact h i
  have ht : ∑ i, J (M⁻¹ a i) * ∑ k, J (M i k) * c k ∈ N :=
    sum_mem fun i _ => times_mem N (j _).2 (hi i)
  simp only [Finset.mul_sum] at ht
  rw [Finset.sum_comm] at ht
  simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, ← Matrix.mul_apply, inv] at ht
  simpa [Matrix.one_apply] using ht

lemma injective_points (n : ℕ) : Function.Injective (fun i : Fin n => (i.val : ℝ)) :=
  Nat.cast_injective.comp Fin.val_injective

/-! ### Binary forms -/

/-- Homogeneous of degree n. -/
@[expose] public def Binary (n : ℕ) (F : R → R → R) : Prop :=
  ∃ c : Fin (n + 1) → R, ∀ a b, F a b = ∑ i, a^(n - i.val) * b^i.val * c i

namespace Binary

variable {n m : ℕ} {F G : R → R → R}

public lemma extend (hf : Binary n F) (j : ℝ →+* S) {N : Submodule S R}
    {s : Fin (n + 1) → ℝ} (hs : Function.Injective s)
    (h : ∀ i, F 1 (j (s i)) ∈ N)
    {a b : R} (ha : a ∈ S) (hb : b ∈ S) : F a b ∈ N := by
  obtain ⟨c, hc⟩ := hf
  simp only [hc, one_pow, one_mul] at h ⊢
  exact sum_mem fun i _ =>
    times_mem N (S.mul_mem (S.pow_mem ha _) (S.pow_mem hb _)) (coefficients j hs c h i)

public lemma fill (hf : Binary n F) (j : ℝ →+* S) {N : Submodule S R}
    (hn : n ≤ 4) (h : ∀ i : Fin 5, F 1 i.val ∈ N)
    {a b : R} (ha : a ∈ S) (hb : b ∈ S) : F a b ∈ N := by
  refine hf.extend j (injective_points _) (fun i => ?_) ha hb
  rw [map_natCast]
  exact h ⟨i, by omega⟩

lemma single (i k : ℕ) (h : i + k = n) (r : R) :
    Binary n (fun a b => a^i * b^k * r) := by
  let s : Fin (n + 1) := ⟨k, by omega⟩
  refine ⟨fun j => if s = j then r else 0, fun a b => ?_⟩
  simp [s, show n - k = i by omega]

public lemma linear (x y : R) (h : ∀ a b, F a b = a * x + b * y) :
    Binary 1 F := by
  refine ⟨![x, y], fun a b => ?_⟩
  simp [h, Fin.sum_univ_two]

public lemma quad (x y z : R) (h : ∀ a b, F a b = a^2 * x + (a * b) * y + b^2 * z) :
    Binary 2 F := by
  refine ⟨![x, y, z], fun a b => ?_⟩
  simp [h, Fin.sum_univ_three]

lemma sum {ι : Type*} [Fintype ι] {f : ι → R → R → R}
    (h : ∀ i, Binary n (f i)) : Binary n (fun a b => ∑ i, f i a b) := by
  choose c hc using h
  refine ⟨fun k => ∑ i, c i k, fun a b => ?_⟩
  simp only [hc, Finset.mul_sum]
  rw [Finset.sum_comm]

public lemma mul (hf : Binary n F) (hg : Binary m G) :
    Binary (n + m) (fun a b => F a b * G a b) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  simp_rw [hc, hd, Finset.sum_mul, Finset.mul_sum]
  refine sum fun i => sum fun k => ?_
  convert single (n - i.val + (m - k.val)) (i.val + k.val)
    (show _ = n + m by omega) (c i * d k) using 1
  funext a b; ring

end Binary

/-! ### Polarization -/

lemma polar_step (j : ℝ →+* S) {N : Submodule S R} {x y : R} {n : ℕ}
    (h : ∀ r : ℝ, ((j r : R) * y + x)^(n + 1) ∈ N) : x^n * y ∈ N := by
  let c (i : Fin (n + 2)) := y^i.val * x^(n + 1 - i.val) * (n + 1).choose i.val
  have hc (r : ℝ) : ∑ i, (j r : R)^i.val * c i ∈ N := by
    have hr := h r
    rw [add_pow, ← Fin.sum_univ_eq_sum_range] at hr
    simpa only [mul_pow, mul_assoc, c] using hr
  have hv := coefficients j (injective_points _) c (fun _ => hc _) ⟨1, by omega⟩
  apply cancel j (Nat.cast_ne_zero (n := n + 1) |>.mpr (by omega))
  simp only [c, pow_one, Nat.add_sub_cancel, Nat.choose_one_right] at hv
  rw [map_natCast, mul_comm, mul_comm _ y]
  exact hv

/-- n-th powers of actual axes suffice to access the whole degree-n span. -/
public lemma polar (j : ℝ →+* S) {s : Set R} (hne : s.Nonempty)
    (closed : ∀ r : ℝ, ∀ y ∈ s, ∀ x ∈ s, (j r : R) * y + x ∈ s)
    {N : Submodule S R} {n : ℕ} (h : ∀ x ∈ s, x^n ∈ N) : (span S s)^n ≤ N := by
  rw [span_pow, span_le]
  induction n generalizing N with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    simpa using h x hx
  | succ n ih =>
    rw [pow_succ]
    intro z hz
    obtain ⟨a, ha, y, hy, rfl⟩ := Set.mem_mul.mp hz
    refine mem_test.mp (ih (fun x hx => ?_) ha)
    exact polar_step j (fun r => h _ (closed r y hy x hx))

end

end PressureFeedback.PressureLaw.Scatter.CubeProof

end

end OAI.MathematicalPhysics.NavierStokes
