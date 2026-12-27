module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Approx
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Farey edges and finiteness

Connectivity and determination of symbols by edges. We also prove
connectivity of the Farey graph restricted to any subset meeting
every edge (for the color argument below).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open OnePoint ModularGroup
open scoped MatrixGroups

namespace BSD.Modular.Auto

lemma GQ.int_S : int S = rot := rfl

lemma GQ.int_T : int T = upper 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T]

local notation "oz" => (↑(0 : ℚ) : OnePoint ℚ)

/-- Farey adjacency. -/
def Farey (a b : OnePoint ℚ) : Prop :=
  ∃ γ, GQ.int γ • (∞ : OnePoint ℚ) = a ∧ GQ.int γ • oz = b

namespace Farey

variable {a b : OnePoint ℚ}
attribute [local simp] GQ.int_S

lemma basic (γ) : Farey (GQ.int γ • (∞ : OnePoint ℚ)) (GQ.int γ • oz) :=
  ⟨γ, rfl, rfl⟩

lemma symm (h : Farey a b) : Farey b a := by
  rcases h with ⟨γ, rfl, rfl⟩
  exact ⟨γ * S, by simp [mul_smul], by simp [mul_smul]⟩

lemma smul (h : Farey a b) (γ) : Farey (GQ.int γ • a) (GQ.int γ • b) := by
  rcases h with ⟨δ, rfl, rfl⟩
  simpa [mul_smul] using basic (γ * δ)

lemma zero_one : Farey oz (↑(1 : ℚ)) := by
  simpa [GQ.int_T, mul_smul, GQ.smul_infty, GQ.smul_coe, GL2.cuspOf]
    using basic (S * T⁻¹)

private lemma const_flag (P : SL(2, ℤ) → Prop)
    (hS : ∀ γ, P (γ*S) ↔ P γ) (hT : ∀ γ, P (γ*T) ↔ P γ)
    (α β) : P α ↔ P β := by
  suffices ∀ δ γ, P (γ*δ) ↔ P γ by simpa using this (β⁻¹*α) β
  intro δ
  have hd : δ ∈ Subgroup.closure {S,T} := by rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hd using Subgroup.closure_induction with
  | mem γ h =>
    rcases h with rfl | h
    · exact hS
    · rw [Set.mem_singleton_iff.mp h]; exact hT
  | one => simp
  | mul _ _ _ _ ih ih' => intro γ; rw [← mul_assoc, ih', ih]
  | inv g _ ih => intro γ; simpa using (ih (γ*g⁻¹)).symm

/-- Connectivity after deletion of an independent set of cusps. -/
lemma connected_on (B P : OnePoint ℚ → Prop)
    (hit : ∀ {x y}, Farey x y → B x ∨ B y)
    (step : ∀ {x y}, Farey x y → B x → B y → P x → P y)
    (ha : B a) (hb : B b) (h : P a) : P b := by
  let Q (x y : OnePoint ℚ) := (B x ∧ P x) ∨ (B y ∧ P y)
  have triangle {x y z} (e : Farey x y) (f : Farey x z) (s : Farey y z) :
      Q x y → Q x z := by
    rintro (h | ⟨hy,h⟩)
    · exact .inl h
    rcases hit f with hx | hz
    · exact .inl ⟨hx, step e.symm hy hx h⟩
    · exact .inr ⟨hz, step s hy hz h⟩
  let A (γ) := Q (GQ.int γ • (∞ : OnePoint ℚ)) (GQ.int γ • oz)
  have hS (γ) : A (γ*S) ↔ A γ := by simp [A, Q, mul_smul, or_comm]
  have hT (γ) : A (γ*T) ↔ A γ := by
    have h₁ : GQ.int T • (∞ : OnePoint ℚ) = ∞ := by simp [GQ.int_T]
    have h₂ : GQ.int T • oz = (↑(1 : ℚ) : OnePoint ℚ) := by
      simp [GQ.int_T, GQ.smul_zero]
    have f := basic (γ*T)
    simp only [A, map_mul, mul_smul, h₁, h₂] at f ⊢
    exact ⟨triangle f (basic γ) (zero_one.symm.smul γ),
      triangle (basic γ) f (zero_one.smul γ)⟩
  obtain ⟨α, rfl⟩ := GQ.exists_int a
  obtain ⟨β, rfl⟩ := GQ.exists_int b
  rcases (const_flag A hS hT α β).mp (.inl ⟨ha, h⟩) with h | h
  · exact h.2
  · exact step (basic β).symm h.1 hb h.2

lemma connected (P : OnePoint ℚ → Prop) (ha : P a)
    (step : ∀ {x y}, Farey x y → P x → P y) (b : OnePoint ℚ) : P b :=
  connected_on (fun _ => True) P (fun _ => .inl trivial)
    (fun e _ _ => step e) trivial trivial ha

end Farey

/-! ## Finite coordinates -/

namespace Level

/-- Number of compact cosets. -/
@[no_expose] def count (K : Level) : ℕ := (Reps.exists_fin K.compact ⊤).choose

/-- A list of maximal-compact coset representatives. -/
@[no_expose] def test (K : Level) : Fin K.count → Khat :=
  (Reps.exists_fin K.compact ⊤).choose_spec.choose

lemma test_reps (K : Level) : Reps K.compact ⊤ K.test :=
  (Reps.exists_fin K.compact ⊤).choose_spec.choose_spec

lemma count_eq (K : Level) : K.count = K.compact.index := by
  simpa using K.test_reps.card_eq

end Level

variable {p : Nat.Primes} {K : Level}

namespace Raw

variable {A : Type*} [AddCommGroup A]

/-- Evaluation on a finite set of Farey edges at level K. -/
def tests (K : Level) : Raw A →+ (Fin K.count → A) where
  toFun x i := x (includeG (K.test i)) ∞ oz
  map_zero' := rfl
  map_add' _ _ := rfl

lemma tests_apply (x : Raw A) (i) :
    tests K x i = x (includeG (K.test i)) ∞ oz := rfl

lemma int_shift (x : Raw A) (γ : SL(2, ℤ)) (k : Khat) (a b) :
    x (includeG (Khat.int γ * k)) (GQ.int γ • a) (GQ.int γ • b) =
      x (includeG k) a b := by
  rw [map_mul, ← rat_int, covariant]

lemma edge_induction (x : Raw A) (P : A → Prop) (zero : P 0)
    (add : ∀ {y z}, P y → P z → P (y+z))
    (edge : ∀ k, P (x (includeG k) ∞ oz)) (g : G) (a b) : P (x g a b) := by
  obtain ⟨r, k, rfl⟩ := g.exists_rat_integral
  rw [covariance]
  refine Farey.connected (fun c => P (x (includeG k) (r⁻¹ • a) c))
    (a := r⁻¹ • a) (by simpa) ?_ _
  intro b c h ih
  rw [← cocycle _ _ _ b]
  refine add ih ?_
  obtain ⟨γ, rfl, rfl⟩ := h
  rw [← mul_inv_cancel_left (Khat.int γ) k, int_shift]
  apply edge

lemma tests_induction {x : Raw A} (hx : Fixed K x) (P : A → Prop) (zero : P 0)
    (add : ∀ {y z}, P y → P z → P (y+z))
    (tests : ∀ i, P (tests K x i)) (g : G) (a b) : P (x g a b) := by
  refine edge_induction x P zero add (fun k => ?_) g a b
  obtain ⟨i, l, hl, rfl⟩ := K.test_reps.factor (Subgroup.mem_top k)
  rw [map_mul, shift hx _ hl]
  exact tests i

lemma edge_ext {x y : Raw A}
    (h : ∀ k, x (includeG k) ∞ oz = y (includeG k) ∞ oz) : x = y :=
  sub_eq_zero.mp (ext (edge_induction (x-y) (· = 0) rfl
    (fun hx hy => by rw [hx,hy,add_zero]) (fun k => by simp [h])))

lemma tests_ext {x y : Raw A} (hx : Fixed K x) (hy : Fixed K y)
    (h : tests K x = tests K y) : x = y := by
  have hs : Fixed K (x-y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg
  exact sub_eq_zero.mp (ext (tests_induction hs (· = 0) rfl
    (fun hx hy => by rw [hx,hy,add_zero]) (fun i => by simp [h])))

lemma finite_fixed [Finite A] (K : Level) :
    Set.Finite {x : Raw A | Fixed K x} :=
  Set.Finite.of_finite_image (f := tests K) (Set.toFinite _) (fun _ hx _ hy => tests_ext hx hy)

lemma finite_fixed_killed (p : Nat.Primes) (K : Level) (n : ℕ) :
    Set.Finite {x : Raw (PMod p) | Fixed K x ∧ ((p : ℕ)^n) • x = 0} := by
  refine Set.Finite.of_finite_image (f := tests K) ?_
    (fun _ hx _ hy => tests_ext hx.1 hy.1)
  refine (Set.Finite.pi' (fun _ => PMod.finite_killed n)).subset ?_
  rintro _ ⟨x, ⟨_, hx⟩, rfl⟩ i
  exact congrArg (fun y => tests K y i) hx

lemma primary (x : Raw (PMod p)) : ∃ n : ℕ, ((p : ℕ)^n) • x = 0 := by
  obtain ⟨K,hx⟩ := x.smooth
  choose n hn using fun i => (tests K x i).exists_killed
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
  refine ⟨m, tests_ext (hx.smul _) .zero (funext fun i => ?_)⟩
  change ((p : ℕ)^m) • (tests K x i) = 0
  obtain ⟨d, hd⟩ := pow_dvd_pow (p : ℕ) (show n i ≤ m from hm ⟨i,rfl⟩)
  rw [hd, mul_comm, mul_smul, hn, smul_zero]

lemma exists_finite_values (x : Raw A) :
    ∃ s : Set A, s.Finite ∧ ∀ g a b, x g a b ∈ AddSubgroup.closure s := by
  obtain ⟨K,hx⟩ := x.smooth
  exact ⟨_, Set.finite_range (tests K x), tests_induction hx
    (fun v => v ∈ AddSubgroup.closure (Set.range (tests K x)))
    (zero_mem _) (fun hy hz => add_mem hy hz)
    (fun i => AddSubgroup.subset_closure ⟨i,rfl⟩)⟩

variable {B : Type*} [AddCommGroup B]

lemma fixed_map (f : A →+ B) {x : Raw A} (hx : Fixed K x) : Fixed K (map f x) := by
  intro g hg
  rw [← map_translate, hx g hg]

lemma map_injective {f : A →+ B} (hf : Function.Injective f) :
    Function.Injective (map f) :=
  fun _ _ h => ext fun _ _ _ => hf (Raw.ext_iff.mp h _ _ _)

lemma fixed_map_iff {f : A →+ B} (hf : Function.Injective f) (x : Raw A) :
    Fixed K (map f x) ↔ Fixed K x :=
  forall_congr' fun g => forall_congr' fun _ => by
    rw [← map_translate, (map_injective hf).eq_iff]

lemma exists_map {f : A →+ B} (hf : Function.Injective f) (x : Raw B)
    (h : ∀ g a b, x g a b ∈ f.range) :
    ∃ y, map f y = x := by
  choose y hy using h
  refine ⟨⟨y, ?_, ?_, ?_⟩, ext hy⟩
  · intro g a b c
    exact hf (by rw [map_add, hy, hy, hy, cocycle])
  · intro r g a b
    exact hf (by rw [hy, hy, covariant])
  · obtain ⟨K, hx⟩ := x.smooth
    exact ⟨K, fun _ hk _ _ _ => hf (by rw [hy, hy, shift hx _ hk])⟩

lemma exists_map_tests {f : A →+ B} (hf : Function.Injective f)
    {x : Raw B} (hx : Fixed K x) (h : ∀ i, tests K x i ∈ f.range) :
    ∃ y, Fixed K y ∧ map f y = x := by
  obtain ⟨y,rfl⟩ := exists_map hf x
    (tests_induction hx (· ∈ f.range) (zero_mem _) (fun hy hz => add_mem hy hz) h)
  exact ⟨y, (fixed_map_iff hf y).mp hx, rfl⟩

lemma exists_map_ι (x : Raw (PMod p)) (n : ℕ) (h : ((p : ℕ)^n) • x = 0) :
    ∃ y, map (PMod.ι p n) y = x :=
  exists_map (PMod.ι_injective n) x fun g a b =>
    (PMod.killed_iff_range _ _).mp (Raw.ext_iff.mp h g a b)

/-! ## Central character -/

lemma rat_scalar (x : Raw A) (a : ℚˣ) :
    ratG (GQ.scalar a) • x = x := by
  refine ext fun g b c => ?_
  rw [translate_apply, Subgroup.mem_center_iff.mp (rat_scalar_mem_center a) g,
      covariance, ← map_inv GQ.scalar]
  rw [GQ.scalar_smul, GQ.scalar_smul]

lemma central_iff (x : Raw A) :
    Central x ↔ ∀ u : Uhat, includeG (Khat.scalar u) • x = x := by
  constructor
  · exact fun h u => h _ (include_scalar_mem_center u)
  · intro h g hg
    obtain ⟨a,u,rfl⟩ := G.center_split hg
    rw [mul_smul, h, rat_scalar]

lemma central {x : Raw A} (hx : Fixed K x) (hc : K.Centered) : Central x :=
  (central_iff x).mpr fun u => hx _ (hc.scalar_mem u)

variable {R : Type*} [Semiring R] [Module R A]

lemma tests_smul (c : R) (x : Raw A) : tests K (c • x) = c • tests K x := rfl

def testsLinear (R : Type*) [Semiring R] [Module R A] (K : Level) :
    Raw A →ₗ[R] (Fin K.count → A) where
  __ := tests K
  map_smul' _ _ := rfl

def evalLinear (R : Type*) [Semiring R] [Module R A] (g : G) (a b : OnePoint ℚ) :
    Raw A →ₗ[R] A where
  __ := eval g a b
  map_smul' _ _ := rfl

end Raw

namespace H

variable {t : Packet p}

lemma primary (x : H t) : ∃ n : ℕ, ((p : ℕ)^n) • x = 0 := by
  obtain ⟨n,h⟩ := x.raw.primary
  exact ⟨n, raw_injective (by rw [map_nsmul, h, map_zero])⟩

lemma finite_fixed_killed (t : Packet p) (K : Level) (n : ℕ) :
    Set.Finite {x : H t | Fixed K x ∧ ((p : ℕ)^n) • x = 0} := by
  refine Set.Finite.of_finite_image ?_ raw_injective.injOn
  refine (Raw.finite_fixed_killed p K n).subset ?_
  rintro _ ⟨x, ⟨hx,h⟩, rfl⟩
  exact ⟨fixed_raw.mpr hx, by rw [← map_nsmul, h, map_zero]⟩

lemma tests_ext {x y : H t} (hx : Fixed K x) (hy : Fixed K y)
    (h : Raw.tests K x.raw = Raw.tests K y.raw) : x = y :=
  raw_injective (Raw.tests_ext (fixed_raw.mpr hx) (fixed_raw.mpr hy) h)

end H

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
