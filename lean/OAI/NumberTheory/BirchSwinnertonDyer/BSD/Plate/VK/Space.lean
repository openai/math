module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Functional
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Fourier
import Mathlib.Tactic.NoncommRing

/-!
# Functional analysis lemmas in an unbundled pre-Hilbert space

Here the inner product lives on a submodule T (think: tests inside all smooth).
We give convenient formulations of the preceding lemmas, Laplacian
identities and energy estimates.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.VK

open Module Filter
open scoped ComplexConjugate ComplexOrder Topology

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A sesquilinear form giving an inner product on T. -/
structure IP (T : Submodule ℂ M) (p : M → M → ℂ) : Prop where
  add_left (a b c) : p (a+b) c = p a c + p b c
  smul_left (z : ℂ) (a b) : p (z • a) b = z * p a b
  add_right (a b c) : p a (b+c) = p a b + p a c
  smul_right (z : ℂ) (a b) : p a (z • b) = conj z * p a b
  flip (a b) : a ∈ T ∨ b ∈ T → conj (p a b) = p b a
  pos {a} : a ∈ T → a ≠ 0 → 0 < p a a

@[expose] def size (p : M → M → ℂ) (a : M) : ℝ := Real.sqrt (p a a).re

omit [AddCommGroup M] [Module ℂ M] in
lemma size_nonneg (p : M → M → ℂ) (a) : 0 ≤ size p a := Real.sqrt_nonneg _

namespace IP
variable {T : Submodule ℂ M} {p : M → M → ℂ} (h : IP T p)

include h

variable {a b : M}

lemma zero_left (a) : p 0 a = 0 := by simpa using h.smul_left 0 0 a

lemma zero_right (a) : p a 0 = 0 := by simpa using h.smul_right 0 a 0

lemma neg_left (a b) : p (-a) b = -p a b := by simpa using h.smul_left (-1) a b

lemma neg_right (a b) : p a (-b) = -p a b := by simpa using h.smul_right (-1) a b

lemma sub_left (a b c) : p (a-b) c = p a c - p b c := by
  simp [sub_eq_add_neg, h.add_left, h.neg_left]

lemma sub_right (a b c) : p a (b-c) = p a b - p a c := by
  simp [sub_eq_add_neg, h.add_right, h.neg_right]

lemma nonneg (ha : a ∈ T) : 0 ≤ p a a := by
  by_cases e : a=0
  · rw [e, h.zero_left]
  · exact (h.pos ha e).le

lemma definite (ha : a ∈ T) (e : p a a = 0) : a = 0 :=
  by_contra fun h0 ↦ (h.pos ha h0).ne' e

lemma size_sq (ha : a ∈ T) : size p a ^ 2 = (p a a).re :=
  Real.sq_sqrt (h.nonneg ha).1

lemma self (ha : a ∈ T) : p a a = ((size p a ^ 2 : ℝ) : ℂ) :=
  Complex.ext (h.size_sq ha).symm (h.nonneg ha).2.symm

lemma size_zero : size p 0 = 0 := by simp [size, h.zero_left]

lemma size_pos (ha : a ∈ T) (h0 : a ≠ 0) : 0 < size p a :=
  Real.sqrt_pos.mpr (h.pos ha h0).1

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

@[instance_reducible] private def core (i : V →ₗ[ℂ] M) (hi : Function.Injective i) (hiT : ∀ v, i v ∈ T) :
    InnerProductSpace.Core ℂ V where
  inner x y := p (i y) (i x)
  conj_inner_symm x _ := h.flip _ _ (.inl (hiT x))
  re_inner_nonneg x := (h.nonneg (hiT x)).1
  definite x e := hi ((h.definite (hiT x) e).trans (map_zero i).symm)
  add_left x y z := by rw [map_add, h.add_right]
  smul_left x y z := by rw [map_smul, h.smul_right]

@[instance_reducible] private def coreTest : InnerProductSpace.Core ℂ T :=
  h.core _ T.subtype_injective (fun x ↦ x.property)

lemma cs (ha : a ∈ T) (hb : b ∈ T) : ‖p a b‖ ≤ size p a * size p b := by
  let := h.coreTest.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.coreTest.toCore
  rw [mul_comm]
  exact norm_inner_le_norm (𝕜 := ℂ) (⟨b, hb⟩ : T) ⟨a, ha⟩

lemma size_add (ha : a ∈ T) (hb : b ∈ T) : size p (a+b) ≤ size p a + size p b := by
  let := h.coreTest.toNormedAddCommGroup
  exact norm_add_le (⟨a, ha⟩ : T) ⟨b, hb⟩

lemma tendsto_add {a b : ℕ → M}
    (ha : ∀ n, a n ∈ T) (hb : ∀ n, b n ∈ T)
    (la : Tendsto (fun n ↦ size p (a n)) atTop (𝓝 0))
    (lb : Tendsto (fun n ↦ size p (b n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ size p (a n + b n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ size_nonneg ..) (fun n ↦ h.size_add (ha n) (hb n))
    (by simpa using la.add lb)

lemma tendsto_sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → M}
    (ha : ∀ i n, a i n ∈ T)
    (la : ∀ i, Tendsto (fun n ↦ size p (a i n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ size p (∑ i ∈ s, a i n)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.size_zero]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact h.tendsto_add (ha i) (fun n ↦ sum_mem fun j _ ↦ ha j n) (la i) ih

lemma size_smul (ha : a ∈ T) (z : ℂ) : size p (z • a) = ‖z‖ * size p a := by
  let := h.coreTest.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.coreTest.toCore
  exact norm_smul z (⟨a, ha⟩ : T)

/-- Duality gives solution to first-order equation given regularity and a bound. -/
lemma solve (D : End ℂ M)
    (short : ∀ v ∈ T, D v ∈ T)
    (sym : ∀ v ∈ T, ∀ u, p (D v) u = p v (D u))
    (unique : ∀ x y, (∀ v ∈ T, p v x = p v y) → x = y)
    (reg : ∀ U : M →ₗ[ℂ] ℂ,
      (∀ k : ℕ, ∃ C, ∀ v ∈ T, ‖U ((D^k) v)‖ ≤ C * size p v) →
      ∃ u, ∀ v ∈ T, U v = p v u)
    {f : M} (hf : f ∈ T)
    (bound : ∀ v ∈ T, ‖p v f‖ ≤ size p f * size p (D v)) :
    ∃ u, D u = f ∧ ∀ v ∈ T, ‖p v u‖ ≤ size p f * size p v := by
  have step : ∃ U : M →ₗ[ℂ] ℂ, (∀ v ∈ T, U (D v) = p v f) ∧
      ∀ v ∈ T, ‖U v‖ ≤ size p f * size p v := by
    let := h.coreTest.toNormedAddCommGroup
    let := InnerProductSpace.ofCore h.coreTest.toCore
    let d := D.restrict short
    obtain ⟨L, he, hb⟩ := factor_bound (innerₛₗ ℂ (⟨f, hf⟩ : T)) d (size_nonneg p f)
      (fun v ↦ bound v v.property)
    obtain ⟨U, hU⟩ := L.toLinearMap.exists_extend
    have e v : U v.val = L v := DFunLike.congr_fun hU v
    exact ⟨U, fun v hv ↦ (e (d ⟨v, hv⟩)).trans (he _), fun v hv ↦ by
      rw [show U v = L ⟨v, hv⟩ from e ⟨v, hv⟩]
      exact hb _⟩
  obtain ⟨U, he, hb⟩ := step
  have iter (k : ℕ) : ∃ C, ∀ v ∈ T, ‖U ((D^k) v)‖ ≤ C * size p v := by
    cases k with
    | zero => simpa using (show ∃ C, ∀ v ∈ T, ‖U v‖ ≤ C * size p v from ⟨_, hb⟩)
    | succ k =>
      have hw : ∃ w ∈ T, ∀ v ∈ T, U ((D^(k+1)) v) = p v w := by
        induction k with
        | zero => exact ⟨_, hf, by simpa using he⟩
        | succ k ih =>
          obtain ⟨w, hw, eq⟩ := ih
          exact ⟨_, short w hw, fun v hv ↦ by rw [pow_succ, End.mul_apply, eq _ (short _ hv), sym _ hv]⟩
      obtain ⟨w, hw, eq⟩ := hw
      exact ⟨size p w, fun v hv ↦ by rw [eq _ hv, mul_comm]; exact h.cs hv hw⟩
  obtain ⟨u, hu⟩ := reg _ iter
  exact ⟨u, unique _ _ (fun v hv ↦ by rw [← sym _ hv, ← hu _ (short _ hv), he _ hv]),
    fun v hv ↦ by rw [← hu _ hv]; exact hb _ hv⟩

/-- Fredholm alternative when T is everything and we also have compactness. -/
lemma split (D : End ℂ M)
    (allT : ∀ v, v ∈ T)
    (sym : ∀ v u, p (D v) u = p v (D u))
    (reg : ∀ U : ℕ → M →ₗ[ℂ] ℂ,
      (∀ k : ℕ, ∃ C, ∀ n v, ‖U n ((D^k) v)‖ ≤ C * size p v) →
      ∃ u : ℕ → M, (∀ n v, U n v = p v (u n)) ∧
        ((∀ v, Tendsto (fun n ↦ U n v) atTop (𝓝 0)) →
          Tendsto (fun n ↦ size p (u n)) atTop (𝓝 0))) :
    Split D := by
  let c := h.core LinearMap.id Function.injective_id allT
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  apply RegCompact.split
  constructor
  · exact fun x y ↦ (sym y x).symm
  · intro U hb
    obtain ⟨u, hu, -⟩ := reg (fun _ ↦ U)
      (fun k ↦ (hb k).imp fun _ hc _ ↦ hc)
    exact ⟨u 0, hu 0⟩
  · intro U hb lm ε he
    obtain ⟨u, hu, lu⟩ := reg _ hb
    filter_upwards [(lu lm).eventually (gt_mem_nhds he)] with n hn
    intro v
    rw [hu, mul_comm]
    exact (h.cs (allT _) (allT _)).trans
      (mul_le_mul_of_nonneg_left hn.le (size_nonneg ..))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Form of `rapid_of_symbol` convenient for use with globally defined operators,
but the bound only on T and the symbol invertible only locally (on R). -/
lemma rapid (R : Submodule ℂ M) (hr : R ≤ T)
    (D : End ℂ M) (P S : E → End ℂ M)
    (D_mem : ∀ x ∈ R, D x ∈ R)
    (P_mem : ∀ ξ x, x ∈ R → P ξ x ∈ R)
    (S_mem : ∀ ξ x, x ∈ R → S ξ x ∈ R)
    (S_add : ∀ ξ η, S (ξ+η) = S ξ + S η)
    (S_smul : ∀ (r : ℝ) ξ, S (r • ξ) = (r:ℂ) • S ξ)
    (hP : ∀ ξ, ∀ x ∈ R, size p (P ξ x) ≤ size p x)
    (sym : ∀ ξ x, D (P ξ x) = P ξ (D x) + P ξ (S ξ x))
    (comm : ∀ ξ (m : ℕ) x,
      (S ξ ^ (2*m)) ((S ξ ^ (2*m)) (D x)) =
        (2:ℂ) • (S ξ ^ (2*m)) (D ((S ξ ^ (2*m)) x)) - D ((S ξ ^ (2*m)) ((S ξ ^ (2*m)) x)))
    (sur : ∀ ξ, ‖ξ‖ = 1 → ∀ x ∈ R, ∃ y ∈ R, S ξ y = x)
    (inv : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖ξ‖ = 1 → ∀ x ∈ R, size p x ≤ C * size p (S ξ x))
    (U : ℕ → M →ₗ[ℂ] ℂ)
    (bd : ∀ n : ℕ, ∃ C, ∀ i, ∀ x ∈ T, ‖U i ((D ^ n) x)‖ ≤ C * size p x)
    {x : M} (hx : x ∈ R) (k : ℕ) :
    ∃ B, ∀ i ξ, (1 + ‖ξ‖)^k * ‖U i (P ξ x)‖ ≤ B := by
  let c := h.core _ R.subtype_injective (fun x ↦ hr x.property)
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  let d := (D.restrict D_mem).restrictScalars ℝ
  let q := fun ξ ↦ ((P ξ).restrict (P_mem ξ)).restrictScalars ℝ
  let V := fun i ↦ ((U i).comp R.subtype).restrictScalars ℝ
  let s : E →ₗ[ℝ] End ℝ R := {
    toFun ξ := ((S ξ).restrict (S_mem ξ)).restrictScalars ℝ
    map_add' ξ η := LinearMap.ext fun x ↦ Subtype.ext <| by
      change S (ξ+η) _ = _
      rw [S_add]; rfl
    map_smul' r ξ := LinearMap.ext fun x ↦ by
      rw [RingHom.id_apply, LinearMap.smul_apply, ← Complex.coe_smul]
      apply Subtype.ext
      change S (r • ξ) _ = _
      rw [S_smul]; rfl
  }
  have pow {a : End ℝ R} {A : End ℂ M} (h : ∀ x, (a x).val = A x.val) (n : ℕ) (x) :
      ((a^n) x).val = (A^n) x.val := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', End.mul_apply, h, ih, pow_succ', End.mul_apply]
  have sp ξ n x : ((s ξ ^ n) x).val = (S ξ ^ n) x.val := pow (fun _ ↦ rfl) n x
  have de x : (d x).val = D x.val := rfl
  refine rapid_of_symbol d q s (fun ξ x ↦ hP ξ x x.2)
    (fun ξ x ↦ Subtype.ext (sym ξ x)) ?_ ?_ ?_ V ?_ ⟨x, hx⟩ k
  · intro ξ m v
    rw [← Complex.coe_smul, Complex.ofReal_ofNat]
    apply Subtype.ext
    simp only [sp, de, Submodule.coe_sub, Submodule.coe_smul_of_tower]
    exact comm ξ m v
  · rintro ξ hn v
    obtain ⟨y, hy, e⟩ := sur ξ hn _ v.2
    exact ⟨⟨y, hy⟩, Subtype.ext e⟩
  · exact inv.imp fun _ hb ↦ ⟨hb.1, fun ξ hn v ↦ hb.2 ξ hn v v.2⟩
  · intro n
    refine (bd n).imp fun _ hb i v ↦ ?_
    change ‖U i (((d^n) v).val)‖ ≤ _
    rw [pow de]
    exact hb i _ (hr v.property)

end IP
end BSD.Plate.VK

/-!
# Laplacian identities and energy estimates

The purely algebraic inputs. The `cutoff` lemma splits a first-order
equation, using a cutoff hypothesis (taking the role of completeness).
-/

namespace BSD.Plate.VK

open Complex (I)
open Module
open scoped ComplexConjugate

section

variable {R : Type*} [Ring R]

/-- The anticommutator. -/
@[expose] def ac (d δ : R) := d*δ + δ*d

lemma sq_ac {d δ : R} (hd : d*d = 0) (he : δ*δ = 0) :
    (d+δ) * (d+δ) = ac d δ := by
  rw [ac, add_mul, mul_add, mul_add, hd, he, zero_add, add_zero]

lemma comm_ac_left {d : R} (hd : d*d = 0) (δ : R) :
    d * ac d δ = ac d δ * d := by
  rw [ac, mul_add, add_mul, ← mul_assoc d d, hd, zero_mul, zero_add,
    mul_assoc δ d d, hd, mul_zero, add_zero, mul_assoc]

variable [Algebra ℂ R]

lemma sq_smul {d : R} (hd : d*d = 0) (z : ℂ) : (z • d) * (z • d) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, hd, smul_zero]

lemma ac_smul (d δ : R) (z : ℂ) : ac d (z • δ) = z • ac d δ := by
  rw [ac, ac, smul_mul_assoc, mul_smul_comm, smul_add]

/-- Bochner–Kodaira–Nakano algebra identity. -/
lemma bkn (a b f : R) :
    ac b (-I • (f*a - a*f)) =
      ac a (I • (f*b - b*f)) + ((I • ac a b)*f - f*(I • ac a b)) := by
  rw [ac_smul, ac_smul, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, ← smul_add, neg_smul, ← smul_neg]
  congr 1
  unfold ac
  noncomm_ring

lemma flat_ac {a : R} (ha : a*a = 0) (b f : R) :
    ac (a+b) (-I • (f*a - a*f)) = ac b (-I • (f*a - a*f)) := by
  rw [ac_smul, ac_smul]
  have h : ac (a+b) (f*a-a*f) = ac b (f*a-a*f) + (f*(a*a) - (a*a)*f) := by
    unfold ac; noncomm_ring
  rw [h, ha, mul_zero, zero_mul, sub_self, add_zero]

lemma flat_L {a b f e : R} (ha : e*a = a*e) (hb : e*b = b*e)
    (hh : (e*f - f*e)*a - a*(e*f - f*e) = a) (hz : ac a b = 0) :
    e * ac b (-I • (f*a - a*f)) = ac b (-I • (f*a - a*f)) * e := by
  rw [ac_smul, mul_smul_comm, smul_mul_assoc]
  congr 1
  let c := f*a-a*f
  have hc : e*c - c*e = a := by
    refine Eq.trans ?_ hh
    simp only [c, mul_sub, sub_mul, mul_assoc, ha]
    rw [← mul_assoc e a, ha, mul_assoc]
    abel
  apply sub_eq_zero.mp
  have aux :
      e * ac b c - ac b c * e = ac (e*c-c*e) b + ac (e*b-b*e) c := by
    unfold ac
    noncomm_ring
  rw [hc, hb, hz] at aux
  simpa [ac] using aux

end

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    {T : Submodule ℂ M} {p : M → M → ℂ}

/-- Differential and formal adjoint. -/
structure Duo (T : Submodule ℂ M) (p : M → M → ℂ) (d δ : End ℂ M) : Prop
    extends IP T p where
  sq_d : d*d = 0
  sq_δ : δ*δ = 0
  mem_d : ∀ v ∈ T, d v ∈ T
  mem_δ : ∀ v ∈ T, δ v ∈ T
  adj (u v) : u ∈ T ∨ v ∈ T → p (d u) v = p u (δ v)

namespace Duo
variable {d δ : End ℂ M} (h : Duo T p d δ)

include h

lemma adj' (u v) (ht : u ∈ T ∨ v ∈ T) : p (δ u) v = p u (d v) := by
  rw [← h.flip v _ (ht.symm.imp_right (h.mem_δ _)),
    ← h.adj _ _ ht.symm, h.flip _ _ (ht.symm.imp_left (h.mem_d _))]

lemma mem (v) (hv : v ∈ T) : (d + δ) v ∈ T := add_mem (h.mem_d _ hv) (h.mem_δ _ hv)

lemma sym (u) (hu : u ∈ T) (v) : p ((d + δ) u) v = p u ((d + δ) v) := by
  rw [LinearMap.add_apply, LinearMap.add_apply, h.add_left, h.add_right,
    h.adj _ _ (.inl hu), h.adj' _ _ (.inl hu), add_comm]

lemma sq : (d+δ) * (d+δ) = ac d δ := sq_ac h.sq_d h.sq_δ

lemma energy {v} (hv : v ∈ T) :
    (p (ac d δ v) v).re = size p (d v)^2 + size p (δ v)^2 := by
  change (p (d (δ v) + δ (d v)) v).re = _
  rw [h.add_left, h.adj _ _ (.inr hv), h.adj' _ _ (.inr hv), Complex.add_re,
    h.size_sq (h.mem_d _ hv), h.size_sq (h.mem_δ _ hv), add_comm]

lemma harmonic {v} (hv : v ∈ T) (hz : ac d δ v = 0) : d v = 0 ∧ δ v = 0 := by
  have l := h.energy hv
  rw [hz, h.zero_left, Complex.zero_re] at l
  constructor
  · by_contra hn
    have := h.size_pos (h.mem_d _ hv) hn
    nlinarith
  · by_contra hn
    have := h.size_pos (h.mem_δ _ hv) hn
    nlinarith

end Duo

namespace IP
variable (h : IP T p)
include h

lemma le_of_test {a} (ha : a ∈ T) {b : ℝ} (hb : 0 ≤ b)
    (hn : ‖p a a‖ ≤ b * size p a) : size p a ≤ b := by
  by_cases hz : a = 0
  · rw [hz, h.size_zero]
    exact hb
  apply le_of_mul_le_mul_right _ (h.size_pos ha hz)
  rw [← sq, h.size_sq ha]
  exact (Complex.re_le_norm _).trans hn

lemma le_of_ip {a b} (ha : a ∈ T) (hb : b ∈ T)
    (he : p a a = p b a) : size p a ≤ size p b :=
  h.le_of_test ha (size_nonneg ..) (he ▸ h.cs hb ha)

end IP

namespace Duo
variable {d δ : End ℂ M} (h : Duo T p d δ)
include h

lemma le_dirac {u f} (hu : u ∈ T) (hf : f ∈ T) (hc : d f = 0) :
    size p (d u - f) ≤ size p ((d+δ) u - f) := by
  apply h.le_of_ip (sub_mem (h.mem_d _ hu) hf) (sub_mem (h.mem _ hu) hf)
  rw [LinearMap.add_apply, add_sub_right_comm, h.add_left,
    h.adj' _ _ (.inl hu), map_sub, hc, ← End.mul_apply, h.sq_d]
  simp [h.zero_right]

/-- Estimate with curvature gap on a graded piece. -/
lemma gap (P : End ℂ M)
    (pm : ∀ u ∈ T, P u ∈ T)
    (pe : ∀ u, P (P u) = P u)
    (ps : ∀ u v, p (P u) v = p u (P v))
    (pc : ∀ u, ac d δ (P u) = P (ac d δ u))
    {a α} (h' : Duo T p a α)
    (k : ℝ) (hk : 1 ≤ k)
    (curve : ∀ u, P u = u → ac d δ u = ac a α u + (k:ℂ) • u)
    {f} (hf : f ∈ T) (pf : P f = f)
    (u) (hu : u ∈ T) :
    ‖p u f‖ ≤ size p f * size p ((d+δ) u) := by
  let D := d+δ
  let v := P u
  have hv := pm u hu
  have h1 : size p v ≤ size p (D v) := by
    suffices e : size p v ^ 2 ≤ size p (D v) ^ 2 from
      le_of_sq_le_sq e (size_nonneg ..)
    rw [h.size_sq (h.mem _ hv), ← h.sym _ (h.mem _ hv), ← End.mul_apply, h.sq,
      curve _ (pe u), h.add_left, h.smul_left, Complex.add_re,
      h'.energy hv, Complex.re_ofReal_mul, ← h.size_sq hv]
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left (sq_nonneg _) hk)
  have h2 : size p (D v) ≤ size p (D u) := by
    apply h.le_of_ip (h.mem _ hv) (h.mem _ hu)
    rw [← h.sym _ (h.mem _ hv), ← h.sym (D u) (h.mem _ hu) v, ← End.mul_apply,
      ← End.mul_apply D D u, h.sq, pc, ps, pe]
  rw [show p u f = p v f by rw [ps, pf], mul_comm]
  exact (h.cs hv hf).trans
    (mul_le_mul_of_nonneg_right (h1.trans h2) (size_nonneg ..))

open Filter
open scoped Topology

/-- For `(d+δ)u=f` with a pairing bound and closed test f, cutoffs force du=f. -/
lemma cutoff
    (unique : ∀ x y, (∀ v ∈ T, p v x = p v y) → x = y)
    (cut : ∀ u ∈ T, ∀ v ∈ T, ∀ ε : ℝ, 0 < ε → ∃ c : End ℂ M,
      (∀ w, c w ∈ T) ∧ (∀ a b, p (c a) b = p a (c b)) ∧ c u = u ∧ c v = v ∧
      ∀ w ∈ T, size p ((d+δ) (c w) - c ((d+δ) w)) ≤ ε * size p w)
    {u f} (hf : f ∈ T) (hc : d f = 0)
    (he : (d+δ) u = f)
    (hb : ∀ v ∈ T, ‖p v u‖ ≤ size p f * size p v) :
    d u = f := by
  refine unique _ _ fun v hv ↦ ?_
  rw [← sub_eq_zero, ← h.sub_right]
  apply norm_eq_zero.mp
  suffices bd : ∀ ε : ℝ, 0 < ε →
      ‖p v (d u - f)‖ ≤ size p v * (size p f * ε) by
    have l : Tendsto (fun ε ↦ size p v * (size p f * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have le : Tendsto (fun ε ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (le.const_mul (size p f)).const_mul (size p v)
    exact le_antisymm (ge_of_tendsto l (eventually_of_mem self_mem_nhdsWithin bd)) (norm_nonneg _)
  intro ε hε
  obtain ⟨c, cm, cs, cf, cv, small⟩ := cut f hf _ (h.mem_δ v hv) ε hε
  let D := d+δ
  let w := D (c u) - f
  have hw : w ∈ T := sub_mem (h.mem _ (cm u)) hf
  let y := D (c w) - c (D w)
  have hy : y ∈ T := sub_mem (h.mem _ (cm w)) (cm _)
  -- The error w is [D, c]u. Test against w and move the commutator,
  -- costing ε by hypothesis.
  have eq : p w w = -p y u := by
    calc
      _ = p w (D (c u)) - p w (c (D u)) := by rw [he, cf, ← h.sub_right]
      _ = p (c (D w)) u - p (D (c w)) u := by
        rw [← h.sym _ hw, cs (D w), h.sym _ (cm w), cs w]
      _ = _ := by rw [← neg_sub, h.sub_left]
  have le : size p w ≤ size p f * ε := by
    apply h.le_of_test hw (mul_nonneg (size_nonneg ..) hε.le)
    rw [eq, norm_neg, mul_assoc]
    exact (hb _ hy).trans (mul_le_mul_of_nonneg_left (small _ hw) (size_nonneg ..))
  rw [show p v (d u - f) = p v (d (c u) - f) from by
    rw [h.sub_right, h.sub_right, ← h.adj' _ u (.inl hv), ← h.adj' _ (c u) (.inl hv),
      ← cs (δ v), cv]]
  exact (h.cs hv (sub_mem (h.mem_d _ (cm u)) hf)).trans
    (mul_le_mul_of_nonneg_left ((h.le_dirac (cm u) hf hc).trans le) (size_nonneg ..))

end Duo

end BSD.Plate.VK

end OAI.NumberTheory.BirchSwinnertonDyer
