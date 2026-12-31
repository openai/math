module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Poincaré duality from a diagonal

Pure algebra for a connected object. With a central diagonal class in Künneth
coordinates whose point restriction is nonzero, the duality and even finiteness
are automatic. `p` throughout is restriction to `{point} × X`, `l` the first
projection pull and `r` the second. All fields including positive characteristic.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function
open scoped TensorProduct

variable {K : Type} [Field K]

namespace GMod.Kunneth

variable {A B C : GMod K} {f : Bilin A B C} (h : Kunneth f)
variable {n i j a b : ℕ}

/-- Right contraction by a functional. -/
def cut (e : i + j = n) (φ : B j →ₗ[K] K) : C n →ₗ[K] A i :=
  (TensorProduct.lift φ.smulRightₗ).comp
    ((LinearMap.proj (⟨i, j, e⟩ : Split n)).comp (h.equiv n).symm.toLinearMap)

lemma cut_pure (e : i + j = n) (φ : B j →ₗ[K] K) (x : A i) (y : B j) :
    h.cut e φ (f e x y) = φ y • x := by
  rw [← h.equiv_tmul]
  simp [cut, tmul]

lemma cut_pure_of_ne (e : i + j = n) (φ : B j →ₗ[K] K) (d : a + b = n)
    (hne : i ≠ a) (x : A a) (y : B b) :
    h.cut e φ (f d x y) = 0 := by
  rw [← h.equiv_tmul]
  have hne' : (⟨i, j, e⟩ : Split n) ≠ ⟨a, b, d⟩ := by rintro ⟨⟩; contradiction
  simp [cut, tmul, Pi.single_eq_of_ne hne']

end GMod.Kunneth

namespace GAlg

variable {A C : GAlg K} {n : ℕ}

structure IsDiagonal (l r : A.Hom C) (p : C.Hom A) (z : C n) : Prop where
  connected : A.Connected
  kunneth : GMod.Kunneth (cross l r)
  central {i : ℕ} (x : A i) :
    C.cup (Nat.add_comm n i) z (r i x) = C.cup rfl (l i x) z
  pl {i : ℕ} (hi : i ≠ 0) (x : A i) : p i (l i x) = 0
  pr {i : ℕ} (x : A i) : p i (r i x) = x
  nonzero : p n z ≠ 0

variable {l r : A.Hom C} {p : C.Hom A} {z : C n}

namespace IsDiagonal

variable (h : IsDiagonal l r p z) {i : ℕ}

include h in
lemma exists_functional : ∃ φ : A n →ₗ[K] K, φ (p n z) = 1 := by
  obtain ⟨φ, hφ⟩ := not_forall.mp ((Module.forall_dual_apply_eq_zero_iff K _).not.mpr h.nonzero)
  exact ⟨(φ (p n z))⁻¹ • φ, by simp [hφ]⟩

/-- Orientation normalized on the point restriction (unique, as follows a posteriori). -/
def orientation : A n →ₗ[K] K := h.exists_functional.choose

lemma orientation_pt : h.orientation (p n z) = 1 := h.exists_functional.choose_spec

lemma cut_left (φ : A n →ₗ[K] K) (v : A i) (w : C n) :
    h.kunneth.cut (i := i) rfl φ (C.cup rfl (l i v) w) = φ (p n w) • v := by
  induction w using h.kunneth.induction with
  | zero => simp
  | add _ _ ih ih' => simp [ih, ih', add_smul]
  | @pure a b e x y =>
    by_cases ha : a = 0
    · subst a
      obtain rfl : b = n := by omega
      obtain ⟨t, rfl⟩ := h.connected.2 x
      have hcut := h.kunneth.cut_pure rfl φ v y
      rw [cross_apply] at hcut
      simp [cross_apply, hcut, h.pr, smul_smul]
    · have hcut := h.kunneth.cut_pure_of_ne (i := i) rfl φ (by omega) (by omega) (A.cup rfl v x) y
      rw [cross_apply, Hom.map_cup, C.cup_assoc _ _ e] at hcut
      simp [cross_apply, hcut, h.pl ha]

/-- Turn any class into an endomorphism of each degree. -/
def act (i : ℕ) : C n →ₗ[K] A i →ₗ[K] A i :=
  ((((C.cup (Nat.add_comm n i)).flip.comp (r i)).flip).compr₂
    (h.kunneth.cut rfl h.orientation))

lemma act_apply (w : C n) (v : A i) :
    h.act i w v = h.kunneth.cut rfl h.orientation
      (C.cup (Nat.add_comm n i) w (r i v)) := rfl

lemma act_self (v : A i) : h.act i z v = v := by
  rw [act_apply, h.central, h.cut_left, h.orientation_pt, one_smul]

lemma act_cross {j : ℕ} (e : i + j = n) (x : A i) (y : A j) (v : A i) :
    h.act i (cross l r e x y) v = h.orientation (A.cup (by omega) y v) • x := by
  rw [act_apply, cross_apply, C.cup_assoc _ _ (show j + i = n by omega), ← Hom.map_cup]
  exact h.kunneth.cut_pure rfl _ _ _

lemma act_cross_of_ne {a b : ℕ} (e : a + b = n) (hne : i ≠ a)
    (x : A a) (y : A b) (v : A i) :
    h.act i (cross l r e x y) v = 0 := by
  rw [act_apply, cross_apply, C.cup_assoc _ _ rfl, ← Hom.map_cup]
  exact h.kunneth.cut_pure_of_ne rfl _ _ hne _ _

include h in
lemma finite (i : ℕ) : FiniteDimensional K (A i) := by
  have aux (w : C n) :
      ∃ S : Submodule K (A i), S.FG ∧ ∀ v, h.act i w v ∈ S := by
    induction w using h.kunneth.induction with
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨S, hS, h₁⟩ := h₁
      obtain ⟨T, hT, h₂⟩ := h₂
      refine ⟨S ⊔ T, hS.sup hT, fun v => ?_⟩
      simpa using Submodule.add_mem_sup (h₁ v) (h₂ v)
    | @pure a b e x y =>
      by_cases hi : i = a
      · subst a
        refine ⟨K ∙ x, Submodule.fg_span_singleton _, fun v => ?_⟩
        rw [act_cross]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
      exact ⟨⊥, Submodule.fg_bot, fun _ => by rw [act_cross_of_ne _ _ hi]; simp⟩
  obtain ⟨S, hS, mem⟩ := aux z
  have : S = ⊤ := top_unique fun v _ => by rw [← h.act_self v]; exact mem v
  subst S
  exact ⟨hS⟩

/-- Span-membership test using a specified set of generators for the diagonal. -/
lemma test_span (v : A i) (M : AddSubgroup (A i))
    (P : ∀ a b, A a → A b → Prop)
    (hz : z ∈ AddSubgroup.closure {w | ∃ (a b : ℕ) (e : a + b = n) (x : A a) (y : A b),
      P a b x y ∧ w = cross l r e x y})
    (hv : ∀ j (d : j + i = n) (x : A i) (y : A j), P i j x y →
      h.orientation (A.cup d y v) • x ∈ M) :
    v ∈ M := by
  rw [← h.act_self v]
  let m : C n →ₗ[K] A i := (h.act i).flip v
  exact (AddSubgroup.closure_le (M.comap m)).mpr (by
    rintro _ ⟨a, b, e, x, y, hp, rfl⟩
    change h.act i _ v ∈ M
    by_cases ha : i = a
    · subst a
      rw [act_cross]
      exact hv _ _ _ _ hp
    rw [act_cross_of_ne _ _ ha]
    exact M.zero_mem) hz

/-- Formula reduces vanishing (or membership) of `v` to a pairing test. -/
lemma test (v : A i) (M : AddSubgroup (A i))
    (hv : ∀ {j} (e : j + i = n) (x : A i) (y : A j),
      h.orientation (A.cup e y v) • x ∈ M) : v ∈ M := by
  let S := {w : C n | ∃ (a b : ℕ) (e : a + b = n) (x : A a) (y : A b),
    True ∧ w = cross l r e x y}
  apply h.test_span v M (fun _ _ _ _ => True) _ (fun _ e x y _ => hv e x y)
  suffices ∀ w : C n, w ∈ AddSubgroup.closure S from this z
  intro w
  induction w using h.kunneth.induction with
  | zero => simp
  | add _ _ h₁ h₂ => exact add_mem h₁ h₂
  | pure e x y => exact AddSubgroup.subset_closure ⟨_, _, e, x, y, trivial, rfl⟩

lemma eq_zero (v : A i)
    (hv : ∀ {j} (e : j + i = n) (y : A j), h.orientation (A.cup e y v) = 0) :
    v = 0 := h.test v ⊥ (by simp [hv])

include h in
lemma vanishes (hi : n < i) : Subsingleton (A i) :=
  ⟨fun _ _ => sub_eq_zero.mp (h.eq_zero _ fun e => by omega)⟩

lemma orientation_bijective : Bijective h.orientation := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => h.eq_zero v ?_,
    fun c => ⟨c • p n z, by simp [orientation_pt]⟩⟩
  intro j e y
  obtain rfl : j = 0 := by omega
  obtain ⟨a, rfl⟩ := h.connected.2 y
  simp [hv]

include h in
lemma point_basis : Bijective (fun c : K => c • p n z) := by
  constructor
  · intro a b e
    simpa [orientation_pt] using congrArg h.orientation e
  · intro v
    exact ⟨h.orientation v, h.orientation_bijective.1 (by simp [orientation_pt])⟩

variable {j : ℕ}

/-- Pairs by `(v, y) ↦ orientation (y v)`. -/
def pairing (e : i + j = n) : A i →ₗ[K] Module.Dual K (A j) :=
  ((A.cup (by omega)).compr₂ h.orientation).flip

lemma pairing_injective (e : i + j = n) : Injective (h.pairing e) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => h.eq_zero v ?_
  intro k d y
  obtain rfl : j = k := by omega
  exact DFunLike.congr_fun hv y

include h in
lemma finrank_eq (e : i + j = n) : Module.finrank K (A i) = Module.finrank K (A j) := by
  have le {i j} (e : i + j = n) : Module.finrank K (A i) ≤ Module.finrank K (A j) := by
    have := h.finite j
    simpa only [Subspace.dual_finrank_eq] using
      LinearMap.finrank_le_finrank_of_injective (h.pairing_injective e)
  exact le_antisymm (le e) (le (by omega))

lemma perfect (e : i + j = n) : Bijective (h.pairing e) := by
  have := h.finite i
  have := h.finite j
  refine ⟨h.pairing_injective e,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (h.pairing_injective e)⟩
  rw [Subspace.dual_finrank_eq, h.finrank_eq e]

end IsDiagonal

lemma slice_unique (h : A.Connected) (kun : GMod.Kunneth (cross l r)) (p q : C.Hom A)
    (pl : ∀ {i}, i ≠ 0 → ∀ x, p i (l i x) = 0)
    (pr : ∀ {i} x, p i (r i x) = x)
    (ql : ∀ {i}, i ≠ 0 → ∀ x, q i (l i x) = 0)
    (qr : ∀ {i} x, q i (r i x) = x) :
    p = q := by
  ext i w
  induction w using kun.induction with
  | zero => simp
  | add _ _ ih ih' => simp [ih, ih']
  | @pure a b e x y =>
    by_cases ha : a = 0
    · subst a
      obtain ⟨s, rfl⟩ := h.2 x
      simp [cross_apply, pr, qr]
    simp [cross_apply, pl ha, ql ha]

lemma IsDiagonal.slice_eq (h : IsDiagonal l r p z) (q : C.Hom A)
    (ql : ∀ {i}, i ≠ 0 → ∀ x, q i (l i x) = 0)
    (qr : ∀ {i} x, q i (r i x) = x) :
    q = p :=
  slice_unique h.connected h.kunneth q p ql qr h.pl h.pr

end GAlg

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
