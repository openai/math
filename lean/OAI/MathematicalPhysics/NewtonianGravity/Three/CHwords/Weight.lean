module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam
public import Mathlib.Algebra.Lie.Nilpotent

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open Poisson PolyHam

structure Seed (R : Type*) [CommRing R] where
  /-- Square root of the action unit -/
  s : Rˣ
  /-- Pure base inputs -/
  pure : Finset R
  /-- Normalized coefficient inputs -/
  coeff : Finset R
  eta : R

universe u
variable {R : Type u}

section

variable [AddCommGroup R] [Module ℚ R]

/-- Span of all levels ≥ i -/
@[no_expose] def high (v : ℕ → R → Prop) (i : ℕ) : Submodule ℚ R :=
  Submodule.span ℚ {x | ∃ j, i ≤ j ∧ v j x}

variable {v w : ℕ → R → Prop} {i j : ℕ} {x y : R} {S : Submodule ℚ R}

lemma high_le (h : ∀ j, i ≤ j → ∀ x, v j x → x ∈ S) : high v i ≤ S :=
  Submodule.span_le.mpr fun _ ⟨_, le, hx⟩ => h _ le _ hx

lemma mem_high (le : i ≤ j) (hx : v j x) : x ∈ high v i :=
  Submodule.subset_span ⟨_, le, hx⟩

lemma high_anti : Antitone (high v) :=
  fun _ _ h => high_le fun _ le _ => mem_high (h.trans le)

lemma high_induction {p : R → Prop} (hx : x ∈ high v i)
    (mem : ∀ j, i ≤ j → ∀ x, v j x → p x) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (q : ℚ) x, p x → p (q • x)) : p x :=
  Submodule.span_induction (s := {x | ∃ j, i ≤ j ∧ v j x}) (p := fun x _ => p x)
    (fun _ ⟨_, h, hx⟩ => mem _ h _ hx) zero
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) hx

lemma high_map {V : Type*} [AddCommGroup V] [Module ℚ V] {S : Submodule ℚ V}
    (f : R → V) (add : ∀ a b, f (a + b) = f a + f b) (hx : x ∈ high v i)
    (mem : ∀ j, i ≤ j → ∀ a, v j a → f a ∈ S) : f x ∈ S := by
  let g := AddMonoidHom.mk' f add
  refine high_induction (p := fun a => g a ∈ S) hx mem ?_ ?_ ?_
  · rw [map_zero]
    exact S.zero_mem
  · intro a b ha hb; rw [map_add]; exact S.add_mem ha hb
  · intro q a ha; rw [map_rat_smul]; exact S.smul_mem _ ha

private lemma bin (f : R → R → R)
    (add_left : ∀ a b c, f (a + b) c = f a c + f b c)
    (add_right : ∀ a b c, f a (b + c) = f a b + f a c)
    (hx : x ∈ high v i) (hy : y ∈ high w j)
    (mem : ∀ r, i ≤ r → ∀ a, v r a → ∀ t, j ≤ t → ∀ b, w t b → f a b ∈ S) :
    f x y ∈ S :=
  high_map (fun a => f a y) (fun _ _ => add_left ..) hx fun _ le a ha =>
    high_map (f a) (add_right a) hy (mem _ le a ha)

end

namespace Seed

variable [CommRing R] [Poisson R] (c : Seed R)

/-- Pure base expressions, before linear combinations. -/
inductive Pure : ℕ → R → Prop
  | atom {x} : x ∈ c.pure → Pure 1 x
  | bracket {i j x y} : Pure i x → Pure j y → Pure (i + j) (pb x y)

/-- Normalized coefficient expressions. Parameter `e` assigns a weight
to eta, with standard choice `1`. -/
inductive Coeff (e : ℕ) : ℕ → R → Prop
  | atom {x} : x ∈ c.coeff → Coeff e 1 x
  | eta : Coeff e e c.eta
  | one : Coeff e 0 1
  | mul {i j x y} : Coeff e i x → Coeff e j y → Coeff e (i + j) (x * y)
  | action {i j x y} : c.Pure i x → Coeff e j y → Coeff e (i + j) (pb x y)
  | log {i x} : c.Pure i x → Coeff e i (logPb c.s x)
  | bracket {i j x y} : Coeff e i x → Coeff e j y → Coeff e (i + j + 1) (thinPb c.s x y)
  | scaled {i x} : Coeff e i x → Coeff e (i + 1) (thin c.s x)

variable {c} {e e' i j : ℕ} {x y : R}

lemma Pure.pos (h : c.Pure i x) : 0 < i := by
  induction h with
  | atom => exact Nat.zero_lt_succ _
  | bracket _ _ h k => exact Nat.add_pos_left h _

section
variable [Algebra ℚ R]

/-- Pure base terms of weight at least i. -/
def P (c : Seed R) (i : ℕ) := high c.Pure i

/-- Normalized coefficients of weight at least i. -/
def A (c : Seed R) (e i : ℕ) := high (c.Coeff e) i

lemma Pure.mem (h : c.Pure i x) : x ∈ c.P i := mem_high le_rfl h

lemma Coeff.mem (h : c.Coeff e i x) : x ∈ c.A e i := mem_high le_rfl h

lemma P_anti : Antitone c.P := high_anti

lemma A_anti : Antitone (c.A e) := high_anti

lemma P_zero : c.P 0 = c.P 1 :=
  le_antisymm (high_le fun _ _ _ h => mem_high h.pos h) (P_anti (Nat.zero_le _))

lemma one_mem_A : 1 ∈ c.A e 0 := Coeff.one.mem

lemma eta_mem_A : c.eta ∈ c.A e e := Coeff.eta.mem

lemma pb_mem_P (hx : x ∈ c.P i) (hy : y ∈ c.P j) : pb x y ∈ c.P (i + j) :=
  bin _ add_pb pb_add hx hy fun _ h _ a _ k _ b => mem_high (Nat.add_le_add h k) (a.bracket b)

lemma mul_mem_A (hx : x ∈ c.A e i) (hy : y ∈ c.A e j) : x * y ∈ c.A e (i + j) :=
  bin _ add_mul mul_add hx hy fun _ h _ a _ k _ b => mem_high (Nat.add_le_add h k) (a.mul b)

lemma pb_mem_A (hx : x ∈ c.P i) (hy : y ∈ c.A e j) : pb x y ∈ c.A e (i + j) :=
  bin _ add_pb pb_add hx hy fun _ h _ a _ k _ b => mem_high (Nat.add_le_add h k) (.action a b)

lemma logPb_mem (hx : x ∈ c.P i) : logPb c.s x ∈ c.A e i :=
  high_map (logPb c.s) (by intros; unfold logPb; rw [add_pb, mul_add]) hx
    fun _ h _ a => mem_high h (.log a)

lemma thinPb_mem (hx : x ∈ c.A e i) (hy : y ∈ c.A e j) :
    thinPb c.s x y ∈ c.A e (i + j + 1) :=
  bin (thinPb c.s) (by intros; unfold thinPb; rw [add_pb, mul_add])
    (by intros; unfold thinPb; rw [pb_add, mul_add]) hx hy
    fun _ h _ a _ k _ b => mem_high (Nat.succ_le_succ (Nat.add_le_add h k)) (a.bracket b)

lemma thin_mem (hx : x ∈ c.A e i) : thin c.s x ∈ c.A e (i + 1) :=
  high_map (thin c.s) (by intros; unfold thin logPb; rw [add_pb, mul_add, mul_add]) hx
    fun _ h _ a => mem_high (Nat.succ_le_succ h) (a.scaled)

lemma onCoeff_mem (hx : x ∈ c.P i) (hy : y ∈ c.A e j) (r) :
    onCoeff c.s r x y ∈ c.A e (i + j) :=
  Submodule.add_mem _ (pb_mem_A hx hy)
    (mul_mem_A (zsmul_mem (logPb_mem hx) _) hy)

lemma baseCoeff_mem (hx : x ∈ c.A e i) (hy : y ∈ c.A e j) (r t) :
    baseCoeff c.s r t x y ∈ c.A e (i + j + 1) := by
  refine Submodule.sub_mem _ (Submodule.add_mem _ (thinPb_mem hx hy) ?_) ?_
  · rw [add_right_comm]
    exact mul_mem_A (zsmul_mem (thin_mem hx) _) hy
  · rw [add_assoc, add_comm]
    exact mul_mem_A (zsmul_mem (thin_mem hy) _) hx

lemma A_mono (h : e ≤ e') : c.A e i ≤ c.A e' i := by
  suffices ∀ r x, c.Coeff e r x → x ∈ c.A e' r from
    high_le fun _ le _ a => A_anti le (this _ _ a)
  intro _ _ a
  induction a with
  | atom a => exact (Coeff.atom a).mem
  | eta => exact A_anti h eta_mem_A
  | one => exact one_mem_A
  | mul _ _ ha hb => exact mul_mem_A ha hb
  | action a _ hb => exact pb_mem_A a.mem hb
  | log a => exact logPb_mem a.mem
  | bracket _ _ ha hb => exact thinPb_mem ha hb
  | scaled _ ha => exact thin_mem ha

/-- Polynomial Hamiltonians of weight ≥ i (with eta weight e). -/
def W (c : Seed R) (d e i : ℕ) : Submodule ℚ (PolyHam d R) :=
  space c.s (c.P i) (fun _ => c.A e i)

variable {d : ℕ} {p q : PolyHam d R}

lemma W_anti : Antitone (c.W d e) :=
  fun _ _ h => space_mono (P_anti h) fun _ => A_anti h

lemma W_mono (h : e ≤ e') : c.W d e i ≤ c.W d e' i :=
  space_mono le_rfl fun _ => A_mono h

lemma C_mem_W (hx : x ∈ c.P i) : MvPolynomial.C x ∈ c.W d e i := C_mem_space hx

lemma nmono_mem_W (m : Index d) (hx : x ∈ c.A e i) : nmono c.s m x ∈ c.W d e i :=
  nmono_mem_space hx

lemma ncoeff_mem (hp : p ∈ c.W d e i) {m : Index d} (hm : m ≠ 0) :
    ncoeff c.s m p ∈ c.A e i :=
  ncoeff_mem_of_mem hp hm

lemma pb_mem_W (hp : p ∈ c.W d e i) (hq : q ∈ c.W d e j) :
    pb p q ∈ c.W d e (i + j) :=
  BracketRule.pb_mem
    { pure_pb := pb_mem_P
      left := fun ha hb => onCoeff_mem ha hb _
      right := fun ha hb => add_comm j i ▸ onCoeff_mem hb ha _
      base := fun ha hb => A_anti (Nat.le_succ _) (baseCoeff_mem ha hb _ _)
      mul := fun ha hb _ _ _ _ _ => mul_mem_A ha hb }
    hp hq

end

/-! ## Finiteness in bounded weights

For `e = 1`: pure inputs have positive weight and the only
weight-zero generator is 1. Thus a product is redundant
if one input is weight zero.
-/

def low {V : Type*} (v : ℕ → V → Prop) (n : ℕ) := {x | ∃ i, i < n ∧ v i x}

private lemma low0 {V : Type*} (v : ℕ → V → Prop) : (low v 0).Finite :=
  Set.finite_empty.subset fun _ ⟨_, lt, _⟩ => Nat.not_lt_zero _ lt

lemma pure_finite (c : Seed R) (n) : (low c.Pure n).Finite := by
  induction n with
  | zero => exact low0 _
  | succ n ih =>
    refine (c.pure.finite_toSet.union (ih.image2 pb ih)).subset ?_
    rintro _ ⟨_, le, h⟩
    cases h with
    | atom h => exact .inl h
    | bracket h k =>
      have := h.pos
      have := k.pos
      exact .inr (Set.mem_image2_of_mem ⟨_, by omega, h⟩ ⟨_, by omega, k⟩)

lemma Coeff.wt_zero (h : c.Coeff 1 i x) (e : i = 0) : x = 1 := by
  induction h with
  | atom | eta | bracket | scaled => cases e
  | one => rfl
  | mul _ _ h k =>
    obtain ⟨l, r⟩ := Nat.add_eq_zero_iff.mp e
    rw [h l, k r, one_mul]
  | action a => exact (a.pos.ne' (Nat.add_eq_zero_iff.mp e).1).elim
  | log a => exact (a.pos.ne' e).elim

lemma coeff_finite (c : Seed R) (n) : (low (c.Coeff 1) n).Finite := by
  induction n with
  | zero => exact low0 _
  | succ n ih =>
    have hp := pure_finite c (n + 1)
    have seeds := (c.coeff.finite_toSet.insert c.eta).insert 1
    have p := (hp.image (logPb c.s)).union (hp.image2 pb ih)
    have t := (ih.image (thin c.s)).union (ih.image2 (thinPb c.s) ih)
    refine ((seeds.union (ih.image2 (·*·) ih)).union (p.union t)).subset ?_
    rintro _ ⟨_, lt, h⟩
    induction h with
    | atom h => exact .inl (.inl (.inr (.inr h)))
    | eta => exact .inl (.inl (.inr (.inl rfl)))
    | one => exact .inl (.inl (.inl rfl))
    | @mul i j x y h k a b =>
      by_cases u : i = 0
      · rw [h.wt_zero u, one_mul]
        exact b (by omega)
      by_cases v : j = 0
      · rw [k.wt_zero v, mul_one]
        exact a (by omega)
      exact .inl (.inr (Set.mem_image2_of_mem ⟨_, by omega, h⟩ ⟨_, by omega, k⟩))
    | action h k =>
      have := h.pos
      exact .inr (.inl (.inr (Set.mem_image2_of_mem ⟨_, by omega, h⟩ ⟨_, by omega, k⟩)))
    | log h => exact .inr (.inl (.inl ⟨_, ⟨_, lt, h⟩, rfl⟩))
    | bracket h k =>
      exact .inr (.inr (.inr (Set.mem_image2_of_mem ⟨_, by omega, h⟩ ⟨_, by omega, k⟩)))
    | scaled h => exact .inr (.inr (.inl ⟨_, ⟨_, by omega, h⟩, rfl⟩))

end Seed

/-! ## Truncation ideals

We truncate weights at `h`. Optionally, when `width = some M`, also
discard terms of (degree + weight) > h + M. This *jet* version remains
an ideal in the positive part, since a bracket with a positive loses
at most one degree and gains at least one weight.
-/

/-- Truncation parameters. -/
structure Trunc where
  h : ℕ
  width : Option ℕ

namespace Trunc

variable (t : Trunc)

def full : Trunc := ⟨t.h, none⟩

/-- First weight discarded, at the indicated degree. -/
def atDeg (r : ℕ) : ℕ :=
  match t.width with
  | none => t.h + 1
  | some M => max 1 (min (t.h + 1) (t.h + M + 1 - r))

lemma pos (r) : 1 ≤ t.atDeg r := by unfold atDeg; split <;> omega

lemma le (r) : t.atDeg r ≤ t.h + 1 := by unfold atDeg; split <;> omega

lemma anti : Antitone t.atDeg := by
  intro i j h
  unfold atDeg
  split <;> omega

lemma zero : t.atDeg 0 = t.h + 1 := by unfold atDeg; split <;> omega

lemma step {r r' : ℕ} (h : r ≤ r' + 1) : t.atDeg r' ≤ t.atDeg r + 1 := by
  unfold atDeg; split <;> omega

lemma atDeg_eq {M r} (h : t.width = some M) (le : r ≤ M) :
    t.atDeg r = t.h + 1 := by simp only [atDeg, h]; omega

lemma atDeg_high {M r} (h : t.width = some M) (le : t.h + M ≤ r) :
    t.atDeg r = 1 := by simp only [atDeg, h]; omega

end Trunc

namespace Seed

variable [CommRing R] [Poisson R] [Algebra ℚ R]

/-- Terms discarded in a truncation. -/
def discard (c : Seed R) (d : ℕ) (t : Trunc) : Submodule ℚ (PolyHam d R) :=
  space c.s (c.P (t.h + 1)) (fun m => c.A 1 (t.atDeg m.degree))

variable {c : Seed R} {d : ℕ} {t : Trunc} {p q : PolyHam d R}

lemma high_discard : c.W d 1 (t.h + 1) ≤ c.discard d t :=
  space_mono le_rfl (fun _ => A_anti (t.le _))

lemma discard_positive : c.discard d t ≤ c.W d 1 1 :=
  space_mono (P_anti (Nat.succ_pos _)) (fun _ => A_anti (t.pos _))

lemma discard_full : c.discard d t.full = c.W d 1 (t.h + 1) := rfl

lemma pb_nmono_discard {a : R} {m : Index d} {w : ℕ}
    (ha : a ∈ c.A 1 w) (h : 1 ≤ w ∨ 2 ≤ m.degree) (hq : q ∈ c.discard d t) :
    pb (nmono c.s m a) q ∈ c.discard d t := by
  refine pb_space_mem hq ?_ ?_
  · intro b hb
    rw [← pb_skew, pb_C_nmono]
    exact Submodule.neg_mem _ (nmono_mem_space <|
      A_anti ((t.le _).trans (Nat.le_add_right ..)) (onCoeff_mem hb ha _))
  · intro n b hb
    apply pb_nmono_mem
    · refine nmono_mem_space (A_anti ?_ (baseCoeff_mem ha hb _ _))
      rw [map_add]
      exact (t.anti (Nat.le_add_left ..)).trans (by omega)
    · intro i j _ hi hj
      refine nmono_mem_space (A_anti ?_ (mul_mem_A ha hb))
      have := degree_cross hi hj
      rcases h with h | h
      · have := degree_sub hi
        exact (t.step (r := n.degree) (by omega)).trans (by omega)
      · exact (t.anti (show n.degree ≤ _ from by omega)).trans (by omega)

lemma pb_discard (hp : p ∈ c.W d 1 1) (hq : q ∈ c.discard d t) :
    pb p q ∈ c.discard d t := by
  refine space_induction (mot := fun p => pb p q ∈ c.discard d t) hp ?_ ?_ ?_
  · intro a ha
    refine pb_space_mem hq ?_ ?_
    · intro b hb
      rw [pb_C_C]
      exact C_mem_space (P_anti (Nat.le_add_left ..) (pb_mem_P ha hb))
    · intro m b hb
      rw [pb_C_nmono]
      exact nmono_mem_space (A_anti (Nat.le_add_left ..) (onCoeff_mem ha hb _))
  · exact fun _ _ ha => pb_nmono_discard ha (.inl le_rfl) hq
  · intro x y hx hy
    rw [add_pb]
    exact Submodule.add_mem _ hx hy

lemma pb_positive (hp : p ∈ c.W d 1 1) (hq : q ∈ c.W d 1 1) :
    pb p q ∈ c.W d 1 1 :=
  W_anti (Nat.le_add_left ..) (pb_mem_W hp hq)

end Seed

/-! ## The positive nilpotent Lie algebra -/

open LieSubmodule.Quotient in
private lemma quotient_model {V : Type u} [LieRing V] [LieAlgebra ℚ V]
    (P I : Submodule ℚ V)
    (hp : ∀ {x y}, x ∈ P → y ∈ P → ⁅x, y⁆ ∈ P)
    (hi : ∀ {x y}, x ∈ P → y ∈ I → ⁅x, y⁆ ∈ I) :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra ℚ L) (q : V →ₗ[ℚ] L),
      (∀ z, ∃ x ∈ P, q x = z) ∧
      (∀ {x}, x ∈ P → (q x = 0 ↔ x ∈ I)) ∧
      (∀ {x y}, x ∈ P → y ∈ P → q ⁅x, y⁆ = ⁅q x, q y⁆) := by
  let S : LieSubalgebra ℚ V := ⟨P, hp⟩
  let J : LieIdeal ℚ S := ⟨I.comap S.toSubmodule.subtype, fun {x _} => hi x.2⟩
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (p := S.toSubmodule) (mk' J).toLinearMap
  have h (x : S) : q x = mk' J x := DFunLike.congr_fun hq x
  refine ⟨S ⧸ J, inferInstance, inferInstance, q, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, e⟩ := surjective_mk' J z
    exact ⟨_, x.2, (h x).trans e⟩
  · intro x hx
    exact (iff_of_eq (congrArg (· = 0) (h ⟨x, hx⟩))).trans (mk_eq_zero J)
  · intro x y hx hy
    let x' : S := ⟨x, hx⟩
    let y' : S := ⟨y, hy⟩
    change q ↑⁅x', y'⁆ = ⁅q ↑x', q ↑y'⁆
    rw [h, h, h]
    exact mk_bracket J x' y'

variable [CommRing R] [Poisson R] [Algebra ℚ R]

/-- The truncated positive Lie algebra as an abstract quotient. For
convenience `proj` extends the quotient projection to all polynomials;
its value is immaterial outside the positive part. -/
structure Cut (c : Seed R) (d : ℕ) (t : Trunc) where
  L : Type u
  [instLieRing : LieRing L]
  [instLieAlgebra : LieAlgebra ℚ L]
  proj : PolyHam d R →ₗ[ℚ] L
  surj : ∀ x, ∃ p ∈ c.W d 1 1, proj p = x
  zero_iff : ∀ {p}, p ∈ c.W d 1 1 → (proj p = 0 ↔ p ∈ c.discard d t)
  bracket : ∀ {p q}, p ∈ c.W d 1 1 → q ∈ c.W d 1 1 → proj (pb p q) = ⁅proj p, proj q⁆

namespace Cut

attribute [instance] instLieRing instLieAlgebra

variable {c : Seed R} {d : ℕ} {t : Trunc}

instance : Nonempty (Cut c d t) := by
  obtain ⟨L, r, a, p, s, z, b⟩ := quotient_model (V := AsLie (PolyHam d R))
    (c.W d 1 1) (c.discard d t) Seed.pb_positive Seed.pb_discard
  exact ⟨⟨L, p, s, z, b⟩⟩

open LieModule in
lemma lower_le {V : Type*} [LieRing V] [LieAlgebra ℚ V]
    (F : ℕ → Submodule ℚ V) (h₁ : F 1 = ⊤)
    (hb : ∀ i (x y : V), y ∈ F i → ⁅x, y⁆ ∈ F (i + 1)) (n : ℕ) :
    (lowerCentralSeries ℚ V V n).toSubmodule ≤ F (n + 1) := by
  induction n with
  | zero => rw [h₁]; exact le_top
  | succ n ih =>
    rw [lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, _, _, h, rfl⟩
    exact hb _ _ _ (ih h)

variable (J : Cut c d t) {p q : PolyHam d R} {i j : ℕ}

lemma eq_iff (hp : p ∈ c.W d 1 1) (hq : q ∈ c.W d 1 1) :
    J.proj p = J.proj q ↔ p - q ∈ c.discard d t := by
  rw [← J.zero_iff (Submodule.sub_mem _ hp hq), map_sub, sub_eq_zero]

lemma zero (hp : p ∈ c.discard d t) : J.proj p = 0 :=
  (J.zero_iff (Seed.discard_positive hp)).mpr hp

lemma high_zero (hp : p ∈ c.W d 1 (t.h + 1)) : J.proj p = 0 :=
  J.zero (Seed.high_discard hp)

/-- The induced weight filtration. -/
def F (i : ℕ) : Submodule ℚ J.L := (c.W d 1 i).map J.proj

lemma F_anti : Antitone J.F :=
  fun _ _ h => Submodule.map_mono (Seed.W_anti h)

lemma F_one : J.F 1 = ⊤ :=
  top_unique fun x _ => Submodule.mem_map.mpr (J.surj x)

lemma F_high : J.F (t.h + 1) = ⊥ := by
  refine bot_unique ?_
  intro x hx
  obtain ⟨_, h, rfl⟩ := Submodule.mem_map.mp hx
  exact J.high_zero h

lemma proj_mem (hp : p ∈ c.W d 1 i) : J.proj p ∈ J.F i :=
  Submodule.mem_map.mpr ⟨_, hp, rfl⟩

lemma F_surj {x : J.L} (hx : x ∈ J.F i) :
    ∃ p ∈ c.W d 1 i, p ∈ c.W d 1 1 ∧ J.proj p = x := by
  cases i with
  | zero =>
    obtain ⟨p, h, e⟩ := J.surj x
    exact ⟨p, Seed.W_anti (Nat.zero_le _) h, h, e⟩
  | succ i =>
    obtain ⟨p, h, e⟩ := Submodule.mem_map.mp hx
    exact ⟨p, h, Seed.W_anti (Nat.succ_pos _) h, e⟩

lemma F_bracket {x y : J.L} (hx : x ∈ J.F i) (hy : y ∈ J.F j) :
    ⁅x, y⁆ ∈ J.F (i + j) := by
  obtain ⟨p, hi, hp, rfl⟩ := J.F_surj hx
  obtain ⟨q, hj, hq, rfl⟩ := J.F_surj hy
  rw [← J.bracket hp hq]
  exact J.proj_mem (Seed.pb_mem_W hi hj)

lemma F_lower (n : ℕ) : (LieModule.lowerCentralSeries ℚ J.L J.L n).toSubmodule ≤ J.F (n + 1) :=
  lower_le _ J.F_one (fun i _ _ h => add_comm 1 i ▸ J.F_bracket (by rw [J.F_one]; trivial) h) n

lemma lower_nil : LieModule.lowerCentralSeries ℚ J.L J.L t.h = ⊥ :=
  (LieSubmodule.eq_bot_iff _).mpr fun _ h => (J.F_lower t.h |>.trans J.F_high.le) h

instance : LieRing.IsNilpotent J.L :=
  LieModule.IsNilpotent.mk _ J.lower_nil

/-! ### Finite dimension in the jet version -/

lemma high_monomial {M : ℕ} (w : t.width = some M)
    {m : Index d} (hm : t.h + M ≤ m.degree) {a : R} (ha : a ∈ c.A 1 1) :
    J.proj (nmono c.s m a) = 0 := by
  refine J.zero (nmono_mem_space ?_)
  rwa [t.atDeg_high w hm]

lemma top_of_generators {S : Submodule ℚ J.L}
    (base : ∀ b ∈ c.P 1, J.proj (MvPolynomial.C b) ∈ S)
    (normal : ∀ m, ∀ a ∈ c.A 1 1, J.proj (nmono c.s m a) ∈ S) :
    S = ⊤ := by
  refine top_unique ?_
  rw [← J.F_one]
  exact Submodule.map_le_iff_le_comap.mpr (space_le base normal)

lemma finiteDimensional {M : ℕ} (w : t.width = some M) : FiniteDimensional ℚ J.L := by
  have b := (c.pure_finite (t.h + 1)).image (fun x => J.proj (MvPolynomial.C x))
  have a := (Finsupp.finite_of_degree_lt (σ := Axis d) (t.h + M)).image2
    (fun m x => J.proj (nmono c.s m x)) (c.coeff_finite (t.h + 1))
  refine ⟨Submodule.fg_def.mpr ⟨_, b.union a, J.top_of_generators ?_ ?_⟩⟩
  · intro x hx
    refine high_map (fun x => J.proj (MvPolynomial.C x)) ?_ hx ?_
    · intro _ _; rw [map_add, map_add]
    · intro i _ x h
      rcases lt_or_ge i (t.h + 1) with lt | le
      · exact Submodule.subset_span (.inl ⟨x, ⟨_, lt, h⟩, rfl⟩)
      · rw [J.high_zero (Seed.C_mem_W (mem_high le h))]
        exact Submodule.zero_mem _
  · intro m x hx
    rcases le_or_gt (t.h + M) m.degree with hm | hm
    · rw [J.high_monomial w hm hx]
      exact Submodule.zero_mem _
    refine high_map (fun x => J.proj (nmono c.s m x)) ?_ hx ?_
    · intro _ _; rw [map_add, map_add]
    · intro i _ x h
      rcases lt_or_ge i (t.h + 1) with lt | le
      · exact Submodule.subset_span (.inr (Set.mem_image2_of_mem hm ⟨_, lt, h⟩))
      · rw [J.high_zero (Seed.nmono_mem_W m (mem_high le h))]
        exact Submodule.zero_mem _

end Cut
end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords
