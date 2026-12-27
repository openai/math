module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Defs
public import Mathlib.Tactic.NoncommRing
public import Mathlib.RingTheory.Nakayama
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.Tactic.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SquareLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Plant

/-!
# Transfer on the symmetric square of the punctured elliptic curve

Let R be the coordinate ring of an elliptic curve over ℚ with its origin
removed. Write A for the symmetric tensors in R ⊗ R over ℚ. For each r,
we construct a homomorphism GL(r, R) → GL(2r + w, A) for some w.
Its restriction to the diagonal is polynomially homotopic to g ↦ diag(g, g, 1).
The result is available as
`OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.transfers_sap`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Transfer

/-! ## Homotopy from a matrix representation -/

section

open Matrix Polynomial

abbrev Ix (k : ℕ) := (Unit ⊕ Unit) ⊕ Fin k

variable {k : ℕ}

abbrev l : Ix k := .inl (.inl ())
abbrev r : Ix k := .inl (.inr ())

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- A matrix representation over the symmetric pair ring.
Specializing at the diagonal, the representation has shape
```
[x  *  *]
[0  x  0]
[0  0  0]
```
in the three blocks, the last of size `k`. -/
structure Representation (k : ℕ) where
  mat : R →ₙ+* Matrix (Ix k) (Ix k) (SymPair R)
  entry (x : R) (i j : Ix k) : (i = l → j = l) →
    symPairDiag R (mat x i j) = if i = j ∧ (i = l ∨ i = r) then x else 0

variable {R}

namespace Representation

variable {n : ℕ}

abbrev size (k n : ℕ) := n + n + k * n

def ind : Ix k × Fin n ≃ Fin (size k n) :=
  let e : (Unit ⊕ Unit) × Fin n ≃ Fin (n + n) :=
    (Equiv.sumProdDistrib ..).trans
      ((Equiv.sumCongr (.punitProd _) (.punitProd _)).trans finSumFinEquiv)
  (Equiv.sumProdDistrib ..).trans
    ((Equiv.sumCongr e finProdFinEquiv).trans finSumFinEquiv)

variable (d : Representation R k)

def embed (a : Mat R n) : Mat (SymPair R) (size k n) :=
  of fun i j =>
    d.mat (a (ind.symm i).2 (ind.symm j).2) (ind.symm i).1 (ind.symm j).1

theorem embed_ind (a : Mat R n) (i j : Ix k) (s t : Fin n) :
    d.embed a (ind (i, s)) (ind (j, t)) = d.mat (a s t) i j := by
  simp [embed]

def rho : Mat R n →ₙ+* Mat (SymPair R) (size k n) where
  toFun := d.embed
  map_zero' := by ext i j : 2; simp [embed]
  map_add' a b := by ext i j : 2; simp [embed]
  map_mul' a b := by
    ext i j : 2
    obtain ⟨⟨i, s⟩, rfl⟩ := ind.surjective i
    obtain ⟨⟨j, t⟩, rfl⟩ := ind.surjective j
    rw [Matrix.mul_apply, ← ind.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [embed_ind, Matrix.mul_apply, _root_.map_sum, Matrix.sum_apply, _root_.map_mul]

variable (n)

def forward : SquareGL R n →* SquareGL (SymPair R) (size k n) :=
  MonoidHom.toHomUnits
  { toFun := fun g => 1 + d.rho (g.val - 1)
    map_one' := by simp
    map_mul' := by
      intro g h
      rw [Units.val_mul, show g.val * h.val - 1 =
        (g.val - 1) + (h.val - 1) + (g.val - 1) * (h.val - 1) by noncomm_ring,
        _root_.map_add, _root_.map_add, _root_.map_mul]
      noncomm_ring }

def a : SquareGL R n →* SquareGL R (size k n) :=
  (SquareGL.map (symPairDiag R).toRingHom _).comp (d.forward n)

section

omit [Algebra ℚ R]

variable (R k)

def b : SquareGL R n →* SquareGL R (size k n) :=
  (SquareGL.block R _ _).comp ((SquareGL.twice R n).prod 1)

variable {R k n}

theorem b_ind (g : SquareGL R n) (i j : Ix k) (s t : Fin n) :
    ((b k R n g).val - 1) (ind (i, s)) (ind (j, t)) =
      if i = j ∧ (i = l ∨ i = r) then (g.val - 1) s t else 0 := by
  change (Mat.block _ _ _ (Mat.block _ _ _ (g.val, g.val), 1) - 1) _ _ = _
  simp only [Matrix.sub_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases i with ((⟨⟩|⟨⟩)|i) <;> rcases j with ((⟨⟩|⟨⟩)|j) <;>
    simp [ind, l, r, Mat.block_LL, Mat.block_LR, Mat.block_RL, Mat.block_RR,
      -Fin.natAdd_eq_addNat, Matrix.one_apply]

end

variable {n}

theorem diff_ind (g : SquareGL R n) (i j : Ix k) (s t : Fin n) (h : i = l → j = l) :
    ((b k R n g).val - (d.a n g).val) (ind (i, s)) (ind (j, t)) = 0 := by
  rw [← sub_sub_sub_cancel_right _ _ 1, Matrix.sub_apply, b_ind]
  have e : (d.a n g).val - 1 =
      (d.embed (g.val - 1)).map (symPairDiag R).toRingHom := by
    change ((1 + d.embed (g.val - 1)).map _ - 1) = _
    rw [Matrix.map_add _ (_root_.map_add _)]
    simp
  rw [e, map_apply, embed_ind, sub_eq_zero]
  exact (d.entry _ _ _ h).symm

theorem diff_square (g h : SquareGL R n) :
    ((b k R n g).val - (d.a n g).val) * ((b k R n h).val - (d.a n h).val) = 0 := by
  ext i j : 2
  obtain ⟨⟨i, s⟩, rfl⟩ := ind.surjective i
  obtain ⟨⟨j, t⟩, rfl⟩ := ind.surjective j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  obtain ⟨⟨z, w⟩, rfl⟩ := ind.surjective z
  by_cases h : z = l
  · rw [diff_ind _ _ _ _ _ _ (fun _ => h), zero_mul]
  · rw [diff_ind d _ z j _ _ (fun h' => False.elim (h h')), mul_zero]

omit [Algebra ℚ R] in
private theorem blend_mul (a b c d : Mat R n) (h : (b - a) * (d - c) = 0) :
    C.mapMatrix (a * c) + (X : R[X]) • C.mapMatrix (b * d - a * c) =
      (C.mapMatrix a + (X : R[X]) • C.mapMatrix (b - a)) *
      (C.mapMatrix c + (X : R[X]) • C.mapMatrix (d - c)) := by
  have e : b * d - a * c = a * (d - c) + (b - a) * c := by
    rw [← add_zero (a * (d - c) + _), ← h]
    noncomm_ring
  rw [e, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, ← _root_.map_mul, ← _root_.map_mul, ← _root_.map_mul,
    ← _root_.map_mul, h, _root_.map_zero, smul_zero, smul_zero,
    add_zero, _root_.map_add, smul_add, add_assoc]

theorem transfers (d : Representation R k) : Transfers R := by
  intro n
  let H : SquareGL R n →* SquareGL R[X] (size k n) := MonoidHom.toHomUnits
    { toFun := fun g =>
        C.mapMatrix (d.a n g).val + (X : R[X]) •
          C.mapMatrix ((b k R n g).val - (d.a n g).val)
      map_one' := by simp
      map_mul' := by
        intro g h
        rw [_root_.map_mul, _root_.map_mul]
        exact blend_mul _ _ _ _ (d.diff_square g h) }
  have val (g) : (H g).val =
      C.mapMatrix (d.a n g).val + (X : R[X]) •
        C.mapMatrix ((b k R n g).val - (d.a n g).val) := rfl
  refine ⟨_, d.forward n, H, fun g => ?_, fun g => ?_⟩
  · change _ = d.a n g
    ext
    simp [SquareGL.map_val, val]
  · change _ = b k R n g
    ext
    simp [SquareGL.map_val, val]

end Representation

theorem transfers_split (s : R →ₐ[ℚ] SymPair R) (h : ∀ x, symPairDiag R (s x) = x) :
    Transfers R := by
  intro n
  let f : SquareGL R n →* SquareGL R (n + n + 0) :=
    (SquareGL.block R _ _).comp ((SquareGL.twice R n).prod 1)
  refine ⟨0, (SquareGL.map s.toRingHom _).comp f, (SquareGL.map C _).comp f,
    fun g => ?_, fun g => ?_⟩
  · ext
    simp [SquareGL.map_val, h]
  · change _ = f g
    ext
    simp [SquareGL.map_val]

open scoped TensorProduct

abbrev B (R : Type) [CommRing R] [Algebra ℚ R] := R ⊗[ℚ] R

abbrev fst : R →ₐ[ℚ] B R := Algebra.TensorProduct.includeLeft

variable (R)

/-- A dual frame for B as projective over SymPair, adapted along the diagonal.
The `l` summand will represent the conormal of the diagonal. -/
structure Frame (k : ℕ) where
  e : Ix k → B R
  f : Ix k → B R →ₗ[SymPair R] SymPair R
  sum (b : B R) : ∑ i, f i b • e i = b
  entry (x : R) (i j : Ix k) : (i = l → j = l) →
    symPairDiag R (f i (fst x * e j)) = if i = j ∧ (i = l ∨ i = r) then x else 0

variable {R}

namespace Frame

variable (d : Frame R k)

def representation : Representation R k where
  mat :=
    { toFun := fun x => of fun i j => d.f i (fst x * d.e j)
      map_zero' := by ext i j : 2; simp
      map_add' := by
        intro x y
        ext i j : 1
        simp only [Matrix.add_apply, of_apply, _root_.map_add, add_mul]
      map_mul' := by
        intro x y
        ext i j : 1
        simp only [of_apply, _root_.map_mul, mul_apply]
        conv_lhs =>
          rw [mul_assoc, ← d.sum (fst y * d.e j), Finset.mul_sum, _root_.map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm] }
  entry := d.entry

theorem transfers (d : Frame R k) : Transfers R := d.representation.transfers

end Frame

end

/-! ## A dual frame adapted to the diagonal -/

section

open scoped TensorProduct

variable {R : Type} [CommRing R] [Algebra ℚ R]

def σ : B R ≃ₐ[ℚ] B R := Algebra.TensorProduct.comm ℚ R R
abbrev snd : R →ₐ[ℚ] B R := Algebra.TensorProduct.includeRight
abbrev μ : B R →ₐ[ℚ] R := Algebra.TensorProduct.lmul' ℚ
abbrev I (R : Type) [CommRing R] [Algebra ℚ R] : Ideal (B R) := RingHom.ker μ

lemma mem_pair (x : B R) : x ∈ symPairSub R ↔ σ x = x := Iff.rfl

lemma σ_σ (x : B R) : σ (σ x) = x := (σ (R := R)).symm_apply_apply x
lemma σ_coe (x : SymPair R) : σ x.val = x.val := x.property

lemma μ_fst (x : R) : μ (fst x) = x := by simp
lemma μ_snd (x : R) : μ (snd x) = x := by simp

lemma μ_σ (x : B R) : μ (σ x) = μ x := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul a b => simp [σ, mul_comm]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

lemma μ_anti {x : B R} (h : σ x = -x) : μ x = 0 := by
  calc
    _ = (1/2 : ℚ) • (μ x + μ x) := by module
    _ = (1/2 : ℚ) • (μ x + μ (σ x)) := by rw [μ_σ]
    _ = 0 := by rw [h, map_neg, add_neg_cancel, smul_zero]

def minus : B R →ₗ[SymPair R] B R where
  toFun x := (1/2 : ℚ) • (x - σ x)
  map_add' x y := by rw [map_add]; module
  map_smul' a x := by
    change _ • (_ - σ (a.val * x)) = a.val * _
    rw [map_mul, σ_coe, mul_smul_comm, mul_sub]
    rfl

def plus : B R →ₗ[SymPair R] B R := LinearMap.id - minus

lemma minus_eq (x : B R) : minus x = (1/2 : ℚ) • (x - σ x) := rfl
lemma plus_eq (x : B R) : plus x = (1/2 : ℚ) • (x + σ x) := by
  change x - minus x = _
  rw [minus_eq]
  module

lemma σ_minus (x : B R) : σ (minus x) = -minus x := by
  rw [minus_eq, map_smul, map_sub, σ_σ]
  module

lemma σ_plus (x : B R) : σ (plus x) = plus x := by
  rw [plus_eq, map_smul, map_add, σ_σ, add_comm (σ x)]

lemma plus_add (x : B R) : plus x + minus x = x := sub_add_cancel x _

lemma μ_plus (x : B R) : μ (plus x) = μ x := by
  change μ (x - _) = _
  rw [map_sub, μ_anti (σ_minus x), sub_zero]

lemma minus_mul (x : B R) {d : B R} (hd : σ d = -d) :
    minus (x * d) = plus x * d := by
  rw [minus_eq, plus_eq, map_mul, hd, mul_neg, sub_neg_eq_add, smul_mul_assoc, add_mul]

lemma plus_mul (x : B R) {d : B R} (hd : σ d = -d) :
    plus (x * d) = minus x * d := by
  rw [plus_eq, minus_eq, map_mul, hd, mul_neg, ← sub_eq_add_neg, smul_mul_assoc, sub_mul]

lemma decomp {x : B R} (hx : μ x = 0) :
    ∃ k, ∃ a b : Fin k → B R,
      (∀ i, σ (a i) = -a i) ∧ (∀ i, σ (b i) = -b i) ∧ plus x = ∑ i, a i * b i := by
  obtain ⟨k, u, v, h⟩ := TensorProduct.exists_sum_tmul_eq x
  let b (i) := snd (v i) - fst (v i)
  have hb (i) : σ (b i) = -b i := by simp [b, σ]
  have he : x = ∑ i, fst (u i) * b i := by
    calc
      _ = x - fst (μ x) := by rw [hx, map_zero, sub_zero]
      _ = _ := by
        rw [h, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show μ (u i ⊗ₜ[ℚ] v i) = u i * v i by simp, map_mul]
        simp [b, mul_sub]
  refine ⟨k, fun i => minus (fst (u i)), b, fun i => σ_minus _, hb, ?_⟩
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => plus_mul _ (hb i)

lemma plus_mem_sq {x : B R} (hx : μ x = 0) : plus x ∈ I R ^ 2 := by
  obtain ⟨k, a, b, ha, hb, he⟩ := decomp hx
  rw [he, sq]
  exact Submodule.sum_mem _ (fun i _ => Ideal.mul_mem_mul (μ_anti (ha i)) (μ_anti (hb i)))

/-- Principalize along a neighborhood of the diagonal; generator `minus x`. -/
lemma nak (hfg : (I R).FG) (x : B R) (hx : x ∈ I R)
    (h : I R ≤ Ideal.span {x} ⊔ I R ^ 2) :
    ∃ c : B R, σ c = c ∧ μ c = 1 ∧ ∀ y ∈ I R, minus x ∣ c * y := by
  have h' : I R ≤ Ideal.span {minus x} ⊔ I R ^ 2 := by
    refine h.trans (sup_le ?_ le_sup_right)
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_sup.mpr
      ⟨minus x, Ideal.mem_span_singleton.mpr dvd_rfl, plus x, plus_mem_sq hx,
        (add_comm _ _).trans (plus_add x)⟩
  rw [sq] at h'
  obtain ⟨b, hb, hb'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := I R) hfg le_rfl h'
  change μ (b - 1) = 0 at hb
  rw [map_sub, map_one, sub_eq_zero] at hb
  refine ⟨σ b * b, by rw [map_mul, σ_σ, mul_comm],
    by rw [map_mul, μ_σ, hb, one_mul], fun y hy => ?_⟩
  rw [mul_assoc]
  refine dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp (hb' ?_)) _
  exact Submodule.smul_mem_pointwise_smul y b (I R) hy

variable [IsDomain (B R)]

lemma dual (d c : B R) (hd : σ d = -d) (hn : d ≠ 0) (hc : σ c = c)
    (h : ∀ y ∈ I R, d ∣ c * y) :
    ∃ f : B R →ₗ[SymPair R] SymPair R, ∀ y, d * (f y).val = c * minus y := by
  choose f hf using fun y => (h (minus y) (μ_anti (σ_minus y)))
  have mem (y) : σ (f y) = f y := by
    apply mul_left_cancel₀ hn
    rw [← hf]
    have e := congrArg σ (hf y)
    rw [map_mul, hc, σ_minus, map_mul, hd, neg_mul, mul_neg, neg_inj] at e
    exact e.symm
  refine ⟨⟨⟨fun y => ⟨f y, mem y⟩, ?_⟩, ?_⟩, fun y => (hf y).symm⟩
  · intro y z
    apply Subtype.ext
    apply mul_left_cancel₀ hn
    change d * f (y + z) = d * (f y + f z)
    rw [mul_add, ← hf, ← hf, ← hf, map_add, mul_add]
  · intro a y
    apply Subtype.ext
    apply mul_left_cancel₀ hn
    change d * f (a • y) = d * (a • f y)
    rw [mul_smul_comm, ← hf, ← hf, map_smul, mul_smul_comm]

def unitPart : B R →ₗ[SymPair R] SymPair R where
  toFun x := ⟨plus x, σ_plus x⟩
  map_add' x y := Subtype.ext (map_add plus x y)
  map_smul' a x := Subtype.ext (map_smul plus a x)

def remainder (z : B R) (hz : σ z = -z) : B R →ₗ[SymPair R] SymPair R where
  toFun x := ⟨minus x * z, (mem_pair _).mpr (by rw [map_mul, σ_minus, hz, neg_mul_neg])⟩
  map_add' x y := Subtype.ext (show minus _ * z = _ from by rw [map_add, add_mul]; rfl)
  map_smul' a x := Subtype.ext (show minus _ * z = _ from by rw [map_smul, smul_mul_assoc]; rfl)

lemma transfers_local (d c : B R) (hd : σ d = -d) (hn : d ≠ 0)
    (hc : σ c = c) (hc1 : μ c = 1)
    (h : ∀ y ∈ I R, d ∣ c * y) :
    Transfers R := by
  obtain ⟨f, hf⟩ := dual d c hd hn hc h
  obtain ⟨k, a, b, ha, hb, he⟩ := decomp (show μ (1 - c) = 0 by
    rw [map_sub, map_one, hc1, sub_self])
  rw [plus_eq, map_sub, map_one, hc, show (1/2 : ℚ) • (1 - c + (1 - c)) = 1 - c by module] at he
  let e : Ix k → B R := Sum.elim (Sum.elim (fun _ => d) (fun _ => 1)) b
  apply Frame.transfers (k := k)
  refine
    { e := e
      f := Sum.elim (Sum.elim (fun _ => f) (fun _ => unitPart)) (fun i => remainder _ (ha i))
      sum := ?_
      entry := ?_ }
  · intro x
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    change (f x).val * d + plus x * 1 + ∑ i, (minus x * a i) * b i = x
    rw [mul_comm _ d, hf, mul_one]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← he, mul_sub, mul_one, mul_comm (minus x)]
    exact (show _ = plus x + minus x by abel).trans (plus_add x)
  · rintro x ((i | i) | i) j hj
    · obtain rfl := hj rfl
      rw [_root_.ite_eq_left ⟨rfl, Or.inl rfl⟩]
      change μ (f (fst x * d)).val = x
      have hf' : (f (fst x * d)).val = c * plus (fst x) := by
        apply mul_left_cancel₀ hn
        rw [hf, minus_mul _ hd, ← mul_assoc, mul_comm _ d]
      rw [hf', map_mul, μ_plus, hc1, μ_fst, one_mul]
    · change μ (plus (fst x * e j)) = _
      rw [μ_plus, map_mul, μ_fst]
      rcases j with ((j | j) | j)
      · simp [e, μ_anti hd]
      · simp [e, r]
      · simp [e, μ_anti (hb j)]
    · change μ (_ * a i) = _
      rw [map_mul, μ_anti (ha i), mul_zero]
      simp [l, r]

theorem transfers (hfg : (I R).FG) (h : ∃ x ∈ I R, I R ≤ Ideal.span {x} ⊔ I R ^ 2) :
    Transfers R := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨c, hc, hc1, h⟩ := nak hfg x hx hx'
  by_cases hn : minus x = 0
  · -- Degenerate case of trivial involution.
    have nontriv : Nontrivial R := fst.toRingHom.domain_nontrivial
    have hc0 : c ≠ 0 := by intro e; rw [e, map_zero] at hc1; exact zero_ne_one hc1
    have hall (b : B R) : σ b = b := by
      have h' := h (σ b - b) (show μ _ = 0 by rw [map_sub, μ_σ, sub_self])
      rw [hn, zero_dvd_iff, mul_eq_zero] at h'
      exact sub_eq_zero.mp (h'.resolve_left hc0)
    exact transfers_split (fst.codRestrict _ fun _ => hall _) μ_fst
  · exact transfers_local _ _ (σ_minus x) hn hc hc1 h

end

/-! ## The case of the punctured elliptic curve -/

section

open BSD Common Plate AlgebraicGeometry
open scoped TensorProduct

variable (G : GS ℚ) [G.IsSmooth] (hdim : G.dim = 1)
variable {R : Type} [CommRing R] [Algebra ℚ R]

include hdim in
lemma one_eqn (I : Ideal R) (hI : I ^ 2 = ⊥)
    (x : G.reductionKernel I) :
    ∃ m ∈ I, ∀ {T : Type} [CommRing T] [Algebra ℚ T] (f : R →ₐ[ℚ] T),
      f m = 0 → G.mapPts f x.val = 0 := by
  obtain ⟨t, rfl⟩ := (G.sqLog I hI).symm.surjective x
  have pure : ∃ m v, t = m ⊗ₜ[ℚ] v := by
    obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp (G.finrank_lie.trans hdim)
    apply TensorProduct.exists_eq_tmul_of_forall
    intro a b w y
    obtain ⟨s, rfl⟩ := hv w
    obtain ⟨t, rfl⟩ := hv y
    exact ⟨s • a + t • b, v, by simp [TensorProduct.add_tmul, TensorProduct.smul_tmul']⟩
  obtain ⟨m, v, rfl⟩ := pure
  refine ⟨m, m.property, ?_⟩
  intro T _ _ f hf
  apply Eq.trans (b := G.mapPts f ((G.sqLog I hI).symm ((0 : I) ⊗ₜ[ℚ] v)).val) _ (by simp)
  simp only [G.sqLog_symm_tmul, GS.mapPts, G.map_map]
  apply G.map_congr
  exact RingHom.ext fun z => by simp [DualNum.evalSq_apply, hf]

include hdim in
lemma zero_mod_span (I : Ideal R) (x : G.pts R) (hx : x ∈ G.reductionKernel I) :
    ∃ d ∈ I, x ∈ G.reductionKernel (Ideal.span {d} ⊔ I ^ 2) := by
  let q := Ideal.Quotient.mkₐ ℚ (I ^ 2)
  let J := I.map q
  have hJ : J ^ 2 = ⊥ := by
    rw [show J ^ 2 = _ from (Ideal.map_pow q I 2).symm]
    exact Ideal.map_quotient_self _
  have hx' : G.mapPts q x ∈ G.reductionKernel J :=
    GS.map_mem_modKer (I := I) (J := J) _ q.comp_algebraMap
      (fun _ h => Ideal.mem_map_of_mem q h) hx
  obtain ⟨m, hm, hm'⟩ := one_eqn G hdim J hJ ⟨_, hx'⟩
  obtain ⟨d, hd, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hm
  refine ⟨d, hd, ?_⟩
  have le : I ^ 2 ≤ Ideal.span {d} ⊔ I ^ 2 := le_sup_right
  have hd' : d ∈ Ideal.span {d} ⊔ I ^ 2 :=
    (show Ideal.span {d} ≤ _ from le_sup_left) (Ideal.mem_span_singleton_self d)
  let f := Ideal.Quotient.factorₐ ℚ le
  have hz : G.mapPts f (G.mapPts q x) = 0 :=
    hm' f (Ideal.Quotient.eq_zero_iff_mem.mpr hd')
  rw [G.mapPts_mapPts] at hz
  exact hz

include hdim in
lemma diagonal (p : G.pts R)
    (hp : ∀ {T : Type} [CommRing T] [Algebra ℚ T] (i j : R →ₐ[ℚ] T),
      G.mapPts i p = G.mapPts j p → i = j) :
    ∃ d ∈ I R, I R ≤ Ideal.span {d} ⊔ I R ^ 2 := by
  let x := G.mapPts fst p - G.mapPts snd p
  have iff (J : Ideal (B R)) :
      x ∈ G.reductionKernel J ↔
        (Ideal.Quotient.mkₐ ℚ J).comp fst = (Ideal.Quotient.mkₐ ℚ J).comp snd := by
    change G.mapPts (Ideal.Quotient.mkₐ ℚ J) (_ - _) = 0 ↔ _
    rw [map_sub, sub_eq_zero, G.mapPts_mapPts, G.mapPts_mapPts]
    exact ⟨hp _ _, fun e => by rw [e]⟩
  have hx : x ∈ G.reductionKernel (I R) := by
    rw [iff]
    refine AlgHom.ext fun y => Ideal.Quotient.eq.mpr ?_
    change μ (fst y - snd y) = 0
    rw [map_sub, μ_fst, μ_snd, sub_self]
  obtain ⟨d, hd, hd'⟩ := zero_mod_span G hdim (I R) x hx
  let q := Ideal.Quotient.mkₐ ℚ (Ideal.span {d} ⊔ I R ^ 2)
  have h : q.comp fst = q.comp snd := (iff _).mp hd'
  have e : q = (q.comp fst).comp μ := by
    apply Algebra.TensorProduct.ext
    · refine AlgHom.ext fun y => ?_
      change q (fst y) = q (fst (μ (fst y)))
      rw [μ_fst]
    · refine AlgHom.ext fun y => ?_
      change q (snd y) = q (fst (μ (snd y)))
      rw [μ_snd]
      exact DFunLike.congr_fun h.symm y
  refine ⟨d, hd, fun z hz => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change q z = 0
  rw [e, AlgHom.comp_apply, show μ z = 0 from hz, map_zero]

open scoped P6.RegImage

lemma domain (E : EC ℚ) : IsDomain (B E.sap.S) := by
  let X := E.sap.obj.space
  let XX := X.prod X
  let p : X.pts E.sap.S := Sch.specId E.sap.a
  have hp : X.Univ p := Sch.univ_specId E.sap.a
  have aff : X.Aff := hp.aff
  have hXX : AlgebraicGeometry.IsIntegral XX.scheme.left := by
    have hn : Nonempty XX.scheme.left :=
      ⟨XX.probe (show XX.pts E.sap.S from (p,p)) Classical.ofNonempty⟩
    have hU : AlgebraicGeometry.IsIntegral (E.qp.prod E.qp).space.scheme.left :=
      GS.integral_of_smooth_conn (E.toGS.prod E.toGS)
    have him := QP.Hom.prop_prod E.sap.ι E.sap.ι (@IsOpenImmersion)
      inferInstance inferInstance
    exact isIntegral_of_isOpenImmersion (E.sap.ι.prod E.sap.ι).hom.scheme.left
  let e : XX.Func ≃ₐ[ℚ] B E.sap.S :=
    (X.prodFuncEquiv X).trans (Algebra.TensorProduct.congr hp.algEquiv hp.algEquiv)
  have : IsDomain XX.Func := Sch.domain_func
  exact e.symm.injective.isDomain _

theorem transfers_sap (E : EC ℚ) : Transfers E.sap.S := by
  have := domain E
  apply transfers
  · have : Algebra.FiniteType ℚ E.sap.S := E.sap.toAffChart.finiteType
    have : Algebra.FiniteType ℚ (B E.sap.S) := this.trans inferInstance
    have : IsNoetherianRing (B E.sap.S) := Algebra.FiniteType.isNoetherianRing ℚ _
    exact IsNoetherian.noetherian _
  · apply diagonal E.toGS E.dim_eq_one E.sap.pt
    intro T _ _ i j h
    exact AlgHom.coe_ringHom_injective <| E.sap.toAffChart.map_inj
      (hi := i.comp_algebraMap) (hj := j.comp_algebraMap) h

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Transfer
