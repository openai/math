module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Euler
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Minor
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp

/-!
# Basis factors at fixed points

Numerical Euler and Vandermonde identities in the localization
calculation. We use `vand` with the opposite order of differences
to Δ in the manuscript, making the downward basis multiplier simply 1/vand.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

variable {n r : ℕ} {E K : Type} [Field K]

def vand (f : Fin r → K) : K :=
  ∏ i, ∏ j, if i < j then f j - f i else 1

lemma vand_ne {f : Fin r → K} (h : Function.Injective f) :
    vand f ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split
  · rename_i hi; exact sub_ne_zero.mpr (fun e => hi.ne' (h e))
  · exact one_ne_zero

lemma vand_one (f : Fin 1 → K) : vand f = 1 := by simp [vand]

lemma vand_perm (f : Fin r → K) (σ : Equiv.Perm (Fin r)) :
    vand (f ∘ σ) = (σ.sign : ℤ) * vand f := by
  have v (g : Fin r → K) : vand g = (Matrix.vandermonde g).det := by
    rw [Matrix.det_vandermonde, vand]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  rw [v, v]
  exact Matrix.det_permute σ (Matrix.vandermonde f)

lemma vand_neg (f : Fin r → K) :
    vand (-f) = (-1) ^ r.choose 2 * vand f := by
  have card (m : ℕ) : ∑ i : Fin m, i.val = m.choose 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, Nat.choose]
      simpa [add_comm] using congrArg (· + m) ih
  have h : ∏ i : Fin r, ∏ j, (if i < j then (-1 : K) else 1) = (-1) ^ r.choose 2 := by
    rw [Finset.prod_comm, ← card, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter, Finset.prod_const]
    rw [show Finset.univ.filter (· < i) = Finset.Iio i by ext; simp, Fin.card_Iio]
  rw [← h, vand, vand, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases e : i < j <;> simp [e, sub_eq_add_neg, add_comm]

lemma prod_cross (f : Fin r → K) :
    ∏ i, ∏ j, (if j = i then 1 else f i - f j) = vand f * vand (-f) := by
  rw [vand, vand]
  conv_rhs => lhs; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy j i with e|e|e
  · simp [e, e.ne, e.not_gt]
  · simp [e]
  · simp [e, e.ne', e.not_gt, sub_eq_add_neg, add_comm]

/-- Rank-one downward Euler class. -/
def atom (z : Fin n → K) (i : Fin n) : K :=
  Fix.eg z {i}

lemma atom_eq (z : Fin n → K) (i : Fin n) :
    atom z i = ∏ j, if j = i then 1 else z i - z j := by
  rw [atom, Fix.eg, Finset.prod_singleton]
  rw [show ({i} : Finset (Fin n))ᶜ = Finset.univ.filter (· ≠ i) by ext; simp]
  simp [Finset.prod_filter]

lemma prod_atom (z : Fin n → K) {g : Fin r → Fin n} (hg : Function.Injective g)
    {I : Finset (Fin n)} (hi : Set.range g = I) :
    ∏ a, atom z (g a) =
      Fix.eg z I * (vand (z ∘ g) * vand (-(z ∘ g))) := by
  have mem (a) : g a ∈ I := show g a ∈ (I : Set _) from hi ▸ ⟨a, rfl⟩
  have reindex (f : Fin n → K) : ∏ a, f (g a) = ∏ i ∈ I, f i := by
    refine Finset.prod_bij (fun a _ => g a) (fun _ _ => mem _) (fun _ _ _ _ e => hg e) ?_
      (fun _ _ => rfl)
    intro i h
    obtain ⟨a, rfl⟩ : i ∈ Set.range g := hi.symm ▸ h
    exact ⟨a, Finset.mem_univ _, rfl⟩
  rw [Fix.eg, ← reindex, ← prod_cross, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [atom_eq, ← Finset.prod_mul_prod_compl I, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun j hj =>
      ite_eq_right (fun (e : j = g a) => Finset.mem_compl.mp hj (e.symm ▸ mem a))
  · rw [← reindex]
    simp [hg.eq_iff]

variable (z : E → Fin n → K) (s : Step n E) {A B : Word n E}

/-- One basis multiplier. -/
def basisAtom (i : s.Idx) : K :=
  let v := vand (z s.factor ∘ inc i)
  if s.down then v⁻¹ else Fix.eg (z s.factor) i.val * v

/-- Basis multiplier at a fixed chain. -/
def basisFactor (a : Idxs A) : K :=
  ∏ j, basisAtom z (A.get j) (a j)

lemma basis_join (a : Idxs A) (b : Idxs B) :
    basisFactor z (Idxs.join A B (a, b)) = basisFactor z a * basisFactor z b :=
  Idxs.prod_join (basisAtom z) _

lemma basis_nil (a : Idxs ([] : Word n E)) : basisFactor z a = 1 :=
  Fin.prod_univ_zero _

lemma basis_single (i : s.Idx) : basisFactor z (Idxs.singleton s i) = basisAtom z s i :=
  Idxs.prod_singleton _ _ _

lemma basis_rename {E' : Type} (w : E' → Fin n → K) (e : E → E') (a : Idxs A) :
    basisFactor w (Idxs.rename e A a) = basisFactor (w ∘ e) a :=
  Idxs.prod_rename (basisAtom w) _ _

lemma map_basis {L : Type} [Field L] (f : K →+* L) (a : Idxs A) :
    f (basisFactor z a) = basisFactor (fun σ => f ∘ z σ) a := by
  simp [basisFactor, basisAtom, vand, Fix.eg, apply_ite f]

variable {z}

lemma basisAtom_ne (hz : ∀ e, Function.Injective (z e)) (i : s.Idx) :
    basisAtom z s i ≠ 0 := by
  have v := vand_ne ((hz s.factor).comp (inc_mono i).injective)
  cases h : s.down <;> simp [basisAtom, h, v, Fix.eg_ne_zero (hz _)]

lemma basis_ne (hz : ∀ e, Function.Injective (z e)) (a : Idxs A) :
    basisFactor z a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => basisAtom_ne _ hz _

lemma basisAtom_pair (hz : ∀ e, Function.Injective (z e)) (i : s.Idx) :
    basisAtom z s i * basisAtom z s.rev i = Fix.eg (z s.factor) i.val := by
  have v := vand_ne ((hz s.factor).comp (inc_mono i).injective)
  cases h : s.down
  · simp [basisAtom, h, v]
  · rw [mul_comm]
    simp [basisAtom, h, v]

variable (z)

def tintStep : ℕ :=
  s.rank.choose 2 + if s.down then 0 else s.dim

def tint (A : Word n E) : ℕ :=
  ∑ j : Fin A.length, tintStep (A.get j)

/-- Diagonal weight at a point of the exterior factor. -/
def paintStep (i : s.Idx) : K :=
  let x := ∏ a, atom (z s.factor) (inc i a)
  if s.down then x else x⁻¹

def paint (a : Idxs A) : K :=
  ∏ j, paintStep z (A.get j) (a j)

variable {z}

lemma factor_paint (hz : ∀ e, Function.Injective (z e)) (i : s.Idx) :
    Fix.factor z s i = paintStep z s i * (-1) ^ tintStep s * basisAtom z s i ^ 2 := by
  have v := vand_ne ((hz s.factor).comp (inc_mono i).injective)
  have e := Fix.eg_ne_zero (hz s.factor) i.val
  simp only [Fix.factor, paintStep, tintStep, basisAtom,
    prod_atom _ (inc_mono i).injective (range_inc i), vand_neg, pow_add]
  split
  · field_simp
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  · field_simp

lemma total_paint (hz : ∀ e, Function.Injective (z e)) (a : Idxs A) :
    Fix.total z a = paint z a * (-1) ^ tint A * basisFactor z a ^ 2 := by
  simp only [Fix.total, factor_paint _ hz, Finset.prod_mul_distrib, Finset.prod_pow,
    Finset.prod_pow_eq_pow_sum]
  rfl

private lemma prod_diagonal {ι : Type} [Fintype ι] {T : ι → Type}
    [∀ i, DecidableEq (T i)] [DecidableEq (∀ i, T i)]
    (d : ∀ i, T i → K) (x y : ∀ i, T i) :
    (∏ i, Matrix.diagonal (d i) (x i) (y i)) =
      Matrix.diagonal (fun z => ∏ i, d i (z i)) x y := by
  rw [Matrix.diagonal_apply]
  split
  · subst y; simp
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

private lemma compound_diagonal (d : Fin n → K) :
    compound r (Matrix.diagonal d) =
      Matrix.diagonal (fun i => ∏ a, d (inc i a)) := by
  have h := copies_mul_antisym (r := r) (Matrix.diagonal d)
  rw [show copies r (Matrix.diagonal d) =
      Matrix.diagonal (fun z => ∏ i, d (z i)) from
        Matrix.ext fun x y => prod_diagonal (fun _ => d) x y] at h
  ext i j
  have e := Matrix.ext_iff.mpr h (inc i) j
  rw [Matrix.diagonal_mul, Matrix.mul_apply] at e
  simpa [antisym_inc, Matrix.diagonal_apply] using e.symm

private lemma atom_ne (hz : ∀ e, Function.Injective (z e)) (e i) :
    atom (z e) i ≠ 0 := Fix.eg_ne_zero (hz e) _

lemma paint_rho (hz : ∀ e, Function.Injective (z e)) :
    ∃ g : D n E K, ∀ A, rho A g = Matrix.diagonal (paint z) := by
  let g : D n E K := fun e => {
    val := Matrix.diagonal (atom (z e))
    inv := Matrix.diagonal (fun i => (atom (z e) i)⁻¹)
    val_inv := by simp [atom_ne hz]
    inv_val := by simp [atom_ne hz]
  }
  have h (s : Step n E) : exterior s g = Matrix.diagonal (paintStep z s) := by
    rw [exterior, leg]
    split
    · rename_i hs
      change compound _ (Matrix.diagonal _) = _
      rw [compound_diagonal]
      simp [paintStep, hs]
    · rename_i hs
      change compound _ (Matrix.diagonal _).transpose = _
      rw [Matrix.diagonal_transpose, compound_diagonal]
      simp [paintStep, hs]
  refine ⟨g, fun A => ?_⟩
  ext a b
  simp only [rho, Matrix.of_apply, h]
  exact prod_diagonal (fun j => paintStep z (A.get j)) a b

lemma Intertwines.paint_eq (hz : ∀ e, Function.Injective (z e)) {f : Mat A B K}
    (hf : Intertwines f) {b a} (hne : f b a ≠ 0) : paint z a = paint z b := by
  obtain ⟨g, hg⟩ := paint_rho hz
  have h := Matrix.ext_iff.mpr (hf g) b a
  rw [hg, hg, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h
  exact mul_left_cancel₀ hne h.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
