module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl.Vectors

/-!
# Multiplication-table check

`AlgebraOK` precisely checks that the coded operations are those on a
commutative ℚ-algebra in some basis (`Fits`; see `construct` for building
the algebra itself). `RowsOK` does likewise for a list of endomorphisms,
additionally required pairwise distinct.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
open Module FP

/-! The degree n is a separate argument throughout, so no dependent
rewriting is needed when building up a certificate. -/

/-- Unit; products of basis elements. -/
abbrev Table := Element × List (List Element)

def prodEntry (t : Table) (i j : ℕ) : Element :=
  (t.2.getD i []).getD j []

def constV (n : ℕ) (t : Table) (q : ℚ) : Element :=
  scale n q t.1

def mulV (n : ℕ) (t : Table) (x y : Element) : Element :=
  sumV n (fun i => sumV n (fun j =>
    scale n (atE x i * atE y j) (prodEntry t i j)))

def powerV (n : ℕ) (t : Table) (x : Element) (k : ℕ) : Element :=
  (mulV n t x)^[k] t.1

def AlgebraOK (n : ℕ) (t : Table) : Prop :=
  (AllLt n fun i => EqV n (mulV n t t.1 (std n i)) (std n i)) ∧
  (AllLt n fun i => AllLt n fun j => EqV n
    (mulV n t (std n i) (std n j)) (mulV n t (std n j) (std n i))) ∧
  (AllLt n fun i => AllLt n fun j => AllLt n fun k => EqV n
    (mulV n t (mulV n t (std n i) (std n j)) (std n k))
    (mulV n t (std n i) (mulV n t (std n j) (std n k))))

section
variable {α : Type} [Code α]

@[fun_prop] theorem r_prodEntry {t : α → Table} {i j : α → ℕ}
    (ht : R t) (hi : R i) (hj : R j) : R (fun s => prodEntry (t s) (i s) (j s)) := by
  unfold prodEntry; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_constV {n : α → ℕ} {t : α → Table} {q : α → ℚ}
    (hn : R n) (ht : R t) (hq : R q) : R (fun s => constV (n s) (t s) (q s)) := by
  unfold constV; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_mulV {n : α → ℕ} {t : α → Table} {x y : α → Element}
    (hn : R n) (ht : R t) (hx : R x) (hy : R y) : R (fun s => mulV (n s) (t s) (x s) (y s)) := by
  unfold mulV; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_powerV {n k : α → ℕ} {t : α → Table} {x : α → Element}
    (hn : R n) (ht : R t) (hx : R x) (hk : R k) : R (fun s => powerV (n s) (t s) (x s) (k s)) := by
  unfold powerV; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_AlgebraOK {n : α → ℕ} {t : α → Table}
    (hn : R n) (ht : R t) : R (fun s => AlgebraOK (n s) (t s)) := by
  unfold AlgebraOK; with_reducible_and_instances fun_prop

end

variable {n : ℕ} {t : Table}

section
variable {M : Type} [AddCommGroup M] [Module ℚ M]

private lemma eval_mulV (b : Basis (Fin n) ℚ M) (μ : M →ₗ[ℚ] M →ₗ[ℚ] M)
    (hm : ∀ i j : Fin n, decode b (prodEntry t i j) = μ (b i) (b j))
    (x y : Element) :
    decode b (mulV n t x y) = μ (decode b x) (decode b y) := by
  conv_rhs => unfold decode
  simp_rw [mulV, decode_sumV, decode_scale, hm]
  rw [map_sum μ, LinearMap.sum_apply]
  simp_rw [map_sum, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

end

variable {B : Type} [CommRing B] [Algebra ℚ B] {b : Basis (Fin n) ℚ B}

structure Fits (b : Basis (Fin n) ℚ B) (t : Table) : Prop where
  one : decode b t.1 = 1
  mul (x y : Element) : decode b (mulV n t x y) = decode b x * decode b y

lemma Fits.const (h : Fits b t) (q : ℚ) :
    decode b (constV n t q) = algebraMap ℚ B q := by
  simp [constV, h.one, Algebra.algebraMap_eq_smul_one]

lemma Fits.power (h : Fits b t) (x : Element) (k : ℕ) :
    decode b (powerV n t x k) = decode b x ^ k := by
  unfold powerV
  induction k with
  | zero => simp [h.one]
  | succ k ih => rw [Function.iterate_succ_apply', h.mul, ih, pow_succ']

lemma Fits.algebraOK (h : Fits b t) : AlgebraOK n t := by
  simp [AlgebraOK, lt_fin, eqV_iff b, h.mul, h.one, mul_assoc]
  exact fun i j => mul_comm _ _

lemma table_exists (b : Basis (Fin n) ℚ B) : ∃ t, Fits b t := by
  let s := List.ofFn fun i => List.ofFn fun j => encode b (b i * b j)
  refine ⟨(encode b 1, s), decode_encode .., ?_⟩
  exact eval_mulV b (LinearMap.mul ℚ B) (by simp [prodEntry, s])

section
variable {M : Type} [AddCommGroup M] [Module ℚ M]

/-- Extending a multilinear identity off the basis, one slot at a time. -/
lemma basis_extend (b : Basis (Fin n) ℚ M) {P : M → Prop}
    (hb : ∀ i, P (b i)) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (q : ℚ) x, P x → P (q • x)) (x : M) : P x := by
  have h : x ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
  exact Submodule.span_induction (fun _ ⟨i, e⟩ => e ▸ hb i) hz
    (fun x y _ _ => ha x y) (fun q x _ => hs q x) h

private theorem construct (b : Basis (Fin n) ℚ M) (ok : AlgebraOK n t) :
    ∃ B : Type, ∃ _ : CommRing B, ∃ _ : Algebra ℚ B,
      ∃ b : Basis (Fin n) ℚ B, Fits b t := by
  let e := decode b t.1
  let μ : M →ₗ[ℚ] M →ₗ[ℚ] M := b.constr ℚ fun i =>
    b.constr ℚ fun j => decode b (prodEntry t i j)
  have hm := eval_mulV (t := t) b μ (by simp [μ])
  simp_rw [AlgebraOK, lt_fin, eqV_iff b, hm, decode_std] at ok
  obtain ⟨un, co, ass⟩ := ok
  have hu (x) : μ e x = x := by
    induction x using basis_extend b
    · exact un _
    all_goals simp [*]
  have hc (x y) : μ x y = μ y x := by
    induction x using basis_extend b
    · induction y using basis_extend b
      · exact co _ _
      all_goals simp [*]
    all_goals simp [*]
  have ha (x y z) : μ (μ x y) z = μ x (μ y z) := by
    clear hc co
    induction x using basis_extend b
    · induction y using basis_extend b
      · induction z using basis_extend b
        · exact ass _ _ _
        all_goals simp [*]
      all_goals simp [*]
    all_goals simp [*]
  let : CommRing M := {
    (inferInstance : AddCommGroup M) with
    mul := fun x y => μ x y
    one := e
    mul_assoc := ha
    one_mul := hu
    mul_one := fun x => (hc x e).trans (hu x)
    mul_comm := hc
    zero_mul := fun x => (hc 0 x).trans (map_zero _)
    mul_zero := fun x => map_zero _
    left_distrib := fun x y z => map_add _ _ _
    right_distrib := fun x y z => DFunLike.congr_fun (map_add μ x y) z
  }
  let : Algebra ℚ M := Algebra.ofModule
    (fun q x y => DFunLike.congr_fun (map_smul μ q x) y)
    (fun q x y => map_smul (μ x) q y)
  exact ⟨M, _, _, b, rfl, hm⟩

end

theorem AlgebraOK.exists_basis (ok : AlgebraOK n t) :
    ∃ B : Type, ∃ _ : CommRing B, ∃ _ : Algebra ℚ B,
      ∃ b : Basis (Fin n) ℚ B, Fits b t :=
  construct (Pi.basisFun ..) ok

/-! ### Endomorphism rows -/

abbrev Rows := List (List Element)

def rowEntry (r : Rows) (i j : ℕ) : Element :=
  (r.getD i []).getD j []

def row (n : ℕ) (r : Rows) (i : ℕ) (x : Element) : Element :=
  sumV n fun j => scale n (atE x j) (rowEntry r i j)

def RowsOK (n : ℕ) (t : Table) (r : Rows) : Prop :=
  (AllLt n fun i => EqV n (row n r i t.1) t.1 ∧
    (AllLt n fun j => AllLt n fun k => EqV n
      (row n r i (mulV n t (std n j) (std n k)))
      (mulV n t (row n r i (std n j)) (row n r i (std n k))))) ∧
  (AllLt n fun i => AllLt n fun j => Imp
    (AllLt n fun k => EqV n (row n r i (std n k)) (row n r j (std n k)))
    (i = j))

section
variable {α : Type} [Code α]

@[fun_prop] theorem r_rowEntry {r : α → Rows} {i j : α → ℕ}
    (hr : R r) (hi : R i) (hj : R j) : R (fun s => rowEntry (r s) (i s) (j s)) := by
  unfold rowEntry; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_row {n i : α → ℕ} {r : α → Rows} {x : α → Element}
    (hn : R n) (hr : R r) (hi : R i) (hx : R x) : R (fun s => row (n s) (r s) (i s) (x s)) := by
  unfold row; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_RowsOK {n : α → ℕ} {t : α → Table} {r : α → Rows}
    (hn : R n) (ht : R t) (hr : R r) : R (fun s => RowsOK (n s) (t s) (r s)) := by
  unfold RowsOK; with_reducible_and_instances fun_prop

end

variable {r : Rows}

def RowFit (b : Basis (Fin n) ℚ B) (g : Fin n → B →ₐ[ℚ] B) (r : Rows) : Prop :=
  ∀ i : Fin n, ∀ x, decode b (row n r i x) = g i (decode b x)

private lemma eval_row (f : B →ₗ[ℚ] B) (i : Fin n)
    (h : ∀ j : Fin n, decode b (rowEntry r i j) = f (b j)) (x : Element) :
    decode b (row n r i x) = f (decode b x) := by
  conv_rhs => unfold decode
  simp [row, h]

lemma rows_exists (b : Basis (Fin n) ℚ B) (g : Fin n → B →ₐ[ℚ] B) :
    ∃ r, RowFit b g r := by
  refine ⟨List.ofFn fun i => List.ofFn fun j => encode b (g i (b j)), fun i x => ?_⟩
  exact eval_row (g i).toLinearMap i (by simp [rowEntry]) x

lemma RowFit.rowsOK {g : Fin n → B →ₐ[ℚ] B} (h : RowFit b g r)
    (hb : Fits b t) (hi : Function.Injective g) : RowsOK n t r := by
  unfold RowFit at h
  simp [RowsOK, lt_fin, eqV_iff b, hb.mul, h, hb.one, Imp, Fin.val_inj]
  intro i j hij
  apply hi
  have e : (g i).toLinearMap = (g j).toLinearMap := b.ext hij
  exact AlgHom.toLinearMap_injective e

lemma RowsOK.sound (ok : RowsOK n t r) (hb : Fits b t) :
    ∃ g, RowFit b g r ∧ Function.Injective g := by
  let f (i : Fin n) : B →ₗ[ℚ] B := b.constr ℚ fun j => decode b (rowEntry r i j)
  have h (i : Fin n) := eval_row (b := b) (r := r) (f i) i (by simp [f])
  simp [RowsOK, lt_fin, eqV_iff b, hb.mul, h, hb.one, Imp, Fin.val_inj] at ok
  have hm (i : Fin n) (x y) : f i (x * y) = f i x * f i y := by
    induction x using basis_extend b
    · induction y using basis_extend b
      · exact (ok.1 i).2 _ _
      all_goals simp [mul_add, *]
    all_goals simp [add_mul, *]
  let g (i : Fin n) : B →ₐ[ℚ] B := AlgHom.ofLinearMap (f i) (ok.1 i).1 (hm i)
  refine ⟨g, h, fun i j e => ok.2 i j fun k => ?_⟩
  exact DFunLike.congr_fun e _

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
