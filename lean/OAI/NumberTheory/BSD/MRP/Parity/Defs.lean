module

public import OAI.NumberTheory.BSD.C05.Sep.Bits
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import Mathlib.Order.Extension.Linear
import OAI.NumberTheory.BSD.Cat.Mat.Matrix
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.MRP.Parity

open Function (Bijective LeftInverse)
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} {V : C.Obj} {ι S U k : Type}

/-- Bits are sorted in one fixed linear extension of their pointwise order. -/
def key : Bits ι ↪ LinearExtension (ι → ℕ) where
  toFun a := toLinearExtension (fun i => (a i).val)
  inj' := by
    intro a b h
    change (fun i => (a i).val) = (fun i => (b i).val) at h
    funext i
    exact ZMod.val_injective _ (congrFun h i)

theorem key_mono {a b : Bits ι} (h : ∀ i, (a i).val ≤ (b i).val) :
    key a ≤ key b :=
  (toLinearExtension (α := ι → ℕ)).monotone h

/-- Convenience (for local use only). -/
@[implicit_reducible]
def keyOrder : LinearOrder (Bits ι) := LinearOrder.lift' key key.injective

/-- Bits `d` in sector `s`, transported through the pairing permutation. -/
def tau (π : S → Equiv.Perm ι) (d : Bits ι) (s : S) : Bits ι :=
  d ∘ (π s).symm

theorem tau_apply (π : S → Equiv.Perm ι) (d : Bits ι) (s : S) (j : ι) :
    tau π d s j = d ((π s).symm j) := rfl

@[simp] theorem tau_perm (π : S → Equiv.Perm ι) (d : Bits ι) (s : S) (i : ι) :
    tau π d s (π s i) = d i := by rw [tau_apply, Equiv.symm_apply_apply]

variable [CommRing k] (ρ : (U → k) →+* V.End)

/-! ### Matrix conventions -/

abbrev GLbit (k : Type) [CommRing k] := (Matrix (ZMod 2) (ZMod 2) k)ˣ

section Kron

variable {D : Type}

/-- n-ary Kronecker product of square matrices. -/
def kron [Fintype ι] (A : ι → Matrix D D k) : Matrix (ι → D) (ι → D) k :=
  Matrix.of fun a b => ∏ i, A i (a i) (b i)

theorem kron_apply [Fintype ι] (A : ι → Matrix D D k) (a b) :
    kron A a b = ∏ i, A i (a i) (b i) := rfl

theorem kron_one [Fintype ι] [DecidableEq D] [DecidableEq (ι → D)] :
    kron (1 : ι → Matrix D D k) = 1 := by
  ext a b
  rw [kron_apply, Matrix.one_apply]
  split
  · subst b; simp
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem kron_mul [Fintype ι] [DecidableEq ι] [Fintype D]
    (A B : ι → Matrix D D k) : kron (A * B) = kron A * kron B := by
  ext a b
  simp only [Matrix.mul_apply, kron_apply, Pi.mul_apply]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

/-- Matrix of site-functions. -/
def table (A : U → Matrix D D k) : Matrix D D (U → k) :=
  Matrix.of fun a b u => A u a b

omit [CommRing k] in
theorem table_apply (A : U → Matrix D D k) (a b : D) (u : U) :
    table A a b u = A u a b := rfl

theorem table_one [DecidableEq D] :
    table (1 : U → Matrix D D k) = 1 := by
  ext a b u
  rw [table_apply, Matrix.one_apply, Pi.one_apply, Matrix.one_apply]
  split <;> rfl

theorem table_mul [Fintype D] (A B : U → Matrix D D k) :
    table (A * B) = table A * table B := by
  ext a b u
  simp only [Matrix.mul_apply, table_apply, Pi.mul_apply, Finset.sum_apply]

/-- Matrix action on copies, sitewise. -/
def rack [Finite D] (A : U → Matrix D D k) : (C.copies D V).End :=
  V.matrix ρ (table A)

theorem rack_apply [Fintype D] (A : U → Matrix D D k)
    (x : C.copies D V) (a : D) :
    rack ρ A x a = ∑ b, ρ (fun u => A u a b) (x b) :=
  matrix_apply ..

theorem rack_one [Finite D] [DecidableEq D] :
    rack ρ (1 : U → Matrix D D k) = 1 := by
  rw [rack, table_one, matrix_one]

theorem rack_mul [Fintype D] (A B : U → Matrix D D k) :
    rack ρ (A * B) = rack ρ A * rack ρ B := by
  rw [rack, table_mul, matrix_mul]
  rfl

end Kron

section Basis

variable [Fintype ι]

/-- Matrix at each site. -/
def basis (T : U → ι → GLbit k) (u : U) : Matrix (Bits ι) (Bits ι) k :=
  kron fun i => (T u i).val

theorem basis_apply (T : U → ι → GLbit k) (u : U) (a b : Bits ι) :
    basis T u a b = ∏ i, (T u i).val (a i) (b i) := rfl

theorem basis_one [DecidableEq (Bits ι)] :
    basis (1 : U → ι → GLbit k) = 1 :=
  funext fun _ => kron_one

theorem basis_mul [DecidableEq ι] (T T' : U → ι → GLbit k) :
    basis (T * T') = basis T * basis T' :=
  funext fun u => kron_mul (fun i => (T u i).val) (fun i => (T' u i).val)

/-- Matrix action of the new basis. -/
def basisEnd (T : U → ι → GLbit k) : (C.copies (Bits ι) V).End :=
  rack ρ (basis T)

theorem basisEnd_apply [Fintype (Bits ι)] (T : U → ι → GLbit k)
    (x : C.copies (Bits ι) V) (a : Bits ι) :
    basisEnd ρ T x a = ∑ b : Bits ι, ρ (fun u => ∏ i, (T u i).val (a i) (b i)) (x b) :=
  rack_apply ρ (basis T) x a

@[simp] theorem basisEnd_one :
    basisEnd ρ (1 : U → ι → GLbit k) = 1 := by
  classical
  rw [basisEnd, basis_one, rack_one]

theorem basisEnd_mul (T T' : U → ι → GLbit k) :
    basisEnd ρ (T * T') = basisEnd ρ T * basisEnd ρ T' := by
  classical
  rw [basisEnd, basis_mul, rack_mul]
  rfl

@[simp] theorem basisEnd_inv_mul (T : U → ι → GLbit k) :
    basisEnd ρ T⁻¹ * basisEnd ρ T = 1 := by
  rw [← basisEnd_mul, inv_mul_cancel, basisEnd_one]

@[simp] theorem basisEnd_mul_inv (T : U → ι → GLbit k) :
    basisEnd ρ T * basisEnd ρ T⁻¹ = 1 := by
  rw [← basisEnd_mul, mul_inv_cancel, basisEnd_one]

@[simp] theorem basisEnd_inv_apply_apply (T : U → ι → GLbit k)
    (x : C.copies (Bits ι) V) :
    basisEnd ρ T⁻¹ (basisEnd ρ T x) = x :=
  DFunLike.congr_fun (basisEnd_inv_mul ρ T) x

@[simp] theorem basisEnd_apply_inv_apply (T : U → ι → GLbit k)
    (x : C.copies (Bits ι) V) :
    basisEnd ρ T (basisEnd ρ T⁻¹ x) = x :=
  DFunLike.congr_fun (basisEnd_mul_inv ρ T) x

theorem basisEnd_isUnit (T : U → ι → GLbit k) : IsUnit (basisEnd ρ T) :=
  ⟨⟨_, basisEnd ρ T⁻¹, basisEnd_mul_inv .., basisEnd_inv_mul ..⟩, rfl⟩

theorem basisEnd_bijective (T : U → ι → GLbit k) : Bijective (basisEnd ρ T) :=
  ⟨LeftInverse.injective (basisEnd_inv_apply_apply ρ T), fun y => ⟨_, basisEnd_apply_inv_apply ρ T y⟩⟩

end Basis

/-! ### Cut operations -/

section First

variable [Finite ι]

/-- Support in the first bits, up to `d` inclusive. -/
def headCut (V : C.Obj) (d : Bits ι) : (C.copies (Bits ι) V).Cut :=
  Cut.pi (fun a => if key a ≤ key d then ⊤ else ⊥)

theorem mem_headCut {d : Bits ι} {x : C.copies (Bits ι) V} :
    x ∈ headCut V d ↔ ∀ a : Bits ι, key d < key a → x a = 0 := by
  rw [headCut, Cut.mem_pi]
  apply forall_congr'
  intro a
  by_cases h : key a ≤ key d
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- Grade of an array cut at coordinate `d`. -/
def coordinate (d : Bits ι) (K : (C.copies (Bits ι) V).Cut) : V.Cut :=
  (eval (fun _ => V) d).map (K ⊓ headCut V d)

theorem coordinate_mono (d : Bits ι) :
    Monotone (coordinate (V := V) d) :=
  fun _ _ h => (eval _ d).map_mono (inf_le_inf_right _ h)

theorem mem_coordinate {d : Bits ι} {K : (C.copies (Bits ι) V).Cut} {x : V} :
    x ∈ coordinate d K ↔ ∃ y ∈ K, y ∈ headCut V d ∧ y d = x := by
  rw [coordinate, Hom.mem_map]
  simp only [Cut.mem_inf, eval_apply, and_assoc]

end First

section Start

variable [Fintype ι] (T : U → ι → GLbit k)

/-- Repeat and express in the new basis. -/
def start (Q : V.Cut) : (C.copies (Bits ι) V).Cut :=
  (basisEnd ρ T⁻¹).map (Cut.pi fun _ => Q)

theorem mem_start {Q : V.Cut} {x : C.copies (Bits ι) V} :
    x ∈ start ρ T Q ↔ ∀ d, basisEnd ρ T x d ∈ Q := by
  rw [start, Hom.mem_map]
  constructor
  · rintro ⟨y,h,rfl⟩
    simpa only [basisEnd_apply_inv_apply] using Cut.mem_pi.mp h
  · intro h
    exact ⟨_, Cut.mem_pi.mpr h, basisEnd_inv_apply_apply ..⟩

theorem start_mono : Monotone (start ρ T) := by
  intro Q R h x hx
  rw [mem_start] at *
  exact fun d => h (hx d)

/-- The first grading. -/
def firstCut (d : Bits ι) (Q : V.Cut) : V.Cut :=
  coordinate d (start ρ T Q)

theorem firstCut_mono (d : Bits ι) : Monotone (firstCut ρ T d) :=
  (coordinate_mono d).comp (start_mono ρ T)

end Start

variable (q : U → S) (π : S → Equiv.Perm ι)

/-- Sector projector. -/
def proj (I : Set S) : V.End :=
  ρ (fun u => I.indicator (fun _ => 1) (q u))

/-- Grade `Q` by the permuted bits; the `e`-piece. -/
def sidePiece (d e : Bits ι) (Q : V.Cut) : V.Cut :=
  (proj ρ q {s | tau π d s = e}).map
    (Q ⊓ (proj ρ q {s | key (tau π d s) ≤ key e}).range)

theorem sidePiece_mono (d e : Bits ι) : Monotone (sidePiece ρ q π d e) :=
  fun _ _ h => (proj ρ q _).map_mono (inf_le_inf_right _ h)

variable [C.Full]

/-- Grade `Q` by the permuted bits. -/
def sideCut (d : Bits ι) (Q : V.Cut) : V.Cut :=
  ⨆ e, sidePiece ρ q π d e Q

theorem sideCut_mono (d : Bits ι) : Monotone (sideCut ρ q π d) :=
  fun _ _ h => iSup_mono fun _ => sidePiece_mono ρ q π d _ h

section Both

variable [Fintype ι] (T : U → ι → GLbit k)

/-- The double grading used to couple the two blocks. -/
def pencilCut (d : Bits ι) (Q : V.Cut) : V.Cut :=
  sideCut ρ q π d (firstCut ρ T d Q)

theorem pencilCut_mono (d : Bits ι) : Monotone (pencilCut ρ q π T d) :=
  (sideCut_mono ρ q π d).comp (firstCut_mono ρ T d)

end Both

/-! ### Locality hypotheses -/

/-- The first-column projection in the new basis (viewed in old coordinates)
has separated entries, with coefficients specified by `P`. -/
def Separated (T : U → ι → GLbit k) (m : ℕ) (P : (U → k) → Prop) : Prop :=
  ∀ a b : ZMod 2, ∃ L R : Fin m → ι → U → k,
    (∀ n i, P (L n i)) ∧
    (∀ n j, P (R n j)) ∧
    ∀ u i, (T u i).val a 0 * ((T u i)⁻¹).val 0 b =
      ∑ n, L n i u * R n (π (q u) i) u

/-- Sector-by-sector, the basis entries have allowed coefficients. -/
def Localized (T : U → ι → GLbit k) (P : (U → k) → Prop) : Prop :=
  ∀ s i a b, ∃ f, P f ∧ ∀ u, q u = s → (T u i).val a b = f u

end OAI.NumberTheory.BSD.MRP.Parity
