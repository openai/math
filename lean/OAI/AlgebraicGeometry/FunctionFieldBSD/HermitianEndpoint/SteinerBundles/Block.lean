module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Split
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The block construction

Start with a base split presentation. We take copies of it, then add
a new block of rows. Our choices of frames are such that this makes
the transitions upper triangular, with identity on the first block,
and on the second block copies of the transitions of the base. Hence
overall this produces extensions of copies of a fixed bundle by
powers of the structure sheaf.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

open scoped Kronecker

variable {U : Fin 3 → X.Opens} {L : X.Line}
variable {A B Q D : Type}
variable [Fintype A] [Fintype B] [Fintype Q]
variable [DecidableEq A] [DecidableEq B] [DecidableEq Q]
variable {h : Matrix B A X.Raw} (F : Split U L h Q)

namespace Split

lemma reindex {A' B' : Type} [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    (a : A' ≃ A) (b : B' ≃ B) (h' : Matrix B' A' X.Raw) (hh : h' = h.submatrix b a) :
    ∃ G : Split U L h' Q, G.g = F.g := by
  subst h'
  let G : Split U L (h.submatrix b a) Q :=
    { p i := (F.p i).submatrix id b
      s i := (F.s i).submatrix b id
      t i := (F.t i).submatrix a b
      rp _ := fun _ _ ↦ F.rp _ _ _
      rs _ := fun _ _ ↦ F.rs _ _ _
      rt _ := fun _ _ ↦ F.rt _ _ _
      ph _ := by rw [submatrix_mul_equiv, F.ph]; rfl
      th _ := by rw [submatrix_mul_equiv, F.th]; simp
      ps _ := by rw [submatrix_mul_equiv, F.ps]; rfl
      sp _ := by
        rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, F.sp, submatrix_mul_equiv]
        simp [submatrix_sub] }
  exact ⟨G, funext fun _ ↦ submatrix_mul_equiv _ _ id b id⟩

variable (D) [DecidableEq D]
local notation "I" => (1 : Matrix D D X.Raw)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma regK {V : X.Opens} (hh : RMat L V h) : RMat L V (h ⊗ₖ I) := by
  intro i j
  rw [kroneckerMap_apply, one_apply]
  split
  · rw [mul_one]
    exact hh _ _
  · rw [mul_zero]
    exact L.regOn_zero _

variable [Fintype D]

def copies : Split U L (h ⊗ₖ I) (Q × D) where
  p i := F.p i ⊗ₖ I
  s i := F.s i ⊗ₖ I
  t i := F.t i ⊗ₖ I
  rp i := regK _ (F.rp i)
  rs i := regK _ (F.rs i)
  rt i := regK _ (F.rt i)
  ph _ := by rw [← mul_kronecker_mul, F.ph, zero_kronecker]
  th _ := by rw [← mul_kronecker_mul, F.th, one_mul, one_kronecker_one]
  ps _ := by rw [← mul_kronecker_mul, F.ps, one_mul, one_kronecker_one]
  sp _ := by
    rw [← mul_kronecker_mul, F.sp, ← mul_kronecker_mul, one_mul,
      ← one_kronecker_one (n := D)]
    ext a b : 1
    simp only [kroneckerMap_apply, Matrix.sub_apply, _root_.sub_mul]

lemma copies_g (i) : (F.copies D).g i = F.g i ⊗ₖ I := by
  change (_ ⊗ₖ I) * (_ ⊗ₖ I) = _
  rw [← mul_kronecker_mul, one_mul]
  rfl

variable {D}

lemma ts (i) : F.t i * F.s i = 0 := by
  calc
    _ = F.t i * (F.s i * F.p i) * F.s i := by simp [Matrix.mul_assoc, F.ps]
    _ = 0 := by rw [F.sp, Matrix.mul_sub, ← Matrix.mul_assoc _ h, F.th]; simp

omit [Fintype A] [DecidableEq A] in
lemma regUpper {C D' : Type} [DecidableEq C] {V : X.Opens}
    {m : Matrix C A X.Raw} {n : Matrix D' A X.Raw}
    (hm : RMat 1 V m) (hn : RMat 1 V n) :
    RMat 1 V (fromBlocks (1 : Matrix C C X.Raw) m 0 n) := by
  rintro (i|i) (j|j)
  · exact RMat.one i j
  · exact hm i j
  · exact RMat.zero i j
  · exact hn i j

def addRows {d : Matrix D A X.Raw} (rd : RMat L ⊤ d) :
    Split U L (fromRows d h) (D ⊕ Q) where
  p i := fromBlocks 1 (-(d * F.t i)) 0 (F.p i)
  s i := fromBlocks 1 0 0 (F.s i)
  t i := fromCols 0 (F.t i)
  rp i := by
    have hd : RMat 1 (U i) (d * F.t i) := by simpa using (rd.mono le_top).mul (F.rt i)
    exact regUpper (fun a b ↦ (hd a b).neg) (F.rp i)
  rs i := regUpper RMat.zero (F.rs i)
  rt i := by
    rintro a (b|b)
    · exact RMat.zero a b
    · exact F.rt i a b
  ph i := by simp [fromBlocks_mul_fromRows, Matrix.mul_assoc, F.th, F.ph]
  th i := by simp [fromCols_mul_fromRows, F.th]
  ps i := by simp [fromBlocks_multiply, Matrix.mul_assoc, F.ts, F.ps]
  sp i := by
    rw [fromBlocks_multiply, fromRows_mul_fromCols, F.sp]
    ext (a|a) (b|b) : 1 <;> simp [one_apply]

lemma addRows_g {d : Matrix D A X.Raw} (rd : RMat L ⊤ d) (i) :
    (F.addRows rd).g i = fromBlocks 1 (-(d * F.t i) * F.s (i + 1)) 0 (F.g i) := by
  simp [g, addRows, fromBlocks_multiply]

end Split

abbrev Out (r : ℕ) := Fin r ⊕ (Fin 2 × Fin r)

/-- Block upper triangular matrix with specified diagonal, identity and
copies of a two-by-two matrix. -/
def Upper {r : ℕ} (a : Matrix (Fin 2) (Fin 2) X.Raw)
    (b : Matrix (Out r) (Out r) X.Raw) : Prop :=
  ∃ w, b = fromBlocks 1 w 0 (a ⊗ₖ (1 : Matrix (Fin r) (Fin r) X.Raw))

lemma Upper.det {r : ℕ} {a : Matrix (Fin 2) (Fin 2) X.Raw}
    {b : Matrix (Out r) (Out r) X.Raw} (h : Upper a b) :
    b.det = a.det ^ r := by
  rcases h with ⟨w, rfl⟩
  simp [det_fromBlocks_zero₂₁, det_kronecker]

def base (x : Six → X.Raw) : Matrix (Fin 3) Unit X.Raw :=
  of fun i _ ↦ x (.inl (some i))

private def rows (r : ℕ) : Rows r ≃ Fin r ⊕ (Fin 3 × Fin r) where
  toFun
  | (none, i) => .inl i
  | (some j, i) => .inr (j, i)
  invFun
  | .inl i => (none, i)
  | .inr (j, i) => (some j, i)
  left_inv := by rintro ⟨(_ | _), _⟩ <;> rfl
  right_inv := by intro i; cases i <;> rfl

lemma enlarge (x : Six → X.Raw) (hx : ∀ e, L.Reg (x e))
    (S : Split U L (base x) (Fin 2)) (r : ℕ) [NeZero r] :
    ∃ G : Split U L (presentation r x) (Out r), ∀ i, Upper (S.g i) (G.g i) := by
  let d : Matrix (Fin r) (Unit × Fin r) X.Raw :=
    of fun i j ↦ presentation r x (none, i) j.2
  have rd : RMat L ⊤ d := fun _ _ ↦ presentation_reg hx _ _
  let a : Fin r ≃ Unit × Fin r := (Equiv.punitProd _).symm
  obtain ⟨G, hG⟩ := ((S.copies (Fin r)).addRows rd).reindex a (rows r) (presentation r x) (by
    ext ⟨b, i⟩ j : 1
    cases b with
    | none => rfl
    | some k =>
      change _ = x (.inl (some k)) * (1 : Matrix (Fin r) (Fin r) X.Raw) i j
      simp [presentation_some, one_apply])
  refine ⟨G, fun i ↦ ?_⟩
  rw [hG, Split.addRows_g, Split.copies_g]
  exact ⟨_, rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
