module

public import OAI.NumberTheory.Langlands.MapTop

/-!
# Unipotent coordinates

`Blocks.unipotentEquiv` and `Blocks.unipotentHomeomorph` identify the
upper radical with affine space. Ordering the coordinates by `gap` (column
minus row), the multiplication law is triangular:
`coord_p(g*h) = coord_p(g) + coord_p(h) + tail`, where the tail involves
only strictly earlier coordinates (`Blocks.mulTail_congr`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {R S : Type} [CommRing R] [CommRing S]

/-- Strictly upper-block positions. -/
abbrev Upper := {p : Fin n × Fin n // s.idx p.1 < s.idx p.2}

lemma upper_lt (p : s.Upper) : p.val.1 < p.val.2 :=
  lt_of_not_ge fun h => p.2.not_ge (s.monotone_idx h)

/-- Difference between column and row. -/
def gap (p : s.Upper) : ℕ := p.val.2.val - p.val.1.val

/-- Unipotent matrix from upper entries. -/
def unipotentMatrix (x : s.Upper → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if h : s.idx i < s.idx j then x ⟨(i,j),h⟩ else (1 : Matrix (Fin n) (Fin n) R) i j

lemma unipotentMatrix_apply (x : s.Upper → R) (i j : Fin n) :
    s.unipotentMatrix x i j =
      if h : s.idx i < s.idx j then x ⟨(i,j),h⟩ else (1 : Matrix (Fin n) (Fin n) R) i j :=
  rfl

lemma det_unipotentMatrix (x : s.Upper → R) : (s.unipotentMatrix x).det = 1 := by
  have h : (s.unipotentMatrix x).BlockTriangular id := by
    intro i j (hij : j < i)
    rw [unipotentMatrix_apply, dite_eq_right (not_lt.mpr (s.monotone_idx hij.le))]
    exact Matrix.one_apply_ne hij.ne'
  rw [Matrix.det_of_isUpperTriangular h]
  simp [unipotentMatrix_apply]

/-- Unipotent coordinates. -/
def unipotentEquiv : s.unipotent R ≃ (s.Upper → R) where
  toFun g p := g.1.val p.1.1 p.1.2
  invFun x := ⟨{
    val := s.unipotentMatrix x
    inv := (s.unipotentMatrix x).adjugate
    val_inv := by rw [Matrix.mul_adjugate, det_unipotentMatrix, one_smul]
    inv_val := by rw [Matrix.adjugate_mul, det_unipotentMatrix, one_smul]
  }, s.mem_unipotent.mpr fun _ _ h => dite_eq_right h.not_gt⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    change s.unipotentMatrix (fun p => g.1.val p.1.1 p.1.2) = g.1.val
    ext i j
    rw [unipotentMatrix_apply]
    split
    · rfl
    · rename_i h
      exact (s.mem_unipotent.mp g.2 (not_lt.mp h)).symm
  right_inv x := by
    funext p
    change s.unipotentMatrix x p.1.1 p.1.2 = x p
    rw [unipotentMatrix_apply, dite_eq_left p.2]

lemma unipotentEquiv_apply (g : s.unipotent R) (p : s.Upper) :
    s.unipotentEquiv g p = g.1.val p.1.1 p.1.2 := rfl

lemma val_unipotentEquiv_symm (x : s.Upper → R) :
    (s.unipotentEquiv.symm x).1.val = s.unipotentMatrix x := rfl

@[simp]
lemma unipotentEquiv_one : s.unipotentEquiv (1 : s.unipotent R) = 0 :=
  funext fun p => Matrix.one_apply_ne (s.upper_lt p).ne

@[simp]
lemma unipotentEquiv_symm_zero : s.unipotentEquiv.symm (0 : s.Upper → R) = 1 := by
  apply s.unipotentEquiv.injective
  simp

lemma unipotentEquiv_map (f : R →+* S) (g : s.unipotent R) :
    s.unipotentEquiv (s.unipotentMap f g) = fun p => f (s.unipotentEquiv g p) := rfl

section Topology

variable [TopologicalSpace R]

@[fun_prop]
lemma continuous_unipotentMatrix : Continuous (s.unipotentMatrix (R := R)) := by
  refine continuous_matrix fun i j => ?_
  simp_rw [unipotentMatrix_apply]
  split
  · exact continuous_apply _
  · exact continuous_const

@[fun_prop]
lemma continuous_unipotentEquiv : Continuous (s.unipotentEquiv (R := R)) :=
  continuous_pi fun _ => (MGL.continuous_entry _ _).comp continuous_subtype_val

variable [IsTopologicalRing R]

@[fun_prop]
lemma continuous_unipotentEquiv_symm : Continuous (s.unipotentEquiv (R := R)).symm :=
  continuous_induced_rng.mpr (Units.continuous_iff.mpr
    ⟨s.continuous_unipotentMatrix, s.continuous_unipotentMatrix.matrix_adjugate⟩)

/-- Coordinate homeomorphism. -/
def unipotentHomeomorph : s.unipotent R ≃ₜ (s.Upper → R) where
  toEquiv := s.unipotentEquiv
  continuous_toFun := s.continuous_unipotentEquiv
  continuous_invFun := s.continuous_unipotentEquiv_symm

lemma unipotentHomeomorph_apply (g : s.unipotent R) :
    s.unipotentHomeomorph g = s.unipotentEquiv g := rfl

end Topology

/-- Nonlinear correction in the multiplication law. -/
def mulTail (g h : s.unipotent R) (p : s.Upper) : R :=
  ((g.1.val - 1) * (h.1.val - 1)) p.1.1 p.1.2

lemma unipotentEquiv_mul (g h : s.unipotent R) (p : s.Upper) :
    s.unipotentEquiv (g * h) p =
      s.unipotentEquiv g p + s.unipotentEquiv h p + s.mulTail g h p := by
  rw [mulTail, sub_mul, one_mul, mul_sub, mul_one, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.sub_apply, Matrix.one_apply_ne (s.upper_lt p).ne, sub_zero]
  simp only [unipotentEquiv_apply, Subgroup.coe_mul, Units.val_mul]
  rw [sub_sub, add_sub_cancel]

@[simp] lemma mulTail_one (g : s.unipotent R) (p : s.Upper) :
    s.mulTail g 1 p = 0 := by simp [mulTail]

@[simp] lemma one_mulTail (h : s.unipotent R) (p : s.Upper) :
    s.mulTail 1 h p = 0 := by simp [mulTail]

lemma mulTail_congr {g h g' h' : s.unipotent R} (p : s.Upper)
    (hg : ∀ q, s.gap q < s.gap p → s.unipotentEquiv g q = s.unipotentEquiv g' q)
    (hh : ∀ q, s.gap q < s.gap p → s.unipotentEquiv h q = s.unipotentEquiv h' q) :
    s.mulTail g h p = s.mulTail g' h' p := by
  rw [mulTail, mulTail, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.sub_apply]
  rcases le_or_gt (s.idx k) (s.idx p.1.1) with h₁ | h₁
  · rw [s.mem_unipotent.mp g.2 h₁, s.mem_unipotent.mp g'.2 h₁, sub_self, zero_mul, zero_mul]
  rcases le_or_gt (s.idx p.1.2) (s.idx k) with h₂ | h₂
  · rw [s.mem_unipotent.mp h.2 h₂, s.mem_unipotent.mp h'.2 h₂, sub_self, mul_zero, mul_zero]
  have h₁' : p.1.1 < k := lt_of_not_ge fun hn => h₁.not_ge (s.monotone_idx hn)
  have h₂' : k < p.1.2 := lt_of_not_ge fun hn => h₂.not_ge (s.monotone_idx hn)
  have e₁ : g.1.val p.1.1 k = g'.1.val p.1.1 k :=
    hg ⟨(p.1.1,k), h₁⟩ (by simp only [gap]; omega)
  have e₂ : h.1.val k p.1.2 = h'.1.val k p.1.2 :=
    hh ⟨(k,p.1.2), h₂⟩ (by simp only [gap]; omega)
  rw [e₁, e₂]

end OAI.NumberTheory.Langlands.Blocks
