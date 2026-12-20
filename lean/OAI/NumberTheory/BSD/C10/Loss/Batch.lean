module
public import OAI.NumberTheory.BSD.C10.Query.Shot
public import OAI.NumberTheory.BSD.C10.DSL.PConfig
public import OAI.NumberTheory.BSD.C10.DSL.Decompose

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Batch
open Function
open scoped Quaternion Matrix

/-- Unit-coordinate query on a singleton. -/
@[implicit_reducible] def shot : Shot := ⟨.unit, fun _ => .const 1⟩

def single {A : Type} (i : A) : Unit ↪ A := ⟨fun _ => i, fun _ _ _ => rfl⟩
@[simp] theorem single_apply {A : Type} (i : A) (k) : single i k = i := rfl

@[implicit_reducible] def query {A : Type} (i : A) : Shot.At A :=
  shot.place (single i)

@[simp] theorem push_query {A B : Type} (f : A ↪ B) (i : A) :
    (query i).push f = query (f i) := rfl

theorem col_query {A : Type} (i : A) :
    (query i).col = qpush (single i) := by
  have : shot.col = (1 : Matrix Unit Unit ℍ) := by
    ext ⟨⟩ ⟨⟩ : 1
    rw [Matrix.one_apply_eq]; rfl
  rw [query, Shot.col_place, this]
  exact Matrix.mul_one _

variable (C : Cfg) (I : Idx) (u : I ↪ C.A) (D : ℝ)

abbrev ord : OrdGroup := shot.ord D

@[implicit_reducible] def list : Listd OrdGroup := ⟨I, fun _ => ord D⟩
@[implicit_reducible] def pack : Pack palette := .ofOrd _ (list I D)

theorem pack_unit : pack .unit D = shot.pack D := rfl

theorem isEmpty_aux : IsEmpty (pack I D).aux.ix := inferInstanceAs (IsEmpty Empty)

def vert : I ≃ (pack I D).Vert where
  toFun i := ⟨i, ()⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem vert_fst (i) : (vert I D i).1 = i := rfl

def row : I ≃ (pack I D).Row where
  toFun i := .inl (vert I D i)
  invFun := Sum.elim (vert I D).symm Empty.elim
  left_inv _ := rfl
  right_inv := by rintro (_|i); exact rfl; exact Empty.elim i

theorem row_apply (i) : row I D i = .inl (vert I D i) := rfl
@[simp] theorem row_symm_inl (v) :
    (row I D).symm (.inl v) = (vert I D).symm v := rfl

theorem ordDiag_pack {D : ℝ} (hD : 0 < D) (v) :
    (pack I D).ordDiag v = D := shot.ord_diag hD v.2

theorem diag_pack {D : ℝ} (hD : 0 < D) (r) :
    (pack I D).diag r = D := by
  rcases r with v | i
  · exact ordDiag_pack _ hD _
  · exact Empty.elim i

@[simp] theorem bg_pack : (pack I D).bg = 0 := by
  apply C09.Edges.ext
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    rw [Pack.bg_same]
    rfl
  · rw [Pack.bg_diff _ h]
    rfl

theorem fullLen_pack {D : ℝ} (hD : 0 < D) (a : ℕ) (v) :
    (pack I D).fullLen a v = a * D := by
  simp [Pack.fullLen, ordDiag_pack _ hD]

def exitPi (l : I → ℝ) : Exit (pack I D) :=
  .ofOrd _ fun v => .front (l v.1).toNNReal

@[simp] theorem exitPi_ord (l v) :
    (exitPi I D l).ord v = .front (l v.1).toNNReal := rfl

theorem exitPi_ord_len {l : I → ℝ} (hl : ∀ i, 0 ≤ l i) (v) :
    (((exitPi I D l).ord v).len : ℝ) = l v.1 :=
  Real.coe_toNNReal _ (hl _)

theorem monotone_exitPi : Monotone (exitPi I D) :=
  fun _ _ h => ⟨fun v => Portion.inside_front (Real.toNNReal_le_toNNReal (h v.1)), fun i => Empty.elim i⟩

theorem exitPi_fits {D : ℝ} (hD : 0 < D) {a : ℕ} {l : I → ℝ}
    (hl : ∀ i, l i ≤ a * D) :
    (exitPi I D l).Fits a := by
  intro v
  rw [exitPi_ord, Portion.len_front, Real.coe_toNNReal', fullLen_pack _ hD]
  exact max_le (hl v.1) (mul_nonneg (Nat.cast_nonneg _) hD.le)

theorem exitPi_weight {l : I → ℝ} (hl : ∀ i, 0 ≤ l i) (a : ℕ) :
    (exitPi I D l).weight a = ∏ i, l i := by
  let := isEmpty_aux I D
  rw [Exit.weight, Fintype.prod_empty (fun i => (exitPi I D l).aux i ^ a), mul_one, ← (vert I D).prod_comp]
  simp only [exitPi_ord_len _ _ hl, vert_fst]

def exit (l : ℝ) : Exit (pack I D) := exitPi I D fun _ => l

@[simp] theorem exit_ord (l v) : (exit I D l).ord v = .front l.toNNReal := rfl
theorem exit_ord_len {l : ℝ} (hl : 0 ≤ l) (v) :
    (((exit I D l).ord v).len : ℝ) = l := Real.coe_toNNReal _ hl

theorem exit_unit (l : ℝ) :
    exit .unit D l = shot.exit D (.front l.toNNReal) := rfl

theorem monotone_exit : Monotone (exit I D) :=
  fun _ _ h => monotone_exitPi _ _ fun _ => h

theorem exit_fits {D : ℝ} (hD : 0 < D) {a : ℕ} {l : ℝ}
    (hl : l ≤ a * D) : (exit I D l).Fits a := exitPi_fits _ hD fun _ => hl

theorem exit_weight {l : ℝ} (hl : 0 ≤ l) (a : ℕ) :
    (exit I D l).weight a = l ^ Fintype.card I := by
  rw [exit, exitPi_weight _ _ (fun _ => hl)]
  simp

@[implicit_reducible] def add : Cfg :=
  C.addOrd (list I D) fun i => single (u i)

@[implicit_reducible] def face : Face C (add C I u D) (pack I D) :=
  C.addOrdFace _ _

@[simp] theorem face_anc : (face C I u D).anc = Embedding.refl _ := rfl

theorem face_unit (j : C.A) :
    face C .unit (single j) D = (query j).face C D := rfl

theorem face_queries :
    (face C I u D).queries = qpush (fun r => u ((row I D).symm r)) := by
  apply Matrix.ext
  intro j r
  obtain ⟨i,rfl⟩ := (row I D).surjective r
  rw [qpush_apply, Equiv.symm_apply_apply]
  change (add C I u D).Q j ⟨.inr i, ()⟩ = _
  split
  · subst j
    exact (add C I u D).Q_in (.inr i) () ()
  · apply Config.Q_out
    rintro ⟨k,rfl⟩
    contradiction

theorem face_queries_row :
    (face C I u D).queries.submatrix id (row I D) = qpush u := by
  rw [face_queries, submatrix_qpush]
  simp only [Function.comp_def, Equiv.symm_apply_apply]

section
variable {D} (hD : 0 < D)
include hD

theorem face_res (X : QHerm C.A) :
    (face C I u D).res X =
      D • (1 : QHerm (pack I D).Row) - X.submatrix (fun r => u ((row I D).symm r)) := by
  rw [Face.res, face_queries]
  congr 1
  · apply QHerm.ext
    apply Matrix.ext
    intro j k
    have ee : D • (1 : ℍ) = (D : ℍ) := by rw [Algebra.smul_def, mul_one]; rfl
    simp [ee, Matrix.diagonal_apply, Matrix.one_apply, smul_ite, diag_pack _ hD]
  · apply QHerm.ext
    rw [QHerm.cong_m, QHerm.submatrix_m,
      Matrix.conjTranspose_conjTranspose, submatrix_eq_qpush]

theorem face_res_row (X : QHerm C.A) :
    ((face C I u D).res X).submatrix (row I D) =
      D • (1 : QHerm I) - X.submatrix u := by
  apply QHerm.ext
  apply Matrix.ext
  intro j k
  simp [face_res _ _ _ hD, Matrix.one_apply]

end

section Functor

variable {C C' C'' : Cfg} {p : Pack palette}

@[implicit_reducible] def addHom (f : C.Hom C') (I : Idx) (u : I ↪ C.A) (D : ℝ) :
    (add C I u D).Hom (add C' I (u.trans f.anc) D) :=
  f.addOrd (list I D) (fun i => single (u i))

theorem face_sq (f : C.Hom C') (I : Idx) (u : I ↪ C.A) (D : ℝ) :
    (face C I u D).Sq (face C' I (u.trans f.anc) D) f (addHom f I u D) :=
  f.addOrd_sq _ _

theorem addHom_trans (f : C.Hom C') (g : C'.Hom C'') (I : Idx) (u : I ↪ C.A) (D : ℝ) :
    addHom (f.trans g) I u D = (addHom f I u D).trans (addHom g I _ D) :=
  f.addOrd_trans g _ _

@[implicit_reducible] def addFace (f : Face C C' p) (I : Idx) (u : I ↪ C.A) (D : ℝ) :
    Face (add C I u D) (add C' I (u.trans f.anc) D) p :=
  (face_sq f.toHom I u D).rightFace

theorem face_square (f : Face C C' p) (I : Idx) (u : I ↪ C.A) (D : ℝ) :
    (face C I u D).Square (face C' I (u.trans f.anc) D) f (addFace f I u D) :=
  (face_sq f.toHom I u D).square_right

@[simp] theorem addFace_toHom (f : Face C C' p) (I : Idx) (u : I ↪ C.A) (D : ℝ) :
    (addFace f I u D).toHom = addHom f.toHom I u D := rfl

end Functor

@[simp] theorem addHom_id :
    addHom C.id I u D = (add C I u D).id :=
  Config.Hom.addOrd_id _ _ _

theorem square_addAux (s : Listd AuxGroup) (a : ∀ i, (s.g i).supp ↪ C.A) :
    (face C I u D).Square (face (C.addAux s a) I u D)
      (C.addAuxFace s a) ((add C I u D).addAuxFace s a) :=
  (Face.square_addAux_addOrd _ _ _ _ _).flip

section Split

variable (C : Cfg) (I J K : Idx) (u : K ↪ C.A) (D : ℝ) (f : I ↪ K) (g : J ↪ K)

def push : (pack I D).Hom (pack K D) where
  aux := .mk (Embedding.refl _) (fun _ => rfl)
  ord := .mk f (fun _ => rfl)

@[simp] theorem push_vert (i : I) :
    (push I K D f).vert (vert I D i) = vert K D (f i) := rfl

@[simp] theorem push_row (i : I) :
    (push I K D f).row (row I D i) = row K D (f i) := rfl

theorem res_exitPi (l : K → ℝ) :
    (exitPi K D l).res (push I K D f) = exitPi I D (l ∘ f) := rfl

@[simp] theorem res_exit (l : ℝ) :
    (exit K D l).res (push I K D f) = exit I D l := rfl

/-- When adding the K batch is factored through its I part,
the second step adding complementary J. -/
def second (h : Partition f g) :
    Face (add C I (f.trans u) D) (add C K u D) (pack J D) where
  aux := C.aux.id
  ord := C.ord.id.add (push I K D f).ord
  anc := .refl _
  auxEmb _ := HEq.rfl
  ordEmb := by rintro (_|_) <;> exact HEq.rfl
  surj i := ⟨i, rfl⟩
  rest := (push J K D g).trans (face C K u D).rest
  auxPartition := @Partition.refl_left Empty _ _ _
  ordPartition := Face.sumRight_partition h

theorem composite (h : Partition f g) :
    (face C I (f.trans u) D).Composite (second C I J K u D f g h) (face C K u D)
      (push I K D f) (push J K D g) where
  comm := rfl
  left := rfl
  right := rfl

theorem square_split (h : Partition f g) :
    (face C I (f.trans u) D).Square (second C J I K u D g f h.symm)
      (face C J (g.trans u) D) (second C I J K u D f g h) :=
  (composite C I J K u D f g h).square (composite C J I K u D g f h.symm)

end Split

end OAI.NumberTheory.BSD.C10.Batch
