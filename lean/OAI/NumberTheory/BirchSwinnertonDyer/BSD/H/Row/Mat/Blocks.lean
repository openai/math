module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Matrices

/-!
# Block operations on families of matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open scoped Classical

variable {I : Type} {A B C D E : Shape I} {R : Type} [CommRing R]

namespace Mat

variable (A B R)

def inl : Mat (A+B) A R := .graph R fun _ => Sum.inl
def inr : Mat (A+B) B R := .graph R fun _ => Sum.inr
def fst : Mat A (A+B) R := (inl A B R).tr
def snd : Mat B (A+B) R := (inr A B R).tr

@[simp] theorem tr_inl : (inl A B R).tr = fst A B R := rfl
@[simp] theorem tr_inr : (inr A B R).tr = snd A B R := rfl
@[simp] theorem tr_fst : (fst A B R).tr = inl A B R := rfl
@[simp] theorem tr_snd : (snd A B R).tr = inr A B R := rfl

variable {A B R}

@[simp] theorem mm_inl_apply (i : I) {U : Type} (x : Matrix U ((A+B) i) R) (v a) :
    (x * inl A B R i) v a = x v (.inl a) := mm_graph_apply ..

@[simp] theorem fst_mm_apply (i : I) {U : Type} (x : Matrix ((A+B) i) U R) (a v) :
    (fst A B R i * x) a v = x (.inl a) v := tr_graph_mm_apply ..

@[simp] theorem fst_inl_apply (i : I) (a b) :
    (fst A B R) i a (.inl b) = if a = b then 1 else 0 :=
  if_congr Sum.inl.inj_iff rfl rfl

@[simp] theorem fst_inr_apply (i : I) (a b) :
    (fst A B R) i a (.inr b) = 0 := _root_.ite_eq_right (by intro h; cases h)

theorem inl_inl_apply (i : I) (a b) :
    (inl A B R) i (.inl b) a = if a = b then 1 else 0 := fst_inl_apply ..

@[simp] theorem inl_inr_apply (i : I) (a b) :
    (inl A B R) i (.inr b) a = 0 := fst_inr_apply ..

@[simp] theorem fst_inl : fst A B R ◆ inl A B R = 1 := by
  ext i a b
  rw [mm_apply, one_apply, mm_inl_apply, fst_inl_apply]
  rfl

@[simp] theorem fst_inr : fst A B R ◆ inr A B R = 0 := by
  ext i a b
  rw [mm_apply, fst_mm_apply]
  exact _root_.ite_eq_right (by intro h; cases h)

@[simp] theorem fst_inl_assoc (x : Mat A C R) :
    fst A B R ◆ inl A B R ◆ x = x := by rw [← mm_assoc, fst_inl, one_mm]

@[simp] theorem fst_inr_assoc (x : Mat B C R) :
    fst A B R ◆ inr A B R ◆ x = 0 := by rw [← mm_assoc, fst_inr, zero_mm]

@[simp] theorem mm_inr_apply (i : I) {U : Type} (x : Matrix U ((A+B) i) R) (v a) :
    (x * inr A B R i) v a = x v (.inr a) := mm_graph_apply ..

@[simp] theorem snd_mm_apply (i : I) {U : Type} (x : Matrix ((A+B) i) U R) (a v) :
    (snd A B R i * x) a v = x (.inr a) v := tr_graph_mm_apply ..

@[simp] theorem snd_inr_apply (i : I) (a b) :
    (snd A B R) i a (.inr b) = if a = b then 1 else 0 :=
  if_congr Sum.inr.inj_iff rfl rfl

@[simp] theorem snd_inl_apply (i : I) (a b) :
    (snd A B R) i a (.inl b) = 0 := _root_.ite_eq_right (by intro h; cases h)

theorem inr_inr_apply (i : I) (a b) :
    (inr A B R) i (.inr b) a = if a = b then 1 else 0 := snd_inr_apply ..

@[simp] theorem inr_inl_apply (i : I) (a b) :
    (inr A B R) i (.inl b) a = 0 := snd_inl_apply ..

@[simp] theorem snd_inr : snd A B R ◆ inr A B R = 1 := by
  ext i a b
  rw [mm_apply, one_apply, mm_inr_apply, snd_inr_apply]
  rfl

@[simp] theorem snd_inl : snd A B R ◆ inl A B R = 0 := by
  ext i a b
  rw [mm_apply, snd_mm_apply]
  exact _root_.ite_eq_right (by intro h; cases h)

@[simp] theorem snd_inr_assoc (x : Mat B C R) :
    snd A B R ◆ inr A B R ◆ x = x := by rw [← mm_assoc, snd_inr, one_mm]

@[simp] theorem snd_inl_assoc (x : Mat A C R) :
    snd A B R ◆ inl A B R ◆ x = 0 := by rw [← mm_assoc, snd_inl, zero_mm]


theorem ext_rows {x y : Mat (A+B) C R}
    (h : fst A B R ◆ x = fst A B R ◆ y)
    (g : snd A B R ◆ x = snd A B R ◆ y) : x = y := by
  ext i a c
  rcases a with a|b
  · simpa using congrArg (fun z : Mat A C R => z i a c) h
  · simpa using congrArg (fun z : Mat B C R => z i b c) g

theorem ext_cols {x y : Mat C (A+B) R}
    (h : x ◆ inl A B R = y ◆ inl A B R)
    (g : x ◆ inr A B R = y ◆ inr A B R) : x = y := by
  ext i c a
  rcases a with a|b
  · simpa using congrArg (fun z : Mat C A R => z i c a) h
  · simpa using congrArg (fun z : Mat C B R => z i c b) g

theorem sum_proj : inl A B R ◆ fst A B R + inr A B R ◆ snd A B R = 1 := by
  apply ext_rows <;> simp

def rows (x : Mat A C R) (y : Mat B C R) : Mat (A+B) C R :=
  fun i => Matrix.of (Sum.elim (x i) (y i))

def cols (x : Mat A B R) (y : Mat A C R) : Mat A (B+C) R := (x.tr.rows y.tr).tr

def block (x : Mat A B R) (y : Mat A D R) (z : Mat C B R) (w : Mat C D R) :
    Mat (A+C) (B+D) R := rows (cols x y) (cols z w)

def bidi (x : Mat A B R) (y : Mat C D R) : Mat (A+C) (B+D) R := block x 0 0 y


section
variable (x : Mat A C R) (y : Mat B C R)

omit [CommRing R] in
@[simp] theorem rows_inl (i a c) : rows x y i (.inl a) c = x i a c := rfl
omit [CommRing R] in
@[simp] theorem rows_inr (i b c) : rows x y i (.inr b) c = y i b c := rfl

@[simp] theorem fst_rows : fst A B R ◆ rows x y = x := by ext; simp
@[simp] theorem snd_rows : snd A B R ◆ rows x y = y := by ext; simp

omit [CommRing R] in
@[simp] theorem tr_rows : (rows x y).tr = cols x.tr y.tr := rfl

theorem rows_eq : rows x y = inl A B R ◆ x + inr A B R ◆ y := by
  apply ext_rows <;> simp

theorem rows_mm (z : Mat C D R) :
    rows x y ◆ z = rows (x ◆ z) (y ◆ z) := by rw [rows_eq, rows_eq]; simp

@[simp] theorem fst_rows_assoc (z : Mat C D R) :
    fst A B R ◆ rows x y ◆ z = x ◆ z := by rw [← mm_assoc, fst_rows]

@[simp] theorem snd_rows_assoc (z : Mat C D R) :
    snd A B R ◆ rows x y ◆ z = y ◆ z := by rw [← mm_assoc, snd_rows]

@[simp] theorem rows_fst_snd : rows (fst A B R) (snd A B R) = 1 := by
  apply ext_rows <;> simp
end

omit [CommRing R] in
@[simp] theorem cols_inl_apply (x : Mat C A R) (y : Mat C B R) (i c a) :
    cols x y i c (.inl a) = x i c a := rfl
omit [CommRing R] in
@[simp] theorem cols_inr_apply (x : Mat C A R) (y : Mat C B R) (i c b) :
    cols x y i c (.inr b) = y i c b := rfl


section
variable (x : Mat C A R) (y : Mat C B R)

@[simp] theorem cols_inl : cols x y ◆ inl A B R = x := by ext; simp
@[simp] theorem cols_inr : cols x y ◆ inr A B R = y := by ext; simp

@[simp] theorem cols_inl_assoc (z : Mat A D R) :
    cols x y ◆ inl A B R ◆ z = x ◆ z := by rw [← mm_assoc, cols_inl]
@[simp] theorem cols_inr_assoc (z : Mat B D R) :
    cols x y ◆ inr A B R ◆ z = y ◆ z := by rw [← mm_assoc, cols_inr]

omit [CommRing R] in
@[simp] theorem tr_cols : (cols x y).tr = rows x.tr y.tr := rfl

theorem cols_eq : cols x y = x ◆ fst A B R + y ◆ snd A B R := by
  apply ext_cols <;> simp

theorem mm_cols (z : Mat D C R) :
    z ◆ cols x y = cols (z ◆ x) (z ◆ y) := by apply ext_cols <;> simp

@[simp] theorem cols_inl_inr : cols (inl A B R) (inr A B R) = 1 := by
  apply ext_cols <;> simp

@[simp] theorem cols_rows (z : Mat A D R) (w : Mat B D R) :
    cols x y ◆ rows z w = x ◆ z + y ◆ w := by rw [cols_eq]; simp
end

section
variable (x : Mat A B R) (y : Mat A D R) (z : Mat C B R) (w : Mat C D R)

omit [CommRing R] in
theorem block_apply (i) :
    block x y z w i = Matrix.fromBlocks (x i) (y i) (z i) (w i) := by
  ext a b
  rcases a with _|_ <;> rcases b with _|_ <;> rfl


omit [CommRing R] in
theorem block_cols : block x y z w = cols (rows x z) (rows y w) := by
  ext i a b
  rcases a with _|_ <;> rcases b with _|_ <;> rfl

omit [CommRing R] in
@[simp] theorem tr_block : (block x y z w).tr = block x.tr z.tr y.tr w.tr := by
  rw [block_cols]; rfl

@[simp] theorem fst_block : fst A C R ◆ block x y z w = cols x y := fst_rows ..
@[simp] theorem snd_block : snd A C R ◆ block x y z w = cols z w := snd_rows ..

@[simp] theorem block_inl : block x y z w ◆ inl B D R = rows x z := by
  rw [block_cols, cols_inl]
@[simp] theorem block_inr : block x y z w ◆ inr B D R = rows y w := by
  rw [block_cols, cols_inr]

@[simp] theorem fst_block_assoc (u : Mat (B+D) E R) :
    fst A C R ◆ block x y z w ◆ u = cols x y ◆ u := fst_rows_assoc ..
@[simp] theorem snd_block_assoc (u : Mat (B+D) E R) :
    snd A C R ◆ block x y z w ◆ u = cols z w ◆ u := snd_rows_assoc ..

@[simp] theorem block_inl_assoc (u : Mat B E R) :
    block x y z w ◆ inl B D R ◆ u = rows x z ◆ u := by rw [← mm_assoc, block_inl]
@[simp] theorem block_inr_assoc (u : Mat D E R) :
    block x y z w ◆ inr B D R ◆ u = rows y w ◆ u := by rw [← mm_assoc, block_inr]

@[simp] theorem block_rows (a : Mat B E R) (b : Mat D E R) :
    block x y z w ◆ rows a b = rows (x ◆ a + y ◆ b) (z ◆ a + w ◆ b) := by
  apply ext_rows <;> simp


@[simp] theorem cols_block (a : Mat E A R) (b : Mat E C R) :
    cols a b ◆ block x y z w = cols (a ◆ x + b ◆ z) (a ◆ y + b ◆ w) := by
  apply ext_cols <;> simp

theorem block_mm {F} (a : Mat B E R) (b : Mat B F R) (c : Mat D E R) (d : Mat D F R) :
    block x y z w ◆ block a b c d = block (x ◆ a + y ◆ c) (x ◆ b + y ◆ d)
      (z ◆ a + w ◆ c) (z ◆ b + w ◆ d) := by
  apply ext_rows <;> simp
end

section
variable (x : Mat A B R) (y : Mat C D R)

/-- Block direct sum. -/
theorem bidi_apply (i) :
    bidi x y i = Matrix.fromBlocks (x i) 0 0 (y i) := block_apply ..

@[simp] theorem tr_bidi : (bidi x y).tr = bidi x.tr y.tr := tr_block ..

@[simp] theorem fst_bidi : fst A C R ◆ bidi x y = x ◆ fst B D R := by
  unfold bidi
  rw [fst_block, cols_eq]; simp

@[simp] theorem snd_bidi : snd A C R ◆ bidi x y = y ◆ snd B D R := by
  unfold bidi
  rw [snd_block, cols_eq]; simp

@[simp] theorem bidi_inl : bidi x y ◆ inl B D R = inl A C R ◆ x := by
  unfold bidi
  rw [block_inl, rows_eq]; simp

@[simp] theorem bidi_inr : bidi x y ◆ inr B D R = inr A C R ◆ y := by
  unfold bidi
  rw [block_inr, rows_eq]; simp

@[simp] theorem fst_bidi_assoc (u : Mat (B+D) E R) :
    fst A C R ◆ bidi x y ◆ u = x ◆ fst B D R ◆ u := by
  rw [← mm_assoc, fst_bidi, mm_assoc]


@[simp] theorem snd_bidi_assoc (u : Mat (B+D) E R) :
    snd A C R ◆ bidi x y ◆ u = y ◆ snd B D R ◆ u := by
  rw [← mm_assoc, snd_bidi, mm_assoc]

@[simp] theorem bidi_inl_assoc (u : Mat B E R) :
    bidi x y ◆ inl B D R ◆ u = inl A C R ◆ x ◆ u := by
  rw [← mm_assoc, bidi_inl, mm_assoc]

@[simp] theorem bidi_inr_assoc (u : Mat D E R) :
    bidi x y ◆ inr B D R ◆ u = inr A C R ◆ y ◆ u := by
  rw [← mm_assoc, bidi_inr, mm_assoc]

@[simp] theorem bidi_rows (a : Mat B E R) (b : Mat D E R) :
    bidi x y ◆ rows a b = rows (x ◆ a) (y ◆ b) := by
  simp [bidi]

@[simp] theorem cols_bidi (a : Mat E A R) (b : Mat E C R) :
    cols a b ◆ bidi x y = cols (a ◆ x) (b ◆ y) := by
  simp [bidi]

theorem bidi_mm {F} (z : Mat B E R) (w : Mat D F R) :
    bidi x y ◆ bidi z w = bidi (x ◆ z) (y ◆ w) := by
  simp [bidi, block_mm]

@[simp] theorem bidi_one : bidi (1 : Mat A A R) (1 : Mat B B R) = 1 := by
  apply ext_cols <;> simp
end

variable {S : Type} [CommRing S] (f : R →+* S)

@[simp] theorem map_inl : map f (inl A B R) = inl A B S := map_graph ..
@[simp] theorem map_inr : map f (inr A B R) = inr A B S := map_graph ..
@[simp] theorem map_fst : map f (fst A B R) = fst A B S := by simp only [fst, map_tr, map_inl]

@[simp] theorem map_snd : map f (snd A B R) = snd A B S := by simp only [snd, map_tr, map_inr]

@[simp] theorem map_rows (x : Mat A C R) (y : Mat B C R) :
    map f (rows x y) = rows (map f x) (map f y) := by simp [rows_eq]

@[simp] theorem map_cols (x : Mat A B R) (y : Mat A C R) :
    map f (cols x y) = cols (map f x) (map f y) := by simp [cols_eq]

@[simp] theorem map_block (x : Mat A B R) (y : Mat A D R) (z : Mat C B R) (w : Mat C D R) :
    map f (block x y z w) = block (map f x) (map f y) (map f z) (map f w) := by simp [block]

@[simp] theorem map_bidi (x : Mat A B R) (y : Mat C D R) :
    map f (bidi x y) = bidi (map f x) (map f y) := by simp [bidi]

end Mat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
