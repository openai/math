module

public import OAI.NumberTheory.Langlands.BZ.Geo.GeoBase
public import OAI.NumberTheory.Langlands.MGL.Cat
import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# Quadrant calculations for the geometric lemma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Geo

open MGL

variable {K : Type}
  {a b c d n m : ℕ} (u : a+b=n) (v : c+d=m)


def TL (x : Mat K n m) : Mat K a c :=
  x.submatrix ((Blocks.bin a b u).coord false) ((Blocks.bin c d v).coord false)

def TR (x : Mat K n m) : Mat K a d :=
  x.submatrix ((Blocks.bin a b u).coord false) ((Blocks.bin c d v).coord true)

def BL (x : Mat K n m) : Mat K b c :=
  x.submatrix ((Blocks.bin a b u).coord true) ((Blocks.bin c d v).coord false)

def BR (x : Mat K n m) : Mat K b d :=
  x.submatrix ((Blocks.bin a b u).coord true) ((Blocks.bin c d v).coord true)

lemma quad_ext {x y : Mat K n m}
    (h₁ : TL u v x = TL u v y) (h₂ : TR u v x = TR u v y)
    (h₃ : BL u v x = BL u v y) (h₄ : BR u v x = BR u v y) : x = y := by
  ext i j
  obtain ⟨_ | _,i,rfl⟩ := (Blocks.bin a b u).exists_coord i <;>
    obtain ⟨_ | _,j,rfl⟩ := (Blocks.bin c d v).exists_coord j
  · exact congrFun (congrFun h₁ i) j
  · exact congrFun (congrFun h₂ i) j
  · exact congrFun (congrFun h₃ i) j
  · exact congrFun (congrFun h₄ i) j

section
variable (x : Mat K a c) (y : Mat K a d) (z : Mat K b c) (t : Mat K b d)

def assemble : Mat K n m :=
  vcat u (hcat v x y) (hcat v z t)

@[simp] lemma TL_assemble : TL u v (assemble u v x y z t) = x := by
  ext
  simp only [TL, Matrix.submatrix_apply, assemble, coord_left, vcat_top, hcat_left]

@[simp] lemma TR_assemble : TR u v (assemble u v x y z t) = y := by
  ext
  simp only [TR, Matrix.submatrix_apply, assemble, coord_left, coord_right, vcat_top, hcat_right]

@[simp] lemma BL_assemble : BL u v (assemble u v x y z t) = z := by
  ext
  simp only [BL, Matrix.submatrix_apply, assemble, coord_right, coord_left, vcat_bot, hcat_left]

@[simp] lemma BR_assemble : BR u v (assemble u v x y z t) = t := by
  ext
  simp only [BR, Matrix.submatrix_apply, assemble, coord_right, vcat_bot, hcat_right]

end

variable [NontriviallyNormedField K]

@[simp] lemma TL_zero : TL u v (0 : Mat K n m) = 0 := rfl
lemma TL_add (x y : Mat K n m) : TL u v (x + y) = TL u v x + TL u v y := rfl

@[simp] lemma TR_zero : TR u v (0 : Mat K n m) = 0 := rfl
lemma TR_add (x y : Mat K n m) : TR u v (x + y) = TR u v x + TR u v y := rfl

@[simp] lemma BL_zero : BL u v (0 : Mat K n m) = 0 := rfl
lemma BL_add (x y : Mat K n m) : BL u v (x + y) = BL u v x + BL u v y := rfl

@[simp] lemma BR_zero : BR u v (0 : Mat K n m) = 0 := rfl
lemma BR_add (x y : Mat K n m) : BR u v (x + y) = BR u v x + BR u v y := rfl

lemma BL_sub (x y : Mat K n m) : BL u v (x-y) = BL u v x - BL u v y := rfl

def put (x : Mat K b c) : Mat K n m := assemble u v 0 0 x 0

@[simp] lemma BL_put (x : Mat K b c) : BL u v (put u v x) = x := BL_assemble _ _ _ _ _ _

lemma put_zero : put u v (0 : Mat K b c) = 0 := by
  apply quad_ext u v <;> simp [put]

lemma put_add (x y : Mat K b c) : put u v (x+y) = put u v x + put u v y := by
  apply quad_ext u v <;> simp [put, TL_add, TR_add, BL_add, BR_add]

lemma continuous_put : Continuous (put (K := K) u v) := by
  refine continuous_matrix ?_
  intro i j
  induction i using cat_cases u <;> induction j using cat_cases v <;>
    simp [put, assemble] <;> fun_prop

lemma BL_mul {e f k : ℕ} (w : e+f=k) (x : Mat K n k) (y : Mat K k m) :
    BL u v (x * y) = BL u w x * TL w v y + BR u w x * BL w v y := by
  ext i j
  simp only [BL, TL, BR, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [cat_sum w]
  simp only [coord_left, coord_right]

lemma mem_P (x : MGL n K) : x ∈ P K u ↔ BL u u x.val = 0 := mem_bin_parabolic u

lemma BL_P (x : P K u) : BL u u x.1.val = 0 := (mem_P u x.1).mp x.property

lemma TL_proj (x : P K u) : TL u u x.1.val = (proj u x).1.val := rfl

lemma BR_proj (x : P K u) : BR u u x.1.val = (proj u x).2.val := rfl

lemma BL_biact (x : P K u) (z : Mat K n m) (y : P K v) :
    BL u v (x.1.val * z * y.1.val) =
      (proj u x).2.val * BL u v z * (proj v y).1.val := by
  rw [BL_mul u v v, BL_mul u v u, BL_P, BL_P, Matrix.zero_mul, zero_add,
    Matrix.mul_zero, add_zero, TL_proj, BR_proj]

lemma TL_block (x : M K a b) : TL u u (block₂ a b u x).val = x.1.val :=
  slice_block₂_ul u x

lemma TL_rad (x : Mat K a b) : TL u u (rad₂ a b u x).val = 1 :=
  slice_rad₂_ul u x

lemma TR_block (x : M K a b) : TR u u (block₂ a b u x).val = 0 :=
  slice_block₂_ur u x

lemma TR_rad (x : Mat K a b) : TR u u (rad₂ a b u x).val = x :=
  slice_rad₂_ur u x

lemma BL_block (x : M K a b) : BL u u (block₂ a b u x).val = 0 :=
  slice_block₂_ll u x

lemma BL_rad (x : Mat K a b) : BL u u (rad₂ a b u x).val = 0 :=
  slice_rad₂_ll u x

lemma BR_block (x : M K a b) : BR u u (block₂ a b u x).val = x.2.val :=
  slice_block₂_lr u x

lemma BR_rad (x : Mat K a b) : BR u u (rad₂ a b u x).val = 1 :=
  slice_rad₂_lr u x

@[simp] lemma TL_one : TL u u (1 : Mat K n n) = 1 := (Blocks.bin a b u).slice_one false
@[simp] lemma BR_one : BR u u (1 : Mat K n n) = 1 := (Blocks.bin a b u).slice_one true

/-! ### Change from column to row coordinates -/

variable (g : Blocks.Grid a b c d) (h : c+d=a+b)

def rot (x : MGL (a+b) K) : MGL (a+b) K := w g h * x * (w g h)⁻¹

lemma TL_rot (x : MGL (a+b) K) :
    TL (row a b) (row a b) (rot g h x).val =
      assemble g.ab g.ab
        (TL g.ac g.ac (TL h h x.val))
        (TL g.ac g.bd (TR h h x.val))
        (TL g.bd g.ac (BL h h x.val))
        (TL g.bd g.bd (BR h h x.val)) := by
  apply quad_ext g.ab g.ab
  all_goals
    simp only [TL_assemble, TR_assemble, BL_assemble, BR_assemble]
    ext
    simp only [TL, TR, BL, BR, Matrix.submatrix_apply, rot, w, weyl_conj_apply,
      g.inv_perm_A, g.inv_perm_B]

lemma BL_rot (x : MGL (a+b) K) :
    BL (row a b) (row a b) (rot g h x).val =
      assemble g.cd g.ab
        (BL g.ac g.ac (TL h h x.val))
        (BL g.ac g.bd (TR h h x.val))
        (BL g.bd g.ac (BL h h x.val))
        (BL g.bd g.bd (BR h h x.val)) := by
  apply quad_ext g.cd g.ab
  all_goals
    simp only [TL_assemble, TR_assemble, BL_assemble, BR_assemble]
    ext
    simp only [TL, TR, BL, BR, Matrix.submatrix_apply, rot, w, weyl_conj_apply,
      g.inv_perm_C, g.inv_perm_D, g.inv_perm_A, g.inv_perm_B]

lemma BR_rot (x : MGL (a+b) K) :
    BR (row a b) (row a b) (rot g h x).val =
      assemble g.cd g.cd
        (BR g.ac g.ac (TL h h x.val))
        (BR g.ac g.bd (TR h h x.val))
        (BR g.bd g.ac (BL h h x.val))
        (BR g.bd g.bd (BR h h x.val)) := by
  apply quad_ext g.cd g.cd
  all_goals
    simp only [TL_assemble, TR_assemble, BL_assemble, BR_assemble]
    ext
    simp only [TL, TR, BL, BR, Matrix.submatrix_apply, rot, w, weyl_conj_apply,
      g.inv_perm_C, g.inv_perm_D]

lemma assemble_eq_zero {x : Mat K a c} {y : Mat K a d} {z : Mat K b c} {t : Mat K b d} :
    assemble u v x y z t = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  constructor
  · intro e
    exact ⟨by simpa using congrArg (TL u v) e, by simpa using congrArg (TR u v) e,
      by simpa using congrArg (BL u v) e, by simpa using congrArg (BR u v) e⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    apply quad_ext u v <;> simp

lemma rot_mem (q : P K h) :
    rot g h q.1 ∈ P K (row a b) ↔
      ((proj h q).1 ∈ P K g.ac ∧ (proj h q).2 ∈ P K g.bd) ∧
        BL g.ac g.bd (TR h h q.1.val) = 0 := by
  rw [mem_P, mem_P, mem_P, BL_rot, assemble_eq_zero, BL_P, BL_zero, TL_proj, BR_proj]
  exact ⟨fun ⟨a,b,_,d⟩ ↦ ⟨⟨a,d⟩,b⟩, fun ⟨⟨a,d⟩,b⟩ ↦ ⟨a,b,rfl,d⟩⟩

lemma rot_bl_mem (r : R K g) : rot g h (bl h (incl g r)).1 ∈ P K (row a b) := by
  rw [rot_mem, proj_bl]
  have : TR h h (bl h (incl g r)).1.val = 0 := TR_block h (incl g r)
  exact ⟨⟨r.1.2,r.2.2⟩, by rw [this, BL_zero]⟩

lemma rot_up_mem (z : Mat K c d) :
    rot g h (up h (rad h z)).1 ∈ P K (row a b) ↔ BL g.ac g.bd z = 0 := by
  rw [rot_mem, proj_up]
  have : TR h h (up h (rad h z)).1.val = z := TR_rad h z
  rw [this]
  simp

lemma proj_rot_bl (r : R K g) :
    proj (row a b) ⟨_, rot_bl_mem g h r⟩ =
      (block₂ _ _ g.ab (ab g r), block₂ _ _ g.cd (cd g r)) := by
  apply Prod.ext
  · apply Units.ext
    change TL (row a b) (row a b) (rot g h (block₂ c d h (incl g r))).val = (block₂ _ _ g.ab (ab g r)).val
    rw [TL_rot, TL_block, TR_block, BL_block, BR_block]
    apply quad_ext g.ab g.ab
    all_goals simp only [TL_assemble, TR_assemble, BL_assemble, BR_assemble,
      TL_block, TR_block, BL_block, BR_block, TL_zero]
    all_goals rfl
  · apply Units.ext
    change BR (row a b) (row a b) (rot g h (block₂ c d h (incl g r))).val = (block₂ _ _ g.cd (cd g r)).val
    rw [BR_rot, TL_block, TR_block, BL_block, BR_block]
    apply quad_ext g.cd g.cd
    all_goals simp only [TL_assemble, TR_assemble, BL_assemble, BR_assemble,
      TL_block, TR_block, BL_block, BR_block, BR_zero]
    all_goals rfl

lemma proj_rot_up {z : Mat K c d} (hz : BL g.ac g.bd z = 0) :
    proj (row a b) ⟨_, (rot_up_mem g h z).mpr hz⟩ =
      (rad₂ _ _ g.ab (TL g.ac g.bd z), rad₂ _ _ g.cd (BR g.ac g.bd z)) := by
  apply Prod.ext
  · apply Units.ext
    change TL (row a b) (row a b) (rot g h (rad₂ c d h z)).val =
      (rad₂ _ _ g.ab (TL g.ac g.bd z)).val
    rw [TL_rot, TL_rad, TR_rad, BL_rad, BR_rad]
    apply quad_ext g.ab g.ab <;> simp [TL_rad, TR_rad, BL_rad, BR_rad]
  · apply Units.ext
    change BR (row a b) (row a b) (rot g h (rad₂ c d h z)).val =
      (rad₂ _ _ g.cd (BR g.ac g.bd z)).val
    rw [BR_rot, TL_rad, TR_rad, BL_rad, BR_rad]
    apply quad_ext g.cd g.cd <;> simp [TL_rad, TR_rad, BL_rad, BR_rad]

end OAI.NumberTheory.Langlands.BZ.Geo
