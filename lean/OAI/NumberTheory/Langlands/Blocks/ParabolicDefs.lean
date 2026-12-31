module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import OAI.NumberTheory.Langlands.Blocks.BlockMatrix

/-!
# Standard parabolic subgroups

See `OAI.NumberTheory.Langlands.Parabolic` for Borels.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {R : Type} [CommRing R]

/-- Upper block triangular subgroup. -/
def parabolic (R : Type) [CommRing R] : Subgroup (MGL n R) where
  carrier := {g | g.val.BlockTriangular s.idx}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' h h' := Matrix.BlockTriangular.mul h h'
  inv_mem' := by
    intro g h
    let := g.invertible
    change (g⁻¹).val.BlockTriangular _
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular h

lemma mem_parabolic {g : MGL n R} :
    g ∈ s.parabolic R ↔ ∀ ⦃i j⦄, s.idx j < s.idx i → g.val i j = 0 := Iff.rfl

lemma mem_parabolic_iff_slice {g : MGL n R} :
    g ∈ s.parabolic R ↔ ∀ i j, j < i → s.slice g.val i j = 0 :=
  s.blockTriangular_iff

lemma mgl_ext {g h : MGL n R} (e : ∀ i j, s.slice g.val i j = s.slice h.val i j) :
    g = h :=
  Units.ext (s.ext_slice e)

/-- Levi embedding. -/
def block : (∀ i, MGL (s.size i) R) →* MGL n R :=
  MonoidHom.toHomUnits {
    toFun d := s.blockDiagonal fun i => (d i).val
    map_one' := s.blockDiagonal_one
    map_mul' d d' := s.blockDiagonal_mul (fun i => (d i).val) (fun i => (d' i).val)
  }

variable (d : ∀ i, MGL (s.size i) R)

lemma val_block : (s.block d).val = s.blockDiagonal fun i => (d i).val := rfl

@[simp]
lemma slice_block (i : ι) : s.slice (s.block d).val i i = (d i).val :=
  s.slice_blockDiagonal ..

lemma slice_block_of_ne {i j : ι} (h : i ≠ j) : s.slice (s.block d).val i j = 0 :=
  s.slice_blockDiagonal_of_ne _ h

lemma block_apply (i : ι) (x y : Fin (s.size i)) :
    (s.block d).val (s.coord i x) (s.coord i y) = (d i).val x y := by
  rw [← s.slice_apply (s.block d).val, slice_block]

lemma block_apply_of_ne {i j : ι} (h : i ≠ j) (x : Fin (s.size i)) (y : Fin (s.size j)) :
    (s.block d).val (s.coord i x) (s.coord j y) = 0 := by
  rw [← s.slice_apply (s.block d).val, s.slice_block_of_ne _ h]; rfl

lemma slice_mul_block (g : MGL n R) (i j : ι) :
    s.slice (g * s.block d).val i j = s.slice g.val i j * (d j).val :=
  s.slice_mul_blockDiagonal ..

lemma slice_block_mul (g : MGL n R) (i j : ι) :
    s.slice (s.block d * g).val i j = (d i).val * s.slice g.val i j :=
  s.slice_blockDiagonal_mul ..

@[simp]
lemma block_mem_parabolic : s.block d ∈ s.parabolic R :=
  s.mem_parabolic_iff_slice.mpr fun _ _ h => s.slice_block_of_ne d h.ne'

/-- Levi embedding with target restricted to the parabolic. -/
def blockP : (∀ i, MGL (s.size i) R) →* s.parabolic R :=
  s.block.codRestrict _ s.block_mem_parabolic

@[simp]
lemma coe_blockP : (s.blockP d : MGL n R) = s.block d := rfl

lemma block_injective : Function.Injective (s.block (R := R)) := by
  intro a b h
  funext i
  apply Units.ext
  rw [← slice_block, ← slice_block, h]

@[simp]
lemma block_inj {a b : ∀ i, MGL (s.size i) R} : s.block a = s.block b ↔ a = b :=
  s.block_injective.eq_iff

/-- Levi projection. -/
def proj : s.parabolic R →* (∀ i, MGL (s.size i) R) :=
  MonoidHom.pi fun i =>
    MonoidHom.toHomUnits {
      toFun g := s.slice g.1.val i i
      map_one' := s.slice_one i
      map_mul' g h := s.slice_mul_self g.2 h.2 i
    }

lemma val_proj (g : s.parabolic R) (i : ι) :
    (s.proj g i).val = s.slice g.1.val i i := rfl

lemma proj_apply (g : s.parabolic R) (i : ι) (x y : Fin (s.size i)) :
    (s.proj g i).val x y = g.1.val (s.coord i x) (s.coord i y) := rfl

@[simp]
lemma proj_block : s.proj ⟨s.block d, s.block_mem_parabolic d⟩ = d :=
  funext fun i => Units.ext (s.slice_block d i)

@[simp]
lemma proj_blockP : s.proj (s.blockP d) = d := s.proj_block d

lemma det_parabolic (g : s.parabolic R) :
    MGL.det g.1 = ∏ i, MGL.det (s.proj g i) := by
  apply Units.ext
  simpa [val_proj] using s.det_eq_prod g.2

@[simp]
lemma det_block : MGL.det (s.block d) = ∏ i, MGL.det (d i) := by
  simpa using s.det_parabolic (s.blockP d)

/-- Unipotent radical, as a subgroup of the full GL. -/
def unipotent (R : Type) [CommRing R] : Subgroup (MGL n R) where
  carrier := {g | ∃ h : g ∈ s.parabolic R, s.proj ⟨g,h⟩ = 1}
  one_mem' := ⟨(s.parabolic R).one_mem, map_one s.proj⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    refine ⟨(s.parabolic R).mul_mem hg hh, ?_⟩
    change s.proj (⟨g,hg⟩ * ⟨h,hh⟩) = _
    rw [map_mul, hg', hh', one_mul]
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    refine ⟨(s.parabolic R).inv_mem hg, ?_⟩
    change s.proj (⟨g,hg⟩⁻¹) = _
    rw [map_inv, hg', inv_one]

lemma unipotent_le_parabolic : s.unipotent R ≤ s.parabolic R :=
  fun _ h => h.1

lemma mem_unipotent_iff_exists {g : MGL n R} :
    g ∈ s.unipotent R ↔ ∃ h : g ∈ s.parabolic R, s.proj ⟨g,h⟩ = 1 := Iff.rfl

lemma mem_unipotent_iff_proj (g : s.parabolic R) :
    g.1 ∈ s.unipotent R ↔ s.proj g = 1 := by
  rw [mem_unipotent_iff_exists]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.2,h⟩⟩

lemma mem_unipotent_iff_slice {g : MGL n R} :
    g ∈ s.unipotent R ↔ g ∈ s.parabolic R ∧ ∀ i, s.slice g.val i i = 1 := by
  rw [mem_unipotent_iff_exists]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, fun i => ?_⟩
    change (s.proj ⟨g,h⟩ i).val = 1
    rw [h']; rfl
  · rintro ⟨h,h'⟩
    exact ⟨h, funext fun i => Units.ext (h' i)⟩

lemma mem_unipotent {g : MGL n R} :
    g ∈ s.unipotent R ↔ ∀ ⦃i j⦄, s.idx j ≤ s.idx i →
      g.val i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [mem_unipotent_iff_slice, mem_parabolic]
  constructor
  · rintro ⟨h,h'⟩ i j hij
    rcases hij.lt_or_eq with hij | hij
    · rw [h hij, Matrix.one_apply_ne (ne_of_apply_ne _ hij.ne')]
    · obtain ⟨k,x,rfl⟩ := s.exists_coord i
      rw [idx_coord] at hij
      obtain ⟨y,rfl⟩ := (s.idx_eq_iff _ _).mp hij
      rw [← s.slice_apply g.val, ← s.slice_apply 1, h', slice_one]
  · intro h
    refine ⟨fun i j hij => (h hij.le).trans (Matrix.one_apply_ne (ne_of_apply_ne _ hij.ne')),
      fun i => ?_⟩
    rw [← s.slice_one i]
    ext
    exact h (by simp)

lemma det_of_mem_unipotent {g : MGL n R} (h : g ∈ s.unipotent R) : MGL.det g = 1 := by
  obtain ⟨h,h'⟩ := s.mem_unipotent_iff_exists.mp h
  simpa [h'] using s.det_parabolic ⟨g,h⟩

section Lower

/-- Lower parabolic via contragredient. -/
def lower (R : Type) [CommRing R] : Subgroup (MGL n R) :=
  (s.parabolic R).comap MGL.contragredient.toMonoidHom

/-- Lower unipotent radical. -/
def lowerUnipotent (R : Type) [CommRing R] : Subgroup (MGL n R) :=
  (s.unipotent R).comap MGL.contragredient.toMonoidHom

lemma mem_lower_iff_contragredient {g : MGL n R} :
    g ∈ s.lower R ↔ MGL.contragredient g ∈ s.parabolic R := Iff.rfl

lemma mem_lowerUnipotent_iff_contragredient {g : MGL n R} :
    g ∈ s.lowerUnipotent R ↔ MGL.contragredient g ∈ s.unipotent R := Iff.rfl

lemma mem_lower_iff_transpose {g : MGL n R} :
    g ∈ s.lower R ↔ MGL.transpose g ∈ s.parabolic R :=
  show (MGL.transpose g)⁻¹ ∈ s.parabolic R ↔ _ from
    (s.parabolic R).inv_mem_iff

lemma mem_lowerUnipotent_iff_transpose {g : MGL n R} :
    g ∈ s.lowerUnipotent R ↔ MGL.transpose g ∈ s.unipotent R :=
  show (MGL.transpose g)⁻¹ ∈ s.unipotent R ↔ _ from
    (s.unipotent R).inv_mem_iff

/-- Equivalence of lower and upper via contragredient. -/
def lowerEquiv : s.lower R ≃* s.parabolic R where
  toFun g := ⟨MGL.contragredient g.1, g.2⟩
  invFun g := ⟨MGL.contragredient g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := Subtype.ext (map_mul MGL.contragredient _ _)

@[simp]
lemma coe_lowerEquiv (g : s.lower R) : (s.lowerEquiv g).1 = MGL.contragredient g.1 := rfl

@[simp]
lemma coe_lowerEquiv_symm (g : s.parabolic R) :
    (s.lowerEquiv.symm g).1 = MGL.contragredient g.1 := rfl

/-- Projection to Levi from lower. -/
def lowerProj : s.lower R →* (∀ i, MGL (s.size i) R) where
  toFun g i := MGL.contragredient (s.proj (s.lowerEquiv g) i)
  map_one' := by ext i : 1; simp
  map_mul' _ _ := by ext i : 1; simp

lemma lowerProj_def (g : s.lower R) (i : ι) :
    s.lowerProj g i = MGL.contragredient (s.proj (s.lowerEquiv g) i) := rfl

lemma val_lowerProj (g : s.lower R) (i : ι) :
    (s.lowerProj g i).val = s.slice g.1.val i i := rfl

lemma lowerProj_apply (g : s.lower R) (i : ι) (x y : Fin (s.size i)) :
    (s.lowerProj g i).val x y = g.1.val (s.coord i x) (s.coord i y) := rfl

lemma transpose_block :
    MGL.transpose (s.block d) = s.block fun i => MGL.transpose (d i) := by
  refine s.mgl_ext fun i j => ?_
  by_cases h : i = j
  · subst j; simp
  · simp [slice_block_of_ne, h, Ne.symm h]

lemma contragredient_block :
    MGL.contragredient (s.block d) = s.block fun i => MGL.contragredient (d i) := by
  rw [MGL.contragredient_apply, ← map_inv, transpose_block]; rfl

@[simp]
lemma block_mem_lower : s.block d ∈ s.lower R := by
  rw [mem_lower_iff_transpose, transpose_block]
  exact s.block_mem_parabolic _

@[simp]
lemma lowerProj_block : s.lowerProj ⟨s.block d, s.block_mem_lower d⟩ = d :=
  funext fun i => Units.ext (s.slice_block d i)

end Lower

end OAI.NumberTheory.Langlands.Blocks
