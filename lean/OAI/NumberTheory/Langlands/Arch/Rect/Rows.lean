module

public import OAI.NumberTheory.Langlands.Arch.Rect.Rectangle
public import OAI.LieTheory.Langlands.Lie
public import OAI.NumberTheory.Langlands.MGL.Binary
public import OAI.LieTheory.Langlands.SmoothDefs
import OAI.NumberTheory.Langlands.Arch.Rect.RectCovariant
import OAI.LieTheory.Langlands.Units

/-!
# Smooth descent to the frame locus, compact transport
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Rect

open LieTheory.Langlands

open MGL Set Topology
open scoped ContDiff

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Units

open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-- Use Pi-space as an intermediate to avoid mixing matrix norms. -/
private def forget :
    Matrix (Fin n) (Fin n) K ≃L[ℝ] (Fin n → Fin n → K) :=
  (show Matrix (Fin n) (Fin n) K ≃ₗ[ℝ] (Fin n → Fin n → K) from
    { toFun := fun x i j => x i j
      invFun := Matrix.of
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).toContinuousLinearEquiv

lemma smooth_entries :
    Smooth (fun g : MGL n K => fun i j => g.val i j) :=
  isC_val.postcomp (forget (K:=K) (n:=n)).contDiff

private lemma at_entries (f : (Fin n → Fin n → K) → E)
    (hf : Smooth (fun g : MGL n K => f (fun i j => g.val i j))) (g : MGL n K) :
    ContDiffAt ℝ ∞ f (fun i j => g.val i j) := by
  have h : ContDiffAt ℝ ∞ (f ∘ forget) g.val :=
    isCAt_units.mp (hf.isCAt g)
  exact h.comp (f := (forget (K:=K) (n:=n)).symm) (fun i j => g.val i j) (forget (K:=K) (n:=n)).symm.contDiff.contDiffAt

private lemma open_entries (n : ℕ) :
    IsOpenMap (fun g : MGL n K => fun i j => g.val i j) :=
  (forget (n:=n) (K:=K)).isOpenMap.comp Units.isOpenEmbedding_val.isOpenMap

end Units

open scoped Matrix.Norms.Elementwise

lemma smooth_val {n : ℕ} : Smooth (fun g : MGL n K => g.val) := by
  let f : (Fin n → Fin n → K) →ₗ[ℝ] Matrix (Fin n) (Fin n) K :=
    { toFun := Matrix.of
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact smooth_entries.postcomp f.toContinuousLinearMap.contDiff


def rows (g : MGL (m+1) K) : Mat m K :=
  g.val.submatrix Fin.castSucc id

/-- Matrices which extend to an invertible one. -/
def locus (m : ℕ) (K : Type) [NontriviallyNormedField K] : Set (Mat m K) :=
  Set.range rows

private def cut : (Fin (m+1) → Fin (m+1) → K) →L[ℝ] Mat m K :=
  (show (Fin (m+1) → Fin (m+1) → K) →ₗ[ℝ] Mat m K from
    { toFun := fun g => Matrix.of fun i j => g i.castSucc j
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).toContinuousLinearMap

lemma smooth_rows : Smooth (rows (m:=m) (K:=K)) :=
  smooth_entries.postcomp (cut (m:=m) (K:=K)).contDiff

private lemma cut_surj : Function.Surjective (cut (m:=m) (K:=K)) := by
  intro X
  refine ⟨Fin.snoc (α := fun _ => _) (fun i j => X i j) 0, ?_⟩
  ext i j
  change Fin.snoc (α := fun _ => _) (fun i j => X i j) 0 i.castSucc j = _
  rw [Fin.snoc_castSucc]

lemma rows_isOpenMap : IsOpenMap (rows (m:=m) (K:=K)) :=
  ((cut (K:=K) (m:=m)).isOpenMap cut_surj).comp (open_entries (K:=K) _)

lemma isOpen_locus : IsOpen (locus m K) :=
  rows_isOpenMap.isOpen_range

lemma smooth_descend (f : Mat m K → E) (hf : tsupport f ⊆ locus m K)
    (h : Smooth (f ∘ rows)) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro X
  by_cases hx : X ∈ tsupport f
  · obtain ⟨g,rfl⟩ := hf hx
    let y := fun i j => g.val i j
    let p := cut (m:=m) (K:=K)
    have top : ContDiffAt ℝ ∞ (f ∘ p) y := at_entries (f ∘ p) h g
    obtain ⟨L,hL⟩ := p.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr cut_surj)
    have l (z) : p (L z) = z := LinearMap.congr_fun hL z
    let sec z := y + L (z - p y)
    have e : sec (p y) = y := by simp [sec]
    have e' : (f ∘ p) ∘ sec = f := by
      funext z; rw [Function.comp_apply, Function.comp_apply]; unfold sec
      rw [map_add,l,add_sub_cancel]
    rw [← e] at top
    rw [← e']
    have s : ContDiff ℝ ∞ sec :=
      contDiff_const.add (L.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
    exact top.comp (p y) s.contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

private lemma lift_compact {C : Set (Mat m K)} (hC : IsCompact C) (sub : C ⊆ locus m K) :
    ∃ D : Set (MGL (m+1) K), IsCompact D ∧ C ⊆ rows '' D := by
  choose U hU nU using fun g : MGL (m+1) K => exists_compact_mem_nhds g
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover (fun g => rows '' interior (U g))
    (fun g => rows_isOpenMap _ isOpen_interior)
    (fun x hx => by
      obtain ⟨g,rfl⟩ := sub hx
      exact mem_iUnion.mpr ⟨g, g, mem_interior_iff_mem_nhds.mpr (nU g), rfl⟩)
  refine ⟨⋃ g ∈ s, U g, s.finite_toSet.isCompact_biUnion (fun g _ => hU g), fun x hx => ?_⟩
  obtain ⟨g,hg,y,hy,rfl⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨y, mem_iUnion₂.mpr ⟨g,hg,interior_subset hy⟩, rfl⟩

section
omit [LocalFld K] [IsArch K]

lemma rows_mem (g : MGL (m+1) K) : rows g ∈ locus m K := ⟨_,rfl⟩

lemma frame_mem : frame m K ∈ locus m K := rows_mem 1

lemma rows_eq (g : MGL (m+1) K) : rows g = frame m K * g.val :=
  (frame_mul _).symm

lemma rows_mul (g g' : MGL (m+1) K) : rows (g*g') = rows g * g'.val := by
  rw [rows_eq,rows_eq, Matrix.mul_assoc]; rfl

abbrev upper : MGL m K →* MGL (m+1) K := embedUL (Nat.le_succ m)

lemma rows_upper (h : MGL m K) (g : MGL (m+1) K) :
    rows (upper h * g) = h.val * rows g := by
  rw [rows_mul, rows_eq, rows_eq, ← Matrix.mul_assoc, upper, frame_embed]

lemma mem_locus_left (h : MGL m K) {X} (hx : X ∈ locus m K) :
    h.val * X ∈ locus m K := by
  obtain ⟨g,rfl⟩ := hx
  exact ⟨_,rows_upper h g⟩

lemma mem_locus_right (g : MGL (m+1) K) {X} (hx : X ∈ locus m K) :
    X * g.val ∈ locus m K := by
  obtain ⟨q,rfl⟩ := hx
  exact ⟨_, rows_mul q g⟩

private def ratio (g g' : MGL (m+1) K) : Matrix (Fin m) (Fin m) K :=
  (rows (g * g'⁻¹)).submatrix id Fin.castSucc

private lemma ratio_eq (g g' : MGL (m+1) K) (h : MGL m K)
    (e : rows g = h.val * rows g') : ratio g g' = h.val := by
  rw [← rows_upper] at e
  rw [ratio, rows_mul,e, ← rows_mul, mul_inv_cancel_right]
  ext i j
  change (upper h).val i.castSucc j.castSucc = _
  exact embedUL_apply_castLE (Nat.le_succ m) h i j

end

/-- Compact transport under the left action. -/
lemma compact_transport {C D : Set (Mat m K)} (hC : IsCompact C) (c : C ⊆ locus m K)
    (hD : IsCompact D) (d : D ⊆ locus m K) :
    ∃ S : Set (MGL m K), IsCompact S ∧
      ∀ h : MGL m K, ∀ X ∈ C, h.val * X ∈ D → h ∈ S := by
  obtain ⟨U,hU,u⟩ := lift_compact hC c
  obtain ⟨V,hV,v⟩ := lift_compact hD d
  let r (p : MGL (m+1) K × MGL (m+1) K) := (ratio p.2 p.1, MulOpposite.op (ratio p.1 p.2))
  have cr : Continuous r := by unfold r ratio rows; fun_prop
  refine ⟨_,Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((hU.prod hV).image cr), fun h x hx he => ?_⟩
  obtain ⟨g,hg,rfl⟩ := u hx
  obtain ⟨g',hg',e⟩ := v he
  have e' : rows g = (h⁻¹).val * rows g' := by
    rw [e, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  exact ⟨(g,g'), ⟨hg,hg'⟩, Prod.ext (ratio_eq _ _ _ e)
    (congrArg MulOpposite.op (ratio_eq _ _ _ e'))⟩

omit [LocalFld K] [IsArch K] in
lemma mem_of_mul {X : Mat m K} {Y : Matrix (Fin (m+1)) (Fin m) K} (e : X * Y = 1) :
    X ∈ locus m K := by
  have lin : LinearIndependent K X.row := by
    apply LinearIndependent.of_comp Y.vecMulLinear
    change LinearIndependent K (X * Y).row
    rw [e, Matrix.linearIndependent_rows_iff_isUnit]
    exact isUnit_one
  obtain ⟨z,hz⟩ := exists_linearIndependent_snoc_of_lt_finrank lin (by simp)
  let g := Matrix.of (Fin.snoc (α := fun _ => _) X.row z)
  have u : IsUnit g := Matrix.linearIndependent_rows_iff_isUnit.mp hz
  refine ⟨u.unit, ?_⟩
  ext i j
  change Fin.snoc (α := fun _ => _) X.row z i.castSucc j = _
  rw [Fin.snoc_castSucc]
  rfl

end OAI.NumberTheory.Langlands.Arch.Rect
