module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Probe
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Boundary
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Cartier

/-! Primitive paths are divisors, universally. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

lemma isIso_aff [Fintype I] [DecidableEq I] {A : Matrix I I ℤ}
    (h : IsUnit A.det) (a : I → Γ) : IsIso (aff a A) := by
  have : IsIso (aff 0 A) :=
    ⟨aff 0 A⁻¹,
      by rw [aff_aff, Matrix.nonsing_inv_mul _ h, affT_zero, aff_id],
      by rw [aff_aff, Matrix.mul_nonsing_inv _ h, affT_zero, aff_id]⟩
  rw [aff_eq, add_comm]
  change IsIso (aff 0 A ≫ translate (tors a))
  infer_instance

def surfPair : surf ≅ M.prod M where
  hom := (axis 0).pair (axis 1)
  inv := axes ![fst _ _, snd _ _]
  hom_inv_id := by apply axes_ext; intro i; fin_cases i <;> rfl
  inv_hom_id := rfl

namespace PathDivisor

variable (a : Tor2) (w : BVec)

/-- Coordinate of the parallel. -/
def height : Γ := rowT 0 (perp w) a

def centered (v : BVec) : surf ⟶ M := row (-rowT 0 v a) v

def normal : surf ⟶ M := centered a (perp w)

def line : Line surf := theta.pull (normal a w)
def sect : surf.Fn := (normal a w).comap (Curve.aux.sz KB)

lemma width : IsMat (line a w) (outer (perp w)) := .row ..

lemma mem : sect a w ∈ (line a w).sects :=
  theta.comap_mem _ (Curve.aux.sz_mem KB)

lemma path_centered (v : BVec) :
    path a w ≫ centered a v = stepM 0 (v ⬝ᵥ w) := by
  rw [centered, path_row]
  simp only [rowT, zero_add, neg_add_cancel]

lemma path_normal :
    path a w ≫ normal a w = 0 := by
  rw [normal, path_centered, perp_dot_self, stepM_zero, tor_zero]

lemma sect_zero (x : surf R) :
    sect a w x = 0 ↔ normal a w x = 0 := Curve.Proj.z_eq_zero _

lemma sect_zero_torspt (x : Tor2) :
    sect a w (torspt x) = 0 ↔ height x w = height a w := by
  rw [sect_zero, normal, centered, row_torspt, ← torpt_zero, torpt_injective.eq_iff]
  simp only [height, rowT, zero_add, neg_add_eq_zero]
  exact eq_comm

lemma coords {v : BVec} (h : v ⬝ᵥ w = 1) :
    IsIso ((normal a w).pair (centered a v)) := by
  let A : BMat := Matrix.of ![perp w, v]
  let b : Tor2 := ![-height a w, -rowT 0 v a]
  have hd : A.det = -1 := by
    rw [Matrix.det_fin_two, ← h, dotProduct, Fin.sum_univ_two]
    change -w 1 * v 1 - w 0 * v 0 = _
    ring
  have : IsIso (aff b A) := isIso_aff (by simp [hd]) _
  change IsIso (aff b A ≫ surfPair.hom)
  infer_instance

variable {w} (hw : IsCoprime (w 0) (w 1))
include hw

lemma dual : ∃ v : BVec, v ⬝ᵥ w = 1 :=
  let ⟨x,y,h⟩ := hw
  ⟨![x,y], by simpa [dotProduct, Fin.sum_univ_two]⟩

omit hw in
lemma recover {v : BVec} (h : v ⬝ᵥ w = 1) (x : surf R) (hx : sect a w x = 0) :
    path a w (centered a v x) = x := by
  have := coords a w h
  let e := asIso ((normal a w).pair (centered a v))
  have hi : Function.Injective (e.hom (R := R)) :=
    Function.LeftInverse.injective (inv_hom_apply e)
  apply hi
  change (normal a w _, centered a v _) = (_, _)
  rw [← comp_apply (path a w), ← comp_apply (path a w),
    path_normal, path_centered, h, stepM_id, id_apply, (sect_zero ..).mp hx]
  rfl

lemma injective : Function.Injective (path a w (R := R)) := by
  obtain ⟨v,h⟩ := dual hw
  have hi : Function.LeftInverse (centered a v (R := R)) (path a w (R := R)) := by
    intro x
    rw [← comp_apply, path_centered, h, stepM_id, id_apply]
  exact hi.injective

lemma image (x : surf R) :
    sect a w x = 0 ↔ ∃ y, path a w y = x := by
  obtain ⟨_,h⟩ := dual hw
  refine ⟨fun hx => ⟨_,recover a h x hx⟩, ?_⟩
  rintro ⟨y,rfl⟩
  rw [sect_zero, ← comp_apply, path_normal]
  rfl

lemma imageT (x : Tor2) :
    sect a w (torspt x) = 0 ↔ ∃ y, pathT a w y = x := by
  obtain ⟨v,h⟩ := dual hw
  constructor
  · intro hx
    have k := recover a h _ hx
    rw [centered, row_torspt, path_torpt] at k
    exact ⟨_,torspt_injective k⟩
  · rintro ⟨y,rfl⟩
    exact (image a hw _).mpr ⟨_, path_torpt ..⟩

lemma divisor {B : Type} [CommRing B] (φ : KB →+* B) :
    Divisor (surf.extend φ (sect a w)) ((path a w).base φ) where
  injective S := injective (R := S.restrict φ) a hw
  image {S} x := image (R := S.restrict φ) a hw x
  cartier := by
    obtain ⟨v,h⟩ := dual hw
    have := coords a w h
    let e := asIso ((normal a w).pair (centered a v))
    exact ((Curve.aux.cartier_sz_fst B (M.base φ)).iso (baseIso e φ) : _)

lemma height_surjective : Function.Surjective (fun x => height x w) := by
  obtain ⟨v,h⟩ := exists_perp_dot_one hw
  intro b
  refine ⟨pathT 0 v b, ?_⟩
  dsimp only
  rw [height, rowT_pathT, rowT_zero, h, one_smul, zero_add]

end PathDivisor
end OAI.NumberTheory.BSD.RADCOM.C11EC
