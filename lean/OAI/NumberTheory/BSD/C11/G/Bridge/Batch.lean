module

import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Herm.Basic
public import OAI.NumberTheory.BSD.C11.G.Bridge.Plane
public import OAI.NumberTheory.BSD.C11.G.Cross.API
public import OAI.NumberTheory.BSD.C11.C.Inputs.Row
public import OAI.NumberTheory.BSD.C11.G.Balanced
import OAI.NumberTheory.BSD.AG.Rel.Bilinear

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G.Bridge
open Matrix Filter Cross AuxGeom AG
open scoped AuxFast

abbrev MatZ := Herm (Fin 2) ℤ

variable {ι ℓ : Type}

def dir (flip : Bool) (ε : ι → ℤ) (pos pm : Bool) : ι × Fin 2 → ℤ :=
  twoCol ε *ᵥ Plane.p flip pos pm

def rowPull (ε : ι → ℤ) [Fintype ι] (V : VB surf.sp) : VB (pow (ι × Fin 2)).sp :=
  V.pull (AuxGeom.Map.lin (twoCol ε)ᵀ).hom

def offset (ι : Type) [Fintype ι] (T : ℓ → MatZ) :=
  (Offset.letter (fun l => (T l).mat)).power ι

def total [Fintype ι] (T : ℓ → MatZ) (l : ι → ℓ) : Plane :=
  (∑ i, T (l i)).cast ℝ

lemma rowMap_twoCol (ε : ι → ℤ) (i : ι) :
    (rowMap i).comp (AuxGeom.Map.lin (twoCol ε)) = ε i • AuxGeom.Map.id := by
  apply AuxGeom.Map.ext_proj
  intro j
  rw [(AuxGeom.Map.Additive.proj j).comp_zsmul, AuxGeom.Map.comp_id]
  rw [← Map.comp_assoc, rowMap, Map.proj_pi]
  rw [AuxGeom.Map.proj_lin]
  simp [AuxGeom.Map.row,twoCol_apply]

variable [Fintype ι] {ε : ι → ℤ}

lemma offset_form [Curve.CubeAPI] (he : ∀ i, ε i = 1 ∨ ε i = -1)
    (T : ℓ → MatZ) (l : ι → ℓ) :
    Form (((offset ι T).theta l).pull (Map.lin (twoCol ε)).hom)
      (∑ i, T (l i)).mat := by
  have eq :
      ((offset ι T).theta l).pull (Map.lin (twoCol ε)).hom =
      ∑ i, mat (T (l i)).mat (ε i • Map.id) := by
    change Line.pullHom _ (∑ i, (mat (T (l i)).mat .id).pull (rowMap i).hom) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((mat _ .id).pull _).pull _ = _
    rw [mat_pull, Map.id_comp, mat_pull, rowMap_twoCol]
  rw [eq]
  refine (FormWith.standard (Herm.transpose_mat _)).of_cl
    (Rigid.sum _ fun _ _ => rigid_mat _ _) ?_
  change _ = Pic.cl (matHom _ _)
  rw [Herm.mat_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matHom_apply]
  rcases he i with h | h
  · rw [h,one_smul]
  · rw [h,neg_one_smul]
    simp only [mat, map_add, map_sum, map_zsmul, (Map.Additive.proj _).comp_neg,
      cl_P_neg_left, cl_P_neg_right, neg_neg, cl_θ_neg]

/-- Middle negative score shift per unit of `v`, at each color. -/
def drift (flip : Bool) (N : ℕ) (T : ℓ → MatZ) (l : ι → ℓ) : Plane :=
  - (Shift.matrix flip N (total T l))⁻¹

/-- Simultaneous algebraic crossings and middle bundles. -/
structure Batch (flip : Bool) (ε : ι → ℤ) (ℓ : Type) where
  R : Plan (dir flip ε)
  H : R.Twist
  d : Bool → Bool → ℤ
  V₀ : VB (pow (ι × Fin 2)).sp
  V : (ι → ℓ) → VB surf.sp

variable {flip : Bool}

def Batch.middle (B : Batch flip ε ℓ) (l) := rowPull ε (B.V l)

/-- Batch specification. -/
structure Batch.Valid (B : Batch flip ε ℓ) (T : ℓ → MatZ) (low : ℤ) (N : ℕ) : Prop where
  rank₀ : B.V₀.rank = N^2
  cert₀ : Nonempty (B.R.Cert B.H B.V₀)
  rank (l) : ((B.middle l).rank : ℝ) = Shift.rank flip N (total T l)
  semi (l) : Semi (B.V l) (drift flip N T l).mat
  cert (l) : Nonempty (B.R.Cert (B.R.adjust B.H ((offset ι T).theta l)) (B.middle l))
  ge (pos a) : low ≤ B.d pos a
  good (pos a) : (B.R.path pos a).Good (B.H pos a) (B.d pos a)
  positive (pos a) : (offset ι T).Positive (dir flip ε pos a) (B.d pos a)
  large (pos a i) :
    (offset ι T).Large (dir flip ε pos a) (B.d pos a) ((B.R.path pos a).samples i)

lemma exists_batch_eventually [Cross.API] [Curve.CubeAPI] [Finite ℓ]
    (he : ∀ i, ε i = 1 ∨ ε i = -1) (T : ℓ → MatZ) {low : ℤ} (hlow : 0 < low) (flip : Bool) :
    ∀ᶠ N in atTop, ∃ B : Batch flip ε ℓ, B.Valid T low N := by
  let A (l : ι → ℓ) := (∑ i, T (l i)).mat
  have hs := signs_eventually flip 0 low
  simp only [add_zero] at hs
  filter_upwards [hs, eventually_all.mpr (fun l => signs_eventually flip (A l) 0)] with N hs hs'
  obtain ⟨R,H,d,hge,h0,h⟩ := API.cross (twoCol ε) (Plane.twist flip N).mat
    (Plane.p flip) low hlow (twist_symm flip N) (Plane.p_coprime flip) (area_p flip)
    (fun a => (hs a).1.le) (fun b => (hs b).2) (offset ι T).theta A (offset_form he T)
    (fun _ _ => (hs' _ _).1) (fun _ _ => (hs' _ _).2)
  obtain ⟨V₀,hr₀,-,hc₀⟩ := h0.cert
  rw [twist_det, neg_neg] at hr₀
  choose V hr hsemi hc using fun l => (h l).cert
  have hv (l : ι → ℓ) pos a :
      (offset ι T).slope l (dir flip ε pos a) = form (A l) (Plane.p flip pos a) := by
    rw [show A l = ∑ i, (T (l i)).mat from Herm.mat_sum ..]
    exact sum_form_twoCol he _ _
  refine ⟨⟨R,H,d,rowPull ε V₀,V⟩, ?_, hc₀, ?_, ?_, hc, hge, h0.good, ?_, ?_⟩
  · change V₀.rank = _
    exact_mod_cast hr₀
  · intro l
    rw [Shift.rank, Shift.matrix, total, ← Herm.cast_add, Herm.det_cast, Herm.det_eq]
    rw [← map_neg, Herm.mat_add, ← hr l, map_natCast]
    rfl
  · intro l
    rw [drift, Shift.matrix, total, ← Herm.cast_add, Herm.mat_neg, Herm.mat_inv, Herm.mat_cast]
    exact hsemi l
  · intro pos a
    refine ⟨(h0.good _ _).pos, fun l => ?_⟩
    rw [hv]
    exact ((h l).good _ _).pos
  · intro pos a i
    refine ⟨(h0.good _ _).large i, fun l => ?_⟩
    rw [hv]
    exact ((h l).good _ _).large i

end OAI.NumberTheory.BSD.C11.G.Bridge
