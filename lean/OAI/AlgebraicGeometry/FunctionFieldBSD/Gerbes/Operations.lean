module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.TB

/-!
# Operations on twisted bundles
Twisting by lines, duality, determinant, reindexing.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Matrix Function
variable {X Y Z : Scheme.{0}}
variable {i j k : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k]

namespace TB
variable (A : X.TB i) {B : X.TB j}

def tw (L : X.TL) : X.TB i := ⟨L.mat • A.mat, A.equiv.smul L.isUnit⟩

@[simp] lemma mat_tw (L) : (A.tw L).mat = L.mat • A.mat := rfl

@[simp] lemma tw_one : A.tw 1 = A :=
  ext (by rw [mat_tw,map_one,one_smul])

@[simp] lemma tw_tw (L M) : (A.tw L).tw M = A.tw (L*M) :=
  ext (by rw [mat_tw,mat_tw,mat_tw,map_mul,mul_comm, mul_smul])

@[simp] lemma pull_tw (L) (f : Y ⟶ X) :
    (A.tw L).pull f = (A.pull f).tw (f.tlMap L) :=
  ext (rmap_smul ..)

variable {A} {g : X.Gerb} {F : Matrix j i X.R0} {s : i → X.R0}

lemma Charge.tw (h : A.Charge g) (L : X.TL) : (A.tw L).Charge (g * L.curv) := by
  rw [Charge,mat_tw,rmap_smul,rmap_smul,rmap_smul,h.eq,Matrix.smul_mul,Matrix.mul_smul,
      TL.curv_eq_iff.mp (rfl : L.curv = _),smul_smul,mul_comm _ g.mat]
  simp only [smul_smul,map_mul,mul_assoc]

lemma charge_tw_iff {L : X.TL} : (A.tw L).Charge g ↔ A.Charge (g/L.curv) := by
  constructor
  · intro h; simpa [div_eq_mul_inv] using h.tw L⁻¹
  · intro h; simpa using h.tw L

lemma neutral_tw_iff {L : X.TL} : (A.tw L).Neutral ↔ A.Charge L.curv⁻¹ := by
  rw [Neutral,charge_tw_iff,one_div]

lemma neutral_tw_inv_iff {L : X.TL} : (A.tw L⁻¹).Neutral ↔ A.Charge L.curv := by
  rw [neutral_tw_iff,map_inv,inv_inv]

lemma hom_tw_iff {L} : (A.tw L).Hom (B.tw L) F ↔ A.Hom B F := by
  rw [Hom,mat_tw,mat_tw,Matrix.mul_smul,Matrix.smul_mul,L.isUnit.smul_left_cancel]
  rfl

lemma Hom.tw (h : A.Hom B F) (L : X.TL) : (A.tw L).Hom (B.tw L) F :=
  hom_tw_iff.mpr h

lemma hom_tw_left {L} : (A.tw L).Hom B F ↔ A.Hom (B.tw L⁻¹) F := by
  rw [← hom_tw_iff (L := L⁻¹),tw_tw,mul_inv_cancel,tw_one]

lemma Iso.tw (h : A.Iso B F) (L : X.TL) : (A.tw L).Iso (B.tw L) F :=
  ⟨h.hom.tw _,h.equiv⟩

lemma Isomorphic.tw (h : A.Isomorphic B) (L : X.TL) : (A.tw L).Isomorphic (B.tw L) :=
  let ⟨_,h⟩ := h; (h.tw L).isomorphic

lemma isomorphic_tw_iff {L} : (A.tw L).Isomorphic (B.tw L) ↔ A.Isomorphic B :=
  ⟨fun h ↦ by simpa using h.tw L⁻¹, fun h ↦ h.tw L⟩

lemma isomorphic_tw_left {L} : (A.tw L).Isomorphic B ↔ A.Isomorphic (B.tw L⁻¹) := by
  rw [← isomorphic_tw_iff (L := L⁻¹),tw_tw,mul_inv_cancel,tw_one]

lemma tw_gauge (hF : F.IsEquiv) (L) : (A.gauge hF).tw L = (A.tw L).gauge hF :=
  ((A.iso_gauge hF).tw L).unique_target (iso_gauge _ _).hom

lemma Reg.smul_tw (h : A.Reg s) {L : X.TL} {u} (hu : L.Reg u) :
    (A.tw L).Reg (u • s) := by
  rw [Reg,vmap_smul,vmap_smul,mat_tw,smul_mulVec,mulVec_smul,h.eq]
  unfold TL.Reg at hu; rw [hu,smul_smul]

lemma Hom.smul_tw (h : A.Hom B F) {L : X.TL} {u} (hu : L.Reg u) :
    A.Hom (B.tw L) (u • F) := by
  rw [Hom,rmap_smul,rmap_smul,mat_tw,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,h.eq]
  unfold TL.Reg at hu; rw [hu,smul_smul]

lemma iso_prTL (A : X.TB i) (u : X.R0ˣ) :
    A.Iso (A.tw (X.prTL u)) (u.val • 1) :=
  ⟨A.hom_id.smul_tw (reg_prTL _),isEquiv_one.smul u.isUnit⟩

lemma Isomorphic.tw_congr (h : A.Isomorphic B) {L M : X.TL} (e : L.Isomorphic M) :
    (A.tw L).Isomorphic (B.tw M) := by
  obtain ⟨u,he⟩ := e
  refine (h.tw L).trans ?_
  simpa [he] using ((B.tw L).iso_prTL u).isomorphic

/-- Twist by a line. -/
abbrev twist (A : X.TB i) (L : X.Line) := A.tw (X.tl L)

lemma twist_one (A : X.TB i) : A.twist 1 = A := by simp [twist]

lemma twist_twist (A : X.TB i) (L M) :
    (A.twist L).twist M = A.twist (L*M) := by simp [twist]

lemma pull_twist (L) (f : Y ⟶ X) :
    (A.twist L).pull f = (A.pull f).twist (f.lineMap L) := by simp [twist]

lemma charge_twist_iff {L : X.Line} : (A.twist L).Charge g ↔ A.Charge g := by
  rw [twist,charge_tw_iff,curv_tl,div_one]

lemma Charge.twist (h : A.Charge g) (L) : (A.twist L).Charge g :=
  charge_twist_iff.mpr h

lemma Neutral.twist (h : A.Neutral) (L) : (A.twist L).Neutral :=
  Charge.twist h L

lemma Reg.smul_twist (h : A.Reg s) {L : X.Line} {u} (hu : L.Reg u) :
    (A.twist L).Reg (X.rawR0 u • s) :=
  h.smul_tw hu.tl

lemma Hom.smul_twist (h : A.Hom B F) {L : X.Line} {u} (hu : L.Reg u) :
    A.Hom (B.twist L) (X.rawR0 u • F) :=
  h.smul_tw hu.tl

lemma Hom.twist (h : A.Hom B F) (L) : (A.twist L).Hom (B.twist L) F :=
  h.tw _

lemma Iso.twist (h : A.Iso B F) (L) : (A.twist L).Iso (B.twist L) F :=
  h.tw _

lemma Isomorphic.twist (h : A.Isomorphic B) (L) : (A.twist L).Isomorphic (B.twist L) :=
  h.tw _

attribute [simp] twist

def dual (A : X.TB i) : X.TB i := ⟨A.mat⁻¹ᵀ, A.equiv.inv.transpose⟩

@[simp] lemma mat_dual (A : X.TB i) : A.dual.mat = A.mat⁻¹ᵀ := rfl

@[simp] lemma dual_one : (1 : X.TB i).dual = 1 := ext (by simp)

@[simp] lemma dual_dual (A : X.TB i) : A.dual.dual = A :=
  ext (by rw [mat_dual,mat_dual,← transpose_nonsing_inv,transpose_transpose,A.equiv.inv_inv])

private lemma inv_smul' {R : Type*} [CommRing R] {M : Matrix i i R}
    (h : M.IsEquiv) {c c' : R} (e : c' * c = 1) : (c • M)⁻¹ = c' • M⁻¹ :=
  inv_eq_left_inv (by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,e,one_smul,h.inv_mul])

@[simp] lemma dual_tw (A : X.TB i) (L) : (A.tw L).dual = A.dual.tw L⁻¹ :=
  ext (by
    rw [mat_dual,mat_tw,mat_tw,mat_dual,← transpose_smul,inv_smul' A.equiv
      (c' := L⁻¹.mat) (by rw [← map_mul,inv_mul_cancel,map_one])])

lemma dual_twist (A : X.TB i) (L) : (A.twist L).dual = A.dual.twist L⁻¹ := by simp

@[simp] lemma pull_dual (A : X.TB i) (f : Y ⟶ X) :
    A.dual.pull f = (A.pull f).dual :=
  ext (by rw [mat_pull,mat_dual,mat_dual,mat_pull,transpose_map,A.equiv.map_inv])

lemma Charge.dual (h : A.Charge g) : A.dual.Charge g⁻¹ := by
  simp only [Charge,mat_dual,transpose_map,A.equiv.map_inv,h.eq]
  rw [inv_smul' ((A.equiv.map _).mul (A.equiv.map _))
        (c' := g⁻¹.mat) (by rw [← map_mul,inv_mul_cancel,map_one]),
      Matrix.mul_inv_rev,transpose_smul,transpose_mul]

lemma Neutral.dual (h : A.Neutral) : A.dual.Neutral := by
  simpa using Charge.dual h

lemma Hom.dual (h : A.Hom B F) : B.dual.Hom A.dual Fᵀ := by
  rw [Hom,mat_dual,mat_dual,transpose_map,transpose_map,← transpose_mul,← transpose_mul]
  congr 1
  apply A.equiv.mul_right_cancel
  rw [Matrix.mul_assoc,h.eq,← Matrix.mul_assoc,B.equiv.inv_mul,Matrix.one_mul,
      Matrix.mul_assoc,A.equiv.inv_mul,Matrix.mul_one]

lemma Iso.dual (h : A.Iso B F) : B.dual.Iso A.dual Fᵀ :=
  ⟨h.hom.dual,h.equiv.transpose⟩

lemma Isomorphic.dual (h : A.Isomorphic B) : A.dual.Isomorphic B.dual :=
  let ⟨_,h⟩ := h
  h.dual.isomorphic.symm

lemma Frame.dual {D} (h : A.Frame D) : A.dual.Frame D⁻¹ᵀ := by
  simpa only [dual_one] using h.inv.dual

lemma reg_dual : A.dual.Reg s ↔ (X.v1 ∘ s) ᵥ* A.mat = X.v0 ∘ s := by
  rw [Reg,mat_dual,mulVec_transpose]
  constructor <;> intro h
  · rw [h,vecMul_vecMul,A.equiv.inv_mul,vecMul_one]
  · rw [← h,vecMul_vecMul,A.equiv.mul_inv,vecMul_one]

lemma Reg.dotProduct {t} (hs : A.dual.Reg s) (ht : A.Reg t) :
    X.v1 (s ⬝ᵥ t) = X.v0 (s ⬝ᵥ t) := by
  rw [RingHom.map_dotProduct,RingHom.map_dotProduct,ht.eq,dotProduct_mulVec,reg_dual.mp hs]

lemma hom_to_one_row :
    A.Hom (1 : X.TB j) F ↔ ∀ a, A.dual.Reg (F a) := by
  rw [Hom,mat_one,Matrix.one_mul,← Matrix.ext_iff]
  simp only [reg_dual,funext_iff]
  rfl

def det (A : X.TB i) : X.TL := TL.ofUnit A.equiv.det.unit

@[simp] lemma mat_det (A : X.TB i) : A.det.mat = A.mat.det := rfl

@[simp] lemma det_one : (1 : X.TB i).det = 1 :=
  TL.ext (by simp)

@[simp] lemma det_tw (A : X.TB i) (L) : (A.tw L).det = A.det * L ^ Fintype.card i :=
  TL.ext (by rw [mat_det,map_mul,map_pow,mat_det,mat_tw,det_smul,mul_comm])

@[simp] lemma det_dual (A : X.TB i) : A.dual.det = A.det⁻¹ :=
  (eq_inv_iff_mul_eq_one).mpr (TL.ext (by
    rw [map_mul,mat_det,mat_det,mat_dual,det_transpose,← det_mul,A.equiv.inv_mul,Matrix.det_one,map_one]))

@[simp] lemma det_pull (A : X.TB i) (f : Y ⟶ X) :
    (A.pull f).det = f.tlMap A.det :=
  TL.ext (rmap_det _ _)

lemma Charge.curv_det (h : A.Charge g) : A.det.curv = g ^ Fintype.card i := by
  rw [TL.curv_eq_iff,mat_det,map_pow,← rmap_det,h.eq,det_smul,det_mul,rmap_det,rmap_det]

lemma Neutral.curv_det (h : A.Neutral) : A.det.curv = 1 := by
  simpa using Charge.curv_det h

end TB

lemma TL.reg_div {L M : X.TL} {u} :
    (M/L).Reg u ↔ X.v1 u * L.mat = M.mat * X.v0 u := by
  unfold Reg
  rw [← L.isUnit.mul_left_inj,mul_right_comm ((M/L).mat),← map_mul,div_mul_cancel]

namespace TB
variable {A A' : X.TB i}

lemma Hom.det {H} (h : A.Hom A' H) : (A'.det / A.det).Reg H.det := by
  rw [TL.reg_div,mat_det,mat_det,← rmap_det,← det_mul,h.eq,det_mul,rmap_det]

lemma Iso.det {H} (h : A.Iso A' H) : A.det.Isomorphic A'.det :=
  ⟨h.equiv.det.unit, TL.reg_unit.mp h.hom.det⟩

def reindex (A : X.TB i) (e : i ≃ j) : X.TB j :=
  ⟨_, A.equiv.submatrix e.symm e.symm⟩

@[simp] lemma mat_reindex (e : i ≃ j) :
    (A.reindex e).mat = A.mat.submatrix e.symm e.symm := rfl

@[simp] lemma reindex_refl (A : X.TB i) : A.reindex (.refl i) = A := rfl

@[simp] lemma reindex_reindex (A : X.TB i) (e : i ≃ j) (f : j ≃ k) :
    (A.reindex e).reindex f = A.reindex (e.trans f) := rfl

@[simp] lemma pull_reindex (A : X.TB i) (e : i ≃ j) (f : Y ⟶ X) :
    (A.reindex e).pull f = (A.pull f).reindex e := rfl

@[simp] lemma reindex_one (e : i ≃ j) : (1 : X.TB i).reindex e = 1 :=
  ext (submatrix_one _ e.symm.injective)

@[simp] lemma reindex_tw (A : X.TB i) (L) (e : i ≃ j) :
    (A.tw L).reindex e = (A.reindex e).tw L := rfl

@[simp] lemma dual_reindex (A : X.TB i) (e : i ≃ j) :
    (A.reindex e).dual = A.dual.reindex e :=
  ext (by rw [mat_dual,mat_reindex,inv_submatrix_equiv,transpose_submatrix]; rfl)

@[simp] lemma det_reindex (A : X.TB i) (e : i ≃ j) : (A.reindex e).det = A.det :=
  TL.ext (det_submatrix_equiv_self _ _)

variable {l : Type} [Fintype l] [DecidableEq l]
variable {B : X.TB j} {F : Matrix j i X.R0}

lemma Hom.reindex (h : A.Hom B F) (e : i ≃ k) (f : j ≃ l) :
    (A.reindex e).Hom (B.reindex f) (F.submatrix f.symm e.symm) := by
  rw [Hom,mat_reindex,mat_reindex,← submatrix_map,← submatrix_map,
    submatrix_mul_equiv,h.eq,submatrix_mul_equiv]

lemma Iso.reindex (h : A.Iso B F) (e : i ≃ k) (f : j ≃ l) :
    (A.reindex e).Iso (B.reindex f) (F.submatrix f.symm e.symm) :=
  ⟨h.hom.reindex e f,h.equiv.submatrix _ _⟩

lemma iso_reindex (A : X.TB i) (e : i ≃ j) :
    A.Iso (A.reindex e) ((1 : Matrix i i X.R0).submatrix e.symm id) :=
  A.iso_id.reindex (.refl _) e

lemma isomorphic_reindex (A : X.TB i) (e : i ≃ j) : A.Isomorphic (A.reindex e) :=
  (A.iso_reindex e).isomorphic

lemma Reg.reindex {s} (h : A.Reg s) (e : i ≃ j) : (A.reindex e).Reg (s ∘ e.symm) := by
  rw [Reg,mat_reindex,submatrix_mulVec_equiv]
  simp only [Function.comp_assoc,Equiv.symm_symm,Equiv.symm_comp_self,Function.comp_id]
  rw [← h.eq]
  rfl

lemma reg_reindex {e : i ≃ j} {s} : (A.reindex e).Reg s ↔ A.Reg (s ∘ e) :=
  ⟨fun h ↦ by simpa using h.reindex e.symm,
   fun h ↦ by simpa [Function.comp_assoc] using h.reindex e⟩

lemma Charge.reindex {g} (h : A.Charge g) (e : i ≃ j) : (A.reindex e).Charge g :=
  (A.isomorphic_reindex e).charge h

lemma Neutral.reindex (h : A.Neutral) (e : i ≃ j) : (A.reindex e).Neutral :=
  Charge.reindex h e

lemma isomorphic_of_reindex (e : i ≃ j) (h : A.reindex e = B) : A.Isomorphic B :=
  h ▸ A.isomorphic_reindex e

instance [Nonempty X] : Nontrivial X.R0 :=
  let ⟨p,_⟩ := OverPoint.center_surjective (Classical.arbitrary X)
  p.r0.domain_nontrivial

lemma Isomorphic.card_eq [Nonempty X] (h : A.Isomorphic B) : Fintype.card i = Fintype.card j :=
  let ⟨_,h⟩ := h; h.equiv.card_eq

lemma Isomorphic.det (h : A.Isomorphic B) : A.det.Isomorphic B.det := by
  cases isEmpty_or_nonempty X
  · rw [show A.det = B.det from TL.ext (R1.ext fun p ↦ isEmptyElim p.center)]
  · let e := Fintype.equivOfCardEq h.card_eq
    obtain ⟨_,k⟩ := (A.isomorphic_reindex e).symm.trans h
    rw [← det_reindex A e]
    exact k.det

end TB

def TL.bundle (L : X.TL) : X.TB Unit := (1 : X.TB Unit).tw L

namespace TL

@[simp] lemma bundle_one : (1 : X.TL).bundle = 1 := TB.tw_one _

@[simp] lemma mat_bundle (L : X.TL) (a b) : L.bundle.mat a b = L.mat := by
  cases a; cases b; simp [bundle]

lemma charge_bundle (L : X.TL) : L.bundle.Charge L.curv := by
  simpa [bundle] using (TB.neutral_one (i := Unit)).tw L

@[simp] lemma det_bundle (L : X.TL) : L.bundle.det = L := by simp [bundle]

lemma tw_bundle (L M : X.TL) : L.bundle.tw M = (L*M).bundle :=
  TB.tw_tw ..

@[simp] lemma pull_bundle (L : X.TL) (f : Y ⟶ X) :
    L.bundle.pull f = (f.tlMap L).bundle := by simp [bundle]

@[simp] lemma dual_bundle (L : X.TL) : L.bundle.dual = L⁻¹.bundle := by simp [bundle]

lemma bundle_det (A : X.TB Unit) : A.det.bundle = A := by
  apply TB.ext
  ext ⟨⟩ ⟨⟩
  rw [mat_bundle,TB.mat_det,det_unique]

lemma isomorphic_bundle_det [Unique i] (A : X.TB i) : A.Isomorphic A.det.bundle :=
  TB.isomorphic_of_reindex (Equiv.equivPUnit i)
    (by rw [← A.det_reindex (Equiv.equivPUnit i),bundle_det])

lemma reg_bundle {L : X.TL} {s} : L.bundle.Reg s ↔ L.Reg (s ()) := by
  rw [TB.Reg,bundle,TB.mat_tw,TB.mat_one,smul_mulVec,one_mulVec]
  exact ⟨fun h ↦ congrFun h (),fun h ↦ funext fun ⟨⟩ ↦ h⟩

lemma hom_bundle {L M : X.TL} {F} : L.bundle.Hom M.bundle F ↔ (M/L).Reg (F () ()) := by
  rw [bundle,TB.hom_tw_left,tw_bundle,TB.hom_from_one_col,div_eq_mul_inv]
  simp only [reg_bundle]
  exact ⟨fun h ↦ h (),fun h ⟨⟩ ↦ h⟩

lemma isomorphic_bundle {L M : X.TL} :
    L.bundle.Isomorphic M.bundle ↔ L.Isomorphic M :=
  ⟨fun h ↦ by simpa using h.det,
   (TB.Isomorphic.refl (1 : X.TB Unit)).tw_congr⟩

end TL

end AlgebraicGeometry.Scheme
