module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QMorph
public import OAI.NumberTheory.Transcendence.Geo.An.AffSpace
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global

/-!
# The affine line

Following `OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.{Affine, AnAffine}`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

instance : Var ℂ where
  model := SFT.affSpace Unit (Sp ℂ)
  model_reduced := inferInstanceAs (IsReduced 𝔸(Unit; Sp ℂ))
  points := ((SFT.affSpacePtHomeo Unit _).trans (.funUnique _ _)).toEquiv.symm
  hol_points _ :=
    (AffineSpace.regAt_anHomeomorph_symm _ _).comp
      (regAt_pi.mpr fun _ => regAt_id)
  hol_points_symm _ :=
    (regAt_apply ()).comp (AffineSpace.regAt_anHomeomorph _)

instance : QForm ℂ where
  qmodel := SFT.affSpace Unit (Sp qbar)
  qcart := .affSpace _ _

variable {X Y : Type} [Var X] [Var Y]

/-- Evaluation of sections at a point. -/
def valΓ (x : X) : Γ((model X).X, ⊤) →+* ℂ := (points X x).val.evalΓ

lemma Morph.valΓ_app {f : X → Y} (h : Morph f) (x : X) (s : Γ((model Y).X, ⊤)) :
    valΓ x (h.arrow.hom.appTop s) = valΓ (f x) s :=
  congrArg (fun z => z.val.evalΓ s) (h.arrow_points x)

@[simp] lemma valΓ_const (x : X) (a : ℂ) : valΓ x (Sp.adj (model X).π a) = a := by
  rw [valΓ, Scheme.pt.evalΓ_adj, (points X x).property, Sp.toRingHom_pt]
  rfl

def lineCoord : Γ((model ℂ).X, ⊤) := AffineSpace.coord (Sp ℂ) ()

@[simp] lemma valΓ_lineCoord (a : ℂ) : valΓ a lineCoord = a :=
  (points ℂ).symm_apply_apply a

/-- Maps to the affine line. -/
def affineLineHom {S : Scheme} (A : SFT S) :
    (A ⟶ SFT.affSpace Unit S) ≃ Γ(A.X, ⊤) where
  toFun f := f.affCoord ()
  invFun t := A.toAffSpace (fun _ => t)
  left_inv f := SFT.toAffSpace_affCoord f
  right_inv _ := congrFun (SFT.affCoord_toAffSpace _ _) ()

def Morph.section {f : X → ℂ} (h : Morph f) : Γ((model X).X, ⊤) :=
  affineLineHom _ h.arrow

@[simp] lemma Morph.valΓ_section {f : X → ℂ} (h : Morph f) (x : X) :
    valΓ x h.section = f x :=
  (h.valΓ_app x lineCoord).trans (valΓ_lineCoord _)

lemma onPts_section (t : Γ((model X).X, ⊤)) (x : X) :
    onPts (Y := ℂ) ((affineLineHom _).symm t) x = valΓ x t := by
  conv_rhs => rw [← (affineLineHom _).apply_symm_apply t]
  rfl

@[fun_prop] lemma morph_valΓ (t : Γ((model X).X, ⊤)) : Morph (fun x => valΓ x t) :=
  (morph_onPts _).congr (onPts_section t)

lemma morph_iff_valΓ {f : X → ℂ} : Morph f ↔ ∃ t, ∀ x, valΓ x t = f x :=
  ⟨fun h => ⟨_, h.valΓ_section⟩, fun ⟨_,h⟩ => (morph_valΓ _).congr h⟩

lemma section_ext {s t : Γ((model X).X, ⊤)} (h : ∀ x, valΓ x s = valΓ x t) : s = t :=
  (affineLineHom _).symm.injective (onPts_injective (Y := ℂ) (by ext; rw [onPts_section,onPts_section,h]))

@[simp] lemma supp_mem_basicOpen (s : Γ((model X).X, ⊤)) (x : X) :
    supp x ∈ (model X).X.basicOpen s ↔ valΓ x s ≠ 0 :=
  ((points X x).val.support_basicOpen_iff_evalΓ s).trans isUnit_iff_ne_zero

variable [QForm X] [QForm Y]

def qvalΓ (x : X) : Γ((qmodel X).X, ⊤) →+* ℂ := (qpoints X x).val.evalΓ

lemma QMorph.qvalΓ_app {f : X → Y} (h : QMorph f) (x : X) (s : Γ((qmodel Y).X, ⊤)) :
    qvalΓ x (h.arrow.hom.appTop s) = qvalΓ (f x) s :=
  congrArg (fun z => z.val.evalΓ s) (h.arrow_qpoints x)

lemma qvalΓ_eq (x : X) (s : Γ((qmodel X).X, ⊤)) :
    qvalΓ x s = valΓ x ((qcart X).hom.appTop s) := rfl

@[simp] lemma qvalΓ_const (x : X) (a : qbar) :
    qvalΓ x (Sp.adj (qmodel X).π a) = a := by
  rw [qvalΓ, Scheme.pt.evalΓ_adj, (qpoints X x).property, Sp.toRingHom_pt]
  rfl

def qlineCoord : Γ((qmodel ℂ).X, ⊤) := AffineSpace.coord (Sp qbar) ()

@[simp] lemma qvalΓ_lineCoord (a : ℂ) : qvalΓ a qlineCoord = a :=
  (AffineSpace.ptCoord_pt_map (points ℂ a).val _ ()).trans (valΓ_lineCoord a)

lemma qvalΓ_qconj (x : X) (σ : QGal) (s : Γ((qmodel X).X, ⊤)) :
    qvalΓ (qconj σ x) s = σ (qvalΓ x s) := by
  simp [qvalΓ,qpoints_qconj]

@[simp] lemma qconj_complex (σ : QGal) (a : ℂ) : qconj σ a = σ a := by
  simpa only [qvalΓ_lineCoord] using qvalΓ_qconj a σ qlineCoord

def QMorph.section {f : X → ℂ} (h : QMorph f) : Γ((qmodel X).X, ⊤) :=
  affineLineHom _ h.arrow

@[simp] lemma QMorph.qvalΓ_section {f : X → ℂ} (h : QMorph f) (x : X) :
    qvalΓ x h.section = f x :=
  (h.qvalΓ_app x qlineCoord).trans (qvalΓ_lineCoord _)

lemma qonPts_section (t : Γ((qmodel X).X, ⊤)) (x : X) :
    qonPts (Y := ℂ) ((affineLineHom _).symm t) x = qvalΓ x t := by
  rw [← qvalΓ_lineCoord (qonPts ..), qvalΓ, ← pt_qpoints]
  conv_rhs => rw [← (affineLineHom _).apply_symm_apply t]
  rfl

@[fun_prop] lemma qmorph_qvalΓ (t : Γ((qmodel X).X, ⊤)) : QMorph (fun x => qvalΓ x t) :=
  (qmorph_qonPts _).congr (qonPts_section t)

lemma qmorph_iff_qvalΓ {f : X → ℂ} : QMorph f ↔ ∃ t, ∀ x, qvalΓ x t = f x :=
  ⟨fun h => ⟨_, h.qvalΓ_section⟩, fun ⟨_,h⟩ => (qmorph_qvalΓ _).congr h⟩

lemma QMorph.const_qbar (a : qbar) : QMorph (fun _ : X => (a : ℂ)) :=
  qmorph_iff_qvalΓ.mpr ⟨_, fun _ => qvalΓ_const _ a⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
