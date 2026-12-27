module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.PlotShows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PsiImpl


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Log _root_.CategoryTheory CategoryTheory P3.Vol

/-- Sector label of an entry of a geometric coefficient map.
The sector convention uses γ fixing i, with embedding u↦γ(u). -/
@[expose] def Coeff.GeoMap.label {V W : Coeff} (f : V.GeoMap W)
    (i : W.ι) (j : V.ι) : LocallyConstant ArchSector ℤ :=
  ⟨fun γ => f.conj γ.gal i j,
   (f.isLocallyConstant.comp fun M => M i j).comp_continuous continuous_subtype_val⟩

@[simp] lemma Coeff.GeoMap.label_apply {V W : Coeff} (f : V.GeoMap W)
    (i : W.ι) (j : V.ι) (γ : ArchSector) :
    f.label i j γ = f.conj γ.gal i j := rfl

namespace Bead

variable {C : Context} (B : Bead C)

/-- Betti comparison row. -/
noncomputable def psi (V : Primary) (i : V.obj.ι) (τ : ℕ := 1) :
    (B.D V τ).real ⟶ (B.S τ).real := by
  exact PsiImpl.psi B V i τ

/-- Inverse comparison column. -/
noncomputable def psiInv (V : Primary) (i : V.obj.ι) (τ : ℕ := 1) :
    (B.S τ).real ⟶ (B.D V τ).real := by
  exact PsiImpl.psiInv B V i τ

/-- Integer-sector multiplier (via arch pins). -/
noncomputable def scope (φ : LocallyConstant ArchSector ℤ) (τ : ℕ := 1) :
    (B.S τ).real ⟶ (B.S τ).real := by
  exact PsiImpl.scope B φ τ

/-- Bipower criterion. -/
lemma psiInv_psi (V : Primary) (i j : V.obj.ι) (τ) :
    B.psiInv V i τ ≫ B.psi V j τ = if i = j then (𝟙 _) else 0 := by
  exact PsiImpl.psiInv_psi B V i j τ

lemma sum_psi_psiInv (V : Primary) (τ) :
    ∑ i, B.psi V i τ ≫ B.psiInv V i τ = 𝟙 _ := by
  exact PsiImpl.sum_psi_psiInv B V τ

/-- Unit coefficient normalization. -/
lemma psi_unit (i τ) : B.psi .unit i τ = (B.Dunit τ).hom.real := by
  exact PsiImpl.psi_unit B i τ

/-- Compatibility with shortening a double bead. -/
@[reassoc] lemma psi_short (V : Primary) (i : V.obj.ι) :
    B.psi V i 2 ≫ B.shortS.real = (B.shortD V).real ≫ B.psi V i := by
  exact PsiImpl.psi_short B V i

/-- Naturality in geometric maps. Equivariant case included. -/
lemma dmap_psi (V W : Primary) (f : V.obj.GeoMap W.obj) (i : W.obj.ι) (τ) :
    (B.dmap V W f τ).real ≫ B.psi W i τ =
      ∑ j, B.psi V j τ ≫ B.scope (f.label i j) τ := by
  exact PsiImpl.dmap_psi B V W f i τ (f.label i) (fun _ _ => rfl)

/-- Constant sector normalization. -/
lemma scope_const (n : ℤ) (τ) :
    B.scope (.const _ n) τ = n • (𝟙 _) := by
  let R := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange C.R.W.archAQ
  let V : Primary := .unit
  let F : V.obj.GeoMap V.obj →+ ((B.D V τ).real ⟶ (B.D V τ).real) :=
    AddMonoidHom.mk' (fun f => (B.dmap V V f τ).real) fun x y => by
      rw [dmap, B.pmap_add]
      exact R.map_add
  have hF : F (.id _) = 𝟙 _ := by
    change (B.dmap _ _ _ _).real = _
    rw [dmap, B.pmap_id]
    exact R.map_id _
  let f := n • Coeff.GeoMap.id V.obj
  let i : V.obj.ι := ()
  let : Unique V.obj.ι := inferInstanceAs (Unique Unit)
  have hl : f.label i i = .const _ n := by
    ext γ
    simp [f]
  have h := B.dmap_psi V V f i τ
  rw [Fintype.sum_unique] at h
  change F (n • Coeff.GeoMap.id V.obj) ≫ _ = B.psi V i τ ≫ B.scope (f.label i i) τ at h
  rw [map_zsmul, hF, Preadditive.zsmul_comp, Category.id_comp, hl] at h
  have h' := congrArg (B.psiInv V i τ ≫ ·) h
  rw [Preadditive.comp_zsmul, ← Category.assoc, psiInv_psi, ite_eq_left rfl, Category.id_comp] at h'
  exact h'.symm

/-- Gaussian-equivariant case, hence in particular equivariant case. -/
lemma dmap_psi_gauss (V W : Primary) (f : V.obj.GeoMap W.obj)
    (hf : ∀ γ : ArchSector, f.conj γ.gal = f.matrix) (i : W.obj.ι) (τ) :
    (B.dmap V W f τ).real ≫ B.psi W i τ =
      ∑ j, f.matrix i j • B.psi V j τ := by
  rw [dmap_psi]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hl : f.label i j = .const _ (f.matrix i j) := by
    ext γ; simp [hf]
  rw [hl, scope_const, Preadditive.comp_zsmul, Category.comp_id]

lemma hom_psi (V W : Primary) (f : V.obj ⟶ W.obj) (i : W.obj.ι) (τ) :
    (B.dmap V W f.geo τ).real ≫ B.psi W i τ =
      ∑ j, f.matrix i j • B.psi V j τ :=
  B.dmap_psi_gauss V W f.geo (fun _ => rfl) i τ

section Coordinates

variable (V : Primary) {τ : ℕ} {X : Raw (End C.R.W.arch)}

/-- Joint monicity of Betti rows. -/
lemma psi_ext {f g : X ⟶ (B.D V τ).real}
    (h : ∀ i, f ≫ B.psi V i τ = g ≫ B.psi V i τ) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← B.sum_psi_psiInv V τ,
      Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [← Category.assoc, h]

lemma psiInv_ext {f g : (B.D V τ).real ⟶ X}
    (h : ∀ i, B.psiInv V i τ ≫ f = B.psiInv V i τ ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← B.sum_psi_psiInv V τ,
      Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [Category.assoc, h]

@[reassoc] lemma through_psi (f : V.obj.ι → (X ⟶ (B.S τ).real)) (j) :
    (∑ i, f i ≫ B.psiInv V i τ) ≫ B.psi V j τ = f j := by
  simp only [Preadditive.sum_comp, Category.assoc, psiInv_psi]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

@[reassoc] lemma psiInv_through (f : V.obj.ι → ((B.S τ).real ⟶ X)) (j) :
    B.psiInv V j τ ≫ ∑ i, B.psi V i τ ≫ f i = f j := by
  simp only [Preadditive.comp_sum, ← Category.assoc, psiInv_psi]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

end Coordinates

lemma psiInv_dmap (V W : Primary) (f : V.obj.GeoMap W.obj) (j : V.obj.ι) (τ) :
    B.psiInv V j τ ≫ (B.dmap V W f τ).real =
      ∑ i, B.scope (f.label i j) τ ≫ B.psiInv W i τ := by
  refine B.psi_ext W fun i => ?_
  rw [Category.assoc, dmap_psi]
  rw [B.psiInv_through V (fun j => B.scope (f.label i j) τ),
      B.through_psi W (fun i => B.scope (f.label i j) τ)]

@[reassoc] lemma psiInv_short (V : Primary) (i : V.obj.ι) :
    B.psiInv V i 2 ≫ (B.shortD V).real = B.shortS.real ≫ B.psiInv V i := by
  refine B.psi_ext V fun j => ?_
  rw [Category.assoc, Category.assoc, ← psi_short, ← Category.assoc, psiInv_psi, psiInv_psi]
  split <;> simp

section Tame

variable (C)

/-- Joint tameness, with specified live support. -/
abbrev ArchShows {X Y : C.model.axes → Raw (End C.R.W.arch)} (f : ∀ x, X x ⟶ Y x) :=
  (archPlot C.R.W.arch).Shows (Budget.basic 0)
    (fun x : C.model.axes => C.R.paletteReal.live (C.model.pool x)) f

lemma shows_psi (s : Spec) (V : Primary) (i : V.obj.ι) (τ) :
    ArchShows C (fun x => (s.on C x).psi V i τ) := by
  exact PsiImpl.shows_psi C s V i τ

lemma shows_psiInv (s : Spec) (V : Primary) (i : V.obj.ι) (τ) :
    ArchShows C (fun x => (s.on C x).psiInv V i τ) := by
  exact PsiImpl.shows_psiInv C s V i τ

lemma shows_scope (s : Spec) (φ : LocallyConstant ArchSector ℤ) (τ) :
    ArchShows C (fun x => (s.on C x).scope φ τ) := by
  exact PsiImpl.shows_scope C s φ τ

end Tame

lemma over_psi (V : Primary) (i : V.obj.ι) (τ) :
    (B.psi V i τ).over (C.R.paletteReal.live B.support) :=
  (shows_psi C B.toSpec V i τ).over B.x

lemma over_psiInv (V : Primary) (i : V.obj.ι) (τ) :
    (B.psiInv V i τ).over (C.R.paletteReal.live B.support) :=
  (shows_psiInv C B.toSpec V i τ).over B.x

lemma over_scope (φ : LocallyConstant ArchSector ℤ) (τ) :
    (B.scope φ τ).over (C.R.paletteReal.live B.support) :=
  (shows_scope C B.toSpec φ τ).over B.x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
