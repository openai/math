module

public import OAI.NumberTheory.BSD.C06.XP.BasicOps
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# Flattening external product structures

Given a two-step product, change the XP structure to a one-step
structure indexed by a Sigma-type. Comparison on splits and on the base
line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod.XP
open ShaFiniteness Stage AG

variable {ι : Type} [Finite ι]

section

variable {X : ι → Space} {Y : Space}
  {p p' : ∀ i, AG.Hom Y (X i)} {U U' : ∀ i, VB (X i)}

/-- Comparison along equality of projections. -/
def splitProjEq (h : p = p') (U : ∀ i, VB (X i)) : splitVB p U ≃ᵥ splitVB p' U := by
  cases h; exact .refl _

theorem splitProjEq_isPerm (h : p = p') (U : ∀ i, VB (X i)) :
    (splitProjEq h U).IsPerm := by cases h; exact .refl _

theorem splitProjEq_natural (h : p = p') (f : ∀ i, U i ⟶ᵥ U' i) :
    (splitProjEq h U').hom.comp (splitHom p f) = (splitHom p' f).comp (splitProjEq h U).hom := by
  cases h; rfl

abbrev splitIso (p : ∀ i, AG.Hom Y (X i)) (e : ∀ i, U i ≃ᵥ U' i) :
    splitVB p U ≃ᵥ splitVB p U' :=
  VB.Iso.prodTensor fun i => (e i).pull (p i)

theorem splitHom_pull {Z : Space} (p : ∀ i, AG.Hom Y (X i))
    (f : ∀ i, U i ⟶ᵥ U' i) (g : AG.Hom Z Y) :
    (splitHom p f).pull g = splitHom (fun i => (p i).comp g) f :=
  VB.Hom.prodTensor_pull _ _

/-- Splitting commutes with pull. Explicit iso to avoid costly conversion. -/
def pullSplit {Z : Space} (p : ∀ i, AG.Hom Y (X i)) (g : AG.Hom Z Y) (U : ∀ i, VB (X i)) :
    splitVB (fun i => (p i).comp g) U ≃ᵥ (splitVB p U).pull g :=
  .refl _

theorem pullSplit_isPerm {Z : Space} (p : ∀ i, AG.Hom Y (X i)) (g : AG.Hom Z Y)
    (U : ∀ i, VB (X i)) : (pullSplit p g U).IsPerm :=
  .refl _

theorem pullSplit_natural {Z : Space} (p : ∀ i, AG.Hom Y (X i)) (g : AG.Hom Z Y)
    (f : ∀ i, U i ⟶ᵥ U' i) :
    (pullSplit p g U').hom.comp (splitHom (fun i => (p i).comp g) f) =
      ((splitHom p f).pull g).comp (pullSplit p g U).hom :=
  (splitHom_pull p f g).symm

theorem vb_trans_cancel {A B C : VB Y} (e : A ≃ᵥ B) (d : C ≃ᵥ B) :
    (e.trans d.symm).trans d = e :=
  VB.Iso.ext (without_expected_type congrArg (·.comp e.hom) d.hom_inv)

theorem prodTensor_square {A B A' B' : ι → VB Y}
    {e : ∀ i, A i ≃ᵥ B i} {e' : ∀ i, A' i ≃ᵥ B' i}
    {f : ∀ i, A i ⟶ᵥ A' i} {g : ∀ i, B i ⟶ᵥ B' i}
    (h : ∀ i, (e' i).hom.comp (f i) = (g i).comp (e i).hom) :
    (VB.Iso.prodTensor e').hom.comp (VB.Hom.prodTensor f) =
      (VB.Hom.prodTensor g).comp (VB.Iso.prodTensor e).hom := by
  simp only [VB.Iso.prodTensor_hom, ← VB.Hom.prodTensor_comp, h]

theorem splitIso_isPerm (p : ∀ i, AG.Hom Y (X i)) {e : ∀ i, U i ≃ᵥ U' i}
    (he : ∀ i, (e i).IsPerm) : (splitIso p e).IsPerm :=
  .prodTensor fun i => (he i).pull _

end

variable {C : Stage} [C.Tensor] {T : LexChart}

section

variable {S : ι → LexChart} {p : ∀ i, AG.Hom T.X (S i).X}
variable {F : ∀ i, LexMod (S i) C} {H : LexMod T C}
variable (x : XP p F H)

/-- Use different representatives on factors when calculating `via`. -/
theorem via_splitIso (U U' : ∀ i, (S i).Obj) (V : T.Obj)
    (e : V.vb ≃ᵥ splitVB p fun i => (U i).vb) (d : ∀ i, (U i).vb ≃ᵥ (U' i).vb) :
    x.via U' V (e.trans (splitIso p d)) =
      (x.via U V e).trans (Obj.Iso.tensor fun i => (F i).mapIso (U i) (U' i) (d i)) := by
  have t := x.via_naturality U V e U' V (e.trans (splitIso p d))
    (fun i => (d i).hom) V.vb.id (by rfl)
  rw [map_id] at t
  exact Obj.Iso.ext fun a => DFunLike.congr_fun t a

variable (p' : ∀ i, AG.Hom T.X (S i).X)

/-- Rewrite along alignment of projections. -/
def castProj (h : p' = p) : XP p' F H := by cases h; exact x

theorem castProj_via (h : p' = p) (U : ∀ i, (S i).Obj) (V : T.Obj) (e) :
    (x.castProj p' h).via U V e =
      x.via U V (e.trans (splitProjEq h fun i => (U i).vb)) := by
  cases h; rfl

theorem castProj_iso (h : p' = p) (U : ∀ i, (S i).Obj) :
    (x.castProj p' h).iso U =
      x.via U (.ofVB _) (splitProjEq h fun i => (U i).vb) := by
  rw [← via_refl, castProj_via]; rfl

theorem castProj_base (h : p' = p) : (x.castProj p' h).base = x.base := by cases h; rfl

theorem isMap_castProj (h : p' = p)
    {F' : ∀ i, LexMod (S i) C} {H' : LexMod T C} (y : XP p F' H')
    (f : ∀ i, (F i).Hom (F' i)) (g : H.Hom H') :
    (x.castProj p' h).IsMap (y.castProj p' h) f g ↔ x.IsMap y f g := by cases h; rfl

end

variable {κ : ι → Type} [∀ i, Finite (κ i)]

section

variable (X : Sigma κ → Space) {Y : ι → Space} {Z : Space}
variable (p : ∀ i, AG.Hom Z (Y i))
variable (q : ∀ i j, AG.Hom (Y i) (X ⟨i,j⟩))
variable (r : ∀ z, AG.Hom Z (X z))
variable (h : ∀ i j, r ⟨i,j⟩ = (q i j).comp (p i))

include h
omit [Finite ι] [∀ i, Finite (κ i)] in
theorem flatten_proj_eq : r = fun z : Sigma κ => (q z.1 z.2).comp (p z.1) :=
  funext fun z => h z.1 z.2

/-- Comparison between a Sigma split and an iterated split. -/
def splitSigma (U : ∀ z, VB (X z)) :
    splitVB r U ≃ᵥ splitVB p fun i => splitVB (q i) fun j => U ⟨i,j⟩ :=
  (splitProjEq (flatten_proj_eq X p q r h) U).trans
    ((VB.prodTensorSigma _).trans
      (VB.Iso.prodTensor fun i => pullSplit (q i) (p i) fun j => U ⟨i,j⟩))

theorem splitSigma_natural {U U' : ∀ z, VB (X z)} (f : ∀ z, U z ⟶ᵥ U' z) :
    (splitSigma X p q r h U').hom.comp (splitHom r f) =
      (splitHom p fun i => splitHom (q i) fun j => f ⟨i,j⟩).comp (splitSigma X p q r h U).hom := by
  have t := prodTensor_square fun i => pullSplit_natural (q i) (p i) (fun j => f ⟨i,j⟩)
  have s := VB.prodTensorSigma_natural (fun z : Sigma κ => (f z).pull ((q z.1 z.2).comp (p z.1)))
  exact compose_square (splitProjEq_natural (flatten_proj_eq X p q r h) f) (compose_square s t)

theorem splitSigma_isPerm (U : ∀ z, VB (X z)) :
    (splitSigma X p q r h U).IsPerm :=
  (splitProjEq_isPerm ..).trans ((VB.prodTensorSigma_isPerm _).trans
    (.prodTensor fun _ => pullSplit_isPerm ..))

end

variable {R : ι → LexChart} {S : Sigma κ → LexChart}
variable {p : ∀ i, AG.Hom T.X (R i).X} {G G' : ∀ i, LexMod (R i) C}
variable {H H' : LexMod T C} (x : XP p G H) (x' : XP p G' H')
variable {q : ∀ i j, AG.Hom (R i).X (S ⟨i,j⟩).X}
variable (r : ∀ z, AG.Hom T.X (S z).X) (F F' : ∀ z, LexMod (S z) C)
variable (y : ∀ i, XP (q i) (fun j => F ⟨i,j⟩) (G i))
variable (y' : ∀ i, XP (q i) (fun j => F' ⟨i,j⟩) (G' i))
variable (h : ∀ i j, r ⟨i,j⟩ = (q i j).comp (p i))

abbrev flattenMid (S : Sigma κ → LexChart) (R : ι → LexChart)
    (q : ∀ i j, AG.Hom (R i).X (S ⟨i,j⟩).X) (U : ∀ z, (S z).Obj) (i : ι) : (R i).Obj :=
  .ofVB (splitVB (q i) fun j => (U ⟨i,j⟩).vb)

/-- Flatten an iterated external product. -/
def flatten : XP r F H where
  iso U :=
    (x.via (flattenMid S R q U) (.ofVB _)
      (splitSigma (fun z => (S z).X) p q r h fun z => (U z).vb)).trans
      ((Obj.Iso.tensor fun i => (y i).iso (fun j => U ⟨i,j⟩)).trans
        (Obj.tensorSigma fun z => (F z).obj (U z)).symm)
  naturality U U' f := by
    have w := x.via_naturality (flattenMid S R q U) (.ofVB _) _
      (flattenMid S R q U') (.ofVB _) _
      (fun i => splitHom (q i) fun j => f ⟨i,j⟩) (splitHom r f)
      (splitSigma_natural (fun z => (S z).X) p q r h f)
    have t := Sq.tensor fun i => (y i).naturality_sq
      (fun j => U ⟨i,j⟩) (fun j => U' ⟨i,j⟩) (fun j => f ⟨i,j⟩)
    exact (Sq.vert ⟨w⟩ (t.vert
      (Obj.tensorSigma_sq fun z => (F z).map (U z) (U' z) (f z)).vinv)).w

theorem flatten_iso (U : ∀ z, (S z).Obj) :
    (x.flatten r F y h).iso U =
    (x.via (flattenMid S R q U) (.ofVB _)
      (splitSigma (fun z => (S z).X) p q r h fun z => (U z).vb)).trans
      ((Obj.Iso.tensor fun i => (y i).iso (fun j => U ⟨i,j⟩)).trans
        (Obj.tensorSigma fun z => (F z).obj (U z)).symm) := rfl

/-- Flexibility to use different intermediate representatives. -/
theorem flatten_via
    (U : ∀ z, (S z).Obj) (V : ∀ i, (R i).Obj) (W : T.Obj)
    (d : ∀ i, (V i).vb ≃ᵥ splitVB (q i) fun j => (U ⟨i,j⟩).vb)
    (e : W.vb ≃ᵥ splitVB p fun i => (V i).vb) :
    (x.flatten r F y h).via U W
      ((e.trans (splitIso p d)).trans
        (splitSigma (fun z => (S z).X) p q r h fun z => (U z).vb).symm) =
      (x.via V W e).trans
        ((Obj.Iso.tensor fun i => (y i).via (fun j => U ⟨i,j⟩) (V i) (d i)).trans
          (Obj.tensorSigma fun z => (F z).obj (U z)).symm) := by
  rw [via, flatten_iso, ← Obj.Iso.trans_assoc, ← via_trans, vb_trans_cancel,
    x.via_splitIso V (flattenMid S R q U)]
  unfold via
  rw [Obj.Iso.tensor_trans]
  rfl

theorem flatten_base :
    (x.flatten r F y h).base =
      x.base.trans ((Obj.Iso.tensor fun i => (y i).base).trans
        (Obj.tensorSigma fun z => (F z).base).symm) := by
  have b := x.flatten_via r F y h
    (fun z => (S z).baseObj) (fun i => (R i).baseObj) T.baseObj
    (fun i => (Line.basePartsFrame (q i)).iso) (Line.basePartsFrame p).iso
  rw [← base_eq_via] at b
  · exact b
  · exact ((Line.basePartsFrame _).iso_isPerm.trans
      (splitIso_isPerm _ fun i => (Line.basePartsFrame (q i)).iso_isPerm)).trans
        (splitSigma_isPerm ..).symm

variable {x x' y y' F F'}

theorem IsMap.flatten {g : ∀ i, (G i).Hom (G' i)} {k : H.Hom H'}
    (w : x.IsMap x' g k) (f : ∀ z, (F z).Hom (F' z))
    (v : ∀ i, (y i).IsMap (y' i) (fun j => f ⟨i,j⟩) (g i)) :
    (x.flatten r F y h).IsMap (x'.flatten r F' y' h) f k := by
  intro U
  rw [flatten_iso, flatten_iso]
  exact (Sq.vert ⟨w.via ..⟩ ((Sq.tensor fun i => (v i).sq (fun j => U ⟨i,j⟩)).vert
    (Obj.tensorSigma_sq fun z => (f z).app (U z)).vinv)).w

end OAI.NumberTheory.BSD.LexMod.XP
