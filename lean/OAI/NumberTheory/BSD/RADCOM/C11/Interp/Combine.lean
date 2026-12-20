module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Sec
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Gauged
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Read
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsTensor

/-!
# Compatibility of curve section tests

Reindexing and binary product formulas, the latter at ordered degrees
2 ≤ d₁ < d₂ to ensure section multiplication is surjective.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp

open Sheet Arr C11EC AG
open scoped Kronecker

variable {C : Sheet} [C.Linear KB] {W₁ W₂ W : C.Ob}
variable {I₁ I₂ I : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
variable {P₁ : GaugeOp W₁ I₁} {P₂ : GaugeOp W₂ I₂} {P : GaugeOp W I}
variable {f : C.Arr}
variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]


variable {U₁ : Bundle (mp I₁) J₁} {E₁ : Matrix J₁ J₁ P₁.aff.Fn}
variable {U₂ : Bundle (mp I₂) J₂} {E₂ : Matrix J₂ J₂ P₂.aff.Fn}

namespace Reindex
variable {e : I₁ ≃ I} (h : P₁.Reindex P e f)

theorem entry (h₁ : P₁.Frame U₁ E₁)
    {t : I → Γ} {r₁ : Matrix Unit J₁ (mp I₁).Fn}
    (hr₁ : r₁ ∈ U₁.hom (torLine (t ∘ e)).bundle) (j) :
    f ⊚ (P₁.gauge (t ∘ e) * P₁.mat E₁ (P₁.baseMat (t ∘ e)) r₁ () j : W₁.End).arr =
    (P.gauge t * P.mat (E₁.map h.comap) (P.baseMat t)
      (r₁.map (rename e).comap) () j : W.End).arr ⊚ f := by
  have baseEq : P.baseMat t = (P₁.baseMat (t ∘ e)).map h.comap :=
    Matrix.ext (fun _ _ => h.base t)
  rw [Op.mat, Op.mat, baseEq, h.readMat h₁ (P₁.baseMat_spec _) hr₁]
  simp only [Matrix.map_apply, Ob.Hom.arr_mul]
  rw [← comp_assoc, h.gauge, comp_assoc, h.natural, comp_assoc]

theorem combine (h₁ : P₁.Frame U₁ E₁) {S : Type} [Finite S]
    (t : S → I → Γ) {r₁ : S → Matrix Unit J₁ (mp I₁).Fn}
    (hr₁ : ∀ x, r₁ x ∈ U₁.hom (torLine (t x ∘ e)).bundle) :
    (f.cols S).map (P₁.gaugedArr (fun x => t x ∘ e) E₁ r₁).im =
    (P.gaugedArr t (E₁.map h.comap) (fun x => (r₁ x).map (rename e).comap)).im := by
  rw [← im_comp, ← (h.iso.cols J₁).epi.im_comp
    (g := P.gaugedArr t (E₁.map h.comap) _) (h.on.cols J₁).tgt]
  apply congrArg im
  exact W₁.cols_opMat W _ h.on _ (fun x => h.entry h₁ (hr₁ x))

include h in
public theorem reindex_sec [PathFacts] {L d} (hL : IsTwist L d) (hd : 0 < d)
    (a w) (S : Finset Γ) :
    (f.cols S).map (P₁.sec (a ∘ e) (w ∘ e) L d S) = P.sec a w L d S := by
  classical
  apply (h.combine (P₁.frame_spec _) (fun x : S => pathT a w x)
    (fun x => PathFacts.pathRow_mem hL hd (a ∘ e) (w ∘ e) x)).trans
  obtain ⟨g,hg,ep,hr⟩ := PathFacts.pathRow_reindex hL hd e a w
  simp_rw [← hr]
  exact P.im_gaugedArr_mul (h.frame (P₁.frame_spec _)) (P.frame_spec _) hg
    (Bundle.mem_lines_right.mpr (fun x => PathFacts.pathRow_mem hL hd a w x)) (.of_unit ep)

end Reindex

namespace Product

section Rows

variable {k : Type} [Field k] {X : Space k}
variable {R : Type*} {S : Type*} [CommRing R] [CommRing S]

def rowK {ι κ : Type} (x : Matrix Unit ι R) (y : Matrix Unit κ R) :
    Matrix Unit (ι × κ) R :=
  (x ⊗ₖ y).submatrix (fun _ => ((),())) id

theorem rowK_map {ι κ : Type} (x : Matrix Unit ι R) (y : Matrix Unit κ R)
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) :
    (rowK x y).map φ = rowK (x.map φ) (y.map φ) :=
  Matrix.ext (fun _ _ => map_mul φ _ _)

theorem tensor_frame (P : Spot X)
    {V₁ : Bundle X J₁} {V₂ : Bundle X J₂}
    {A₁ : Matrix J₁ J₁ P.aff.Fn} {A₂ : Matrix J₂ J₂ P.aff.Fn}
    (ha₁ : P.Frame V₁ A₁) (ha₂ : P.Frame V₂ A₂) :
    P.Frame (V₁.tensor V₂) (A₁ ⊗ₖ A₂) :=
  ha₁.tensor ha₂

theorem readMat_rowK (P : Spot X)
    {V₁ : Bundle X J₁} {V₂ : Bundle X J₂} {D₁ D₂ : Bundle X Unit}
    {A₁ : Matrix J₁ J₁ P.aff.Fn} {A₂ : Matrix J₂ J₂ P.aff.Fn}
    {B₁ B₂ B : Matrix Unit Unit P.aff.Fn}
    {r₁ r₂}
    (ha₁ : P.Frame V₁ A₁) (ha₂ : P.Frame V₂ A₂)
    (hb₁ : P.Frame D₁ B₁) (hb₂ : P.Frame D₂ B₂)
    (hr₁ : r₁ ∈ V₁.hom D₁) (hr₂ : r₂ ∈ V₂.hom D₂)
    (hb : IsUnit B) (hb' : B () () = B₁ () () * B₂ () ()) :
    P.readMat (A₁ ⊗ₖ A₂) B (rowK r₁ r₂) =
      rowK (P.readMat A₁ B₁ r₁) (P.readMat A₂ B₂ r₂) := by
  apply P.readMat_eq_of hb
  rw [rowK_map, rowK_map]
  have i : Function.Bijective (fun _ : Unit => ((),())) :=
    ⟨fun _ _ _ => rfl, fun _ => ⟨(),rfl⟩⟩
  have e : B = (B₁ ⊗ₖ B₂).submatrix (fun _ => ((),())) (fun _ => ((),())) :=
    Matrix.ext fun _ _ => hb'
  rw [e, rowK, ← Matrix.submatrix_mul _ _ _ _ _ i, ← Matrix.mul_kronecker_mul,
    P.readMat_spec ha₁ hb₁ hr₁, P.readMat_spec ha₂ hb₂ hr₂, Matrix.mul_kronecker_mul,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

end Rows

variable [C.Tensor] {e : I₁ ⊕ I₂ ≃ I} (h : P₁.Product P₂ P e f)

local notation "l₁" => e ∘ Sum.inl
local notation "l₂" => e ∘ Sum.inr

theorem tensor_natural (x : P₁.A) (y : P₂.A) :
    f ⊚ ((P₁.act x).arr * (P₂.act y).arr) =
      (P.act (h.left.φ x * h.right.φ y)).arr ⊚ f := by
  rw [mul_eq_comp, (P₁.act x).on.src, (P₂.act y).on.tgt,
    ← comp_assoc, h.natural_left, comp_assoc, h.natural_right,
    map_mul, Ob.Hom.arr_mul, comp_assoc]

theorem entry (h₁ : P₁.Frame U₁ E₁) (h₂ : P₂.Frame U₂ E₂)
    {t : I → Γ} {r₁ : Matrix Unit J₁ (mp I₁).Fn} {r₂ : Matrix Unit J₂ (mp I₂).Fn}
    (hr₁ : r₁ ∈ U₁.hom (torLine (t ∘ l₁)).bundle)
    (hr₂ : r₂ ∈ U₂.hom (torLine (t ∘ l₂)).bundle) (j k) :
    f ⊚ ((P₁.gauge (t ∘ l₁) * P₁.mat E₁ (P₁.baseMat (t ∘ l₁)) r₁ () j : W₁.End).arr *
      (P₂.gauge (t ∘ l₂) * P₂.mat E₂ (P₂.baseMat (t ∘ l₂)) r₂ () k : W₂.End).arr) =
    (P.gauge t * P.mat (E₁.map h.left.comap ⊗ₖ E₂.map h.right.comap) (P.baseMat t)
      (rowK (r₁.map (rename l₁).comap) (r₂.map (rename l₂).comap)) () (j,k) : W.End).arr ⊚ f := by
  simp only [Op.mat, Matrix.map_apply, Ob.Hom.arr_mul]
  rw [readMat_rowK _ (h.left.frame h₁) (h.right.frame h₂)
    (h.left.frame (P₁.baseMat_spec _)) (h.right.frame (P₂.baseMat_spec _))
    (Bundle.comap_mem _ hr₁) (Bundle.comap_mem _ hr₂) (P.baseMat_spec t).unit (h.base t),
    h.left.readMat h₁ (P₁.baseMat_spec _) hr₁,
    h.right.readMat h₂ (P₂.baseMat_spec _) hr₂]
  rw [comp_mul_comp, ← comp_assoc, h.gauge, comp_assoc, h.tensor_natural, ← comp_assoc]
  · rfl
  · simp
  · simp

variable [C.Rectangle]

theorem combine (h₁ : P₁.Frame U₁ E₁) (h₂ : P₂.Frame U₂ E₂) {S : Type} [Finite S]
    (t : S → I → Γ)
    {r₁ : S → Matrix Unit J₁ (mp I₁).Fn} {r₂ : S → Matrix Unit J₂ (mp I₂).Fn}
    (hr₁ : ∀ x, r₁ x ∈ U₁.hom (torLine (t x ∘ l₁)).bundle)
    (hr₂ : ∀ x, r₂ x ∈ U₂.hom (torLine (t x ∘ l₂)).bundle) :
    (W.sel (fun x : S => (x,x))).map ((f.cols (S × S)).map (W₁.rowsTensor W₂ S S
      (P₁.gaugedArr (fun x => t x ∘ l₁) E₁ r₁).im
      (P₂.gaugedArr (fun x => t x ∘ l₂) E₂ r₂).im)) =
    (P.gaugedArr t (E₁.map h.left.comap ⊗ₖ E₂.map h.right.comap)
      (fun x => rowK ((r₁ x).map (rename l₁).comap) ((r₂ x).map (rename l₂).comap))).im := by
  rw [Ob.rowsTensor, ← im_mul, ← im_comp, ← im_comp, ← im_comp]
  have ep := (h.iso.cols (J₁ × J₂)).epi.comp (W₁.iso_tensorJoin W₂ J₁ J₂).epi
    (h.on.cols (J₁ × J₂)).src.symm
  refine Eq.trans ?_ (ep.im_comp ?_)
  · exact congrArg im (W₁.tensorJoin_opMat_rows W₂ _ _ h.on _ _
      (fun x => h.entry h₁ h₂ (hr₁ x) (hr₂ x)))
  · exact (h.on.cols (J₁ × J₂)).tgt

include h in
public theorem combine_sec [PathFacts] {L₁ L₂ d₁ d₂}
    (h₁ : IsTwist L₁ d₁) (h₂ : IsTwist L₂ d₂) (hd : 2 ≤ d₁) (lt : d₁ < d₂)
    (a w) (S : Finset Γ) :
    (W.sel (fun x : S => (x,x))).map ((f.cols (S × S)).map (W₁.rowsTensor W₂ S S
      (P₁.sec (a ∘ l₁) (w ∘ l₁) L₁ d₁ S)
      (P₂.sec (a ∘ l₂) (w ∘ l₂) L₂ d₂ S))) =
      P.sec a w (L₁ + L₂) (d₁ + d₂) S := by
  classical
  apply (h.combine (P₁.frame_spec _) (P₂.frame_spec _) (fun x : S => pathT a w x)
    (fun x => PathFacts.pathRow_mem h₁ (by omega) (a ∘ l₁) (w ∘ l₁) x)
    (fun x => PathFacts.pathRow_mem h₂ (by omega) (a ∘ l₂) (w ∘ l₂) x)).trans
  obtain ⟨g,hg,ep,hr⟩ := PathFacts.pathRow_blocks h₁ h₂ hd lt e a w
  refine Eq.trans ?_ (P.im_gaugedArr_mul
    (tensor_frame _ (h.left.frame (P₁.frame_spec _)) (h.right.frame (P₂.frame_spec _)))
    (P.frame_spec _) hg
    (Bundle.mem_lines_right.mpr (fun x : S =>
      PathFacts.pathRow_mem (h₁.add h₂) (by omega) a w x)) ep)
  simp_rw [hr]
  rfl

end Product
end OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp
