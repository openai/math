module

public import OAI.NumberTheory.BSD.C11.H.Cylinder.API
public import OAI.NumberTheory.BSD.C11.H.Forward
public import OAI.NumberTheory.BSD.Cat.IsoLink
import OAI.NumberTheory.BSD.Cat.Pt
import OAI.NumberTheory.BSD.C09.Chart.Follows

/-!
# Passing column charts to the cylinder

For probe extension by zero and spectator word of volume one,
regularity, degrees and interval calls are preserved on the columns.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped Quaternion

variable {C : Stage}

namespace ColumnChart
variable [C.Full] {X Y : C.Obj} {D : ColumnChart X} {E : ColumnChart Y}

open AddFun Link

theorem Follows.callForward {e : X ≅ₒ Y} (h : D.Follows E e) : D.CallForward E e.toLink := by
  refine CallForward.mk fun s => ⟨s.along e, .refl _, ?_⟩
  have he : e.toLink.sheet s (s.along e) (.refl _) = .id s.obj :=
    (eq_sheet _ _ _ _ fun i => (relHom_iff_apply _ _).mpr fun a => rfl).symm
  rw [he, h s, show (Link.id s.obj).cut = _root_.id from funext id_cut]
  exact Degree.callForward_equiv (.refl _) (fun _ => rfl) (fun _ => rfl)

theorem CallForward.comp {K Q : Stage} [K.Full] [Q.Full]
    {F : AddFun C K} {G : AddFun K Q} [CompCut G F]
    {A : K.Obj} {B : Q.Obj} {P : ColumnChart A} {R : ColumnChart B}
    {l : F.Link X A} {m : G.Link A B}
    (hg : P.CallForward R m) (hf : D.CallForward P l) :
    D.CallForward R (m.comp l) := by
  intro s u e
  let t := Sheet.copies A s.idx
  have he : (m.comp l).sheet s u e = (m.sheet t u e).comp (l.sheet s t (.refl _)) :=
    (comp_sheet l s t (.refl _) m u e).symm
  rw [he, show ((m.sheet t u e).comp (l.sheet s t (.refl _))).cut =
      (m.sheet t u e).cut ∘ (l.sheet s t (.refl _)).cut
    from funext (Link.comp_cut _ _)]
  exact (hg t u e).comp (hf s t (.refl _)) (cut_mono _)

/-- Compose a root extension with change of frame. -/
theorem CallForward.attach {K : Stage} [K.Full] {F : AddFun C K}
    {B : K.Obj} {P : ColumnChart (F.obj X)} {R : ColumnChart B} {e : F.obj X ≅ₒ B}
    (hf : D.CallForward P (F.root X)) (he : P.Follows R e) :
    D.CallForward R (⟨e⟩ : F.Link X B) := by
  have hg := he.callForward.comp hf
  have eq : (⟨e⟩ : F.Link X B) = e.toLink.comp (F.root X) := rfl
  rw [eq]
  exact hg

end ColumnChart

namespace C11

variable [C.Tensor]

theorem Word.permObj_of_add (Y : C.Obj) (α ι κ : Type)
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    (Word.of Y α (ι ⊕ κ)).permObj ((Word.of _ _ ι).add (.of _ _ κ)) (.refl _) =
      tensorSum (fun _ : ι ⊕ κ => Y) := by
  change permRepr (.refl _) (addRepr (.refl _) (.refl _)) (.refl _) = _
  rw [permRepr, addRepr, tensorEquiv_refl, Iso.refl_tens_refl,
      Iso.refl_trans, Iso.refl_trans, Iso.refl_trans, Iso.symm_symm]

variable {ι κ : Type}

theorem col1_zero : col1 (0 : ι → ℍ) = 0 := map_zero _

variable [C.Full] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {Y : C.Obj} {S : Script Y (Fin 2)}

theorem Script.Covariant.front_sum (h : S.Covariant) (z : ι → ℍ) (z' : κ → ℍ) :
    ((S.col (.of _ _ (ι ⊕ κ))).probe (col1 (Sum.elim z z'))).Follows
      ((S.col ((Word.of _ _ ι).add (.of _ _ κ))).probe (Matrix.fromRows (col1 z) (col1 z')))
      (tensorSum fun _ : ι ⊕ κ => Y) := by
  rw [← Word.permObj_of_add Y (Fin 2)]
  apply h.perm_of_localize
  rintro (i | j) <;> rfl

theorem Script.Covariant.front_equiv (h : S.Covariant) (e : ι ≃ κ) (z : ι → ℍ) :
    ((S.col (.of _ _ ι)).probe (col1 z)).Follows
      ((S.col (.of _ _ κ)).probe (col1 (z ∘ e.symm)))
      (tensorEquiv e fun _ => Y) := by
  have he : (Word.of Y (Fin 2) ι).permObj (.of _ _ κ) e = tensorEquiv e (fun _ => Y) := by
    change Word.permRepr (.refl _) (.refl _) e = _
    rw [Word.permRepr, Iso.refl_trans, Iso.symm_refl, Iso.trans_refl]
  rw [← he]
  apply h.perm_of_localize
  intro i
  ext a b : 1
  change _ = (Pi.single 0 1 : Fin 2 → ℝ) a • z (e.symm (e i))
  rw [e.symm_apply_apply]
  rfl

variable [C.TensorFlat] [C.TensorVol]

open HeckeWeil.AR in
private theorem grid_call {X Y : C.Obj} (hv : Y.vol = 1)
    {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ⊗ₒ Y).Cut}
    (hg : (X.rect Y).Grid D E F) (hs : (X.rect Y).Spect D F)
    (he : E.d ⊤ = 0) :
    D.CallForward F (Y.tensRight.root X).cut := by
  have ht : total Y.Cut = 1 := (len_top _).trans hv
  rw [show (Y.tensRight.root X).cut = (X.rect Y).left from
    funext fun U => (AddFun.root_cut _ _).trans (tensRight_cut U Y)]
  refine ⟨⟨fun hx => hg.reg_left hx, fun hx => ?_⟩, fun ha hb hab => ?_⟩
  · rw [hg.d_left hx, ht, he, mul_one, mul_zero, add_zero]
  · funext t; rw [hs ha hb hab, ht, mul_one]

omit [C.Full] [C.TensorFlat] [C.TensorVol] in
private theorem sheet_right {X Y : C.Obj} (s : Sheet X) :
    (Y.tensRight.root X).sheet s (s.tens (.one _) (.refl _)) (Equiv.prodPUnit _).symm =
      Y.tensRight.root s.obj := by
  symm
  refine (Y.tensRight.root X).eq_sheet s (s.tens (.one Y) (.refl _))
    (Equiv.prodPUnit _).symm fun i => ?_
  rw [Sheet.coord_tens, Sheet.coord_one_hom, Iso.refl_hom, Hom.id_comp]
  exact Y.tensRight.root_rel_map _

/-- Spectator extension of a probe, on columns. -/
theorem Script.Spect.callForward {α : Type} {S : Script Y α}
    (hs : S.Spect) (hw : S.Warps)
    (u v : Word Y α) (hv : v.obj.vol = 1) (x : QCol u.axis) :
    ((S.col u).probe x).CallForward
      ((S.col (u.add v)).probe (Matrix.fromRows x 0)) (v.obj.tensRight.root _) := by
  refine ColumnChart.CallForward.mk fun s =>
    ⟨s.tens (.one _) (.refl _), (Equiv.prodPUnit _).symm, ?_⟩
  rw [sheet_right, QColumn.d_probe, QColumn.d_probe]
  refine grid_call (Y := (Sheet.one v.obj).obj) hv
    (hw.qgrid u v s (.one _) x 0) (hs u v s (.one _) x) ?_
  rw [QDegree.d_probe, QHerm.eval_zero_vec]

theorem Script.Spect.front_left (hs : S.Spect) (hw : S.Warps)
    (hv : (tapeObj Y κ).vol = 1) (z : ι → ℍ) :
    ((S.col (.of _ _ ι)).probe (col1 z)).CallForward
      ((S.col (.of _ _ (ι ⊕ κ))).probe (col1 (Sum.elim z 0)))
      (show (tapeObj Y κ).tensRight.Link _ _ from ⟨(tensorSum fun _ : ι ⊕ κ => Y).symm⟩) := by
  have h := hw.toCovariant.front_sum z (0 : κ → ℍ)
  rw [col1_zero] at h
  exact (hs.callForward hw (.of _ _ ι) (.of _ _ κ) hv (col1 z)).attach h.symm

end C11
end OAI.NumberTheory.BSD
