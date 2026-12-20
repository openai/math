module

public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.Signal
public import OAI.NumberTheory.BSD.Cat.Cyl.Corr
import OAI.NumberTheory.BSD.C09.Chart.SubquotSpan
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.Ultra.Single

/-!
# Tensor windows

In a monoidal model, a subquotient q of a spectator realizes a cell.
Tensoring with its target realizes a window to that cell. We use the
presentation obtained by tensoring the span of q.

Reading signals in a shifted window is then tensor-shift of reading.
Thus, if cuts are semantic-full:
* every relation can be represented by a signal;
* every split relation (extension by tensoring) by a split signal.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.AddSeed
open scoped Corr

variable {C : Stage} [C.Tensor] [C.TensorFlat]
  {S : AddSeed} [S.Tensor] {d x y p r z : S.Obj}

namespace TensorWindow

variable (M : S.Model C) [M.Monoidal]

@[implicit_reducible] def left (U : C.Obj) : S.Model C :=
  M.post U.tensLeft

/-- Splitting isomorphism also accounting for a chosen decomposition in S. -/
def split (U : C.Obj) (e : x ≅ₚ p ⊗ₚ z) :
    (left M U).obj x ≅ₒ (left M U).obj p ⊗ₒ M.obj z :=
  ((Obj.Iso.refl U).tens ((M.mapIso e).trans (M.tensIso p z))).trans (Obj.assoc ..).symm


variable {U V : C.Obj}

omit [C.TensorFlat] in
private theorem sq_tens (f : x ⟶ₚ y) (g : p ⟶ₚ r) :
    Sq (M.tensIso x p).hom (M.tensIso y r).hom (M.map (f ⊗ₘₚ g)) (M.map f ⊗ₕ M.map g) :=
  ⟨M.tensIso_nat f g⟩

def rightLink (z x : S.Obj) :
    (M.obj z).tensRight.Link (M.obj x) (M.obj (x ⊗ₚ z)) :=
  ⟨(M.tensIso x z).symm⟩

def splice (z : S.Obj) (U : C.Obj) (x : S.Obj) :
    (M.obj z).tensRight.Link (U ⊗ₒ M.obj x) (U ⊗ₒ M.obj (x ⊗ₚ z)) :=
  ⟨(U.assoc _ _).trans ((Obj.Iso.refl U).tens (M.tensIso x z).symm)⟩


omit [C.TensorFlat] in
private theorem rel_leg (z : S.Obj) (i : U ⟶ₒ V) (x : S.Obj) :
    (splice M z U x).relHom (splice M z V x)
      (i ⊗ₕ (M.obj x).id) (i ⊗ₕ (M.obj (x ⊗ₚ z)).id) := by
  rw [Stage.AddFun.Link.relHom_iff_sq]
  have h := assoc_sq i (M.obj x).id (M.obj z).id
  rw [Obj.id_tens_id] at h
  exact h.vert ((Sq.vid i).tens (Sq.hid (M.tensIso x z).symm.hom))

omit [C.TensorFlat] in
private theorem rel_tens (d x z : S.Obj) :
    (rightLink M z (d ⊗ₚ x)).relIso (splice M z (M.obj d) x)
      (M.tensIso d x) ((M.mapIso (S.associator d x z)).trans (M.tensIso d _)) := by
  let j := (Obj.Iso.refl (M.obj d)).tens (M.tensIso x z)

  have h : Sq (M.tensIso (d ⊗ₚ x) z).hom j.hom
      ((M.tensIso d _).hom ∘ₒ M.map (S.associator d x z).hom)
      ((Obj.assoc ..).hom ∘ₒ (M.tensIso d x).hom ⊗ₕ (M.obj z).id) :=
    ⟨Model.Monoidal.assoc d x z⟩
  have k := h.vinv.w
  simp only [j, Obj.Iso.tens_symm, Obj.Iso.symm_refl] at k
  exact (Stage.AddFun.Link.relHom_iff ..).mpr k

omit [C.TensorFlat] in
private def rightLinks (z : S.Obj) :
    (M.obj z).tensRight.transport.ModelLink (fun _ => M) (rear M z) where
  atObj x := (rightLink M z x).transport
  rel_map {x y} f := by
    have h := sq_tens M f (S.id z)
    rw [M.map_id] at h
    exact ((rightLink M z x).relHom_iff_sq (rightLink M z y) _ _).mpr h.vinv

private theorem rel_syn (z : S.Obj) (H : Syn x) :
    (rightLink M z x).relCut (H.eval M) (H.eval (rear M z)) :=
  H.relSmall (rightLinks M z)

private theorem rel_signal (z : S.Obj) (R : RelSyn x y) :
    ((rightLink M z x).prod (rightLink M z y)).relCut (R.eval M) (R.eval (rear M z)) := by
  let l := rightLink M z x
  let m := rightLink M z y
  have k : (l.prod m).transport = l.transport.prod m.transport :=
    Transport.Link.eq_prod _ _ (l.rel_fst m) (l.rel_snd m)
  change (l.prod m).transport.relCut (fun _ => R.eval M) _
  rw [k]
  exact R.relSmall (rightLinks M z)

variable {M} (q : (M.obj d).Subquot U)

private def i (x : S.Obj) : q.span ⊗ₒ M.obj x ⟶ₒ M.obj (d ⊗ₚ x) :=
  (M.tensIso d x).symm.hom ∘ₒ q.incl ⊗ₕ (M.obj x).id

private def j (x : S.Obj) : q.span ⊗ₒ M.obj x ⟶ₒ U ⊗ₒ M.obj x :=
  q.proj ⊗ₕ (M.obj x).id

omit [C.TensorFlat] in
private theorem rel_i (x : S.Obj) :
    ((M.obj x).tensRight.root q.span).relHom (rightLink M x d) q.incl (i q x) :=
  (Stage.AddFun.Link.relHom_iff ..).mpr rfl

omit [C.TensorFlat] [S.Tensor] [M.Monoidal] in
private theorem rel_j (x : S.Obj) :
    ((M.obj x).tensRight.root q.span).relHom ((M.obj x).tensRight.root U) q.proj (j q x) :=
  (Stage.AddFun.Link.relHom_iff ..).mpr rfl

private def glass (x : S.Obj) :
    (M.obj (d ⊗ₚ x)).Subquot ((left M U).obj x) :=
  .ofSpan (i q x) (j q x)
    ((rel_i q x).injective q.incl_injective) ((rel_j q x).surjective q.proj_surjective)

private theorem span (x : S.Obj) : (glass q x).Span (i q x) (j q x) :=
  Subquot.span_ofSpan ..

private theorem exists_window (full : M.SynFull) :
    ∃ (A : Cell d) (w : A.Window M (left M U)),
      A.mass M = U.vol ∧ ∀ x, (w.q x).Span (i q x) (j q x) := by
  obtain ⟨L,hL⟩ := full (q.pull ⊥)
  obtain ⟨H,hH⟩ := full (q.pull ⊤)
  let A : Cell d := ⟨L ⊓ H, H, inf_le_right⟩
  have lo : A.lo.eval M = q.pull ⊥ := by
    change (L ⊓ H).eval M = _
    rw [Syn.eval_inf,hL,hH,inf_eq_left.mpr (q.pull_mono bot_le)]
  let w : A.Window M (left M U) := {
    q := glass q
    bot x := by
      apply Stage.AddFun.Link.relCut.unique _ (rel_syn M x A.lo)
      rw [lo,q.canonical.pull_bot,(span q x).pull_bot]
      exact (rel_i q x).map (rel_j q x).ker
    top x := by
      apply Stage.AddFun.Link.relCut.unique _ (rel_syn M x H)
      rw [hH,q.canonical.pull_top,(span q x).pull_top]
      exact (rel_i q x).range
    sq {x y} g := by
      have h := sq_tens M (S.id d) g
      rw [M.map_id] at h
      exact (span q x).sq (span q y) _
        (((Sq.hid q.incl).tens (Sq.vid (M.map g))).vert h.vinv)
        ((Sq.hid q.proj).tens (Sq.vid (M.map g))) }
  have hi : A.hi.eval M = _ := hH
  exact ⟨A,w,by rw [Cell.mass,lo,hi,q.len_pull, len_top], span q⟩

omit [C.TensorFlat] [C.Tensor] in
private theorem iso_span {X Y Z B : C.Obj} {s : Y.Subquot Z}
    (e : X ≅ₒ Y) {i : B ⟶ₒ Y} {j : B ⟶ₒ Z} (hs : s.Span i j) :
    ((Subquot.iso e).trans s).Span (e.symm.hom ∘ₒ i) j := by
  refine ⟨e.symm.injective.comp hs.injective, fun x z => ?_⟩
  simp only [Subquot.trans_r, Subquot.iso_r, exists_eq_left', hs.iff, Hom.comp_apply, Obj.Iso.hom_apply]
  refine exists_congr (fun b => and_congr_left (fun _ => ?_))
  rw [← e.injective.eq_iff (a := e.symm _), Obj.Iso.apply_symm_apply]


variable [S.Sized] {A : Cell d} (w : A.Window M (left M U))

omit [C.TensorFlat] [S.Sized] in
private theorem rel_i_shift (x z : S.Obj) :
    (splice M z q.span x).relHom (rightLink M z (d ⊗ₚ x))
      (i q x) ((M.mapIso (S.associator d x z)).symm.hom ∘ₒ i q (x ⊗ₚ z)) := by
  have h := (rel_tens M d x z).symm.hom.comp (rel_leg M z q.incl x)
  simpa only [Obj.Iso.symm_trans, Obj.Iso.trans_hom, Hom.assoc, i] using h

private theorem rel_read (hs : ∀ x, (w.q x).Span (i q x) (j q x))
    (z : S.Obj) (R : Signal d p r) :
    ((splice M z U p).prod (splice M z U r)).relCut
      (w.read R) ((w.shift z).read R) := by
  unfold Cell.Window.read
  rw [Cell.Window.shift_q, Cell.Window.shift_q, ((hs p).prod (hs r)).part,
    ((iso_span _ (hs _)).prod (iso_span _ (hs _))).part]
  exact ((rel_leg M z q.proj p).prodMap (rel_leg M z q.proj r)).map
    (((rel_i_shift q p z).prodMap (rel_i_shift q r z)).comap (rel_signal M z R))

omit [C.TensorFlat] [S.Sized] in
private theorem split_eq (e : x ≅ₚ p ⊗ₚ z) :
    split M U e =
      ((left M U).mapIso e).trans (splice M z U p).iso.symm := by
  refine Obj.Iso.ext (DFunLike.congr_fun (f := (split M U e).hom) (g := Obj.Iso.hom _) ?_)
  simp only [split,splice,Obj.Iso.symm_trans,Obj.Iso.tens_symm,Obj.Iso.symm_refl,
    Obj.Iso.symm_symm,Obj.Iso.trans_hom,Obj.Iso.tens_hom,Obj.Iso.refl_hom]
  rw [Hom.assoc]
  congr 1
  change _ = _ ∘ₒ U.id ⊗ₕ (M.mapIso e).hom
  rw [Hom.tens_comp_tens, Hom.id_comp]

omit [C.TensorFlat] [C.Tensor] in
private theorem rel_root {F : Stage.AddFun C C} [F.Exact]
    {X Y X' Y' : C.Obj} {l : F.Link X X'} {m : F.Link Y Y'}
    {R : (X ×ₒ Y).Cut} {R' : (X' ×ₒ Y').Cut}
    (h : (l.prod m).relCut R R') :
    (l.iso.symm.prod m.iso.symm).cut R' = ((F.root X).prod (F.root Y)).cut R := by
  have r {X X' : C.Obj} (l : F.Link X X') :
      l.relHom (F.root X) X.id l.iso.symm.hom := by
    rw [Stage.AddFun.Link.relHom_iff,F.map_id]
    exact (Hom.ext l.iso.symm_apply_apply).symm
  have e := (((r l).prodMap (r m)).map h).eq
  rwa [show X.id.prodMap Y.id = (X ×ₒ Y).id from rfl, Hom.id_map, Eq.comm] at e

omit [C.TensorFlat] [C.Tensor] in
private theorem corridor {X Y X' Y' : C.Obj}
    (e : X ≅ₒ X') (f : Y ≅ₒ Y') {R : (X ×ₒ Y).Cut} {R' : X'.Corr Y'}
    (h : (e.prod f).cut R = R'.cut) :
    Corr.ofCut R = (e.hom.corr ;;ₒ R' ;;ₒ f.symm.hom.corr) := by
  apply Corr.ext
  intro x y
  have hm : (x,y) ∈ R ↔ R' (e x) (f y) :=
    ((e.prod f).apply_mem_cut (x,y) R).symm.trans (by rw [h]; rfl)
  have hl (b) : f.symm b = y ↔ b = f y := by
    rw [← f.injective.eq_iff (a := f.symm b), Obj.Iso.apply_symm_apply]
  simp only [Corr.trans_apply, Hom.corr_apply, Obj.Iso.hom_apply, hl,
    exists_eq_left', exists_eq_right]
  exact hm

/-- Signals can realize any tensor-split graph. -/
def Expressive : Prop :=
  ∀ {x y p r z : S.Obj} (e : x ≅ₚ p ⊗ₚ z) (f : y ≅ₚ r ⊗ₚ z)
    (R : Corr ((left M U).obj p) ((left M U).obj r)),
    ∃ T : Signal d x y, T.Split e f ∧ Corr.ofCut (w.read T) =
      ((split M U e).hom.corr ;;ₒ R.tensRight (M.obj z) ;;ₒ (split M U f).symm.hom.corr)

include q in
theorem exists_expressive (full : M.SynFull) :
    ∃ (A : Cell d) (w : A.Window M (left M U)), A.mass M = U.vol ∧ Expressive w := by
  obtain ⟨A,w,h,hs⟩ := exists_window q full
  refine ⟨A,w,h,?_⟩
  intro x y p r z e f R
  obtain ⟨T,hT⟩ := w.read_surjective full R.cut
  refine ⟨T.extend e f, T.split_extend e f, corridor _ _ ?_⟩
  rw [split_eq, split_eq, ← Obj.Iso.prod_trans, Obj.Iso.trans_cut,
    w.read_extend, rel_root (rel_read q w hs z T), hT]
  rfl

end TensorWindow
end OAI.NumberTheory.BSD.Transfer
