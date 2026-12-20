module

public import OAI.NumberTheory.BSD.C07.Spin.Anchor
public import OAI.NumberTheory.BSD.C06.Lex.WidthLinear
public import OAI.NumberTheory.BSD.C06.Lex.WidthPush
public import OAI.NumberTheory.BSD.C06.Lex.Tensor
import OAI.NumberTheory.BSD.C07.Spin.Push

/-!
# Finite target actions for Spin

`target`, `beat`: unary comparison target objects and x actions.
`ring`: duet LexMod for the measurement step (same recipe on x,z).
Both use the b-axis actions of a stationary linked module, on the
widths `tip` (plus z-part as appropriate).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

abbrev chord (d e : ℚ) : Width := x.w d + z.w e

theorem gwZ (e : ℚ) : GoodWidthIn {z} (z.w e) :=
  rowZ.outer.qsmul (uni.mono abx_z.right).2 _

theorem gw_chord (d e) : GoodWidthIn xz (chord d e) :=
  ((gwX d).mono Finset.subset_union_left).add ((gwZ e).mono Finset.subset_union_right)

namespace Pin

/-- Send x to b, z to z. -/
def send : Equiv.Perm Axis := Equiv.swap x b

theorem sx : send x = b := Equiv.swap_apply_left ..
theorem sz : send z = z := Equiv.swap_apply_of_ne_of_ne ne_xz.symm ne_bz.symm

theorem ren : Renames xz send := by
  have cases : ∀ i ∈ xz, i=x ∨ i=z := fun i => by simp [xz]
  exact
    { inj := send.injective.injOn
      color := fun i hi => by rcases cases i hi with rfl|rfl; rw [sx]; rfl; rw [sz]
      div := fun i hi => by rcases cases i hi with rfl|rfl; rw [sx]; rfl; rw [sz] }

theorem image : xz.image send ⊆ abxz := by
  rw [xz, Finset.image_union, Finset.image_singleton, Finset.image_singleton, sx, sz]
  exact Finset.union_subset (Finset.singleton_subset_iff.mpr (ab_xz.left b_mem)) abx_z.right

theorem im : ({x} : Scope).image send ⊆ abx := by
  rw [Finset.image_singleton, sx]
  exact Finset.singleton_subset_iff.mpr (ab_x.left b_mem)

theorem renameX : Renames {x} send := ren.mono Finset.subset_union_left

def σ (k : MarkVal) : MarkVal := pullM (graphW {x} send) k

@[implicit_reducible]
def stem (w : Window) (j : ℚ) : WidthAffine {x} abx :=
  .affine renameX.roundSubst ⟨.graph,(graphW_cols ..).mono im⟩ (w.gw_D j)

set_option backward.isDefEq.respectTransparency false in
theorem stem_wt (w j d) : (stem w j).wt (x.w d) = w.tip d j := by
  rw [stem, WidthAffine.affine_wt, Axis.w, pullW_smul, pullW_graph_sq (by simp), sx]
  rfl

@[implicit_reducible]
def bow (w : Window) (j : ℚ) : WidthAffine xz abxz :=
  .affine ren.roundSubst ⟨.graph,(graphW_cols ..).mono image⟩
    ((w.gw_D j).mono abx_z.left)

set_option backward.isDefEq.respectTransparency false in
theorem bow_wt (w j d e) : (bow w j).wt (chord d e) = w.tip d j + z.w e := by
  rw [bow, WidthAffine.affine_wt, chord, pullW_add, Axis.w, Axis.w, pullW_smul,
    pullW_graph_sq x_mem, pullW_smul, pullW_graph_sq z_mem, sx, sz, add_right_comm]
  rfl

variable [MarkAPI] {E : Geo} {k : MarkVal}

theorem bow_x (w j) {d} (hk : k ∈ marks E (x.w d)) :
    pullM (bow w j).A k = σ k := by
  apply (in_of_mem_sections hk (gwX d).2).pullM_congr ren.goodSubst.toRatBlock
    renameX.goodSubst.toRatBlock
  intro i hi j
  obtain rfl := Finset.mem_singleton.mp hi
  simp only [graphW, FMat.graph_apply, x_mem, Finset.mem_singleton]

theorem bow_z (w j) {e} (hk : k ∈ marks E (z.w e)) :
    pullM (bow w j).A k = k := by
  have h := in_of_mem_sections hk (gwZ e).2
  refine Eq.trans (h.pullM_congr ren.goodSubst.toRatBlock .proj ?_) h.pullM_proj
  intro i hi j
  obtain rfl := Finset.mem_singleton.mp hi
  change (graphW xz send).mat z j = _
  simp only [graphW, FMat.graph_apply, projW, FMat.proj_apply, z_mem, Finset.mem_singleton, sz]

end Pin

variable {C : Stage}

/-- A pi of squares. -/
theorem pi_sq {ι : Type} [Finite ι] {X Y X' Y' : ι → C.Obj}
    {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, X' i ⟶ₒ Y' i}
    {p : ∀ i, X i ⟶ₒ X' i} {q : ∀ i, Y i ⟶ₒ Y' i}
    (h : ∀ i, Sq (f i) (g i) (p i) (q i)) :
    Sq (Hom.piMap f) (Hom.piMap g) (Hom.piMap p) (Hom.piMap q) := by
  constructor
  apply Hom.ext
  intro v
  funext i
  exact DFunLike.congr_fun (h i).w (v i)

variable {E : Geo} [C.Tensor] {K : C.KLin Kalg}
open Pin

namespace Anchor

variable {N : LexMod (widthChart E ab) C} {X : ℚ → C.Obj}
  (A : Anchor N X) (S : C.Obj) (w : Window)

abbrev target (d : ℚ) : C.Obj := S ⊗ₒ w.hall A.L d

def beat : Voice (A.target S w) where
  op d d' k := S.id ⊗ₕ w.play A.L d d' (σ k)

variable [AG.stage.GradeAPI] [C.TensorFlat]

private abbrev tap : LexMod (widthChart E {x}) C :=
  (LexMod.pi (fun j : w.J => A.L.change (stem w j))).tensLeft S

private def tapOut (d) :
    (A.tap S w).eval (x.w d) ≅ₒ A.target S w d :=
  S.tensLeft.mapIso <| .pi (fun j => edit A.L (stem_wt w j d).symm)

private theorem tapGood {d r} (hs : Sound A.L d r) (hw : w.Ready d) :
    (A.tap S w).Good (x.w d) := by
  refine LexMod.Good.push S.tensLeft (.pi (gwX d) ?_)
  intro j
  refine .change_diag (stem w j) (gwX d) ?_
    (fun _ hu => (hu.rename renameX).mono im)
  rw [stem_wt]
  exact hs.good hw j.property

variable [AG.EncodeAPI]

private theorem tapInter (p) :
    ((A.tap S w).voice x).Intertwines (A.beat S w) E x p (fun d => (A.tapOut S w d).hom) := by
  intro d _ d' _ k hk
  suffices h : ∀ j : w.J, Sq
      (edit A.L (stem_wt w j d).symm).hom
      (edit A.L (stem_wt w j d').symm).hom
      ((A.L.change (stem w j)).act (x.w d) (x.w d') k)
      (A.L.act _ _ (σ k))
    from ((pi_sq h).map S.tensLeft).w
  intro j
  unfold Axis.w at hk
  rw [sub_smul] at hk
  erw [A.L.change_act _ (gwX _) (gwX _) hk]
  exact edit_sq ..

theorem beat_valid [VoiceBuildAPI] [MarkAPI] (lin : A.L.IsLinear K.toScalars)
    {d r} (hs : Sound A.L d r) (hw : w.Ready d) :
    (A.beat S w).Valid E K.toScalars x (Set.Ici d) := by
  have ht : (A.tap S w).IsLinear K.toScalars := .tensLeft _ (.pi fun _ => lin.change _)
  refine (ht.valid_voice (by simp) rfl (Set.nonempty_Ici) (isUpperSet_Ici _) ?_).of_intertwines
    (A.tapInter S w _) (fun _ _ => (A.tapOut S w _).bijective)
  intro d' hd'
  rw [show x.w d' = x.w d + (d'-d) • x.sq by unfold Axis.w; rw [sub_smul]; abel]
  exact (A.tapGood S w hs hw).add_diag
    ((DiagonalWidthIn.sq (by simp) rfl).qsmul uni_x.2 (sub_nonneg.mpr hd'))

end Anchor

namespace Window

variable [AG.stage.GradeAPI] [C.TensorFlat]
  (w : Window) (S : C.Obj) (L : LexMod (widthChart E abxz) C)

abbrev note (j : w.J) : LexMod (widthChart E xz) C :=
  L.change (bow w j)

/-- Duet finite LexMod. -/
@[implicit_reducible]
def ring : LexMod (widthChart E xz) C :=
  (LexMod.pi (w.note L)).tensLeft S

theorem ring_linear (lin : L.IsLinear K.toScalars) :
    (w.ring S L).IsLinear K.toScalars :=
  .tensLeft _ (.pi (fun _ => lin.change _))

theorem ring_good {d e} (h : ∀ j, (w.note L j).Good (chord d e)) :
    (w.ring S L).Good (chord d e) :=
  LexMod.Good.push S.tensLeft (.pi (gw_chord ..) h)

end Window
end OAI.NumberTheory.BSD.Spin
