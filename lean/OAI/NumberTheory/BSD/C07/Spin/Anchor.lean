module

public import OAI.NumberTheory.BSD.C07.Spin.Compare
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceBuild
public import OAI.NumberTheory.BSD.C06.XP.Grid
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
public import OAI.NumberTheory.BSD.C06.Lex.WidthChange
import OAI.NumberTheory.BSD.C06.XP.Basic

/-!
# Anchor by grid extension

* Any two anchors for the same voice have isomorphic underlying LexMods.
* Width-shifted intertwiners induce flows.
* Box with a one-voice realization gives an anchor.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin.Anchor
open C07
open AG (EncodeAPI)

variable {E : Geo} {C : Stage} [C.Tensor]
  {N : LexMod (widthChart E ab) C} {X Y : ℚ → C.Obj}
  {A : Anchor N X} {B : Anchor N Y} {p q : Set ℚ} {v : Voice X} {w : Voice Y}

section Play

private abbrev tile (p : Set ℚ) := {W : Width // GoodWidthIn ab W} × p
private abbrev wt (p : Set ℚ) (i : tile p) := i.1.val + i.2.val • x.sq

private theorem tiled (hn : p.Nonempty) (hu : IsUpperSet p) :
    IsGrid abx (Set.range (wt p)) := by
  have ha : IsGrid ab {W | GoodWidthIn ab W} :=
    { nonempty := ⟨0, GoodWidthIn.zero⟩
      valid := fun _ h => h
      step := fun {W i} h hi => GoodWidthIn.add h (.step hi) }
  refine ab_x.addGridRange ha.range_val (V:=fun d : p => d.val • x.sq) ?_
  constructor
  · exact ⟨_,⟨⟨hn.choose,hn.choose_spec⟩,rfl⟩⟩
  · rintro _ ⟨_,rfl⟩
    exact gwX _
  · rintro _ i ⟨d,rfl⟩ hi
    obtain rfl := Finset.mem_singleton.mp hi
    refine ⟨⟨d.val + 2, hu (by linarith : d.val ≤ d.val+2) d.property⟩, ?_⟩
    simp only [add_smul, two_smul]

variable (a : A.Fits p v) (b : B.Fits p w)

namespace Fits

private def backing (i : tile p) : N.eval i.1.1 ⊗ₒ X i.2.1 ≅ₒ A.L.eval (wt p i) :=
  ⟨_,a.bij i.1.2 i.2.2⟩

private def grid (f : ∀ d, X d ⟶ₒ Y d) (i : tile p) :
    A.L.eval (wt p i) ⟶ₒ B.L.eval (wt p i) :=
  (b.backing i).hom ∘ₒ Obj.id _ ⊗ₕ f i.2.1 ∘ₒ (a.backing i).symm.hom

private theorem grid_nat [MarkAPI] {f} (h : v.Intertwines w E x p f)
    (i j : tile p) :
    ∀ r ∈ marks E (wt p j - wt p i),
      a.grid b f j ∘ₒ A.L.act _ _ r = B.L.act _ _ r ∘ₒ a.grid b f i := by
  apply ab_x.natPure i.1.2 (gwX _) j.1.2 (gwX _) rfl rfl
  intro k l hk hl
  rw [← sub_smul] at hl
  have a' : Sq (a.backing i).hom (a.backing j).hom _ _ :=
    a.sq i.1.2 j.1.2 i.2.2 j.2.2 hk hl
  have b' := b.sq i.1.2 j.1.2 i.2.2 j.2.2 hk hl
  have f' : Sq (f i.2.1) (f j.2.1) (v.op _ _ l) (w.op _ _ l) := ⟨h i.2.2 j.2.2 hl⟩
  exact (a'.vinv.vert (((Sq.vid _).tens f').vert b')).w

variable [AG.stage.GradeAPI] [AG.stage.SetupAPI] [LexCogenAPI] [EncodeAPI] [MarkAPI]
include a

theorem hom (b : B.Fits p w) (hn : p.Nonempty) (hu : IsUpperSet p)
    {f} (h : v.Intertwines w E x p f) :
    ∃ φ : A.L.Hom B.L, ∀ {W d}, GoodWidthIn ab W → d ∈ p →
      Sq (A.sp W d) (B.sp W d) (Obj.id _ ⊗ₕ f d) (φ.eval _) := by
  refine ⟨LexMod.Hom.ofRange (wt p) (tiled hn hu) (a.grid b f) (a.grid_nat b h), ?_⟩
  intro W d hw hd
  let i : tile p := (⟨W,hw⟩,⟨d,hd⟩)
  change Sq (a.backing i).hom (b.backing i).hom _ (LexMod.Hom.eval _ (wt p i))
  rw [LexMod.Hom.ofRange_eval]
  constructor
  rw [grid, Hom.assoc, Hom.assoc, Obj.Iso.symm_hom_comp, Hom.comp_id]

theorem iso {A' : Anchor N X} (a' : A'.Fits p v) (hn : p.Nonempty) (hu : IsUpperSet p) :
    Nonempty (A.L.Iso A'.L) := by
  refine ⟨LexMod.Iso.ofRange (wt p) (tiled hn hu) (fun i => ⟨a.grid a' _ i, ?_⟩)
    (a.grid_nat a' .refl)⟩
  dsimp [grid]
  rw [Obj.id_tens_id, Hom.id_comp]
  exact (a'.backing _).bijective.comp (a.backing _).symm.bijective

end Fits
end Play

section Move

/-- Editing equal width expressions. -/
@[expose]
def edit {j} (L : LexMod (widthChart E j) C) {U V} (e : V = U) :
    L.eval U ≅ₒ L.eval V :=
  e ▸ (.refl _ : L.eval V ≅ₒ L.eval V)

omit [C.Tensor] in
theorem edit_sq {j} (L : LexMod (widthChart E j) C) {U V U' V'}
    (e : V = U) (e' : V' = U') (k) :
    Sq (edit L e).hom (edit L e').hom (L.act U U' k) (L.act V V' k) := by
  subst V V'
  exact .vid _

private theorem offset (s : ℚ) : GoodWidthIn abx (s • x.sq) :=
  (gwX s).mono ab_x.right

variable [AG.stage.GradeAPI]

@[implicit_reducible]
private def turn (B : Anchor N Y) (s : ℚ) : Anchor N (fun d => Y (d+s)) where
  L := B.L.shift (offset s)
  sp W d := (edit B.L (Flow.feed (s:=s) (d:=d) rfl W)).symm.hom ∘ₒ B.sp W (d+s)

variable [EncodeAPI]

private theorem Fits.turn (b : B.Fits q w) {s : ℚ} (maps : ∀ d ∈ p, d+s ∈ q) :
    (B.turn s).Fits p (w.shift s) where
  bij hw hd := (edit B.L _).symm.bijective.comp (b.bij hw (maps _ hd))
  sq {W W' d d' k l} hw hw' hd hd' hk hl := by
    dsimp only [Anchor.turn]
    rw [LexMod.shift_act]
    exact (b.sq hw hw' (maps _ hd) (maps _ hd') hk (by rwa [add_sub_add_right_eq_sub])).vert
      (edit_sq B.L _ _ _).vinv

theorem Fits.flow [AG.stage.SetupAPI] [LexCogenAPI] [MarkAPI]
    (a : A.Fits p v) (b : B.Fits q w)
    (hn : p.Nonempty) (hu : IsUpperSet p)
    {s : ℚ} (maps : ∀ d ∈ p, d+s ∈ q) {f} (h : v.Intertwines (w.shift s) E x p f) :
    ∃ F : A.Flow B s, ∀ d ∈ p, F.Carries rfl (f d) := by
  obtain ⟨φ,hφ⟩ := a.hom (b.turn maps) hn hu h
  have act (U V k) : Sq (φ.eval U) (φ.eval V)
      (A.L.act U V k) (B.L.act (U+s • x.sq) (V+s • x.sq) k) := by
    rw [← B.L.shift_act (offset s)]
    exact Sq.of_apply (φ.eval_act U V k)
  let F : A.Flow B s :=
    { f := fun U _ e => (edit B.L e).hom ∘ₒ φ.eval U
      act := fun e e' k => ((act _ _ k).vert (edit_sq B.L e e' k)).flip }
  refine ⟨F, fun d hd W hw => ?_⟩
  constructor
  have he := (hφ hw hd).w
  change _ = (_ ∘ₒ φ.eval _) ∘ₒ _
  rw [Hom.assoc, ← he]
  dsimp only [Anchor.turn]
  rw [Hom.assoc, ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp]

end Move

/-- Zero-shift specialization, to avoid retagging the input. -/
theorem Fits.pass [AG.stage.GradeAPI] [AG.stage.SetupAPI] [LexCogenAPI]
    [EncodeAPI] [MarkAPI] (a : A.Fits p v) (b : B.Fits p w)
    (hn : p.Nonempty) (hu : IsUpperSet p)
    {f} (h : v.Intertwines w E x p f) :
    ∃ F : A.Flow B 0, ∀ d ∈ p, F.Carries (add_zero d).symm (f d) := by
  obtain ⟨φ,hφ⟩ := a.hom b hn hu h
  have same {U V : Width} (e : V = U + (0 : ℚ) • x.sq) : V = U := by simpa using e
  let F : A.Flow B 0 :=
    { f := fun U _ e => (edit B.L (same e)).hom ∘ₒ φ.eval U
      act := fun e e' k =>
        ((Sq.of_apply (φ.eval_act _ _ k)).vert (edit_sq B.L (same e) (same e') k)).flip }
  exact ⟨F, fun _ hd _ hw => hφ hw hd⟩

section Box
open LexMod

variable [AG.stage.GradeAPI] [EncodeAPI] [VoiceBuildAPI]
  {K : C.Scalars Kalg}

theorem of_box (hv : v.Valid E K x p) {L : LexMod (widthChart E abx) C}
    (z : IsBox₂ N (v.build E K x p) L) :
    ∃ A : Anchor N X, A.Fits p v ∧ A.L = L := by
  classical
  let A : Anchor N X :=
    { L := L
      sp := fun W d =>
        if h : GoodWidthIn ab W ∧ d ∈ p then
          (z.split ab_x _ _ h.1 (gwX d)).symm.hom ∘ₒ
            Obj.id _ ⊗ₕ (hv.buildIso h.2).symm.hom
        else 0 }
  refine ⟨A, ⟨?_,?_⟩, rfl⟩
  · intro W d hw hd
    dsimp only [A]
    rw [dite_eq_left ⟨hw,hd⟩]
    exact (z.split ..).symm.bijective.comp
      ((N.eval W).tensLeft.mapIso (hv.buildIso hd).symm).bijective
  · intro W W' d d' k l hw hw' hd hd' hk hl
    dsimp only [A]
    rw [dite_eq_left ⟨hw,hd⟩, dite_eq_left ⟨hw',hd'⟩]
    have a : Sq (hv.buildIso hd).hom (hv.buildIso hd').hom _ _ :=
      ⟨hv.score.inter hd hd' hl⟩
    rw [sub_smul] at hl
    have e : Sq _ _ _ _ :=
      ⟨z.split_naturality ab_x _ _ hw (gwX d) _ _ hw' (gwX d') k l hk hl⟩
    exact ((Sq.vid _).tens a.vinv).vert e.vinv

variable [C.TensorFlat] [XPStageAPI] [XPAPI] {k : C.KLin Kalg}

theorem exists_fits (lin : N.IsLinear k.toScalars) (hv : v.Valid E k.toScalars x p) :
    ∃ A : Anchor N X, A.Fits p v :=
  let z := (ab_x.canBox k lin hv.build_linear
    (fun _ => TensorFlat.flat _) (fun _ => TensorFlat.flat _)).isBox
  let ⟨_,a,_⟩ := of_box hv z
  ⟨_,a⟩

theorem Fits.box [AG.stage.SetupAPI] [LexCogenAPI] [MarkAPI]
    (a : A.Fits p v) (lin : N.IsLinear k.toScalars) (hv : v.Valid E k.toScalars x p) :
    Nonempty (IsBox₂ N (v.build E k.toScalars x p) A.L) := by
  let z := (ab_x.canBox k lin hv.build_linear
    (fun _ => TensorFlat.flat _) (fun _ => TensorFlat.flat _)).isBox
  obtain ⟨_,b,h⟩ := of_box hv z
  have e := b.iso a hv.nonempty hv.upper
  rw [h] at e
  exact ⟨z.congr (.refl _) (.refl _) e.some⟩

end Box
end OAI.NumberTheory.BSD.Spin.Anchor
