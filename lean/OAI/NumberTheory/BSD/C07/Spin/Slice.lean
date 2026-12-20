module

public import OAI.NumberTheory.BSD.C07.Spin.Beat
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove
public import OAI.NumberTheory.BSD.C06.XP.SplitAction

/-!
# Duet slices

The slice of a boxed probe/duet gives an anchor for the old
duet's x-voice. z steps induce zero-shift flows. We identify the
unary beat with the corresponding slice of the duet-scale LexMod,
matching the carry with z-steps there.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07 Anchor

variable {E : Geo} {C : Stage} [C.Tensor]
  {N : LexMod (widthChart E ab) C}

namespace Anchor.Flow

theorem carry_zero {X Y : ℚ → C.Obj} {A : Anchor N X} {B : Anchor N Y}
    (F : A.Flow B 0) (w : Window) (d : ℚ) :
    F.carry w (add_zero d).symm =
      Hom.piMap (fun _ => F.f _ _ (by simp)) := by
  apply Hom.pi_ext
  intro j
  rw [carry, Hom.eval_pi, Hom.eval_piMap, dite_eq_left (by simp)]
  have cast (k : w.J) (e : k=j) :
      F.f (w.tip d k) (w.tip d j) (by simp [e]) ∘ₒ eval (fun i : w.J => A.L.eval (w.tip d i)) k =
        F.f (w.tip d j) (w.tip d j) (by simp) ∘ₒ eval _ j := by subst k; rfl
  exact cast ⟨j+0,by simp⟩ (Subtype.ext (add_zero _))

end Anchor.Flow

theorem chord_x (d d' e) : chord d' e - chord d e = (d'-d) • x.sq := by
  rw [chord, chord, add_sub_add_right_eq_sub, sub_smul]; rfl

theorem chord_z (d e e') : chord d e' - chord d e = z.w (e'-e) := by
  rw [chord, chord, add_sub_add_left_eq_sub]
  exact (sub_smul e' e z.sq).symm

variable {K : C.Scalars Kalg} {X : ℚ → ℚ → C.Obj}
  {p r : Set ℚ} {u : Duet X}

structure Joint (N : LexMod (widthChart E ab) C) (K : C.Scalars Kalg)
    (p r : Set ℚ) (u : Duet X) where
  valid : u.Valid E K x z p r
  L : LexMod (widthChart E abxz) C
  box : LexMod.IsBox₂ N (u.build E K x z p r) L

namespace Joint

@[implicit_reducible]
def strip (e : ℚ) : WidthAffine abx abxz :=
  .affine .proj (WidthAffine.incl abx_z.left).shape ((gwZ e).mono abx_z.right)

theorem strip_wt (e) {W} (h : GoodWidthIn abx W) :
    (strip e).wt W = W + z.w e := by
  rw [strip, WidthAffine.affine_wt, h.2.pullW_proj]

theorem strip_sp (e) {W} (h : GoodWidthIn ab W) (d) :
    (strip e).wt (W + d • x.sq) = W + chord d e := by
  rw [strip_wt e ((h.mono ab_x.left).add ((gwX d).mono ab_x.right)), add_assoc]
  rfl

variable [VoiceBuildAPI] [AG.stage.GradeAPI] (J : Joint N K p r u)
  {d d' e e' : ℚ} {W W' : Width}

@[implicit_reducible]
def slice (e : ℚ) : Anchor N (fun d => X d e) where
  L := J.L.change (strip e)
  sp W d := open Classical in
    if h : GoodWidthIn ab W ∧ d ∈ p ∧ e ∈ r then
      (J.box.splitTo ab_xz _ _ _ h.1 (gw_chord d e) (strip_sp e h.1 d)).symm.hom ∘ₒ
        Obj.id _ ⊗ₕ (J.valid.buildIso ne_xz h.2.1 h.2.2).symm.hom
    else 0

variable [AG.EncodeAPI]

private theorem sp_sq
    (h : GoodWidthIn ab W) (h' : GoodWidthIn ab W')
    (hd : d ∈ p) (he : e ∈ r) (hd' : d' ∈ p) (he' : e' ∈ r)
    {k l} (hk : k ∈ marks E (W'-W)) (hl : l ∈ marks E (chord d' e'-chord d e))
    {g} (hg : Sq (J.valid.buildIso ne_xz hd he).hom (J.valid.buildIso ne_xz hd' he').hom
      ((u.build ..).act _ _ l) g) :
    Sq ((J.slice e).sp W d) ((J.slice e').sp W' d')
      (N.act W W' k ⊗ₕ g)
      (J.L.act _ _ (k*l)) := by
  dsimp only [slice]
  rw [dite_eq_left ⟨h,hd,he⟩, dite_eq_left ⟨h',hd',he'⟩]
  have t : Sq _ _ _ _ :=
    ⟨J.box.splitTo_naturality ab_xz _ _ _ h (gw_chord ..) (strip_sp e h d)
      _ _ _ h' (gw_chord ..) (strip_sp e' h' d') k l hk hl⟩
  exact ((Sq.vid _).tens hg.vinv).vert t.vinv

theorem act (e U V k) :
    (J.slice e).L.act U V k = J.L.act ((strip e).wt U) ((strip e).wt V) k :=
  J.L.change_act_of_proj (strip e) rfl U V k

theorem fits (he : e ∈ r) : (J.slice e).Fits p (u.a e) where
  bij {W d} h hd := by
    dsimp only [slice]
    rw [dite_eq_left ⟨h,hd,he⟩]
    exact (J.box.splitTo ..).symm.bijective.comp
      ((N.eval W).tensLeft.mapIso (J.valid.buildIso ne_xz hd he).symm).bijective
  sq h h' hd hd' hk hl := by
    rw [act]
    exact J.sp_sq h h' hd he hd' he hk (by rwa [chord_x])
      ⟨(J.valid.score ne_xz).inter.a he hd hd' hl⟩

/-! ### Right (z) actions -/

variable [AG.stage.SetupAPI] [LexCogenAPI]
variable {l : MarkVal} (hl : l ∈ marks E (z.w (e'-e)))

def flow : (J.slice e).Flow (J.slice e') 0 where
  f U V _ := J.L.act ((strip e).wt U) ((strip e').wt V) l
  act {U V U' V'} h h' k := by
    simp only [zero_smul, add_zero] at h h'
    subst V V'
    have ht : l ∈ marks E ((strip e').T - (strip e).T) := by
      unfold Axis.w at hl
      rw [sub_smul] at hl
      exact hl
    have ha : (strip e).A = (strip e').A := rfl
    rw [← J.L.changeMap_eval ha ht, ← J.L.changeMap_eval ha ht]
    exact (Sq.of_apply ((J.L.changeMap ha ht).eval_act U U' k)).flip

variable [MarkAPI]

theorem flow_carries (hd : d ∈ p) (he : e ∈ r) (he' : e' ∈ r) :
    (J.flow hl).Carries (add_zero d).symm ((u.b d).op e e' l) := by
  intro W h
  have t : (1 : MarkVal) ∈ marks E (W-W) := by
    rw [sub_self]
    exact one_mem_sections _ _
  have f := J.sp_sq h h hd he hd he' t (l:=l) (by rwa [chord_z])
    ⟨(J.valid.score ne_xz).inter.b hd he he' hl⟩
  rw [one_mul, N.act_one] at f
  exact f

/-! ### Line up the two targets -/

variable [C.TensorFlat] (S : C.Obj) (w : Window)
open Pin

omit [VoiceBuildAPI] [AG.stage.GradeAPI] [AG.EncodeAPI] [AG.stage.SetupAPI]
  [LexCogenAPI] [MarkAPI] [C.TensorFlat] in
theorem aligned (d e j) :
    (strip e).wt (w.tip d j) = (bow w j).wt (chord d e) := by
  rw [strip_wt e (w.gw_tip ..), bow_wt]

omit [VoiceBuildAPI] [AG.stage.GradeAPI] [AG.EncodeAPI] [AG.stage.SetupAPI]
  [LexCogenAPI] [MarkAPI] [C.TensorFlat] in
private theorem sync_sq {ι : Type} [Finite ι] {A B A' B' : ι → C.Obj}
    {f : ∀ i, A i ⟶ₒ A' i} {g : ∀ i, B i ⟶ₒ B' i}
    {k : ∀ i, A i ≅ₒ B i} {k' : ∀ i, A' i ≅ₒ B' i}
    (h : ∀ i, Sq (f i) (g i) (k i).hom (k' i).hom) :
    Sq (S.id ⊗ₕ Hom.piMap f) (S.id ⊗ₕ Hom.piMap g)
      (S.tensLeft.mapIso (.pi k)).hom (S.tensLeft.mapIso (.pi k')).hom :=
  (pi_sq h).map S.tensLeft

def cable (d e) (j : w.J) :
    (w.note J.L j).eval (chord d e) ≅ₒ (J.slice e).L.eval (w.tip d j) :=
  edit J.L (aligned w d e j)

def sync (d e) :
    (w.ring S J.L).eval (chord d e) ≅ₒ (J.slice e).target S w d :=
  S.tensLeft.mapIso (.pi (J.cable w d e))

omit [AG.stage.SetupAPI] [LexCogenAPI] in
theorem sync_x (e) {k} (hk : k ∈ marks E (x.w (d'-d))) :
    Sq ((w.ring S J.L).act (chord d e) (chord d' e) k)
      (((J.slice e).beat S w).op d d' k) (J.sync S w d e).hom (J.sync S w d' e).hom := by
  suffices h : ∀ j : w.J, Sq
      ((w.note J.L j).act (chord d e) (chord d' e) k)
      ((J.slice e).L.act (w.tip d j) (w.tip d' j) (σ k))
      (J.cable w d e j).hom (J.cable w d' e j).hom
    from sync_sq S h
  intro j
  rw [act, J.L.change_act _ (gw_chord ..) (gw_chord ..) (by rwa [chord_x]), bow_x _ _ hk]
  exact (edit_sq ..).flip

theorem sync_z (d) :
    Sq ((w.ring S J.L).act (chord d e) (chord d e') l)
      (S.id ⊗ₕ (J.flow hl).carry w (add_zero d).symm)
      (J.sync S w d e).hom (J.sync S w d e').hom := by
  rw [Flow.carry_zero]
  suffices h : ∀ j : w.J, Sq
      ((w.note J.L j).act (chord d e) (chord d e') l)
      ((J.flow hl).f (w.tip d j) _ (by simp))
      (J.cable w d e j).hom (J.cable w d e' j).hom
    from sync_sq S h
  intro j
  rw [J.L.change_act _ (gw_chord ..) (gw_chord ..) (by rwa [chord_z]), bow_z _ _ hl]
  exact (edit_sq ..).flip

end Joint
end OAI.NumberTheory.BSD.Spin
