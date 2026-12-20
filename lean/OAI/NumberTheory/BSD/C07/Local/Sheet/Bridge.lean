module

public import OAI.NumberTheory.BSD.C07.Local.Sheet.Base
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Chorus
import OAI.NumberTheory.BSD.C06.LexCut.Defs

/-!
# Sheet validity via Lex modules

`onGrid` gives a sheet from a module, evaluating at the diagonal
increment above base. Validity means realizable up to isomorphism
in this way by a linear module good at zero.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Function

variable {C : Stage}

/-- Reindex an object family. -/
def reindex {α : Type*} (X : α → C.Obj) {a b : α} (h : a = b) : X a ≅ₒ X b :=
  h ▸ Iso.refl (X a)

theorem reindex_sq {α : Type*} {X : α → C.Obj} (f : ∀ a b, X a ⟶ₒ X b)
    {a a' b b' : α} (ha : a = a') (hb : b = b') :
    Sq (reindex X ha).hom (reindex X hb).hom (f a b) (f a' b') := by
  subst a' b'; exact .vid _

namespace Sheet

variable {E : Geo}

def eval {J : Scope} (F : LexMod (widthChart E J) C) (W : Addr → Width) : Sheet C where
  obj a := F.eval (W a)
  op _ a b := F.act (W a) (W b)

def evalCongr {J : Scope} (F : LexMod (widthChart E J) C)
    {g : Grid E} {W V : Addr → Width} (h : ∀ {a}, g.Live a → W a = V a) :
    IsoOn g (eval F W) (eval F V) where
  iso ha := reindex F.eval (h ha)
  sq {_ _ _ s} _ := reindex_sq (fun u v => F.act u v s) _ _

variable (g : Grid E)

abbrev onGrid (F : LexMod (widthChart E g.J) C) : Sheet C :=
  eval F g.w

structure Model (X : Sheet C) (k : C.Scalars Kalg) (F : LexMod (widthChart E g.J) C) :
    Prop where
  linear : F.IsLinear k
  good : F.Good 0
  iso : Nonempty (IsoOn g X (onGrid g F))

def chorus (X : Sheet C) : Chorus (fun d => X.obj (g.up d)) where
  op i d e := X.op i (g.up d) (g.up e)

/-- The model at `g` obtained by unary assembly. -/
def assembly (X : Sheet C) (k : C.Scalars Kalg) :=
  (X.chorus g).build E k (Set.Ici 0)

variable {g} {X : Sheet C} {k : C.Scalars Kalg}

theorem Valid.chorus (hx : X.Valid g k) :
    (X.chorus g).Valid E k (Set.Ici 0) where
  div := g.div
  nonempty := Set.nonempty_Ici
  upper := isUpperSet_Ici _
  one i _ hd := by
    have h := (g.live_up hd).step i.2
    exact (hx.line h h).one
  add hd he h _ _ hs ht := by
    have m := g.move_up hd he h hs
    exact (hx.line m.toStep m.toStep.symm).add m.mark (g.move_up hd he h ht).mark
  smul hd he h r _ hs := by
    have m := g.move_up hd he h hs
    exact (hx.line m.toStep m.toStep.symm).smul r m.mark
  mul hd he hf h h' _ _ ht hs := by
    have m := g.move_up hd he h hs
    have n := g.move_up he hf h' ht
    exact (hx.line m.toStep n.toStep).mul n.mark m.mark
  basic hd he hf h h' h₂ h₃ :=
    (hx.line (g.step_up hd he h) (g.step_up he hf h')).basic
      (by rw [Grid.up_apply, Grid.up_apply, h₂, add_assoc])
      (by rw [Grid.up_apply, Grid.up_apply, h₃, add_assoc])
  comm hne _ _ _ _ ha hb hc hd hab hac hbd hcd _ _ hs ht :=
    (hx.sq (fun h => hne (Subtype.ext h))
      (g.step_up ha hb hab) (g.step_up ha hc hac)
      (g.step_up hb hd hbd) (g.step_up hc hd hcd)).comm
      (g.move_up ha hb hab hs).mark (g.move_up ha hc hac ht).mark

variable [ChorusAPI]

theorem Valid.model (hx : X.Valid g k) :
    Model g X k (X.assembly g k) := by
  have h := hx.chorus
  refine ⟨h.build_linear, ?_, ?_⟩
  · rw [← diagW_zero (J := g.J)]
    exact h.build_good Set.self_mem_Ici
  · refine ⟨IsoOn.symm { iso := ?_, sq := ?_ }⟩
    · exact fun {a} ha => (h.buildIso ha.delta).trans (reindex X.obj ha.up_delta)
    · intro i a b s m
      have hs : s ∈ marks E ((⟨i,m.mem⟩ : g.J).val.w
          (g.delta b ⟨i,m.mem⟩ - g.delta a ⟨i,m.mem⟩)) := by
        rw [Grid.delta_diff]; exact m.mark
      exact Sq.vert ⟨h.score.inter m.src.delta m.tgt.delta m.delta hs⟩
        (reindex_sq (fun u v => X.op i u v s) m.src.up_delta m.tgt.up_delta)

variable {F G : LexMod (widthChart E g.J) C}

theorem valid_onGrid (lin : F.IsLinear k) (good : F.Good 0) :
    (onGrid g F).Valid g k := by
  have h : F.chorus.Valid E k (Set.Ici 0) := by
    apply lin.valid_chorus g.div Set.nonempty_Ici (isUpperSet_Ici _)
    intro d hd
    rw [← zero_add (diagW d)]
    exact good.add_diag ⟨.diagW g.div hd, .diagW⟩
  refine ⟨⟨?_⟩, ?_⟩
  · intro i j a b c d hne hab hac hbd hcd
    constructor
    intro s t hs ht
    exact h.comm (fun h => hne (congrArg Subtype.val h))
      hab.src.delta hab.tgt.delta hac.tgt.delta hbd.tgt.delta
      hab.delta hac.delta hbd.delta hcd.delta
      (by rwa [Grid.delta_diff]) (by rwa [Grid.delta_diff])
  · intro i a b c hab hbc
    have ha := hab.src.delta
    have hb := hab.tgt.delta
    have hc := hbc.tgt.delta
    constructor
    · exact h.one ⟨i,hab.mem⟩ ha
    · intro s t hs ht
      exact h.add ha hb hab.delta
        (by rwa [Grid.delta_diff]) (by rwa [Grid.delta_diff])
    · intro r s hs
      exact h.smul ha hb hab.delta r (by rwa [Grid.delta_diff])
    · intro s t ht hs
      exact h.mul ha hb hc hab.delta hbc.delta
        (by rwa [Grid.delta_diff]) (by rwa [Grid.delta_diff])
    · intro hb' hc'
      have hh := h.basic ha hb hc hab.delta hbc.delta
        (by simp [Grid.delta, hb', add_sub_right_comm])
        (by simp [Grid.delta, hc', add_sub_right_comm])
      exact hh

theorem Model.valid [MarkAPI] (h : Model g X k F) : X.Valid g k :=
  (valid_onGrid h.linear h.good).iso h.iso.some.symm

private theorem exists_mono_onGrid
    (hl : F.IsLinear k) (hl' : G.IsLinear k)
    (f : MapOn g (onGrid g F) (onGrid g G)) (mono : f.Mono) :
    ∃ t : F.Hom G, ∀ U, Injective (t.app U) := by
  classical
  let l (d : g.J → ℚ) := reindex F.eval (g.w_up d)
  let r (d : g.J → ℚ) := reindex G.eval (g.w_up d)
  let m (d : g.J → ℚ) : F.eval (diagW d) ⟶ₒ G.eval (diagW d) :=
    if hd : 0 ≤ d then (r d).hom ∘ₒ f.hom (g.live_up hd) ∘ₒ (l d).symm.hom else 0
  have hint : F.chorus.Intertwines G.chorus E (Set.Ici 0) m := by
    intro i d e hd he h s hs
    rw [Set.mem_Ici] at hd he
    rw [show m d = _ from dite_eq_left hd, show m e = _ from dite_eq_left he]
    exact (((reindex_sq (fun u v => F.act u v s) (g.w_up d) (g.w_up e)).vinv.vert
      (f.sq (g.move_up hd he h hs))).vert
      (reindex_sq (fun u v => G.act u v s) (g.w_up d) (g.w_up e))).w
  have dt := Chorus.detector g.div Set.nonempty_Ici (isUpperSet_Ici (0 : g.J → ℚ))
  obtain ⟨t,ht⟩ := dt.lift (fun _ => ⟨_,hl,hl'⟩) hint
  have zero : t.ker.incl = 0 := by
    apply dt.ext
    intro d hd
    have hi : Injective (t.eval (diagW d)) := by
      rw [ht d hd]
      rw [Set.mem_Ici] at hd
      rw [show m d = _ from dite_eq_left hd]
      exact (r d).injective.comp ((mono (g.live_up hd)).comp (l d).symm.injective)
    ext x
    apply hi
    change _ = t.eval (diagW d) 0
    rw [map_zero]
    exact x.property
  refine ⟨t, fun U => ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have : t.ker.incl.app U ⟨x,hx⟩ = 0 := by rw [zero]; rfl
  exact this

theorem Model.exists_mono {Y : Sheet C}
    (h : Model g X k F) (h' : Model g Y k G) (f : MapOn g X Y) (mono : f.Mono) :
    ∃ t : F.Hom G, ∀ U, Injective (t.app U) := by
  obtain ⟨e⟩ := h.iso
  obtain ⟨e'⟩ := h'.iso
  exact exists_mono_onGrid h.linear h'.linear (e'.map.comp (f.comp e.symm.map)) <|
    fun _ ha => (e'.mono ha).comp ((mono ha).comp (e.symm.mono ha))

end Sheet
end OAI.NumberTheory.BSD.C07.Local
