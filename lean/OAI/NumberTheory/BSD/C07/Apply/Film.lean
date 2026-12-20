module

public import OAI.NumberTheory.BSD.C06.Decor.Fixed
public import OAI.NumberTheory.BSD.C06.LexCut.Basic
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceBuild
public import OAI.NumberTheory.BSD.C07.Spin.Valid
public import OAI.NumberTheory.BSD.C07.Apply.Descent
import OAI.NumberTheory.BSD.C07.Spin.Action
import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.Cat.Sq

/-!
# Making a mosaic from masked pieces

Generic lemma for a Boolean action by gates (not necessarily unital).
On a piece one may equally well use an alternate action for the gates,
provided the alternate one agrees when precomposed with any of these
impacts (`sheet_gate`).
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C07.Apply
open ShaFiniteness Stage Obj Set Function
open RankCircuits.EC (Geo)
open Spin

variable {C : Stage} {E : Geo} {K : C.Scalars Kalg} {p : Set ℚ}

public abbrev Panel (C : Stage) (E : Geo) :=
  LexMod (widthChart E {x, z}) C

public abbrev wt (d e : ℚ) := x.w d + z.w e

variable {F G : Panel C E}

public theorem inter (f : F.Hom G) :
    (F.duet x z).Intertwines (G.duet x z) E x z p p (fun d e => f.eval (wt d e)) where
  a := by intro _ _ _ _ _ _ _ _; exact f.naturality_act ..
  b := by intro _ _ _ _ _ _ _ _; exact f.naturality_act ..

public structure Stencil (F : Panel C E) where
  X : F.Cut
  P : Gate → F.Hom F

namespace Stencil
variable (S : Stencil F)

@[expose] public def piece (A : Gate) : F.Cut :=
  S.X ⊓ (S.P A).fixed

public abbrev film (A : Gate) : Panel C E :=
  (S.piece A).sub

public def project (A B : Gate) : (S.film A).Hom (S.film A) := by
  classical
  exact if h : S.piece A ≤ (S.P B).comap (S.piece A)
    then (S.P B).subMap _ _ h else 0

@[expose] public def sheet (A : Gate) :
    GDuet (fun d e => (S.film A).eval (wt d e)) where
  toDuet := (S.film A).duet x z
  gate B d e := (S.project A B).eval (wt d e)

@[expose] public def mosaic (p : Set ℚ) : Mosaic C where
  p := p
  r := p
  obj A d e := (S.film A).eval (wt d e)
  act := S.sheet

public structure Good (K : C.Scalars Kalg) (p : Set ℚ) : Prop where
  cap (A B) : (S.P B).comp (S.P A) = S.P (A.cap B)
  split (A B) : S.P (A.cap B) + S.P (A.minus B) = S.P A
  stable (A) : S.X ≤ (S.P A).comap S.X
  nonempty : p.Nonempty
  upper : IsUpperSet p
  linear (A) : (S.film A).IsLinear K
  good (A) {d e} (hd : d ∈ p) (he : e ∈ p) : (S.film A).Good (wt d e)

namespace Good

variable {S} (h : S.Good K p)
include h

variable {A B : Gate} {U : (widthChart E {x, z}).Obj} {v : F.obj U}

omit h in
private lemma fixed (hv : v ∈ (S.piece A).obj U) : (S.P A).app U v = v :=
  (S.P A).mem_fixed_obj.mp hv.2

private lemma mul (A B) (v : F.obj U) :
    (S.P B).app U ((S.P A).app U v) = (S.P (A.cap B)).app U v :=
  congrArg (fun f => f.app U v) (h.cap A B)

private lemma comm (A B) (v : F.obj U) :
    (S.P B).app U ((S.P A).app U v) = (S.P A).app U ((S.P B).app U v) := by
  rw [h.mul, h.mul, show A.cap B = B.cap A from Subtype.ext (inter_comm ..)]

private lemma idem (A) (v : F.obj U) :
    (S.P A).app U ((S.P A).app U v) = (S.P A).app U v := by
  rw [h.mul, show A.cap A = A from Subtype.ext (inter_self ..)]

private lemma mem (A) (hv : v ∈ S.X.obj U) :
    (S.P A).app U v ∈ (S.piece A).obj U :=
  ⟨h.stable A U hv, (S.P A).mem_fixed_obj.mpr (h.idem ..)⟩

private lemma included (hv : v ∈ (S.piece A).obj U) (hle : A.val ⊆ B.val) :
    (S.P B).app U v = v := by
  rw [← fixed hv, h.mul, show A.cap B = A from Subtype.ext (inter_eq_left.mpr hle)]

private lemma mono (hle : A.val ⊆ B.val) :
    S.piece A ≤ S.piece B :=
  fun _ _ hv => ⟨hv.1,(S.P B).mem_fixed_obj.mpr (h.included hv hle)⟩

private lemma excluded (hv : v ∈ (S.piece A).obj U) (hd : Disjoint A.val B.val) :
    (S.P B).app U v = 0 := by
  have hs := h.split A B
  rw [show A.minus B = A from Subtype.ext (sdiff_eq_left.mpr hd)] at hs
  rw [← fixed hv, h.mul, add_eq_right.mp hs]
  rfl

private lemma project_val (B) (x : (S.film A).obj U) :
    ((S.project A B).app U x).val = (S.P B).app U x.val := by
  have hs : S.piece A ≤ (S.P B).comap (S.piece A) := by
    intro V u hu
    refine ⟨h.stable B V hu.1, (S.P A).mem_fixed_obj.mpr ?_⟩
    change (S.P A).app V ((S.P B).app V u) = (S.P B).app V u
    rw [h.comm, fixed hu]
  rw [project, dite_eq_left hs]
  rfl

public theorem sheet_gate (R : F.Hom F) (eq : R.comp (S.P A) = (S.P B).comp (S.P A)) (d e) :
    Sq ((S.piece A).incl.eval (wt d e)) ((S.piece A).incl.eval (wt d e))
      ((S.sheet A).gate B d e) (R.eval (wt d e)) := by
  refine Sq.of_apply (fun y => ?_)
  refine (h.project_val B y).trans ?_
  change (S.P B).app _ y.val = R.app _ y.val
  rw [← fixed y.property]
  exact congrArg (fun f => f.app _ y.val) eq.symm

public theorem sheet_valid [VoiceBuildAPI] (A) : (S.sheet A).Valid E K x z p p where
  duet := (h.linear A).valid_duet (by simp) (by simp) rfl rfl h.nonempty h.upper h.nonempty h.upper
    (fun _ hd _ he => h.good A hd he)
  idem B _ _ _ _ := by
    refine Hom.ext (fun y => Subtype.ext ?_)
    change ((S.project A B).app _ ((S.project A B).app _ y)).val = ((S.project A B).app _ y).val
    rw [h.project_val, h.project_val, h.idem]
  comm B C _ _ _ _ := by
    refine Hom.ext (fun y => Subtype.ext ?_)
    change ((S.project A B).app _ ((S.project A C).app _ y)).val =
      ((S.project A C).app _ ((S.project A B).app _ y)).val
    rw [h.project_val, h.project_val, h.project_val, h.project_val, h.comm]
  gate B := inter (S.project A B)

omit h in
private lemma inclusion_val {X Y : F.Cut} (le : X ≤ Y) (y : X.sub.obj U) :
    ((X.inclusion Y le).app U y).val = y.val := rfl

private lemma inc (le : S.piece A ≤ S.piece B) :
    (S.sheet A).Intertwines (S.sheet B) E x z p p
      (fun d e => ((S.piece A).inclusion _ le).eval (wt d e)) where
  duet := inter _
  gate C _ _ _ _ := by
    refine Sq.of_apply (fun y => Subtype.ext ?_)
    change (((S.piece A).inclusion _ le).app _ ((S.project A C).app _ y)).val =
      ((S.project B C).app _ (((S.piece A).inclusion _ le).app _ y)).val
    rw [inclusion_val,h.project_val,h.project_val,inclusion_val]

private lemma apart (A B) (le₁ : S.piece (A.cap B) ≤ S.piece A)
    (le₂ : S.piece (A.minus B) ≤ S.piece A) (U) :
    Disjoint (((S.piece _).inclusion _ le₁).app U).range
      (((S.piece _).inclusion _ le₂).app U).range := by
  rw [disjoint_iff]
  refine bot_unique (fun y hy => Cut.mem_bot.mpr (Subtype.ext ?_))
  have h₁ : y.val ∈ (S.piece (A.cap B)).obj U := by
    obtain ⟨b,rfl⟩ := Hom.mem_range.mp hy.1
    rw [inclusion_val]
    exact b.property
  have h₂ : y.val ∈ (S.piece (A.minus B)).obj U := by
    obtain ⟨b,rfl⟩ := Hom.mem_range.mp hy.2
    rw [inclusion_val]
    exact b.property
  exact (h.included h₁ (B := B) inter_subset_right).symm.trans (h.excluded h₂ disjoint_sdiff_left)

private lemma span (A B) (le₁ : S.piece (A.cap B) ≤ S.piece A)
    (le₂ : S.piece (A.minus B) ≤ S.piece A) (U) :
    (((S.piece _).inclusion _ le₁).app U).range ⊔
      (((S.piece _).inclusion _ le₂).app U).range = ⊤ := by
  apply top_unique
  intro y _
  rw [Cut.mem_sup]
  refine ⟨_,(((S.piece _).inclusion _ le₁).app U).range_mem ⟨_, h.mem _ y.property.1⟩,
    _,(((S.piece _).inclusion _ le₂).app U).range_mem ⟨_, h.mem _ y.property.1⟩,Subtype.ext ?_⟩
  exact (congrArg (fun f => f.app _ y.val) (h.split A B)).trans (fixed y.property)

public theorem valid [VoiceBuildAPI] : (S.mosaic p).Valid E K where
  act := h.sheet_valid
  one A B le _ _ _ _ :=
    Hom.ext (fun y => Subtype.ext ((h.project_val B y).trans (h.included y.property le)))
  zero A B hd _ _ _ _ :=
    Hom.ext (fun y => Subtype.ext ((h.project_val B y).trans (h.excluded y.property hd)))
  split A B := by
    refine ⟨_,_, h.inc (h.mono inter_subset_left), h.inc (h.mono sdiff_subset), ?_⟩
    intro d _ e _
    exact ⟨LexMod.Cut.inclusion_injective _ _ _ _,LexMod.Cut.inclusion_injective _ _ _ _,
      h.apart .., h.span ..⟩

public theorem score (A) :
    ((S.mosaic p).act A).toDuet.Score E K x z p p (S.film A)
      (fun _ _ => Obj.id _) where
  linear := h.linear A
  good := h.good A
  inter := inter (S.film A).id
  bij _ _ := bijective_id

end Good
end Stencil

/-! ## Comparison of pieces across a visit -/

section

variable {D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]
variable {F G H : AddFun C D} {L : AddFun D E}
variable {X Y : C.Obj} {X' Y' : D.Obj}
variable (P : F.Pairing G H) (Q : L.Pairing L L)
variable (l : G.Link X X') (r : H.Link Y Y')

private lemma rail_pair :
    ((Q.comp P).iso X Y).hom ∘ₒ (rail L (P.link l r)).iso.hom =
      (Q.link (rail L l) (rail L r)).iso.hom := by
  rw [rail_iso, L.mapIso_hom]
  change ((Q.iso _ _).hom ∘ₒ L.map (P.iso X Y).hom) ∘ₒ
    L.map ((P.iso X Y).trans (l.iso.tens r.iso)).symm.hom =
    ((rail L l).iso.hom ⊗ₕ (rail L r).iso.hom) ∘ₒ (Q.iso _ _).hom
  rw [Hom.assoc, ← L.map_comp, Iso.symm_trans, Iso.tens_symm,
    Iso.trans_hom, ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp, Iso.tens_hom,
    rail_iso, rail_iso, L.mapIso_hom, L.mapIso_hom]
  exact (Q.nat _ _).w

private lemma rail_pair_hom {X₂ : C.Obj} {X₂' : D.Obj} (k : G.Link X₂ X₂')
    {f f'} (hf : (rail L l).relHom (rail L k) f' f)
    {a} (h : Sq ((Q.comp P).iso X Y).hom ((Q.comp P).iso X₂ Y).hom a (f ⊗ₕ Obj.id _)) :
    (rail L (P.link l r)).relHom (rail L (P.link k r)) (f' ⊗ₕ Y'.id) a := by
  rw [AddFun.Link.relHom_iff_sq]
  refine Sq.of_bot ?_ h (Iso.injective _)
  rw [rail_pair, rail_pair]
  exact (Q.relHom hf (rail L r).rel_id).sq

end

private lemma equal_range {X Y Z : C.Obj} {f : X ⟶ₒ Z} {g : Y ⟶ₒ Z}
    (hf : Injective f) (hg : Injective g) (eq : f.range = g.range) :
    ∃ t : X ⟶ₒ Y, Bijective t ∧ f = g ∘ₒ t := by
  let e := f.subIso hf eq
  let d := g.subIso hg rfl
  refine ⟨_,(e.trans d.symm).bijective,?_⟩
  change g.range.incl ∘ₒ e.hom = (g.range.incl ∘ₒ d.hom) ∘ₒ d.symm.hom ∘ₒ e.hom
  rw [Hom.assoc, ← Hom.assoc d.hom, Iso.hom_symm_comp, Hom.id_comp]

private lemma into {D : Stage} {P : AddFun C D} [P.LExact] [P.RExact]
    {X Z : C.Obj} {X' Z' : D.Obj} {f : X ⟶ₒ Z} {g : X' ⟶ₒ Z'}
    (hf : Injective f) (hg : Injective g) {l : P.Link Z Z'} (eq : l.relCut f.range g.range) :
    ∃ t : P.obj X ⟶ₒ X', Bijective t ∧ Sq t l.iso.hom (P.map f) g := by
  obtain ⟨t,ht,h⟩ := equal_range (f := l.iso.hom ∘ₒ P.map f)
    (l.iso.injective.comp (P.map_injective hf)) hg
    (by rw [Hom.range_comp, ← P.cut_range]; exact eq)
  exact ⟨t,ht,⟨h⟩⟩

private lemma into_sq {D : Stage} {P : AddFun C D}
    {X Y Z W : C.Obj} {X' Y' Z' W' : D.Obj}
    {l : P.Link Z Z'} {k : P.Link W W'}
    {t t'} {f : X ⟶ₒ Z} {f' : X' ⟶ₒ Z'} {g : Y ⟶ₒ W} {g' : Y' ⟶ₒ W'}
    {a b a' b'}
    (left : Sq t l.iso.hom (P.map f) f') (right : Sq t' k.iso.hom (P.map g) g')
    (ha : Sq f g a b) (ha' : Sq f' g' a' b') (hb : l.relHom k b b') (inj : Injective g') :
    t' ∘ₒ P.map a = a' ∘ₒ t :=
  sq_eq inj ((ha.map P).horiz right.flip) (left.flip.horiz ha') hb.sq.w

@[expose] public def both {C : Stage} [C.Tensor] {X Y : ℚ → C.Obj}
    (v : Voice X) (w : Voice Y) :
    Duet (fun d e => X d ⊗ₒ Y e) where
  a e := v.push (Y e).tensRight
  b d := w.push (X d).tensLeft

variable {S T U : ArithSys} {V : Visit S T U} {m : Motion V.g}
variable {X Y : ℚ → S.A.G.Obj} {X' Y' : ℚ → T.A.G.Obj}
variable {Z : ℚ → ℚ → S.A.G.Obj}

/--
Compare two pieces, embedded in two boards. On the first board, we have
a gated vertical voice and a horizontal voice. On the second, we know
the horizontal voice corresponds; the vertical voice is *moved*.

Assume also that the pieces correspond on board ranges. Then the first
piece, with moved vertical voice, has a score: the second panel.
-/
public theorem replay (hm : V.Good E m)
    {v : GVoice X} {w : Voice Y} {v' : Voice X'} {w' : Voice Y'}
    (ppos : p ⊆ Ioi 0) (hv : v.Valid E S.k.G.toScalars x (Ioi 0))
    {u : GDuet Z} (hu : u.Valid E S.k.G.toScalars x z p p)
    {N : Panel T.A.G E} (lin : N.IsLinear T.k.G.toScalars)
    (good : ∀ d ∈ p, ∀ e ∈ p, N.Good (wt d e))
    {f : ∀ d e, Z d e ⟶ₒ X d ⊗ₒ Y e}
    (inter : u.toDuet.Intertwines (both v.toVoice w) E x z p p f)
    (gate : ∀ A, ∀ d ∈ p, ∀ e ∈ p, Sq (f d e) (f d e)
      (u.gate A d e) (v.gate A d ⊗ₕ (Y e).id))
    (inj : ∀ d ∈ p, ∀ e ∈ p, Injective (f d e))
    {f' : ∀ d e, N.eval (wt d e) ⟶ₒ X' d ⊗ₒ Y' e}
    (inter' : (N.duet x z).Intertwines (both v' w') E x z p p f')
    (inj' : ∀ d ∈ p, ∀ e ∈ p, Injective (f' d e))
    (l : ∀ d ∈ p, V.map.G.Link (X d) (X' d))
    (r : ∀ e ∈ p, V.ext.F.G.Link (Y e) (Y' e))
    (vert : ∀ {d d' s} (hd : d ∈ p) (hd' : d' ∈ p), s ∈ marks E (x.w (d'-d)) →
      (rail V.inc.F.G (l d hd)).relHom (rail V.inc.F.G (l d' hd'))
        (v'.op d d' s) ((m.run (Ioi 0) v).op d d' s))
    (horiz : ∀ {e e' s} (he : e ∈ p) (he' : e' ∈ p), s ∈ marks E (z.w (e'-e)) →
      (r e he).relHom (r e' he') (w.op e e' s) (w'.op e e' s))
    (ranges : ∀ {d e} (hd : d ∈ p) (he : e ∈ p),
      (V.pairing.link (l d hd) (r e he)).relCut (f d e).range (f' d e).range) :
    ∃ t, (m.first p u).toDuet.Score E U.k.G.toScalars x z p p (N.push V.inc.F.G) t := by
  have : V.g.LExact := inferInstanceAs ((V.inc.F.G.comp V.map.G).LExact)
  have : V.g.RExact := inferInstanceAs ((V.inc.F.G.comp V.map.G).RExact)
  have hi {d e} (hd : d ∈ p) (he : e ∈ p) := V.g.map_injective (inj d hd e he)
  let board d (hd : d ∈ p) e (he : e ∈ p) :=
    rail V.inc.F.G (V.pairing.link (l d hd) (r e he))
  have hr {d e} (hd : d ∈ p) (he : e ∈ p) :
      (board d hd e he).relCut (f' d e).range (V.g.map (f d e)).range := by
    rw [← V.g.cut_range]
    exact rail_cut _ (ranges hd he)
  choose! t bij sq using fun d e hd he => into (inj' d hd e he) (hi hd he) (hr hd he)
  refine ⟨t, lin.push V.inc.linear.G, fun hd he => (good _ hd _ he).push _,
    ⟨?_, ?_⟩, fun hd he => bij _ _ hd he⟩
  · intro e he d hd d' hd' s hs
    have hvy := hv.push (S.k.G.tensRight_linear (Y e))
    have hf := hm.valid.natural (hu.va he) hvy ppos
      (f := fun d => f d e) ⟨inter.a he,fun A d hd => gate A d hd e he⟩
    exact into_sq (sq _ _ hd he) (sq _ _ hd' he) ((inter'.a he).sq hd hd' hs)
      (hf.voice.sq hd hd' hs) (rail_pair_hom _ _ _ _ _ (vert hd hd' hs)
        ((hm.passenger hv _).voice.sq (ppos hd) (ppos hd') hs)) (hi hd' he)
  · intro d hd e he e' he' s hs
    exact into_sq (sq _ _ hd he) (sq _ _ hd he') ((inter'.b hd).sq he he' hs)
      (((inter.b hd).sq he he' hs).map V.g)
      (rail_hom _ (V.pairing.relHom (l d hd).rel_id (horiz he he' hs))) (hi hd he')

end OAI.NumberTheory.BSD.C07.Apply
