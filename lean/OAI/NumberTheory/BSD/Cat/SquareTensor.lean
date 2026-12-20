module
public import OAI.NumberTheory.BSD.Cat.LinkCoherence
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Monoidal squares
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj

variable {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]
variable {F G : AddFun C D} [F.Monoidal] [G.Monoidal]
variable {K : AddFun D E} [K.Monoidal]
variable {X Y : C.Obj} {x y : D.Obj} {a b : E.Obj}

theorem unit_comp (K : AddFun D E) [K.Monoidal] (F : AddFun C D) [F.Monoidal] :
    K.unitLink.comp F.unitLink = (K.comp F).unitLink := rfl

theorem unit_id (C : Stage) [C.Tensor] :
    (id C).unitLink = .id _ := rfl

theorem Link.tens_comp (k : K.Link x a) (k' : K.Link y b) (l : F.Link X x) (m : F.Link Y y) :
    (k.tens k').comp (l.tens m) = (k.comp l).tens (k'.comp m) := by
  apply Link.ext
  apply Iso.ext_hom
  change ((k.iso.hom ⊗ₕ k'.iso.hom) ∘ₒ (K.tensIso x y).hom) ∘ₒ
      K.map ((l.iso.hom ⊗ₕ m.iso.hom) ∘ₒ (F.tensIso X Y).hom) =
    ((k.iso.hom ∘ₒ K.map l.iso.hom) ⊗ₕ (k'.iso.hom ∘ₒ K.map m.iso.hom)) ∘ₒ
      (K.tensIso _ _).hom ∘ₒ K.map (F.tensIso X Y).hom
  rw [Hom.assoc,K.map_comp,K.tensIso_nat_assoc,Hom.tens_comp_tens_assoc]

theorem Link.tens_id (X Y : C.Obj) :
    (Link.id X).tens (.id Y) = .id _ :=
  Link.ext (Iso.ext_hom (id_tens_id X Y))

theorem unit_pull_iff (e : G.NatIso F) :
    F.unitLink.pull e = G.unitLink ↔
      Sq (e.app C.unit).hom D.unit.id G.unitIso.hom F.unitIso.hom :=
  ⟨fun h => ⟨congrArg (fun l => l.iso.hom) h.symm⟩,
   fun h => Link.ext (Iso.ext_hom h.w.symm)⟩

theorem Link.tens_pull_iff (l : F.Link X x) (m : F.Link Y y) (e : G.NatIso F) :
    (l.tens m).pull e = (l.pull e).tens (m.pull e) ↔
      Sq (e.app (X ⊗ₒ Y)).hom ((e.app X).hom ⊗ₕ (e.app Y).hom)
        (G.tensIso X Y).hom (F.tensIso X Y).hom := by
  have h {p q : G.Link (X ⊗ₒ Y) (x ⊗ₒ y)} :
      p = q ↔ p.iso.hom = q.iso.hom :=
    ⟨fun h => h ▸ rfl,fun h => Link.ext (Iso.ext_hom h)⟩
  rw [h]
  change l.iso.hom ⊗ₕ m.iso.hom ∘ₒ (F.tensIso X Y).hom ∘ₒ (e.app _).hom =
    (l.iso.hom ∘ₒ (e.app X).hom) ⊗ₕ (m.iso.hom ∘ₒ (e.app Y).hom) ∘ₒ
      (G.tensIso X Y).hom ↔ _
  rw [Hom.tens_comp,Hom.assoc,
    Hom.cancel_left (show Function.Injective (l.iso.hom ⊗ₕ m.iso.hom) from
      (l.iso.tens m.iso).injective)]
  exact ⟨fun h => ⟨h.symm⟩,fun h => h.w.symm⟩

theorem unit_pull {e : G.NatIso F} (he : e.IsMonoidal) :
    F.unitLink.pull e = G.unitLink := (unit_pull_iff e).mpr he.unit

theorem Link.tens_pull (l : F.Link X x) (m : F.Link Y y)
    {e : G.NatIso F} (he : e.IsMonoidal) :
    (l.tens m).pull e = (l.pull e).tens (m.pull e) :=
  (l.tens_pull_iff m e).mpr (he.tens X Y)

namespace Square

variable {A B : Stage} [A.Tensor] [B.Tensor]
variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable [L.Monoidal] [R.Monoidal] [T.Monoidal] [S.Monoidal]
variable (σ : Square L R T S)

/-- Abbreviation accepting monoidal instances for each side (as opposed to
 `σ.toNatIso.IsMonoidal` which performs instance inference for the composites).
 Thus `σ.IsMonoidal` uses the composite monoidal structure even if some of the
 functors are identities or definally equal to other monoidal functors. -/
abbrev IsMonoidal : Prop := σ.toNatIso.IsMonoidal

theorem compat_unit_iff :
    σ.Compat L.unitLink R.unitLink T.unitLink S.unitLink ↔
      Sq (σ.app A.unit).hom D.unit.id (R.comp T).unitIso.hom (S.comp L).unitIso.hom :=
  eq_comm.trans (unit_pull_iff σ.toNatIso)

theorem compat_unit (h : σ.IsMonoidal) :
    σ.Compat L.unitLink R.unitLink T.unitLink S.unitLink :=
  σ.compat_unit_iff.mpr h.unit

variable {σ}
variable {a a' : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}
variable {l : L.Link a c} {r : R.Link b d} {t : T.Link a b} {s : S.Link c d}
variable {l' : L.Link a' c'} {r' : R.Link b' d'} {t' : T.Link a' b'} {s' : S.Link c' d'}

theorem Compat.tens_iff (h : σ.Compat l r t s) (h' : σ.Compat l' r' t' s') :
    σ.Compat (l.tens l') (r.tens r') (t.tens t') (s.tens s') ↔
      Sq (σ.app (a ⊗ₒ a')).hom ((σ.app a).hom ⊗ₕ (σ.app a').hom)
        ((R.comp T).tensIso a a').hom ((S.comp L).tensIso a a').hom := by
  unfold Compat
  rw [Link.tens_comp, Link.tens_comp, h.eq, h'.eq, eq_comm, Link.tens_pull_iff]

theorem Compat.tens (h : σ.Compat l r t s) (h' : σ.Compat l' r' t' s') (he : σ.IsMonoidal) :
    σ.Compat (l.tens l') (r.tens r') (t.tens t') (s.tens s') :=
  (h.tens_iff h').mpr (he.tens a a')

variable (σ)

theorem tens_bottom
    (he : σ.IsMonoidal) :
    (σ.bottom l r t).tens (σ.bottom l' r' t') =
      σ.bottom (l.tens l') (r.tens r') (t.tens t') :=
  ((σ.compat_bottom ..).tens (σ.compat_bottom ..) he).bottom_unique (σ.compat_bottom ..)

theorem tens_right (he : σ.IsMonoidal) :
    (σ.right l t s).tens (σ.right l' t' s') =
      σ.right (l.tens l') (t.tens t') (s.tens s') :=
  ((σ.compat_right ..).tens (σ.compat_right ..) he).right_unique (σ.compat_right ..)

variable {σ}

theorem IsMonoidal.symm (h : σ.IsMonoidal) : σ.symm.IsMonoidal :=
  TCompatible.symm h

theorem isMonoidal_refl (L : AddFun A C) [L.Monoidal] :
    (refl L).IsMonoidal := by
  unfold IsMonoidal NatIso.IsMonoidal
  rw [comp_idMonoidal,id_compMonoidal]
  exact TCompatible.refl L

variable {P : Stage} [P.Tensor]

theorem IsMonoidal.horiz (h : σ.IsMonoidal)
    {R' : AddFun E P} {T' : AddFun B E} {S' : AddFun D P}
    [R'.Monoidal] [T'.Monoidal] [S'.Monoidal]
    {τ : Square R R' T' S'} (k : τ.IsMonoidal) :
    (σ.horiz τ).IsMonoidal := by
  have ht := k.pre T (fun _ _ f => τ.toNatIso.sq f)
  have hs := h.post S'
  rw [compMonoidal_assoc R' T' T,compMonoidal_assoc S' R T] at ht
  rw [← compMonoidal_assoc S' S L] at hs
  exact TCompatible.trans (F := R'.comp (T'.comp T)) (G := S'.comp (R.comp T))
    (H := (S'.comp S).comp L) ht hs

theorem IsMonoidal.vert (h : σ.IsMonoidal)
    {L' : AddFun C E} {R' : AddFun D P} {S' : AddFun E P}
    [L'.Monoidal] [R'.Monoidal] [S'.Monoidal]
    {τ : Square L' R' S S'} (k : τ.IsMonoidal) :
    (σ.vert τ).IsMonoidal := by
  have hs := h.post R'
  have ht := k.pre L (fun _ _ f => τ.toNatIso.sq f)
  rw [← compMonoidal_assoc R' R T,← compMonoidal_assoc R' S L] at hs
  rw [compMonoidal_assoc S' L' L] at ht
  exact TCompatible.trans (F := (R'.comp R).comp T) (G := (R'.comp S).comp L)
    (H := S'.comp (L'.comp L)) hs ht

end Square
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
