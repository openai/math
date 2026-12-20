module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Frame
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow

/-!
# Building word frames

All word columns admit a frame; we can even take it with endpoints
built up by `Grown` followed by column amplification.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet C11 Word

set_option linter.unusedSectionVars false

namespace Pr
variable {N G : Sheet} {Φ : N.Map G} {M : G.Ob}
    {C C' I : Type} [Fintype C] [Fintype C'] [Fintype I]

@[expose] def ends (p : Pr Φ M C) : Ends G.Cut := ⟨p.s.lo, p.s.hi⟩

variable [G.Tensor] {p : Pr Φ M C}

theorem Good.ends_move (h : p.Good) {f : G.Arr} (hf : f.src = p.s.obj) (i : f.Iso) :
    (p.move f).ends = p.ends :=
  Ends.ext (h.slice.lo_postObj_iso hf i) rfl

theorem ends_rename (e : C ≃ I) :
    (p.rename e).ends = p.ends.rename M e p.y.tgt := by
  unfold ends rename; dsimp only
  rw [Slice.lo_postHost, Slice.hi_postHost, (M.iso_rename ..).map_inv,
    (M.iso_rename ..).map_inv]; rfl

variable [G.Reg] [G.Biexact] [G.Rectangle] [N.Tensor] [Φ.Sym]

theorem Good.ends_mix (h : p.Good) {q : Pr Φ M C'} (k : q.Good) (e : C ⊕ C' ≃ I) :
    (p.mix q e).ends = p.ends.peel q.ends M e p.y.tgt q.y.tgt := by
  unfold ends Pr.mix; dsimp only
  rw [Slice.lo_postHost, Slice.hi_postHost, (M.iso_peel ..).map_inv,
    (M.iso_peel ..).map_inv, h.slice.lo_mul k.slice, Slice.hi_mul]
  rfl

theorem Good.ends_amp (h : p.Good) (z : Φ.Link) :
    (p.amp z).ends = p.ends.amp z.tgt := by
  unfold ends Pr.amp; dsimp only
  rw [h.slice.lo_mul z.tgt.valid_whole, Slice.hi_mul]
  simp [Ends.amp, Ends.map]

end Pr

open Diag
namespace Engine.Letter
variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
variable {E : Engine} (L : Letter E)

theorem make_one (R : ∀ I : Type, [Fintype I] → [Nonempty I] → L.P I → Prop)
    (unary : R Unit (L.s.rename (unaryCoord L.C)))
    (rename : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      {p} (_ : L.Frame p (L.W J).oneCol) (_ : R J p) (e : J ≃ I),
      R I ((p.rename (renameCoord e L.C)).move (L.X.wordRename e).inv))
    (mix : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      [Nonempty I] [Nonempty J] [Nonempty K]
      {p q} (_ : L.Frame p (L.W J).oneCol) (_ : L.Frame q (L.W K).oneCol)
      (_ : R J p) (_ : R K q) (e : J ⊕ K ≃ I),
      R I ((p.mix q (splitCoord e L.C)).move (L.X.wordSplit e).inv)) :
    ∀ (I : Type) [Fintype I] [Nonempty I], ∃ p, L.Frame p (L.W I).oneCol ∧ R I p := by
  apply GoodSplit.induction
  · intro I _ _
    let e := Equiv.ofUnique Unit I
    exact ⟨_, L.unary.rename_one e, rename L.unary unary e⟩
  · rintro I J K _ _ _ _ _ _ ⟨p,h,hp⟩ ⟨q,k,hq⟩ e -
    exact ⟨_, h.mix_one k e, mix h k hp hq e⟩

theorem exists_grown :
    ∀ (I : Type) [Fintype I] [Nonempty I], ∃ p, L.Frame p (L.W I).oneCol ∧
      Grown L.C E.S.M L.s.y L.s.ends I p.y p.ends := by
  apply make_one
  · rw [Pr.ends_rename]
    exact Grown.unary
  · intro I J _ _ _ _ p h g e
    have h' := h.rename e
    rw [h'.on.toGood.ends_move (h'.move_src (L.X.wordRename_on e).tgt)
      (L.X.wordRename_iso e).inv, Pr.ends_rename]
    exact Grown.reindex e g
  · intro I J K _ _ _ _ _ _ p q h k g g' e
    have t := h.mix k e
    rw [t.on.toGood.ends_move (t.move_src (L.X.wordSplit_on e).tgt)
      (L.X.wordSplit_iso e).inv, h.on.toGood.ends_mix k.on.toGood]
    exact Grown.split e g g'

variable {I : Type} [Fintype I] [Nonempty I]

theorem exists_frame_grown (A : (L.W I).Col) :
    ∃ p, L.Frame p A ∧
      ∃ z e, Grown L.C E.S.M L.s.y L.s.ends I z e ∧
        ∃ u : E.Φ.Link, u.tgt.rk = Nat.card A.I ∧ p.y = z * u ∧ p.ends = e.amp u.tgt := by
  obtain ⟨q,h,g⟩ := L.exists_grown I
  obtain ⟨u,f,hr,hf,i,t⟩ := h.amp A
  refine ⟨_,t,_,_,g,u,hr,rfl,?_⟩
  rw [(h.on.toGood.amp u).ends_move hf i, h.on.toGood.ends_amp]

def pick (A : (L.W I).Col) : L.P I :=
  (L.exists_frame_grown A).choose

theorem frame (A : (L.W I).Col) : L.Frame (L.pick A) A :=
  (L.exists_frame_grown A).choose_spec.1

end Engine.Letter
end OAI.NumberTheory.BSD.RADCOM.C10
