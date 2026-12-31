module

public import OAI.NumberTheory.Langlands.BUP.SendD
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Assembly ignores ultrafilter-small discrepancies -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory Limits Filter DG

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {C : I → DGCat.{0}} {D : J → DGCat.{0}}
variable [∀ i, Stable (C i)] [∀ j, Stable (D j)]
variable (K : BUP U C) (L : BUP V D)
variable {X Y : DGCat.{0}}

variable {K L} {S : Shape}

namespace Valid

variable (v : K.Valid) (t : K.Thin)
include v t

theorem iso_of_eventual {x y : K.pre.Obj} (u : x ⟶ y)
    (h : ∀ᶠ i in U.f, IsIso ((K.eval i).h.map u)) :
    IsIso (K.q.h.map u) := by
  let := v.pre_stable
  obtain ⟨z,_,b⟩ := K.pre.triCat.cone u
  apply (K.q.exact b).iso₁_iff.mpr
  exact v.verdier.isZero_iff.mpr (t z (h.mono fun i => ((K.eval i).exact b).iso₁_iff.mp))

theorem iso_diag_of_eventual {x y : Diag S K.pre} (u : x ⟶ y)
    (h : ∀ᶠ i in U.f, IsIso ((K.look i).h.map u)) :
    IsIso ((K.q.post S).h.map u) := by
  let := v.pre_stable
  obtain ⟨z,_,b⟩ := (S ⤇ K.pre).triCat.cone u
  apply ((K.q.post S).exact b).iso₁_iff.mpr
  apply isZeroDiag
  intro s
  apply (v.verdier.isZero_iff (X := z.ob s)).mpr
  apply t
  refine h.mono fun i a => ?_
  have b' := ((K.look i).exact b).iso₁_iff.mp a
  exact (vert _ s).exact.isZero b'


theorem diag_of_eventual {x y : Diag S K.pre}
    (h : ∀ᶠ i in U.f, Nonempty ((K.look i).obj x ≅ (K.look i).obj y)) :
    Nonempty (K.q.comp x ≅ K.q.comp y) := by
  classical
  let a i : (K.look i).obj x ⟶ (K.look i).obj y :=
    if e : Nonempty (_ ≅ _) then e.some.hom else 0
  obtain ⟨u,hu⟩ := K.hom_exists a
  have := v.iso_diag_of_eventual t u (h.mono fun i e => by rw [hu]; unfold a; rw [dite_eq_left e]; infer_instance)
  exact ⟨asIso ((K.q.post S).h.map u)⟩

theorem promote_of_eventual {f g : X ⟶ K.pre}
    (h : ∀ᶠ i in U.f, f ≫ K.small i = g ≫ K.small i) :
    f ≫ K.promote = g ≫ K.promote := by
  induction f using DMap.ind
  induction g using DMap.ind
  simp only [small,Strict.arr, ← DMap.mk_comp,Strict.enh_comp,DMap.mk_eq] at h
  rw [promote, ← DMap.mk_comp, ← DMap.mk_comp, DMap.mk_eq]
  exact v.diag_of_eventual t h

theorem promoteD_of_eventual {f g : X ⟶ (S ⤇ K.pre)}
    (h : ∀ᶠ i in U.f, f ≫ (K.small i).diag S = g ≫ (K.small i).diag S) :
    f ≫ K.promote.diag S = g ≫ K.promote.diag S := by
  induction f using DMap.ind
  induction g using DMap.ind
  simp only [after_diag_small,DMap.mk_eq] at h

  rw [promote,DMap.diag_mk,← DMap.mk_comp,← DMap.mk_comp,DMap.mk_eq]
  apply uncurry_reflect_iso
  simp only [DGCat.Obj.uncurry_post_comp]
  exact v.diag_of_eventual t (h.mono fun i => K.uncurry_proj_iso i)

end Valid

theorem Exec.eventually {f g : ∀ i, X ⟶ C i} {F G}
    (a : K.Exec f F) (b : K.Exec g G) (v : K.Valid) (t : K.Thin)
    (h : ∀ᶠ i in U.f, f i = g i) : F = G := by
  obtain ⟨_,x,rfl⟩ := a
  obtain ⟨_,y,rfl⟩ := b
  exact v.promote_of_eventual t (by simpa only [x,y])

theorem ExecD.eventually {f g : ∀ i, X ⟶ (S ⤇ C i)} {F G}
    (a : K.ExecD S f F) (b : K.ExecD S g G) (v : K.Valid) (t : K.Thin)
    (h : ∀ᶠ i in U.f, f i = g i) : F = G := by
  obtain ⟨_,x,rfl⟩ := a
  obtain ⟨_,y,rfl⟩ := b
  exact v.promoteD_of_eventual t (by simpa only [x,y])

theorem Via.of_eventually {p : J → I} {f g : ∀ j, C (p j) ⟶ D j} {F G}
    (a : K.Via L p f F) (b : K.Via L p g G)
    (v : K.Valid) (w : L.Valid) (t : L.Thin)
    (h : ∀ᶠ j in V.f, f j = g j) : F = G :=
  v.promote_cancel (a.eventually b w t (h.mono (fun _ => congrArg _)))

theorem ViaD.of_eventually {p : J → I} {f g : ∀ j, C (p j) ⟶ (S ⤇ D j)} {F G}
    (a : K.ViaD L S p f F) (b : K.ViaD L S p g G)
    (v : K.Valid) (w : L.Valid) (t : L.Thin)
    (h : ∀ᶠ j in V.f, f j = g j) : F = G :=
  v.promote_cancel (a.eventually b w t (h.mono (fun _ => congrArg _)))

end OAI.NumberTheory.Langlands.BUP
