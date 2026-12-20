module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Seated
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Unzip
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry

/-!
# Splitting the slots of a realization
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Diag C10
open scoped Quaternion
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
    {W V D : Coh} {G : QGroup} {M : D.G.Ob}
    {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J]

section

variable [W.Strict] [V.Strict] [D.Strict]
    {F : W.Strong V} {L : Joint U V D} {r : Realize G F L ℍ}

namespace Realize.Valid
variable (h : r.Valid M)
include h

theorem letterForm (c : C → Cfg G ι) (Y : Pack F L) :
    D.Form (r.letterObj c Y) (M.letter C Y.base) :=
  (h.form_word c).mul ⟨Y.bundle,rfl⟩

theorem letterRename (c : J → Cfg G ι) (e : C ≃ J) (Y : Pack F L) :
    D.Isom (r.letterObj c Y) (r.letterObj (c ∘ e) Y) (M.rename e Y.base) :=
  (h.wordObj_rename c e).mul (D.isom_id Y.bundle)

theorem letterPeel (c : J → Cfg G ι) (e : C ⊕ C' ≃ J) (Y Z : Pack F L) :
    D.Isom (r.letterObj c (Y * Z))
      (r.letterObj (c ∘ e ∘ Sum.inl) Y * r.letterObj (c ∘ e ∘ Sum.inr) Z)
      (M.peel e Y.base Z.base) := by
  have y : D.Form Y.tgt Y.base := ⟨Y.bundle,rfl⟩
  have z : D.Form Z.tgt Z.base := ⟨Z.bundle,rfl⟩
  exact ((h.form_word (c ∘ e ∘ Sum.inl)).isom_interchange
    (h.form_word (c ∘ e ∘ Sum.inr)) y z).comp
      ((h.wordObj_split c e).mul (y.mul z).isom_id)

theorem letterCoeff (c : C → Cfg G ι) {Y Z : Pack F L} {f : D.G.Arr}
    (hf : D.Integral Y.tgt Z.tgt f) :
    D.Integral (r.letterObj c Y) (r.letterObj c Z) (M.withCoeff C f) :=
  (h.form_word c).isom_id.toIntegral.mul hf

theorem letterPack_base (c : C → Cfg G ι) (Y : Pack F L) :
    (r.letterPack c Y).base = M.letter C Y.base :=
  (Coh.Form.mul (show D.Form (r.wordPack c).tgt (M.word C) from
    ⟨(r.wordPack c).bundle,h.wordPack_base c⟩)
      (show D.Form Y.tgt Y.base from ⟨Y.bundle,rfl⟩)).eta

end Realize.Valid
end

variable [W.Here] [V.Here] [D.Here] [Pack.Theory.{u}] [FreeUl U]
    {F : W.Strong V} {L : Joint U V D} {r : Realize G F L ℍ}

private theorem pack_interchange (P Q R S : Pack F L) :
    ((P*Q)*(R*S)).Isom ((P*R)*(Q*S)) (P.base.interchange Q.base R.base S.base) := by
  unfold Ob.interchange
  simpa only [mul_assoc] using
    ((Pack.Isom.id P).mul (Pack.Isom.swap Q R)).mul (Pack.Isom.id S)

namespace Realize.Valid
variable (h : r.Valid M)
include h

theorem letterPackRename (c : J → Cfg G ι) (e : C ≃ J) (Y : Pack F L) :
    (r.letterPack c Y).Isom (r.letterPack (c ∘ e) Y) (M.rename e Y.base) :=
  (h.wordPack_rename c e).mul (Pack.Isom.id Y)

theorem letterPackPeel (c : J → Cfg G ι) (e : C ⊕ C' ≃ J) (Y Z : Pack F L) :
    (r.letterPack c (Y * Z)).Isom
      (r.letterPack (c ∘ e ∘ Sum.inl) Y * r.letterPack (c ∘ e ∘ Sum.inr) Z)
      (M.peel e Y.base Z.base) := by
  have i := pack_interchange (r.wordPack (c ∘ e ∘ Sum.inl))
    (r.wordPack (c ∘ e ∘ Sum.inr)) Y Z
  rw [h.wordPack_base, h.wordPack_base] at i
  have k := Pack.Isom.id (Y * Z)
  rw [Pack.base_mul] at k
  exact i.comp ((h.wordPack_split c e).mul k)

theorem letterPackCoeff (c : C → Cfg G ι) {Y Z : Pack F L} {f : D.G.Arr}
    (hf : Y.Graph Z f) :
    (r.letterPack c Y).Graph (r.letterPack c Z) (M.withCoeff C f) := by
  have e := Pack.Graph.id (r.wordPack c)
  rw [h.wordPack_base] at e
  exact e.mul hf

end Realize.Valid
end OAI.NumberTheory.BSD.RADCOM
