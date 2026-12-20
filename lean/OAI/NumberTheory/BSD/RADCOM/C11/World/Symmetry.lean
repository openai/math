module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackAmp
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Route

/-!
# Realization on words and their columns

Under reindex/split/group, the bundles are related by `Coh.Isom`
and packs by `Pack.Isom` along the corresponding arrow. For amplified
objects (re-part the column frame), the bundles are equal and packs
related by `Pack.Same`.

This file needs only realization validity (no agreement conditions).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Realize
open Sheet Diag Finset
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} {G : QGroup} {P : Type} {X : D.G.Ob}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

section AsWord
variable [W.Strict] [V.Strict] {F : W.Strong V} {L : Joint U V D} (r : Realize G F L P)

theorem ampObj_asWord (A : X.Col) (m) :
    r.ampObj A.asWord m = D.amp A (r.obj (m ())) := by
  rw [ampObj, r.wordObj_unary m ()]
  rfl

theorem ampPack_asWord (A : X.Col) (m) :
    r.ampPack A.asWord m = (r.pack (m ())).amp A := by
  rw [ampPack, r.wordPack_unary m ()]
  rfl

end AsWord

namespace Valid

section Bundle
variable [W.Strict] [V.Strict]
variable {F : W.Strong V} {L : Joint U V D} {r : Realize G F L P} (h : r.Valid X)
include h

theorem pack_base (m) : (r.pack m).base = X := (h.pack m).eta
theorem blank_base : r.blank.base = X := h.pack_base .blank
theorem H_base (p) : (r.H p).base = X := h.pack_base (.H p)

variable [D.Strict]
variable (m : I → WaveMode G ι P)

theorem form_word : D.Form (r.wordObj m) (X.word I) :=
  D.form_ten_univ (fun i => h.form (m i))

theorem wordPack_base : (r.wordPack m).base = X.word I := by
  rw [Pack.base, wordPack, Pack.tgt_ten]
  exact (D.form_ten_univ (fun i => h.pack (m i))).eta

theorem form_amp (A : (X.word I).Col) : D.Form (r.ampObj A m) A.total :=
  (h.form_word m).amp A

theorem ampObj_oneCol : r.ampObj (X.word I).oneCol m = r.wordObj m :=
  (h.form_word m).amp_oneCol

theorem ampObj_plus (A B : (X.word I).Col) :
    r.ampObj (A.plus B) m = r.ampObj A m ⊞ r.ampObj B m :=
  (h.form_word m).amp_plus A B

theorem horizontal_oneCol :
    r.horizontal (X.word I).oneCol m = D.D (r.wordObj m) :=
  congrArg D.D (h.ampObj_oneCol m)

theorem wordObj_rename (e : J ≃ I) :
    D.Isom (r.wordObj m) (r.wordObj (m ∘ e)) (X.wordRename e) :=
  D.isom_reTen (fun i => h.form (m i)) e

theorem ampObj_rename (e : J ≃ I) (A : (X.word J).Col) :
    r.ampObj (A.rename e) m = r.ampObj A (m ∘ e) :=
  (h.wordObj_rename m e).amp_repart A (X.wordRename_on e) (X.wordRename_iso e)

theorem wordObj_split (e : J ⊕ K ≃ I) :
    D.Isom (r.wordObj m)
      (r.wordObj (m ∘ e ∘ Sum.inl) * r.wordObj (m ∘ e ∘ Sum.inr))
      (X.wordSplit e) :=
  D.isom_splitTen (fun i => h.form (m i)) e

theorem ampObj_split (e : J ⊕ K ≃ I) (A : (X.word J).Col) (B : (X.word K).Col) :
    r.ampObj ((X.wordBox e).box A B) m =
      r.ampObj A (m ∘ e ∘ Sum.inl) * r.ampObj B (m ∘ e ∘ Sum.inr) :=
  ((h.wordObj_split m e).amp_repart (A.tensor B) (X.wordSplit_on e) (X.wordSplit_iso e)).trans
    ((h.form_word _).amp_tensor (h.form_word _) A B)

theorem wordObj_group (e : J × K ≃ I) :
    D.Isom (r.wordObj m)
      (univ.ten fun j => r.wordObj (fun k => m (e (j,k))))
      (X.wordGroup e) :=
  D.isom_groupTen (fun i => h.form (m i)) e

theorem ampObj_flatten (e : J × K ≃ I) (A : ((X.word K).word J).Col) :
    r.ampObj (A.flatten e) m =
      D.amp A (univ.ten fun j => r.wordObj (fun k => m (e (j,k)))) :=
  (h.wordObj_group m e).amp_repart A (X.wordGroup_on e) (X.wordGroup_iso e)

theorem wordObj_append (e : J ⊕ Unit ≃ I) :
    D.Isom (r.wordObj m)
      (r.wordObj (m ∘ e ∘ Sum.inl) * r.obj (m (e (.inr ()))))
      (X.wordSplit e) := by
  simpa only [r.wordObj_unary (m ∘ e ∘ Sum.inr) ()] using! h.wordObj_split m e

theorem wordObj_pair (e : Unit ⊕ Unit ≃ I) :
    D.Isom (r.wordObj m)
      (r.obj (m (e (.inl ()))) * r.obj (m (e (.inr ()))))
      (X.wordSplit e) := by
  simpa only [r.wordObj_unary (m ∘ e ∘ Sum.inl) ()] using! h.wordObj_append m e

end Bundle

section Pack

variable [Pack.Theory.{u}] [FreeUl U]
variable [W.Here] [V.Here]
variable [D.Here]
variable {F : W.Strong V} {L : Joint U V D} {r : Realize G F L P} (h : r.Valid X)
include h

theorem wordPack_blank (I : Type) [Fintype I] :
    (r.wordPack (fun _ : I => .blank)).NL :=
  Pack.NL.ten_univ fun _ => h.blank

theorem ampPack_blank (A : (X.word I).Col) :
    (r.ampPack A (fun _ => .blank)).NL :=
  (h.wordPack_blank I).amp A (h.wordPack_base _)

theorem ampPack_tgt (A : (X.word I).Col) {m} (hm : ∀ i, WaveCfg.IsH (m i)) :
    (r.ampPack A m).tgt = r.ampObj A m := by
  rw [ampPack, Pack.tgt_amp _ A (h.wordPack_base m), r.wordPack_tgt hm]
  rfl

variable (m : I → WaveMode G ι P)

theorem ampPack_base (A : (X.word I).Col) : (r.ampPack A m).base = A.total :=
  Pack.base_amp _ A (h.wordPack_base m)

theorem ampPack_oneCol : (r.ampPack (X.word I).oneCol m).Same (r.wordPack m) :=
  Pack.amp_oneCol (h.wordPack_base m)

theorem ampPack_plus (A B : (X.word I).Col) :
    (r.ampPack (A.plus B) m).Same (r.ampPack A m + r.ampPack B m) :=
  Pack.amp_plus A B (h.wordPack_base m)

theorem wordPack_rename (e : J ≃ I) :
    (r.wordPack m).Isom (r.wordPack (m ∘ e)) (X.wordRename e) :=
  Pack.Isom.reTen (fun i => h.pack_base (m i)) e

theorem ampPack_rename (e : J ≃ I) (A : (X.word J).Col) :
    (r.ampPack (A.rename e) m).Same (r.ampPack A (m ∘ e)) :=
  (h.wordPack_rename m e).amp_repart A (X.wordRename_on e) (X.wordRename_iso e)

theorem wordPack_split (e : J ⊕ K ≃ I) :
    (r.wordPack m).Isom
      (r.wordPack (m ∘ e ∘ Sum.inl) * r.wordPack (m ∘ e ∘ Sum.inr))
      (X.wordSplit e) :=
  Pack.Isom.splitTen (fun i => h.pack_base (m i)) e

theorem ampPack_split (e : J ⊕ K ≃ I) (A : (X.word J).Col) (B : (X.word K).Col) :
    (r.ampPack ((X.wordBox e).box A B) m).Same
      (r.ampPack A (m ∘ e ∘ Sum.inl) * r.ampPack B (m ∘ e ∘ Sum.inr)) :=
  ((h.wordPack_split m e).amp_repart (A.tensor B) (X.wordSplit_on e) (X.wordSplit_iso e)).trans
    (Pack.amp_tensor (h.wordPack_base _) (h.wordPack_base _) A B)

theorem wordPack_group (e : J × K ≃ I) :
    (r.wordPack m).Isom
      (univ.ten fun j => r.wordPack (fun k => m (e (j,k))))
      (X.wordGroup e) :=
  Pack.Isom.groupTen (fun i => h.pack_base (m i)) e

theorem ampPack_flatten (e : J × K ≃ I) (A : ((X.word K).word J).Col) :
    (r.ampPack (A.flatten e) m).Same
      (Pack.amp A (univ.ten fun j => r.wordPack (fun k => m (e (j,k))))) :=
  (h.wordPack_group m e).amp_repart A (X.wordGroup_on e) (X.wordGroup_iso e)

theorem wordPack_append (e : J ⊕ Unit ≃ I) :
    (r.wordPack m).Isom
      (r.wordPack (m ∘ e ∘ Sum.inl) * r.pack (m (e (.inr ()))))
      (X.wordSplit e) := by
  simpa only [r.wordPack_unary (m ∘ e ∘ Sum.inr) ()] using! h.wordPack_split m e

theorem wordPack_pair (e : Unit ⊕ Unit ≃ I) :
    (r.wordPack m).Isom
      (r.pack (m (e (.inl ()))) * r.pack (m (e (.inr ()))))
      (X.wordSplit e) := by
  simpa only [r.wordPack_unary (m ∘ e ∘ Sum.inl) ()] using! h.wordPack_append m e

end Pack
end Valid
end OAI.NumberTheory.BSD.RADCOM.Realize
