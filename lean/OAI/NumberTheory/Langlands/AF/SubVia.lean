module

public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.AF.AbelCarries
public import Mathlib.Data.Finset.Lattice.Fold
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Subobject operation with transported target

Companion of `AF.Carries`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] (F : AF C D) {X Y : C} {X' Y' : D} (i : IsoA (F X) X')

/-- Transport `F.sub` along a specified comparison isomorphism. -/
def subVia (S : Sb X) : Sb X' :=
  i.hom.push (F.sub S)

lemma subVia_eq_pull (S : Sb X) : F.subVia i S = i.inv.pull (F.sub S) :=
  i.push_eq_pull _

lemma subVia_mono : Monotone (F.subVia i) := i.sub.monotone.comp F.sub_mono

@[simp] lemma subVia_refl (S : Sb X) : F.subVia (.refl _) S = F.sub S :=
  Mor.aid_push _

@[simp] lemma subVia_bot : F.subVia i ⊥ = ⊥ :=
  (congrArg i.sub F.sub_bot).trans (i.sub.map_bot)

@[simp] lemma subVia_top : F.subVia i ⊤ = ⊤ :=
  (congrArg i.sub F.sub_top).trans (i.sub.map_top)

variable {F}

lemma Faithful.subVia_le_iff (h : F.Faithful) {S T : Sb X} :
    F.subVia i S ≤ F.subVia i T ↔ S ≤ T :=
  i.sub.le_iff_le.trans h.sub_le_sub

lemma Exact.subVia_inf (h : F.Exact) (S T : Sb X) :
    F.subVia i (S ⊓ T) = F.subVia i S ⊓ F.subVia i T :=
  (congrArg i.sub (h.sub_inf ..)).trans (i.sub.map_inf ..)

lemma Exact.subVia_sup (h : F.Exact) (S T : Sb X) :
    F.subVia i (S ⊔ T) = F.subVia i S ⊔ F.subVia i T :=
  (congrArg i.sub (h.sub_sup ..)).trans (i.sub.map_sup ..)

namespace Carries

variable {i} {j : IsoA (F Y) Y'} {f : Mor X Y} {f' : Mor X' Y'}

lemma subVia_push (hf : F.Carries i j f f') (h : F.Exact) (S : Sb X) :
    F.subVia j (f.push S) = f'.push (F.subVia i S) := by
  rw [subVia, h.sub_push, ← Mor.seq_push, hf.comm, Mor.seq_push]
  rfl

lemma subVia_pull (hf : F.Carries i j f f') (h : F.Exact) (T : Sb Y) :
    F.subVia i (f.pull T) = f'.pull (F.subVia j T) := by
  rw [subVia_eq_pull, h.sub_pull, ← Mor.seq_pull, ← hf.inv_comm, Mor.seq_pull,
    subVia_eq_pull]

lemma subVia_range (hf : F.Carries i j f f') (h : F.Exact) :
    F.subVia j f.range = f'.range := by simpa using hf.subVia_push h ⊤

lemma subVia_ker (hf : F.Carries i j f f') (h : F.Exact) :
    F.subVia i f.ker = f'.ker := by simpa using hf.subVia_pull h ⊥

end Carries

namespace Exact

variable {i}

lemma carries_incl (h : F.Exact) {S : Sb X} {T : Sb X'} (hST : F.subVia i S = T) :
    ∃ j, F.Carries j i S.incl T.incl := by
  have hm := (h.map_monic S.incl_monic).seq i.hom_monic
  have hr : (F.map S.incl ≫ₐ i.hom).range = T.incl.range := by
    rw [Mor.range_seq, T.range_incl]
    exact hST
  exact ⟨hm.iso T.incl_monic hr, (hm.iso_hom ..).symm⟩

lemma carries_proj (h : F.Exact) {S : Sb X} {T : Sb X'} (hST : F.subVia i S = T) :
    ∃ j, F.Carries i j S.proj T.proj := by
  have h₁ := h.map_epic S.proj_epic
  have h₂ := i.hom_epic.seq T.proj_epic
  have hk : (F.map S.proj).ker = (i.hom ≫ₐ T.proj).ker := by
    rw [← h.sub_eq_ker_proj, Mor.ker_seq, T.ker_proj, ← hST,
      subVia, i.hom_monic.pull_push]
  exact ⟨h₁.iso h₂ hk, h₁.iso_hom ..⟩

end Exact
end OAI.NumberTheory.Langlands.AF

/-!
## More naturality rules with specified isomorphisms
-/

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D}
  {X Y Z : C} {X' Y' Z' : D}
  {i : IsoA (F X) X'} {j : IsoA (F Y) Y'} {k : IsoA (F Z) Z'}
  {f : Mor X Z} {f' : Mor X' Z'} {g : Mor Y Z} {g' : Mor Y' Z'}

lemma Carries.isIso_iff (hf : F.Carries i k f f') (h : F.Faithful) : f'.IsIso ↔ f.IsIso := by
  constructor
  · intro h'
    apply h.of_map_isIso
    rw [(k.seq_hom_eq_iff).mp hf.comm]
    exact (i.hom_isIso.seq h').seq k.inv_isIso
  · intro h'
    rw [hf.eq]
    exact i.inv_isIso.seq ((F.map_isIso h').seq k.hom_isIso)

omit [Abel C] [Abel D] in
lemma Carries.bip_desc (hf : F.Carries i k f f') (hg : F.Carries j k g g') :
    F.Carries ((F.bipIso X Y).trans (bip.iso i j)) k (bip.desc f g) (bip.desc f' g') := by
  change _ = ((F.bipIso X Y).hom ≫ₐ bip.map i.hom j.hom) ≫ₐ _
  rw [Mor.seq_assoc]
  symm
  rw [IsoA.hom_seq_eq_iff, ← Mor.seq_assoc, F.bipIso_desc]
  apply bip.ext_out
  · rw [bip.inl_map_seq, bip.inl_desc_seq, bip.inl_desc, hf.comm]
  · rw [bip.inr_map_seq, bip.inr_desc_seq, bip.inr_desc, hg.comm]

lemma Faithful.subVia_injective (h : F.Faithful) (i : IsoA (F X) X') :
    Function.Injective (F.subVia i) :=
  fun _ _ eq => le_antisymm ((h.subVia_le_iff i).mp eq.le) ((h.subVia_le_iff i).mp eq.ge)

lemma Exact.subVia_finset_inf (h : F.Exact) (i : IsoA (F X) X') {ι : Type*}
    (s : Finset ι) (f : ι → Sb X) :
    F.subVia i (s.inf f) = s.inf (F.subVia i ∘ f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact F.subVia_top i
  | insert a s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, h.subVia_inf, ih]
    rfl

end OAI.NumberTheory.Langlands.AF
