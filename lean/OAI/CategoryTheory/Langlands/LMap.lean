module

public import OAI.NumberTheory.Langlands.LForm.LLattice
public import OAI.NumberTheory.Langlands.AFExact

/-!
# Functors on forms
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open LForm bip

universe u

variable [GenericSeed.{u}] {C D : Ac.{u}}
variable [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [Abel D] [TauDepth D] [Measured D] [LengthComplete D]

/-- An exact functor with operation on local forms preserving
integrals, restrictions and projections. -/
structure LMap (F : AF (FG C) (FG D)) where
  exact : F.Exact
  obj {X : FG C} : LForm X → LForm (F X)
  integral {X Y : FG C} {L : LForm X} {M : LForm Y} {f} :
    L.Integral M f → (obj L).Integral (obj M) (F.map f)
  res {X Y : FG C} {L : LForm X} {M : LForm Y} {i : Mor X Y} :
    i.Monic → Res L M i → Res (obj L) (obj M) (F.map i)
  proj {X Y : FG C} {L : LForm X} {M : LForm Y} {p : Mor X Y} :
    p.Epic → Proj L M p → Proj (obj L) (obj M) (F.map p)

namespace LMap

variable {F : AF (FG C) (FG D)} (h : LMap F) {X Y : FG C}

theorem mono : Monotone (h.obj (X := X)) := by
  intro L M k
  rw [le_iff] at k ⊢
  rw [← F.map_aid]
  exact h.integral k

theorem inf (L M : LForm X) : h.obj (L ⊓ M) = h.obj L ⊓ h.obj M := by
  refine le_antisymm (le_inf (h.mono inf_le_left) (h.mono inf_le_right)) ?_
  rw [le_iff, h.res (short_diag X).monic (inf_res L M), Mor.aid_seq]
  rw [lift, Mor.aid_seq, Mor.aid_seq, AF.map_add]
  exact ((h.integral (L.integral_inl M)).mono inf_le_left le_rfl).add
    ((h.integral (L.integral_inr M)).mono inf_le_right le_rfl)

theorem sup (L M : LForm X) : h.obj (L ⊔ M) = h.obj L ⊔ h.obj M := by
  refine le_antisymm ?_ (sup_le (h.mono le_sup_left) (h.mono le_sup_right))
  rw [le_iff, h.proj (short_diag X).epic (sup_proj L M), Mor.seq_aid]
  rw [desc, Mor.seq_aid, Mor.seq_neg, Mor.seq_aid, AF.map_add, AF.map_neg]
  exact ((h.integral (L.integral_fst M)).mono le_rfl le_sup_left).add
    ((h.integral (L.integral_snd M)).mono le_rfl le_sup_right).neg

theorem restrict (M : LForm Y) {i : Mor X Y} (hi : i.Monic) :
    h.obj (M.restrict hi) = (h.obj M).restrict (h.exact.map_monic hi) :=
  (h.res hi (M.restrict_res hi)).unique (restrict_res ..)

theorem project (L : LForm X) {p : Mor X Y} (hp : p.Epic) :
    h.obj (L.project hp) = (h.obj L).project (h.exact.map_epic hp) :=
  (h.proj hp (L.project_proj hp)).unique (project_proj ..)

theorem reframe (L : LForm X) (e : IsoA X Y) :
    h.obj (L.reframe e) = (h.obj L).reframe (F.iso e) :=
  ((reframe_eq_iff ..).mpr ⟨h.integral (integral_reframe ..),
    h.integral (integral_reframe_inv ..)⟩).symm

theorem sum (L : LForm X) (M : LForm Y) :
    (h.obj (L.sum M)).reframe (F.bipIso X Y) = (h.obj L).sum (h.obj M) := by
  rw [reframe_eq_iff, integral_to_sum_iff, integral_from_sum_iff]
  simp only [AF.bipIso_hom_fst, AF.bipIso_hom_snd, AF.bipIso_inl_inv, AF.bipIso_inr_inv]
  exact ⟨⟨h.integral (L.integral_fst M), h.integral (L.integral_snd M)⟩,
    h.integral (L.integral_inl M), h.integral (L.integral_inr M)⟩

end LMap
end OAI.CategoryTheory.Langlands
