module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackSign
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.NoTwo

/-!
# Sector splitting along Boolean labels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical
open Arr

variable {C : Sheet} {U V : C.Cut}

theorem NoTwo.exists_double [C.Length] [C.Ranked] (h : C.NoTwo)
    {X : C.Ob} (u : U ≤ X.full) {x : C.El} (hx : x ∈ U) :
    ∃ y ∈ U, y + y = x := by
  let f := X.id + X.id
  have src : f.src = X := by unfold f; wt
  have ff {y} (hy : y ∈ X.full) : f y = y + y := by
    unfold f
    rwₒ [Arr.add_apply, Ob.id_apply hy]
  have m : f.Mono := by
    rw [mono_iff, src]
    exact fun y hy e => h X y hy ((ff hy).symm.trans e)
  have e : f.map U = U := by
    refine eq_of_len_eq (map_le_iff.mpr fun y hy => ?_) (m.len_map (src.symm ▸ u))
    rw [ff (u hy)]
    exact U.add_mem hy hy
  obtain ⟨y,hy,rfl⟩ := mem_map.mp (show x ∈ f.map U from e.symm ▸ hx)
  exact ⟨y,hy,(ff (u hy)).symm⟩

namespace Stack
variable {ι : Type*} [Finite ι] (s : C.Stack ι)
variable (a : ι → ZMod 2) {A B : Set ι}

theorem diagSign_add_self (x : C.El) (hx : x ∈ s.total.full) :
    s.diagSign a x + x = s.diagInd {i | a i = 0} x + s.diagInd {i | a i = 0} x := by
  refine s.el_ext (by wt) (by wt) fun i => ?_
  by_cases a i = 0 <;> simp [pr_diagSign_apply, pr_diagInd_apply, *]

theorem map_diagSign_le (u : U ≤ s.total.full) (uv : U ≤ V)
    (h : (s.diagInd {i | a i = 0}).map U ≤ V) : (s.diagSign a).map U ≤ V :=
  map_le_iff.mpr fun x hx => by
    rw [eq_sub_of_add_eq (s.diagSign_add_self a x (u hx))]
    exact V.sub_mem (V.add_mem (map_le_iff.mp h x hx) (map_le_iff.mp h x hx)) (uv hx)

theorem map_diagSign_le_iff [C.Length] [C.Ranked] (g : C.NoTwo)
    (u : U ≤ s.total.full) (uv : U ≤ V) :
    (s.diagSign a).map U ≤ V ↔ (s.diagInd {i | a i = 0}).map U ≤ V := by
  refine ⟨fun h => map_le_iff.mpr fun x hx => ?_, s.map_diagSign_le a u uv⟩
  obtain ⟨y,hy,rfl⟩ := g.exists_double u hx
  simpa using show s.diagInd {i | a i = 0} y + s.diagInd {i | a i = 0} y ∈ V by
    rw [← s.diagSign_add_self a y (u hy)]
    exact V.add_mem (map_le_iff.mp h y hy) (uv hy)

theorem map_diagInd_compl_le (u : U ≤ s.total.full) (uv : U ≤ V)
    (h : (s.diagInd A).map U ≤ V) : (s.diagInd Aᶜ).map U ≤ V :=
  map_le_iff.mpr fun x hx => by
    rw [eq_sub_of_add_eq' (s.diagInd_add_compl_apply A (u hx))]
    exact V.sub_mem (uv hx) (map_le_iff.mp h x hx)

/-- U splits across the two complementary masks. -/
structure SplitInd (U : C.Cut) (A : Set ι) : Prop where
  le : U ≤ s.total.full
  map_le : (s.diagInd A).map U ≤ U

theorem splitInd_univ (u : U ≤ s.total.full) : s.SplitInd U Set.univ :=
  ⟨u, by simp [Ob.map_id]⟩

theorem splitInd_empty (u : U ≤ s.total.full) : s.SplitInd U ∅ :=
  ⟨u, by simp⟩

theorem splitInd_iff_diagSign [C.Length] [C.Ranked] (g : C.NoTwo) (u : U ≤ s.total.full) :
    s.SplitInd U {i | a i = 0} ↔ (s.diagSign a).map U ≤ U := by
  rw [s.map_diagSign_le_iff a g u le_rfl]
  exact ⟨SplitInd.map_le, fun h => ⟨u,h⟩⟩

namespace SplitInd
variable {s}

theorem compl (h : s.SplitInd U A) : s.SplitInd U Aᶜ :=
  ⟨h.le, s.map_diagInd_compl_le h.le le_rfl h.map_le⟩

theorem inter (ha : s.SplitInd U A) (hb : s.SplitInd U B) : s.SplitInd U (A ∩ B) :=
  ⟨ha.le, by
    rw [diagInd_inter, map_comp]
    exact ((s.diagInd A).map_mono hb.map_le).trans ha.map_le⟩

theorem union (ha : s.SplitInd U A) (hb : s.SplitInd U B) : s.SplitInd U (A ∪ B) := by
  simpa only [Set.compl_inter, compl_compl] using (ha.compl.inter hb.compl).compl

theorem iUnion {κ : Type*} [Finite κ] (u : U ≤ s.total.full) {f : κ → Set ι}
    (h : ∀ i, s.SplitInd U (f i)) : s.SplitInd U (⋃ i, f i) := by
  have all (b : Finset κ) : s.SplitInd U (⋃ i ∈ b, f i) := by
    induction b using Finset.induction with
    | empty => simpa using s.splitInd_empty u
    | insert i b _ ih => simpa using (h i).union ih
  let := Fintype.ofFinite κ
  simpa using all Finset.univ

theorem iInter {κ : Type*} [Finite κ] (u : U ≤ s.total.full) {f : κ → Set ι}
    (h : ∀ i, s.SplitInd U (f i)) : s.SplitInd U (⋂ i, f i) := by
  simpa using (iUnion u fun i => (h i).compl).compl

theorem of_separates (u : U ≤ s.total.full)
    (h : ∀ i ∈ A, ∀ j ∉ A, ∃ B, i ∈ B ∧ j ∉ B ∧ s.SplitInd U B) :
    s.SplitInd U A := by
  choose B hi hj b using fun (i : A) (j : ↥(Aᶜ)) => h i i.2 j j.2
  have e : A = ⋃ i, ⋂ j, B i j := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun hx => ⟨⟨x,hx⟩,hi _⟩,
      fun ⟨i,hx⟩ => by_contra fun k => hj i ⟨x,k⟩ (hx _)⟩

  rw [e]
  exact iUnion u fun i => iInter u (b i)

theorem mem (h : s.SplitInd U A) {x : C.El} (hx : x ∈ U) :
    s.diagInd A x ∈ U ⊓ s.mask A :=
  ⟨map_le_iff.mp h.map_le x hx, s.diagInd_mem A x⟩

theorem eq (h : s.SplitInd U A) :
    U ⊓ s.mask A ⊔ U ⊓ s.mask Aᶜ = U := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  intro x hx
  rw [← s.diagInd_add_compl_apply A (h.le hx)]
  exact Cut.add_mem _ ((show U ⊓ s.mask A ≤ _ from le_sup_left) (h.mem hx))
    ((show U ⊓ s.mask Aᶜ ≤ _ from le_sup_right) (h.compl.mem hx))

theorem of_eq (e : U ≤ U ⊓ s.mask A ⊔ U ⊓ s.mask Aᶜ) : s.SplitInd U A := by
  refine ⟨e.trans (sup_le (inf_le_right.trans (s.mask_le_full _))
    (inf_le_right.trans (s.mask_le_full _))), ((s.diagInd A).map_mono e).trans ?_⟩
  rw [Arr.map_sup]
  refine sup_le (map_le_iff.mpr fun x hx => ?_) ?_
  · rw [s.diagInd_of_mem hx.2]; exact hx.1
  · rw [← ker_diagInd]
    exact ((s.diagInd A).map_mono inf_le_right).trans (by simp)

end SplitInd

theorem map_diagSign_twice (u : U ≤ s.total.full) :
    (s.diagSign a).map ((s.diagSign a).map U) = U := by
  rw [← map_comp, diagSign_self, Ob.map_id, inf_of_le_left u]

theorem inf_map_diagSign [C.Length] [C.Ranked] (g : C.NoTwo)
    (u : U ≤ s.total.full) :
    U ⊓ (s.diagSign a).map U =
      U ⊓ s.mask {i | a i = 0} ⊔ U ⊓ s.mask {i | a i = 0}ᶜ := by
  let A := {i | a i = 0}
  have inv : s.SplitInd (U ⊓ (s.diagSign a).map U) A := by
    rw [s.splitInd_iff_diagSign a g (inf_le_left.trans u),
      (s.iso_diagSign a).mono.map_inf, s.map_diagSign_twice a u, inf_comm]
  refine le_antisymm (inv.eq.ge.trans (sup_le_sup (inf_le_inf inf_le_left le_rfl)
    (inf_le_inf inf_le_left le_rfl))) ?_
  let V := U ⊓ s.mask A ⊔ U ⊓ s.mask Aᶜ
  have split : s.SplitInd V A := SplitInd.of_eq (sup_le_sup
    (le_inf le_sup_left inf_le_right) (le_inf le_sup_right inf_le_right))
  have vu : V ≤ U := sup_le inf_le_left inf_le_left
  exact le_inf vu ((s.map_diagSign_twice a split.le).ge.trans ((s.diagSign a).map_mono
    ((s.map_diagSign_le a split.le le_rfl split.map_le).trans vu)))

theorem disjoint_mask_compl (A : Set ι) : Disjoint (s.mask A) (s.mask Aᶜ) := by
  rw [disjoint_iff, ← mask_inter]
  simp

theorem len_inf_map_diagSign [C.Length] [C.Ranked] (g : C.NoTwo)
    (u : U ≤ s.total.full) :
    len (U ⊓ (s.diagSign a).map U) =
      len (U ⊓ s.mask {i | a i = 0}) + len (U ⊓ s.mask {i | a i = 0}ᶜ) := by
  rw [s.inf_map_diagSign a g u, ← len_val,
    ((s.disjoint_mask_compl _).mono inf_le_right inf_le_right).eq_bot]
  simp


end Stack

end OAI.NumberTheory.BSD.RADCOM.Sheet
