module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Defs
import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
import OAI.NumberTheory.BSD.RADCOM.HMat.Scale
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Mask
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenWidth

/-! Positive definite division-tower widths. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

variable {s t : Finset ℕ} {u v : HMat ℕ} {q : ℚ} {i : ℕ}

namespace HMat
namespace PD

lemma mem (hu : u.PD s) : u ∈ Pen.pdDom s := hu

lemma nonneg (hu : u.PD s) : 0 ≤ u := hu.pd.nonneg hu.on

lemma pos (hu : u.PD s) (hi : i ∈ s) : 0 < u.diagonal i := hu.pd.diagonal_pos hi

lemma of_le (hu : u.PD s) (hv : v.Width s) (hle : u ≤ v) : v.PD s :=
  ⟨hv, hu.pd.of_le hle⟩

lemma rat_smul (hu : u.PD s) (hq : 0 < q) : (q • u).PD s :=
  ⟨hu.width.rat_smul q, hu.pd.rat_smul hq⟩

lemma add_nonneg (hu : u.PD s) (hw : v.Width s) (hv : 0 ≤ v) : (u+v).PD s :=
  hu.of_le (hu.width.add hw) (le_add_of_nonneg_right hv)

lemma add (hu : u.PD s) (hv : v.PD s) : (u+v).PD s :=
  hu.add_nonneg hv.width hv.nonneg

lemma step (hu : u.PD s) (hi : i ∈ s) (hq : 0 ≤ q) :
    (u + q • diagId {i}).PD s :=
  hu.add_nonneg
    (((Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul q)
    (smul_nonneg hq (diagId_nonneg _))

lemma exists_rat_pos_lower (hu : u.PD s) :
    ∃ q : ℚ, 0 < q ∧ q • diagId s ≤ u :=
  hu.pd.exists_rat_pos_lower hu.on

lemma exists_sub_rat_smul (hu : u.PD s) (hv : v.Width s) :
    ∃ q : ℚ, 0 < q ∧ (u - q • v).PD s := by
  obtain ⟨q, hq, h⟩ := hu.pd.exists_sub_rat_smul v
  exact ⟨q, hq, hu.width.sub (hv.rat_smul q), h⟩

lemma lower (hu : u.PD s) :
    ∃ q : ℚ, 0 < q ∧ (u - q • diagId s).PD s :=
  hu.exists_sub_rat_smul (.diagId s)

lemma exists_le_rat_smul (hu : u.PD s) (hv : v.On s) :
    ∃ q : ℚ, 0 < q ∧ v ≤ q • u :=
  hu.pd.exists_le_rat_smul hu.on hv

lemma diagId (s : Finset ℕ) : (diagId s).PD s := ⟨.diagId _, posDefOn_diagId s⟩

lemma zero : (0 : HMat ℕ).PD ∅ := by simpa using diagId ∅

private lemma quad_pos (hu : u.PD s) {x : QCol ℕ} {j}
    (hi : i ∈ s) (hx : x i j ≠ 0) : 0 < u.quad x := by
  rw [← hu.on.onSet_eq, quad_onSet]
  apply hu.pd (QMat.rows_rowsOn_coe ..)
  have : (x.rowsOn s) i j ≠ 0 := (QMat.rowsOn_ne_zero_iff ..).mpr ⟨hi, hx⟩
  intro h
  rw [h] at this
  exact this rfl

lemma add_union (hu : u.PD s) (hv : v.PD t) : (u+v).PD (s ∪ t) := by
  refine ⟨(hu.width.mono Finset.subset_union_left).add
    (hv.width.mono Finset.subset_union_right), ?_⟩
  intro x hx hn
  rw [add_quad]
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra! h
    exact hn (QMat.ext h)
  rcases Finset.mem_union.mp (hx hij) with hi|hi
  · exact add_pos_of_pos_of_nonneg (hu.quad_pos hi hij) (quad_nonneg hv.nonneg _)
  · exact add_pos_of_nonneg_of_pos (quad_nonneg hu.nonneg _) (hv.quad_pos hi hij)

lemma onSet (hu : u.PD s) (h : t ⊆ s) : (u.onSet t).PD t :=
  ⟨⟨hu.allowed.onSet _, on_onSet_coe ..⟩,
    (posDefOn_onSet _ _ subset_rfl).mpr (hu.pd.mono h)⟩

lemma of_add_left (w : (u+v).PD (s ∪ t)) (hu : u.On s) (hv : v.On t)
    (hd : Disjoint s t) : u.PD s := by
  have := w.onSet Finset.subset_union_left
  rwa [onSet_add, hu.onSet_eq, hv.onSet_eq_zero hd.symm, add_zero] at this

lemma of_add_right (w : (u+v).PD (s ∪ t)) (hu : u.On s) (hv : v.On t)
    (hd : Disjoint s t) : v.PD t := by
  have := w.onSet Finset.subset_union_right
  rwa [onSet_add, hv.onSet_eq, hu.onSet_eq_zero hd, zero_add] at this

variable {f : ℕ → ℕ}

lemma ren (hu : u.PD s) (hf : ∀ i ∈ s, color (f i) = color i) (hi : Set.InjOn f s) :
    (u.ren f).PD (s.image f) :=
  ⟨hu.width.ren hf, (hu.on.posDefOn_ren hi).mpr hu.pd⟩

private lemma img (hb : Set.BijOn f s t) : s.image f = t :=
  Finset.coe_injective (by rw [Finset.coe_image, hb.image_eq])

lemma ren_of_bijOn (hu : u.PD s) (hf : ∀ i ∈ s, color (f i) = color i)
    (hb : Set.BijOn f s t) : (u.ren f).PD t :=
  img hb ▸ hu.ren hf hb.injOn

lemma of_ren (h : (u.ren f).PD (s.image f)) (hu : u.Width s) (hi : Set.InjOn f s) :
    u.PD s :=
  ⟨hu, (hu.on.posDefOn_ren hi).mp h.pd⟩

lemma of_ren_of_bijOn (h : (u.ren f).PD t) (hu : u.Width s) (hb : Set.BijOn f s t) :
    u.PD s :=
  of_ren ((img hb).symm ▸ h) hu hb.injOn

end PD

lemma pd_add_union (hu : u.On s) (hv : v.On t) (hd : Disjoint s t) :
    (u+v).PD (s ∪ t) ↔ u.PD s ∧ v.PD t :=
  ⟨fun w => ⟨w.of_add_left hu hv hd, w.of_add_right hu hv hd⟩,
    fun h => h.1.add_union h.2⟩

@[simp] lemma pd_empty : u.PD ∅ ↔ u = 0 :=
  ⟨fun h => by simpa using h.on.onSet_eq.symm, by rintro rfl; exact .zero⟩

end HMat

namespace Pen

lemma pd_domain (s : Finset ℕ) : Domain s (pdDom s) where
  width h := (mem_pdDom.mp h).width
  upper h := (mem_pdDom.mp h).of_le
  lower h := (mem_pdDom.mp h).lower

lemma pd_nonempty (s : Finset ℕ) : (pdDom s).Nonempty :=
  ⟨_, (HMat.PD.diagId s).mem⟩

lemma pd_cofinal (s : Finset ℕ) : Cofinal s (pdDom s) := by
  intro u hu
  have hd := HMat.PD.diagId s
  obtain ⟨q, hq, h⟩ := hd.exists_le_rat_smul hu.on
  exact ⟨_, (hd.rat_smul hq).mem, (hd.rat_smul hq).width, h⟩

lemma pdDom_empty : pdDom ∅ = {0} :=
  Set.ext fun _ => mem_pdDom.trans HMat.pd_empty

variable {T : Tower} {C : Sheet} [C.Linear KB] {F : Pen T C}

lemma PD.nonempty (h : F.PD s) : F.dom.Nonempty := h.dom.symm ▸ pd_nonempty s
lemma PD.cofinal (h : F.PD s) : Cofinal s F.dom := h.dom.symm ▸ pd_cofinal s

end Pen
end OAI.NumberTheory.BSD.RADCOM
