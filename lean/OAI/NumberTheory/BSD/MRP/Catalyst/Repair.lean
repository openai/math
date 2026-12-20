module
public import OAI.NumberTheory.BSD.MRP.Catalyst.Split
import OAI.NumberTheory.BSD.Cat.Arrow.Tensor
import OAI.NumberTheory.BSD.Cat.Arrow.Perturb
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Repair a bridge with rank cost no higher than deficit

First, maximal-rank bridges after amplification can be chosen at minimal
rank, by using projectors onto image and coimage. Then apply this to the
_residual_ test for kernel and cokernel.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.MRP.Catalyst
open ShaFiniteness Stage Obj HeckeWeil.AR Filter

variable {C : Stage} {W X Y Z : C.Obj}

private theorem trim (f : W ⟶ₒ X) (g : Y ⟶ₒ Z) (t : X ⟶ₒ Y)
    {p : X ⟶ₒ X} {q : Y ⟶ₒ Y} (hp : p.IsProj f.range) (hq : q.IsProj g.ker) :
    ∃ u : X ⟶ₒ Y, (g ∘ₒ u ∘ₒ f).rk = (g ∘ₒ t ∘ₒ f).rk ∧ u.rk ≤ min f.rk g.rk := by
  have hf : p ∘ₒ f = f := hp.comp_eq le_rfl
  have hg : g ∘ₒ (1 - q) = g := by
    have : g ∘ₒ q = 0 := Hom.range_le_ker.mp hq.range.le
    rw [Hom.comp_sub, this, sub_zero]
    rfl
  refine ⟨(1 - q) ∘ₒ t ∘ₒ p, ?_, le_min ?_ ?_⟩
  · rw [← Hom.assoc g, ← Hom.assoc g, hg, Hom.assoc, Hom.assoc, hf]
  · rw [← Hom.assoc]
    exact (Hom.rk_comp_le_right ..).trans_eq hp.rk
  · refine (Hom.rk_comp_le_left ..).trans_eq ?_
    rw [Hom.rk_eq_sub, hq.ker_one_sub, ← Hom.rk_eq_sub]

variable [C.Tensor] [C.TensorVol] [C.TensorFlat] [C.Strict] [Catalyst C]

theorem eventually_bridge_thin (f : W ⟶ₒ X) (g : Y ⟶ₒ Z) :
    ∀ᶠ B in catalysts C, ∃ t : X ⊗ₒ B ⟶ₒ Y ⊗ₒ B,
      (g ⊗ₕ B.id ∘ₒ t ∘ₒ f ⊗ₕ B.id).rk = min f.rk g.rk ∧ t.rk ≤ min f.rk g.rk := by
  filter_upwards [eventually_bridge f g, eventually_proj_tens f.range,
    eventually_proj_tens g.ker, eventually_vol_one C] with B h h₁ h₂ hB
  rw [B.tensRight.cut_range] at h₁
  rw [B.tensRight.cut_ker] at h₂
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu, hu'⟩ := trim (f ⊗ₕ B.id) (g ⊗ₕ B.id) t hp hq
  exact ⟨u, hu.trans ht, by simpa only [Hom.rk_tens_id, hB, mul_one] using hu'⟩

/-- Sharp rank repair after amplification, in rectangular form. -/
theorem eventually_repair_bridge (f : W ⟶ₒ X) (g : Y ⟶ₒ Z) (t : X ⟶ₒ Y) :
    ∀ᶠ B in catalysts C, ∃ u : X ⊗ₒ B ⟶ₒ Y ⊗ₒ B,
      (g ⊗ₕ B.id ∘ₒ u ∘ₒ f ⊗ₕ B.id).rk = min f.rk g.rk ∧
        (u - t ⊗ₕ B.id).rk ≤ min f.rk g.rk - (g ∘ₒ t ∘ₒ f).rk := by
  let a := g ∘ₒ t ∘ₒ f
  let i := a.ker.incl
  let q := a.range.proj
  have hi : i.range = ((g ∘ₒ t) ∘ₒ f).ker := a.lexact_ker.exact
  have hq : q.ker = (g ∘ₒ t ∘ₒ f).range := a.rexact_range.exact.range.symm
  have hm : min (f ∘ₒ i).rk (q ∘ₒ g).rk = min f.rk g.rk - a.rk := by
    rw [Hom.rk_kernel_comp hi, Hom.rk_cokernel_comp hq, Hom.assoc, min_sub_sub_right]
  filter_upwards [eventually_bridge_thin (f ∘ₒ i) (q ∘ₒ g), eventually_vol_one C] with B h hB
  rw [hm] at h
  obtain ⟨s, hs, hs'⟩ := h
  let A := a ⊗ₕ B.id
  let d := g ⊗ₕ B.id ∘ₒ s ∘ₒ f ⊗ₕ B.id
  have hi' : (i ⊗ₕ B.id).range = A.ker := (a.lexact_ker.tens_id B.flat).exact
  have hq' : A.range = (q ⊗ₕ B.id).ker := (a.rexact_range.tens_id B).exact
  have hd : gap (d.map A.ker) A.range = min f.rk g.rk - a.rk := by
    rw [← hi', hq', ← Hom.rk_sandwich_gap]
    unfold d
    rw [Hom.assoc, Hom.assoc, ← Hom.tens_comp, ← Hom.assoc, ← Hom.tens_comp,
      Hom.id_comp]
    exact hs
  have hd' : d.rk ≤ gap (d.map A.ker) A.range := by
    rw [hd]
    exact (Hom.rk_comp_le_right ..).trans ((s.rk_comp_le_left _).trans hs')
  have hfull : d.rk = min f.rk g.rk - a.rk :=
    (le_antisymm hd' (by
      rw [gap_eq]
      exact (sub_le_self _ (Cut.len_nonneg _)).trans (d.len_map_le_rk _))).trans hd
  have hA : A.rk = a.rk := by simp only [A, Hom.rk_tens_id, hB, mul_one]
  refine ⟨t ⊗ₕ B.id + s, ?_, ?_⟩
  · have e : g ⊗ₕ B.id ∘ₒ (t ⊗ₕ B.id + s) ∘ₒ f ⊗ₕ B.id = A + d := by
      rw [Hom.add_comp, Hom.comp_add, ← Hom.tens_comp, ← Hom.tens_comp,
        Hom.id_comp, Hom.id_comp]
    rw [e, Hom.rk_add_of_le_gap hd', hfull, hA, add_sub_cancel]
  · rw [add_sub_cancel_left]
    exact hs'

end OAI.NumberTheory.BSD.MRP.Catalyst
