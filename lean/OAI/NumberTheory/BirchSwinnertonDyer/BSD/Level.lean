module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Prices
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Solo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Gauge

/-! # Single-pivot comparison, with linear log radii up to bounded errors -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits BSD.P3 BSD.P3.Vol BSD.Depth BSD.P4.Spec

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {X Y : DSeq (Formal C)} {F : Mat X Y} {l : Label}

theorem DBound.decaysLinear (h : EBound l F)
    (hx : X.toShape.Nonneg) (hy : Y.toShape.Nonneg)
    {s t : ℝ} (hs : 0 < s) (ht : s * Real.exp (-l.a) < t) (hk : s * l.K < 1)
    {p : X.ι → ℝ} {q : Y.ι → ℝ}
    (hp : ∃ K, ∀ x, |p x - s * X.d x| ≤ K) (hq : ∃ K, ∀ y, |q y - t * Y.d y| ≤ K) :
    EDecays F p q := by
  obtain ⟨c,hc,w⟩ := Lv.linear_price hs ht hk
  obtain ⟨A,hp⟩ := hp
  obtain ⟨B,hq⟩ := hq
  refine ⟨c, (), h.source, h.target, .const _ hc, h.entries.of_le_add (.const _ (A+B)) ?_⟩
  intro i
  linarith only [w i.dx i.dy (by exact_mod_cast hx i.x) (by exact_mod_cast hy i.y),
    mul_le_mul_of_nonneg_left (SD.root_le (hx i.x)) hc.le,
    mul_le_mul_of_nonneg_left (SD.root_le (hy i.y)) hc.le,
    (abs_le.mp (hp i.x)).2, (abs_le.mp (hq i.y)).1]

end BSD.Depth

namespace BSD.P4.Relative
open Germ

variable {S : Probe} [S.Saturated] (i : Precision.Index) (D : Disk)
  {X : EntCat (Ban ℂ S)} {p : X ⟶ X} {f : stage X ⟶ stage X}

private theorem adjust (q r : X.seq.ι → ℝ) (h : ∃ C, ∀ x, |q x - r x| ≤ C)
    (hf : SD.Play p q q f) :
    ∃ g, SD.Play p r r g ∧ SameDefect ((O i D).map f) ((O i D).map g) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨a,ha⟩ := SD.Play.move (X := X) (p := q) (q := r)
    (fun x => sub_le_comm.mp (abs_le.mp (h x)).2)
  obtain ⟨b,hb⟩ := SD.Play.move (X := X) (p := r) (q := q)
    (fun x => sub_le_comm.mp (abs_le.mp ((abs_sub_comm _ _).trans_le (h x))).2)
  have : IsIso a := ⟨b, (ha.comp hb).eq .id (Category.id_comp _),
    (hb.comp ha).eq .id (Category.id_comp _)⟩
  have hg := hb.comp (hf.comp ha)
  rw [Category.id_comp,Category.comp_id] at hg
  have w := (hf.comp ha).eq (ha.comp hg) (by simp)
  have w' := (CommSq.mk w).map (O i D)
  exact ⟨_,hg,.of_square (.of_isPullback_isPushout (.of_vert_isIso w') (.of_vert_isIso w'))⟩

theorem SameDefect.levelLinear (hne : X.seq.toShape.Nonneg)
    {l : Label} (hb : EBound l (p - 𝟙 _).mat) (ha : 0 < l.a)
    {s : ℝ} (hs : 0 < s) (hk : s * l.K < 1)
    {q : X.seq.ι → ℝ} (hq : ∃ C, ∀ x, |q x - s * X.seq.d x| ≤ C)
    (hf : Emits p.mat q q f.series) :
    SameDefect ((O i D).map f) ((diskRealization i D).map p) := by
  obtain ⟨g,hg,h⟩ := adjust i D q _ hq (p := p) (f := f) hf
  apply h.trans
  obtain ⟨a,hw⟩ : ∃ a, BicartesianSq ((diskRealization i D).map p) a a ((O i D).map g) := by
    exact Lv.linearSquare i D hne hb ha hs hk hg
  exact .symm (.of_square hw)

end BSD.P4.Relative

end OAI.NumberTheory.BirchSwinnertonDyer
