module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Bundle

/-!
# Filtration biproduct API

`Bundle` certifies that its total filtration is the direct sum of a finite
family with prescribed biproduct structures on bases and gradeds. We show
endpoints and cut grading are compatible with this sum, then prove the
universal property for `Fil.Over`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil

variable {C : Sheet} {γ : Type} [Finite γ] {ι : Type*} [Finite ι]
  {f : ι → C.Fil γ} {g h : C.Fil γ} {a b : C.Stack ι}
  {x y : C.Arr}

theorem Over.pull_map (ho : g.Over h x y) (U : C.Cut) (k : γ) :
    h.pull k (y.map U) = x.map (g.pull k U) ⊔ h.lo k := by
  rw [pull, ← Arr.map_comp, ho.pr, Arr.map_comp]
  exact (ho.cell_over k).pull_map _

theorem Over.map_pull_le (ho : g.Over h x y) {U V : C.Cut}
    (hu : y.map U ≤ V) (k : γ) : x.map (g.pull k U) ≤ h.pull k V := by
  apply le_trans _ (h.pull_mono k hu)
  rw [ho.pull_map]
  exact le_sup_left

namespace Bundle
variable (hb : Bundle f g a b)
include hb

theorem lo (k : γ) : g.lo k = a.box (fun i => (f i).lo k) := by
  apply le_antisymm
  · exact (a.le_box_iff (hb.base ▸ hb.total.lo_le k)).mpr fun i => (hb.pr i).lo k
  · exact a.box_le_iff.mpr fun i => (hb.inc i).lo k

theorem hi (k : γ) : g.hi k = a.box (fun i => (f i).hi k) := by
  apply le_antisymm
  · exact (a.le_box_iff (hb.base ▸ hb.total.hi_le k)).mpr fun i => (hb.pr i).hi k
  · exact a.box_le_iff.mpr fun i => (hb.inc i).hi k

theorem cut_box (U : ι → C.Cut) :
    g.cut (a.box U) = b.box (fun i => (f i).cut (U i)) := by
  apply le_antisymm
  · refine (b.le_box_iff (hb.gr ▸ g.cut_le _)).mpr fun i => (hb.pr i).map_cut_le ?_
    rw [Stack.map_pr_box']
    exact inf_le_left
  · exact b.box_le_iff.mpr fun i => (hb.inc i).map_cut_le (a.map_inc_le_box U i)

theorem pull_box (U : ι → C.Cut) (k : γ) :
    g.pull k (b.box U) = a.box (fun i => (f i).pull k (U i)) := by
  apply le_antisymm
  · refine (a.le_box_iff (hb.base ▸ hb.total.pull_le k _)).mpr fun i =>
      (hb.pr i).map_pull_le ?_ k
    rw [Stack.map_pr_box']
    exact inf_le_left
  · exact a.box_le_iff.mpr fun i => (hb.inc i).map_pull_le (b.map_inc_le_box U i) k

theorem chain [LinearOrder γ] (hf : ∀ i, (f i).Chain) : g.Chain where
  toValid := hb.total
  step h := by
    rw [hb.hi, hb.lo]
    exact congrArg a.box (funext fun i => (hf i).step h)
  first h := by
    rw [hb.lo, ← a.box_bot]
    exact congrArg a.box (funext fun i => (hf i).first h)
  last h := by
    rw [hb.hi, ← hb.base, ← a.box_full]
    exact congrArg a.box (funext fun i => by rw [hb.base_part, (hf i).last h])
  empty h := by
    rw [← hb.base, ← a.box_full, ← a.box_bot]
    exact congrArg a.box (funext fun i => by rw [hb.base_part, (hf i).empty h])

theorem over_of_inc (hh : h.Valid)
    (hx : x :ₒ a.total ⟶ h.base) (hy : y :ₒ b.total ⟶ h.gr)
    (he : ∀ i, (f i).Over h (x ⊚ a.inc i) (y ⊚ b.inc i)) :
    g.Over h x y := by
  have hs : g.Span h x := by
    refine ⟨hb.total, hh, hb.base ▸ hx, fun k => ?_, fun k => ?_⟩
    · rw [hb.lo, Stack.map_box_le_iff]
      exact fun i => (he i).lo k
    · rw [hb.hi, Stack.map_box_le_iff]
      exact fun i => (he i).hi k
  exact ⟨hs, b.inc_ext (hb.gr ▸ g.act_on h x) hy fun i =>
    (hs.over.comp (hb.inc i)).unique (he i)⟩

theorem over_of_pr (hh : h.Valid)
    (hx : x :ₒ h.base ⟶ a.total) (hy : y :ₒ h.gr ⟶ b.total)
    (he : ∀ i, h.Over (f i) (a.pr i ⊚ x) (b.pr i ⊚ y)) :
    h.Over g x y := by
  have hm (U) : x.map U ≤ a.total.full := hx.tgt ▸ x.map_le_full U
  have hs : h.Span g x := by
    refine ⟨hh, hb.total, hb.base ▸ hx, fun k => ?_, fun k => ?_⟩
    · rw [hb.lo, Stack.le_box_iff _ (hm _)]
      intro i
      rw [← Arr.map_comp]
      exact (he i).lo k
    · rw [hb.hi, Stack.le_box_iff _ (hm _)]
      intro i
      rw [← Arr.map_comp]
      exact (he i).hi k
  exact ⟨hs, b.pr_ext (hb.gr ▸ h.act_on g x) hy fun i =>
    ((hb.pr i).comp hs.over).unique (he i)⟩

theorem over_lift (hh : h.Valid) {x y : ι → C.Arr}
    (he : ∀ i, h.Over (f i) (x i) (y i)) :
    h.Over g (a.lift h.base x) (b.lift h.gr y) := by
  apply hb.over_of_pr hh (a.lift_on ..) (b.lift_on ..)
  intro i
  rw [Stack.pr_lift, Stack.pr_lift]
  · exact he i
  · exact fun j => hb.gr_part j ▸ (he j).gr
  · exact fun j => hb.base_part j ▸ (he j).arr

theorem over_desc (hh : h.Valid) {x y : ι → C.Arr}
    (he : ∀ i, (f i).Over h (x i) (y i)) :
    g.Over h (a.desc h.base x) (b.desc h.gr y) := by
  apply hb.over_of_inc hh (a.desc_on ..) (b.desc_on ..)
  intro i
  rw [Stack.desc_inc, Stack.desc_inc]
  · exact he i
  · exact fun j => hb.gr_part j ▸ (he j).gr
  · exact fun j => hb.base_part j ▸ (he j).arr

theorem over_diag {a' b' : C.Stack ι} {f' : ι → C.Fil γ}
    (hb' : Bundle f' h a' b') {x y : ι → C.Arr}
    (he : ∀ i, (f i).Over (f' i) (x i) (y i)) :
    g.Over h (a.diag a' x) (b.diag b' y) := by
  rw [Stack.diag_eq_lift, Stack.diag_eq_lift, hb.base, hb.gr]
  exact hb'.over_lift hb.total fun i => (he i).comp (hb.pr i)

theorem over_mat {κ : Type*} [Finite κ] {a' b' : C.Stack κ}
    {f' : κ → C.Fil γ} (hb' : Bundle f' h a' b')
    {x y : κ → ι → C.Arr} (he : ∀ j i, (f i).Over (f' j) (x j i) (y j i)) :
    g.Over h (a.mat a' x) (b.mat b' y) := by
  rw [Stack.mat_eq_lift, Stack.mat_eq_lift, hb.base, hb.gr]
  apply hb'.over_lift hb.total
  intro j
  rw [hb'.base_part, hb'.gr_part]
  exact hb.over_desc (hb'.valid j) (he j)

theorem over_compare {a' b' : C.Stack ι} (hb' : Bundle f h a' b') :
    g.Over h (a.compare a') (b.compare b') := by
  rw [Stack.compare_eq_lift, Stack.compare_eq_lift, hb.base, hb.gr]
  exact hb'.over_lift hb.total hb.pr

theorem cut_compare {a' b' : C.Stack ι} (hb' : Bundle f h a' b')
    (U : C.Cut) :
    (b.compare b').map (g.cut U) = h.cut ((a.compare a').map U) := by
  apply le_antisymm ((hb.over_compare hb').map_cut_le le_rfl)
  have h1 : (a'.compare a).map ((a.compare a').map U) ≤ U := by
    rw [← Arr.map_comp, Stack.compare_comp_compare, Stack.compare_self, Ob.map_id]
    · exact inf_le_left
    · exact funext fun i => (hb.base_part i).trans (hb'.base_part i).symm
  have h2 := (b.compare b').map_mono ((hb'.over_compare hb).map_cut_le h1)
  rw [← Arr.map_comp, Stack.compare_comp_compare, Stack.compare_self, Ob.map_id] at h2
  · exact (le_inf le_rfl (hb'.gr ▸ h.cut_le _)).trans h2
  · exact funext fun i => (hb'.gr_part i).trans (hb.gr_part i).symm

theorem reindex {κ : Type*} [Finite κ] (e : κ ≃ ι) :
    Bundle (fun i => f (e i)) g (a.reindex e) (b.reindex e) where
  valid i := hb.valid (e i)
  total := hb.total
  base := hb.base
  gr := hb.gr
  base_part i := hb.base_part (e i)
  gr_part i := hb.gr_part (e i)
  inc i := hb.inc (e i)
  pr i := hb.pr (e i)

end Bundle

namespace Amp
variable (ha : Amp g h a b)
include ha

theorem chain [LinearOrder γ] (hg : g.Chain) : h.Chain :=
  ha.toBundle.chain fun _ => hg

theorem reindex {κ : Type*} [Finite κ] (e : κ ≃ ι) :
    Amp g h (a.reindex e) (b.reindex e) := ⟨ha.toBundle.reindex e, ha.src⟩

end Amp
end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
