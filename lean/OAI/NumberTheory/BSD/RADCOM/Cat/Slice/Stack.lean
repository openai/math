module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.StackDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Slice biproduct API

Compatibility with pushing/pulling cuts, universal property for
`Slice.Over`, comparisons, and construction.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice

variable {C : Sheet} {ι : Type*} [Finite ι]
  {f : ι → C.Slice} {g h : C.Slice} {a b : C.Stack ι}
  {x y : C.Arr}

theorem Over.map_push_le (ho : g.Over h x y) {U V : C.Cut}
    (hu : x.map U ≤ V) : y.map (g.push U) ≤ h.push V := by
  rw [← ho.src.push_inf_hi U, ho.map_push inf_le_right]
  exact h.push_mono ((x.map_mono inf_le_left).trans hu)

namespace Bundle
variable (hb : Bundle f g a b)
include hb

theorem lo : g.lo = a.box (fun i => (f i).lo) := by
  apply le_antisymm
  · exact (a.le_box_iff (hb.host ▸ hb.total.lo_le)).mpr fun i => (hb.pr i).span.lo
  · exact a.box_le_iff.mpr fun i => (hb.inc i).span.lo

theorem hi : g.hi = a.box (fun i => (f i).hi) := by
  apply le_antisymm
  · exact (a.le_box_iff (hb.host ▸ hb.total.hi_le)).mpr fun i => (hb.pr i).span.hi
  · exact a.box_le_iff.mpr fun i => (hb.inc i).span.hi

theorem push_box (U : ι → C.Cut) :
    g.push (a.box U) = b.box (fun i => (f i).push (U i)) := by
  apply le_antisymm
  · refine (b.le_box_iff (hb.obj ▸ hb.total.push_le _)).mpr fun i => (hb.pr i).map_push_le ?_
    rw [Stack.map_pr_box']
    exact inf_le_left
  · exact b.box_le_iff.mpr fun i => (hb.inc i).map_push_le (a.map_inc_le_box U i)

theorem pull_box (U : ι → C.Cut) :
    g.pull (b.box U) = a.box (fun i => (f i).pull (U i)) := by
  apply le_antisymm
  · refine (a.le_box_iff (hb.host ▸ hb.total.pull_le _)).mpr fun i =>
      (hb.pr i).map_le_iff.mp ?_
    rw [Stack.map_pr_box']
    exact inf_le_left
  · exact a.box_le_iff.mpr fun i => (hb.inc i).map_le_iff.mp (b.map_inc_le_box U i)

theorem over_of_inc (hh : h.Valid)
    (hx : x :ₒ a.total ⟶ h.host) (hy : y :ₒ b.total ⟶ h.obj)
    (he : ∀ i, (f i).Over h (x ⊚ a.inc i) (y ⊚ b.inc i)) :
    g.Over h x y := by
  have hs : g.Span h x := by
    refine ⟨hb.total, hh, hb.host ▸ hx, ?_, ?_⟩
    · rw [hb.lo, Stack.map_box_le_iff]
      exact fun i => (he i).span.lo
    · rw [hb.hi, Stack.map_box_le_iff]
      exact fun i => (he i).span.hi
  rw [← b.inc_ext (hb.obj ▸ hs.over.obj) hy (fun i =>
    (hs.over.comp (hb.inc i)).unique (he i))]
  exact hs.over

theorem over_of_pr (hh : h.Valid)
    (hx : x :ₒ h.host ⟶ a.total) (hy : y :ₒ h.obj ⟶ b.total)
    (he : ∀ i, h.Over (f i) (a.pr i ⊚ x) (b.pr i ⊚ y)) :
    h.Over g x y := by
  have hm (U) : x.map U ≤ a.total.full := hx.tgt ▸ x.map_le_full U
  have hs : h.Span g x := by
    refine ⟨hh, hb.total, hb.host ▸ hx, ?_, ?_⟩
    · rw [hb.lo, Stack.le_box_iff _ (hm _)]
      intro i
      rw [← Arr.map_comp]
      exact (he i).span.lo
    · rw [hb.hi, Stack.le_box_iff _ (hm _)]
      intro i
      rw [← Arr.map_comp]
      exact (he i).span.hi
  rw [← b.pr_ext (hb.obj ▸ hs.over.obj) hy (fun i =>
    ((hb.pr i).comp hs.over).unique (he i))]
  exact hs.over

theorem over_lift (hh : h.Valid) {x y : ι → C.Arr}
    (he : ∀ i, h.Over (f i) (x i) (y i)) :
    h.Over g (a.lift h.host x) (b.lift h.obj y) := by
  apply hb.over_of_pr hh (a.lift_on ..) (b.lift_on ..)
  intro i
  rw [Stack.pr_lift, Stack.pr_lift]
  · exact he i
  · exact fun j => hb.obj_part j ▸ (he j).obj
  · exact fun j => hb.host_part j ▸ (he j).arr

theorem over_desc (hh : h.Valid) {x y : ι → C.Arr}
    (he : ∀ i, (f i).Over h (x i) (y i)) :
    g.Over h (a.desc h.host x) (b.desc h.obj y) := by
  apply hb.over_of_inc hh (a.desc_on ..) (b.desc_on ..)
  intro i
  rw [Stack.desc_inc, Stack.desc_inc]
  · exact he i
  · exact fun j => hb.obj_part j ▸ (he j).obj
  · exact fun j => hb.host_part j ▸ (he j).arr

theorem over_diag {a' b' : C.Stack ι} {f' : ι → C.Slice}
    (hb' : Bundle f' h a' b') {x y : ι → C.Arr}
    (he : ∀ i, (f i).Over (f' i) (x i) (y i)) :
    g.Over h (a.diag a' x) (b.diag b' y) := by
  rw [Stack.diag_eq_lift, Stack.diag_eq_lift, hb.host, hb.obj]
  exact hb'.over_lift hb.total fun i => (he i).comp (hb.pr i)

theorem over_mat {κ : Type*} [Finite κ] {a' b' : C.Stack κ}
    {f' : κ → C.Slice} (hb' : Bundle f' h a' b')
    {x y : κ → ι → C.Arr} (he : ∀ j i, (f i).Over (f' j) (x j i) (y j i)) :
    g.Over h (a.mat a' x) (b.mat b' y) := by
  rw [Stack.mat_eq_lift, Stack.mat_eq_lift, hb.host, hb.obj]
  apply hb'.over_lift hb.total
  intro j
  rw [hb'.host_part, hb'.obj_part]
  exact hb.over_desc (hb'.valid j) (he j)

theorem over_compare {a' b' : C.Stack ι} (hb' : Bundle f h a' b') :
    g.Over h (a.compare a') (b.compare b') := by
  rw [Stack.compare_eq_lift, Stack.compare_eq_lift, hb.host, hb.obj]
  exact hb'.over_lift hb.total hb.pr

theorem push_compare {a' b' : C.Stack ι} (hb' : Bundle f h a' b')
    (U : C.Cut) :
    (b.compare b').map (g.push U) = h.push ((a.compare a').map U) := by
  apply le_antisymm ((hb.over_compare hb').map_push_le le_rfl)
  have h1 : (a'.compare a).map ((a.compare a').map U) ≤ U := by
    rw [← Arr.map_comp, Stack.compare_comp_compare, Stack.compare_self, Ob.map_id]
    · exact inf_le_left
    · exact funext fun i => (hb.host_part i).trans (hb'.host_part i).symm
  have h2 := (b.compare b').map_mono ((hb'.over_compare hb).map_push_le h1)
  rw [← Arr.map_comp, Stack.compare_comp_compare, Stack.compare_self, Ob.map_id] at h2
  · exact (le_inf le_rfl (hb'.obj ▸ hb'.total.push_le _)).trans h2
  · exact funext fun i => (hb'.obj_part i).trans (hb.obj_part i).symm

theorem reindex {κ : Type*} [Finite κ] (e : κ ≃ ι) :
    Bundle (fun i => f (e i)) g (a.reindex e) (b.reindex e) where
  valid i := hb.valid (e i)
  total := hb.total
  host := hb.host
  obj := hb.obj
  host_part i := hb.host_part (e i)
  obj_part i := hb.obj_part (e i)
  inc i := hb.inc (e i)
  pr i := hb.pr (e i)

end Bundle

theorem bundleWith_spec {m : C.Stack ι} (hf : ∀ i, (f i).Valid)
    (ha : ∀ i, a.part i = (f i).host) (hb : ∀ i, b.part i = (f i).obj)
    (hm : ∀ i, m.part i = (f i).mid) : Bundle f (bundleWith f a b m) a b := by
  have hi j : (f j).i :ₒ m.part j ⟶ a.part j := by
    rw [ha, hm]
    exact (hf j).i
  have hp j : (f j).p :ₒ m.part j ⟶ b.part j := by
    rw [hb, hm]
    exact (hf j).p
  have hv : (bundleWith f a b m).Valid :=
    ⟨m.diag_on .., m.diag_on .., (m.mono_diag_iff a hi).mpr fun j => (hf j).mono,
      (m.epi_diag_iff b hp).mpr fun j => (hf j).epi⟩
  refine ⟨hf, hv, rfl, rfl, ha, hb, fun j => ?_, fun j => ?_⟩
  · refine ⟨hf j, hv, ?_, ?_, m.inc j, ?_,
      (m.diag_inc a hi j).symm, (m.diag_inc b hp j).symm⟩ <;>
      simp [bundleWith, ha, hb, hm]
  · refine ⟨hv, hf j, ?_, ?_, m.pr j, ?_,
      m.pr_diag a hi j, m.pr_diag b hp j⟩ <;>
      simp [bundleWith, ha, hb, hm]

theorem bundle_spec (hf : ∀ i, (f i).Valid)
    (ha : ∀ i, a.part i = (f i).host) (hb : ∀ i, b.part i = (f i).obj) :
    Bundle f (bundle f a b) a b :=
  bundleWith_spec hf ha hb fun _ => rfl

variable (f a b)

@[simp] theorem bundle_host : (bundle f a b).host = a.total := rfl
@[simp] theorem bundle_obj : (bundle f a b).obj = b.total := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
