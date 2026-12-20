module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackMask
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.AtCut
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag

/-!
# Direct sums of flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}
variable [C.Length] [C.Complete]
open scoped unitInterval

section
variable [Fintype ι] (s : C.Stack ι)

/-- Product of cut lattices on summands. -/
abbrev Gr := WProd (fun i => Set.Iic (s.part i).full) (fun _ => ⟨1, one_pos⟩)

def ungrade (U : s.Gr) : Set.Iic s.total.full :=
  ⟨s.box (fun i => U i), s.box_le_full _⟩

omit [C.Length] [C.Complete] in
theorem coe_ungrade (U : s.Gr) : (s.ungrade U : C.Cut) = s.box fun i => U i := rfl

theorem embed_ungrade : Embed 1 s.ungrade where
  nonneg := zero_le_one
  top := Subtype.ext s.box_full
  mono := fun _ _ h => show (s.box _ : C.Cut) ≤ s.box _ from s.box_mono h
  len_eq U := by
    rw [WProd.len_eq]
    change len (s.box (fun i => U i)) = _
    rw [s.len_box (fun i => (U i).2)]
    simp only [one_mul]
    rfl
  inf U V := Subtype.ext (s.box_inf (fun i => U i) (fun i => V i))

variable (x y : ∀ i, (s.part i).Flag)

theorem boxFlag_eq_push :
    s.boxFlag x = pushF s.ungrade (WProd.join x) :=
  Ob.ofCuts_eq fun t => by
    rw [atCut_pushF s.embed_ungrade.toPush, WProd.cut_join]
    rfl

theorem pair_boxFlag :
    pair (s.boxFlag x) (s.boxFlag y) = ∑ i, pair (x i) (y i) := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.pair_pushF, WProd.pair_get]
  simp

theorem len_boxFlag : len (s.boxFlag x) = ∑ i, len (x i) := by
  rw [boxFlag_eq_push, s.embed_ungrade.len_pushF, WProd.len_get]
  simp

theorem size_boxFlag_sq : size (s.boxFlag x) ^ 2 = ∑ i, size (x i) ^ 2 := by
  simp only [← pair_self, pair_boxFlag]

theorem gap_boxFlag : gap (s.boxFlag x) (s.boxFlag y) = ∑ i, gap (x i) (y i) := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.gap_pushF, WProd.gap_get]
  simp

theorem dist_boxFlag_sq :
    dist (s.boxFlag x) (s.boxFlag y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.dist_pushF_sq, WProd.dist_sq_get]
  simp

theorem displ_boxFlag :
    displ (s.boxFlag x) (s.boxFlag y) = ∑ i, displ (x i) (y i) := by
  rw [boxFlag_eq_push, boxFlag_eq_push, s.embed_ungrade.displ_pushF, WProd.displ_get]
  simp

theorem pushF_ungrade (z : F s.Gr) :
    pushF s.ungrade z = s.boxFlag (WProd.get z) := by
  rw [boxFlag_eq_push, WProd.join_get]

end

variable [Finite ι] (s : C.Stack ι) (x y : ∀ i, (s.part i).Flag)

theorem atCut_boxFlag (t : ℝ) :
    (s.boxFlag x).atCut t = s.box fun i => (x i).atCut t := by
  let := Fintype.ofFinite ι
  rw [boxFlag_eq_push, atCut_pushF s.embed_ungrade.toPush, WProd.cut_join]
  rfl

theorem map_pr_boxFlag (t : ℝ) (i : ι) :
    (s.pr i).map ((s.boxFlag x).atCut t) = (x i).atCut t := by
  rw [atCut_boxFlag, map_pr_box _ (fun j => (x j).atCut_le t)]

theorem comap_inc_boxFlag (t : ℝ) (i : ι) :
    (s.inc i).comap ((s.boxFlag x).atCut t) = (x i).atCut t := by
  rw [atCut_boxFlag, comap_inc_box _ (fun j => (x j).atCut_le t)]

theorem boxFlag_le : s.boxFlag x ≤ s.boxFlag y ↔ ∀ i, x i ≤ y i := by
  simp only [le_iff_atCut, atCut_boxFlag,
    box_le_box_iff _ (fun i => (x i).atCut_le _)]
  exact forall_comm

theorem boxFlag_inj : s.boxFlag x = s.boxFlag y ↔ ∀ i, x i = y i := by
  simp only [le_antisymm_iff, boxFlag_le, forall_and]

theorem boxFlag_anchor (a : ℝ) :
    s.boxFlag (fun _ => anchor a) = anchor a := by
  refine atCut_ext fun t => ?_
  rw [atCut_boxFlag]
  by_cases t ≤ a <;> simp [atCut_anchor, *]

@[simp] theorem boxFlag_zero : s.boxFlag (fun _ => 0) = 0 := by
  simpa using s.boxFlag_anchor 0

theorem boxFlag_inf :
    s.boxFlag (fun i => x i ⊓ y i) = s.boxFlag x ⊓ s.boxFlag y := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x, s.boxFlag_eq_push y,
    ← s.embed_ungrade.pushF_inf, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_sup :
    s.boxFlag (fun i => x i ⊔ y i) = s.boxFlag x ⊔ s.boxFlag y := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x, s.boxFlag_eq_push y,
    ← s.embed_ungrade.pushF_sup, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_shift (a : ℝ) :
    s.boxFlag (fun i => shift (x i) a) = shift (s.boxFlag x) a := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x,
    ← s.embed_ungrade.toPush.pushF_shift, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_dil (a : ℝ) :
    s.boxFlag (fun i => dil a (x i)) = dil a (s.boxFlag x) := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x,
    ← s.embed_ungrade.toPush.pushF_dil, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_chord (a : I) :
    s.boxFlag (fun i => chord (x i) (y i) a) = chord (s.boxFlag x) (s.boxFlag y) a := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x, s.boxFlag_eq_push y,
    ← s.embed_ungrade.pushF_chord, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_cadd :
    s.boxFlag (fun i => cadd (x i) (y i)) = cadd (s.boxFlag x) (s.boxFlag y) := by
  let := Fintype.ofFinite ι
  rw [s.boxFlag_eq_push x, s.boxFlag_eq_push y,
    ← s.embed_ungrade.pushF_cadd, pushF_ungrade]
  congr 1; funext; simp

theorem boxFlag_clip (a b : ℝ) :
    s.boxFlag (fun i => clip (x i) a b) = clip (s.boxFlag x) a b := by
  refine atCut_ext fun t => ?_
  rw [atCut_boxFlag, atCut_clip, atCut_boxFlag]
  by_cases t ≤ a <;> by_cases t ≤ b <;> simp [atCut_clip, *]

theorem inCap_boxFlag (a b : ℝ) :
    InCap a b (s.boxFlag x) ↔ ∀ i, InCap a b (x i) := by
  change anchor a ≤ s.boxFlag x ∧ _ ↔ _
  rw [← s.boxFlag_anchor, ← s.boxFlag_anchor b, boxFlag_le, boxFlag_le, ← forall_and]
  rfl

theorem simple_boxFlag :
    Simple (s.boxFlag x) ↔ ∀ i, Simple (x i) := by
  simp only [simple_iff_atCut]
  constructor
  · intro h i
    apply (h.image (s.pr i).map).subset
    rintro _ ⟨t, rfl⟩
    exact ⟨_, Set.mem_range_self t, s.map_pr_boxFlag x t i⟩
  · intro h
    apply ((Set.Finite.pi' h).image s.box).subset
    rintro _ ⟨t, rfl⟩
    exact ⟨_, fun _ => Set.mem_range_self t, (s.atCut_boxFlag x t).symm⟩

theorem boxFlag_reindex {κ : Type*} [Finite κ] (e : κ ≃ ι) :
    (s.reindex e).boxFlag (fun i => x (e i)) = s.boxFlag x :=
  atCut_ext fun t => by
    rw [atCut_boxFlag]
    exact (s.reindex_box e _).trans (s.atCut_boxFlag x t).symm

theorem continuous_boxFlag : Continuous s.boxFlag := by
  let := Fintype.ofFinite ι
  rw [funext s.boxFlag_eq_push]
  exact s.embed_ungrade.toPush.continuous_pushF.comp WProd.continuous_join

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
