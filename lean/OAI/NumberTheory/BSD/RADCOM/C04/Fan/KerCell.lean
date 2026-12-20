module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KerBoolean
public import Mathlib.Basic.Finite.Prod

/-!
# Cell decomposition of compatible partitions

Given finitely many compatible kernel partitions (kernels from each are
stable under each other partition), form joint kernels/cells by joining a
kernel from each partition. We recover a partition, with exact compatibility
for subfamilies (the cylinder rule).

Proof idea: stable cuts split over individual cells. To detect an inclusion,
we can localize to one summand per partition in turn, thus to a single cell.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L G ι κ : Type*} [Lattice L] [Finite G]
variable {lo hi u v : L} {x : ι → G → L} {s t : Set ι} {i j : ι} {I J : Finset ι}

/-- Stability under a family. -/
structure FamKerStable (lo hi : L) (s : Set ι) (x : ι → G → L) (u : L) : Prop where
  mem : u ∈ Icc lo hi
  stable {i : ι} : i ∈ s → KerStable lo hi (x i) u

/-- Cell summand: meet of the chosen summands. -/
def cellAtom (hi : L) (x : ι → G → L) (I : Finset ι) (g : I → G) : L :=
  fmeet hi I.attach (fun i => kerAtom hi (x i) (g i))

section Cell

variable {g : I → G}

omit [Finite G] in
@[simp] theorem cellKer_le_iff :
    cellKer lo x I g ≤ u ↔ lo ≤ u ∧ ∀ i : I, x i (g i) ≤ u := by simp [cellKer]

theorem le_cellAtom_iff :
    u ≤ cellAtom hi x I g ↔ u ≤ hi ∧ ∀ i : I, u ≤ kerAtom hi (x i) (g i) := by
  simp [cellAtom]

variable (lo hi x I g)

omit [Finite G] in
@[simp] theorem lo_le_cellKer : lo ≤ cellKer lo x I g := self_le_fjoin ..

omit [Finite G] in
theorem le_cellKer (i : I) : x i (g i) ≤ cellKer lo x I g :=
  (cellKer_le_iff.mp le_rfl).2 i

@[simp] theorem cellAtom_le_hi : cellAtom hi x I g ≤ hi := fmeet_le_self ..

theorem cellAtom_le (i : I) : cellAtom hi x I g ≤ kerAtom hi (x i) (g i) :=
  (le_cellAtom_iff.mp le_rfl).2 i

omit [Finite G] in
theorem cellKer_congr {y : ι → G → L} (h : ∀ i ∈ I, ∀ g, x i g = y i g) :
    cellKer lo x I g = cellKer lo y I g :=
  fjoin_congr fun i _ => h i i.property _

omit [Finite G] in
theorem cellKer_upper (hu : lo ≤ u) :
    cellKer u (fun i g => u ⊔ x i g) I g = u ⊔ cellKer lo x I g :=
  eq_of_forall_ge_iff fun v => by
    rw [sup_le_iff, cellKer_le_iff, cellKer_le_iff]
    exact ⟨fun ⟨huv,h⟩ => ⟨huv,hu.trans huv,fun i => le_sup_right.trans (h i)⟩,
      fun ⟨huv,_,h⟩ => ⟨huv,fun i => sup_le huv (h i)⟩⟩

theorem cellAtom_le_of_ne (i : I) {a} (hne : g i ≠ a) :
    cellAtom hi x I g ≤ x i a :=
  (cellAtom_le _ _ _ _ i).trans (kerSet_le _ _ hne.symm)

theorem cellAtom_le_cellKer {g'} (hne : g ≠ g') :
    cellAtom hi x I g ≤ cellKer lo x I g' := by
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ g' i := not_forall.mp (mt funext hne)
  exact (cellAtom_le_of_ne _ _ _ _ i hi).trans (le_cellKer _ _ _ _ i)

end Cell

namespace FamKerStable

theorem reindex (hu : FamKerStable lo hi s x u) {t : Set κ} (f : κ → ι)
    (hf : MapsTo f t s) :
    FamKerStable lo hi t (x ∘ f) u :=
  ⟨hu.mem, fun hi => hu.stable (hf hi)⟩

theorem subset (hu : FamKerStable lo hi s x u) (ht : t ⊆ s) :
    FamKerStable lo hi t x u :=
  hu.reindex id ht

theorem sup (hu : FamKerStable lo hi s x u) (hv : FamKerStable lo hi s x v) :
    FamKerStable lo hi s x (u ⊔ v) :=
  ⟨⟨hu.mem.1.trans le_sup_left, sup_le hu.mem.2 hv.mem.2⟩,
    fun hi => (hu.stable hi).sup (hv.stable hi)⟩

theorem fjoin (hu : FamKerStable lo hi s x u) {S : Finset κ} {f : κ → L}
    (hf : ∀ i ∈ S, FamKerStable lo hi s x (f i)) :
    FamKerStable lo hi s x (fjoin u S f) :=
  fjoin_mem (fun _ _ => sup) hu hf

theorem lower_iff (hu : FamKerStable lo hi s x u) :
    FamKerStable lo u s (fun i g => u ⊓ x i g) v ↔ FamKerStable lo hi s x v ∧ v ≤ u := by
  constructor
  · intro hv
    exact ⟨⟨⟨hv.mem.1, hv.mem.2.trans hu.mem.2⟩, fun hi =>
      ((hu.stable hi).lower_iff.mp (hv.stable hi)).1⟩, hv.mem.2⟩
  · rintro ⟨hv,hle⟩
    exact ⟨⟨hv.mem.1, hle⟩, fun hi => (hu.stable hi).lower_iff.mpr ⟨hv.stable hi, hle⟩⟩

variable [IsModularLattice L]

theorem inf (hu : FamKerStable lo hi s x u) (hv : FamKerStable lo hi s x v) :
    FamKerStable lo hi s x (u ⊓ v) :=
  ⟨⟨le_inf hu.mem.1 hv.mem.1, inf_le_left.trans hu.mem.2⟩,
    fun hi => (hu.stable hi).inf (hv.stable hi)⟩

theorem fmeet (hu : FamKerStable lo hi s x u) {S : Finset κ} {f : κ → L}
    (hf : ∀ i ∈ S, FamKerStable lo hi s x (f i)) :
    FamKerStable lo hi s x (fmeet u S f) :=
  fmeet_mem (fun _ _ => inf) hu hf

theorem kerSet [Finite κ] (hu : FamKerStable lo hi s x u) {S : Set κ} {f : κ → L}
    (hf : ∀ i ∈ S, FamKerStable lo hi s x (f i)) :
    FamKerStable lo hi s x (kerSet u f S) :=
  kerSet_mem (fun _ _ => inf) hu hf

end FamKerStable

namespace KernelPartFam

variable (h : KernelPartFam lo hi s x)
include h

theorem stable_lo : FamKerStable lo hi s x lo :=
  ⟨left_mem_Icc.mpr h.le, fun hi => (h.part hi).stable_lo⟩

theorem stable_hi : FamKerStable lo hi s x hi :=
  ⟨right_mem_Icc.mpr h.le, fun hi => (h.part hi).stable_hi⟩

variable [IsModularLattice L]

theorem famStable (hj : j ∈ s) (g) : FamKerStable lo hi s x (x j g) := by
  refine ⟨(h.part hj).mem g, fun {i} hi => ?_⟩
  obtain rfl|hne := eq_or_ne i j
  · exact (h.part hi).stable g
  · exact h.stable hi hj hne g

theorem reindex {t : Set κ} (f : κ → ι) (hf : MapsTo f t s) :
    KernelPartFam lo hi t (x ∘ f) :=
  ⟨h.le, fun hi => h.part (hf hi), fun hi hj _ g => (h.famStable (hf hj) g).stable (hf hi)⟩

omit [IsModularLattice L] in
theorem subset (ht : t ⊆ s) : KernelPartFam lo hi t x :=
  ⟨h.le, fun hi => h.part (ht hi), fun hi hj => h.stable (ht hi) (ht hj)⟩

theorem lower (hu : FamKerStable lo hi s x u) :
    KernelPartFam lo u s (fun i g => u ⊓ x i g) :=
  ⟨hu.mem.1, fun hi => (h.part hi).lower (hu.stable hi),
    fun hi hj _ g => (hu.lower_iff.mpr ⟨hu.inf (h.famStable hj g), inf_le_left⟩).stable hi⟩

theorem stable_upper_iff (hu : FamKerStable lo hi s x u) :
    FamKerStable u hi s (fun i g => u ⊔ x i g) v ↔ FamKerStable lo hi s x v ∧ u ≤ v := by
  constructor
  · intro hv
    exact ⟨⟨⟨hu.mem.1.trans hv.mem.1, hv.mem.2⟩, fun hi =>
      (((h.part hi).stable_upper_iff (hu.stable hi)).mp (hv.stable hi)).1⟩, hv.mem.1⟩
  · rintro ⟨hv,hle⟩
    exact ⟨⟨hle, hv.mem.2⟩, fun hi =>
      ((h.part hi).stable_upper_iff (hu.stable hi)).mpr ⟨hv.stable hi, hle⟩⟩

theorem upper (hu : FamKerStable lo hi s x u) :
    KernelPartFam u hi s (fun i g => u ⊔ x i g) :=
  ⟨hu.mem.2, fun hi => (h.part hi).upper (hu.stable hi),
    fun hi hj _ g =>
      ((h.stable_upper_iff hu).mpr ⟨hu.sup (h.famStable hj g), le_sup_left⟩).stable hi⟩

theorem stable_kerSet (hi' : i ∈ s) (t) : FamKerStable lo hi s x (kerSet hi (x i) t) :=
  h.stable_hi.kerSet fun g _ => h.famStable hi' g

theorem stable_cellKer (hI : ↑I ⊆ s) (g) :
    FamKerStable lo hi s x (cellKer lo x I g) :=
  h.stable_lo.fjoin fun i _ => h.famStable (hI i.property) _

theorem stable_cellAtom (hI : ↑I ⊆ s) (g) :
    FamKerStable lo hi s x (cellAtom hi x I g) :=
  h.stable_hi.fmeet fun i _ => h.stable_kerSet (hI i.property) _

theorem cellKer_lower (hu : FamKerStable lo hi s x u) (hI : ↑I ⊆ s) (g) :
    cellKer lo (fun i j => u ⊓ x i j) I g = u ⊓ cellKer lo x I g := by
  classical
  unfold cellKer
  generalize I.attach = S
  induction S using Finset.induction_on with
  | empty => rw [fjoin_empty, fjoin_empty, inf_eq_right.mpr hu.mem.1]
  | @insert i S _ ih =>
    have hi' := hI i.property
    have hv := h.stable_lo.fjoin (s := s) (S := S) fun j _ =>
      h.famStable (hI j.property) (g j)
    rw [fjoin_insert, fjoin_insert, ih, sup_comm (x ..),
      ((hu.stable hi').splits (g i)).inf_sup_left ((hv.stable hi').splits _), sup_comm]

theorem cellAtom_inf (hI : ↑I ⊆ s) (g) :
    cellAtom hi x I g ⊓ cellKer lo x I g = lo := by
  rw [← h.cellKer_lower (h.stable_cellAtom hI g) hI]
  refine le_antisymm (cellKer_le_iff.mpr ⟨le_rfl, fun i => ?_⟩) (lo_le_cellKer ..)
  exact (inf_le_inf (cellAtom_le _ _ _ _ i) le_rfl).trans
    ((h.part (hI i.property)).pair (g i)).symm.inf.le

/-- Test the order one cell at a time. -/
theorem le_of_cellAtom (hu : FamKerStable lo hi s x u) (hv : lo ≤ v)
    (hI : ↑I ⊆ s) (hc : ∀ g, u ⊓ cellAtom hi x I g ≤ v) :
    u ≤ v := by
  classical
  by_contra hnot
  have hex (J : Finset ι) (hJ : ↑J ⊆ s) :
      ∃ w ≤ u, FamKerStable lo hi s x w ∧ ¬ w ≤ v ∧
        ∀ j ∈ J, ∃ a, w ≤ kerAtom hi (x j) a := by
    induction J using Finset.induction_on with
    | empty => exact ⟨u, le_rfl, hu, hnot, by simp⟩
    | @insert j J _ ih =>
      rw [Finset.coe_insert, insert_subset_iff] at hJ
      obtain ⟨w, hw, hws, hwv, hwa⟩ := ih hJ.2
      obtain ⟨a, ha⟩ := not_forall.mp
        (mt ((h.part hJ.1).le_of_atom (hws.stable hJ.1) hv) hwv)
      refine ⟨_, inf_le_left.trans hw, hws.inf (h.stable_kerSet hJ.1 _), ha, ?_⟩
      rw [Finset.forall_mem_insert]
      refine ⟨⟨a, inf_le_right⟩, fun k hk => ?_⟩
      obtain ⟨b, hb⟩ := hwa k hk
      exact ⟨b, inf_le_left.trans hb⟩
  obtain ⟨w, hw, hws, hwv, hwa⟩ := hex I hI
  choose g hg using fun i : I => hwa i i.property
  exact hwv ((le_inf hw (le_cellAtom_iff.mpr ⟨hws.mem.2, hg⟩)).trans (hc g))

variable (hI : ↑I ⊆ s)
include hI

theorem stable_cells (c) :
    FamKerStable lo hi s x (kerSet hi (cellKer lo x I) c) :=
  h.stable_hi.kerSet fun _ _ => h.stable_cellKer hI _

theorem cells_le (hv : lo ≤ v) {c}
    (hat : ∀ g, g ∉ c → cellAtom hi x I g ≤ v) :
    kerSet hi (cellKer lo x I) c ≤ v := by
  apply h.le_of_cellAtom (h.stable_cells hI c) hv hI
  intro g
  by_cases hg : g ∈ c
  · rw [inf_comm]
    exact (inf_le_inf le_rfl (kerSet_le _ _ hg)).trans
      ((h.cellAtom_inf hI g).le.trans hv)
  · exact inf_le_right.trans (hat g hg)

theorem kerAtom_cellKer (g) :
    kerAtom hi (cellKer lo x I) g = cellAtom hi x I g :=
  le_antisymm (h.cells_le hI (h.stable_cellAtom hI g).mem.1 (by simp))
    (le_kerSet (cellAtom_le_hi ..) fun _ hg => cellAtom_le_cellKer _ _ _ _ _ (Ne.symm hg))

/-- Joint partition. -/
theorem cell :
    KernelPart lo hi (cellKer lo x I) where
  le := h.le
  mem g := (h.stable_cellKer hI g).mem
  univ := le_antisymm (h.cells_le hI le_rfl (by simp)) (h.stable_cells hI _).mem.1
  sup g := by
    rw [show kerSet _ _ _ = _ from h.kerAtom_cellKer hI g]
    have hk := (h.stable_cellKer hI g).mem
    apply le_antisymm (sup_le hk.2 (cellAtom_le_hi ..))
    apply h.le_of_cellAtom h.stable_hi (hk.1.trans le_sup_left) hI
    intro z
    obtain rfl|hne := eq_or_ne z g
    · exact inf_le_right.trans le_sup_right
    · exact inf_le_right.trans ((cellAtom_le_cellKer _ _ _ _ _ hne).trans le_sup_left)

theorem kerStable_cell (hu : FamKerStable lo hi s x u) :
    KerStable lo hi (cellKer lo x I) u := by
  refine ⟨hu.mem, fun g => ((h.cell hI).pair g).splits hu.mem ?_⟩
  rw [h.kerAtom_cellKer hI]
  have hl := le_inf hu.mem.1 (lo_le_cellKer lo x I g)
  apply h.le_of_cellAtom hu (hl.trans le_sup_left) hI
  intro z
  obtain rfl|hne := eq_or_ne z g
  · exact le_sup_right
  · exact (inf_le_inf le_rfl (cellAtom_le_cellKer _ _ _ _ _ hne)).trans le_sup_left

/-- Cylinder over a single coordinate. -/
theorem kerSet_eval_singleton (i : I) (a) :
    kerSet hi (cellKer lo x I) {g | g i = a} = x i a := by
  have hm := (h.part (hI i.property)).mem a
  refine le_antisymm (h.cells_le hI hm.1 (fun g hg => cellAtom_le_of_ne _ _ _ _ _ hg))
    (le_kerSet hm.2 (fun g hg => ?_))
  rw [← show g i = a from hg]
  exact le_cellKer ..

theorem kerSet_eval (i : I) (t) :
    kerSet hi (cellKer lo x I) {g | g i ∈ t} = kerSet hi (x i) t :=
  kerSet_preimage (fun g : I → G => g i) (h.kerSet_eval_singleton hI i) t

theorem kerStable_cell_iff :
    KerStable lo hi (cellKer lo x I) u ↔ FamKerStable lo hi I x u :=
  ⟨fun hu => ⟨hu.mem, fun {i} hi =>
    (h.cell hI).coarsen_stable (fun g => g ⟨i,hi⟩) (h.kerSet_eval_singleton hI ⟨i,hi⟩) hu⟩,
    (h.subset hI).kerStable_cell (Subset.refl _)⟩

/-- Cylinder formula (also allows permuting or repeating coordinates). -/
theorem kerSet_cylinder {y : κ → G → L} {J : Finset κ}
    (f : J → I) (hf : ∀ j : J, ∀ a, x (f j) a = y j a) (c) :
    kerSet hi (cellKer lo x I) {g | g ∘ f ∈ c} = kerSet hi (cellKer lo y J) c := by
  apply kerSet_preimage (fun g : I → G => g ∘ f)
  intro g'
  apply le_antisymm
  · apply h.cells_le hI (lo_le_cellKer ..)
    intro g hg
    obtain ⟨i, he⟩ : ∃ i, g (f i) ≠ g' i := not_forall.mp (mt funext hg)
    exact (cellAtom_le_of_ne _ _ _ _ _ he).trans ((hf ..).le.trans (le_cellKer _ _ _ _ i))
  · rw [cellKer_le_iff]
    refine ⟨(h.stable_cells hI _).mem.1, fun j => ?_⟩
    rw [← hf]
    apply le_kerSet ((h.part (hI (f j).property)).mem _).2
    intro g hg
    rw [← show g ∘ f = g' from hg]
    exact le_cellKer _ _ _ _ (f j)

theorem kerSet_restrict (hj : J ⊆ I) (c) :
    kerSet hi (cellKer lo x I) {g | (fun j : J => g ⟨j, hj j.property⟩) ∈ c} =
      kerSet hi (cellKer lo x J) c :=
  h.kerSet_cylinder hI (fun j : J => ⟨j, hj j.property⟩) (fun _ _ => rfl) c

theorem kerSet_lower (hu : FamKerStable lo hi s x u) (c) :
    kerSet u (cellKer lo (fun i a => u ⊓ x i a) I) c =
      u ⊓ kerSet hi (cellKer lo x I) c := by
  rw [← (h.kerStable_cell hI hu).lower_kerSet]
  exact kerSet_congr fun _ _ => h.cellKer_lower hu hI _

theorem kerSet_upper (hu : FamKerStable lo hi s x u) (c) :
    kerSet hi (cellKer u (fun i a => u ⊔ x i a) I) c =
      u ⊔ kerSet hi (cellKer lo x I) c := by
  rw [← (h.cell hI).upper_kerSet (h.kerStable_cell hI hu)]
  exact kerSet_congr fun _ _ => cellKer_upper _ _ _ _ hu.mem.1

end KernelPartFam

end OAI.NumberTheory.BSD.RADCOM
