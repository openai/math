module

public import OAI.NumberTheory.BSD.Prob.Label.Proj
public import OAI.NumberTheory.BSD.Cat.DiagSigns
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Labels attached to finite decompositions

`Label.blocks b t` for an abstract block decomposition;
`Diag.label he t` for projectors in a Stage.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj MeasureTheory

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L]
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

namespace Label

section Blocks

variable (b : Blocks L ι) (t : ι → α)

private theorem blocks_measure_apply {u : L} (hu : b.Split u)
    {s : Set α} (hs : MeasurableSet s) :
    (∑ i, ENNReal.ofReal (len (b.block i ⊓ u)) • Measure.dirac (t i)) s =
      ENNReal.ofReal (len (u ⊓ b.mask (t ⁻¹' s))) := by
  classical
  rw [Measure.finsetSum_apply, (hu.inf (b.split_mask _)).len_eq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => len_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inf_left_comm (b.block _) u, b.block_inf_mask]
  by_cases h : t i ∈ s <;> simp [h, inf_comm, Measure.dirac_apply' _ hs]

/-- A label constant on blocks of a finite decomposition. -/
def blocks : Label L α where
  mass := ∑ i, ENNReal.ofReal (len (b.block i)) • Measure.dirac (t i)
  raw s _ := {
    yes := b.mask (t ⁻¹' s)
    no := b.mask (t ⁻¹' s)ᶜ
    inf_eq_bot := by simp [← b.mask_inter]
    sup_eq_top := by simp [← b.mask_union] }
  len_raw {s} hs := by
    simpa using (blocks_measure_apply b t b.split_top hs).symm
  raw_mono h :=
    ⟨b.mono_mask (Set.preimage_mono h), b.mono_mask (compl_le_compl (Set.preimage_mono h))⟩
  raw_univ := by ext <;> simp
  raw_compl hs := by ext <;> simp

theorem blocks_cell_yes {s : Set α} (hs : MeasurableSet s) :
    ((blocks b t).cell s).yes = b.mask (t ⁻¹' s) := by
  rw [← raw_eq _ hs]
  rfl

theorem blocks_cell_no {s : Set α} (hs : MeasurableSet s) :
    ((blocks b t).cell s).no = b.mask (t ⁻¹' s)ᶜ := by
  rw [← raw_eq _ hs]
  rfl

theorem blocks_ev {s : Set α} (hs : MeasurableSet s) :
    (blocks b t).ev s = b.mask (t ⁻¹' s) :=
  blocks_cell_yes b t hs

theorem blocks_preserves {u : L} (hu : b.Split u) : (blocks b t).Preserves u := by
  intro s
  let m := t ⁻¹' toMeasurable (blocks b t).mass s
  change (u ⊓ b.mask m) ⊔ (u ⊓ b.mask mᶜ) = u
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  refine hu.le_iff.mpr fun i => le_inf inf_le_left ?_
  by_cases hi : i ∈ m
  · exact le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans (b.block_le_mask hi)))
  · exact le_sup_of_le_right (le_inf inf_le_right (inf_le_left.trans (b.block_le_mask hi)))

theorem blocks_mass :
    (blocks b t).mass = ∑ i, ENNReal.ofReal (len (b.block i)) • Measure.dirac (t i) :=
  rfl

theorem blocks_massOn {u : L} (hu : b.Split u) :
    (blocks b t).massOn u =
      ∑ i, ENNReal.ofReal (len (b.block i ⊓ u)) • Measure.dirac (t i) := by
  unfold massOn
  split
  · rename_i h
    ext s hs
    rw [h.choose_spec _ hs, blocks_ev _ _ hs, blocks_measure_apply b t hu hs]
  · rename_i h
    refine False.elim (h ⟨∑ i, ENNReal.ofReal (len (b.block i ⊓ u)) • Measure.dirac (t i), ?_⟩)
    intro s hs
    rw [blocks_ev _ _ hs, blocks_measure_apply b t hu hs]

variable [MeasurableSingletonClass α]
variable {E : Type*} [NormedAddCommGroup E]

theorem blocks_integrable (g : α → E) : Integrable g (blocks b t).mass := by
  rw [blocks_mass, integrable_finsetSum_measure]
  exact fun _ _ => (integrable_dirac (by simp)).smul_measure (by simp)

variable [NormedSpace ℝ E] [CompleteSpace E]

theorem blocks_integral_massOn {u : L} (hu : b.Split u) (g : α → E) :
    (∫ a, g a ∂((blocks b t).massOn u)) = ∑ i, len (b.block i ⊓ u) • g (t i) := by
  rw [blocks_massOn b t hu, integral_finsetSum_measure]
  · simp [integral_smul_measure, len_nonneg]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure (by simp)

theorem blocks_integral (g : α → E) :
    (∫ a, g a ∂((blocks b t).mass)) = ∑ i, len (b.block i) • g (t i) := by
  rw [blocks_mass, integral_finsetSum_measure]
  · simp [integral_smul_measure, len_nonneg]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure (by simp)

end Blocks
end Label

variable {β : Type*} [MeasurableSpace β]

theorem Label.blocks_map (b : Blocks L ι) (t : ι → α) {f : α → β} (hf : Measurable f) :
    (blocks b t).map f = blocks b (f ∘ t) := by
  apply Label.ext
  intro s hs
  rw [ev_map _ hf hs, blocks_ev _ _ (hf hs), blocks_ev _ _ hs]
  rfl

namespace Diag

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {e : ι → X.End} (he : Diag e) (t : ι → α)

/-- Label a diagonal decomposition. -/
abbrev label : Label X.Cut α := Label.blocks he.blocks t

theorem label_proj {s : Set α} (hs : MeasurableSet s) :
    (he.label t).proj s = he.mask (t ⁻¹' s) := by
  let a := t ⁻¹' s
  have h : (he.mask a).IsProj (he.mask a).range := ⟨he.mask_idem a, rfl⟩
  apply Cell.proj_eq
  · rw [Label.blocks_cell_yes _ _ hs, blocks_mask]
    exact h
  · rw [Label.blocks_cell_no _ _ hs, blocks_mask, mask_compl]
    exact h.one_sub.range.symm

theorem label_map {f : α → β} (hf : Measurable f) :
    (he.label t).map f = he.label (f ∘ t) :=
  Label.blocks_map _ _ hf

theorem label_coarsen {κ : Type*} [Fintype κ] (p : ι → κ) (f : κ → β) :
    (he.coarsen p).label f = he.label (f ∘ p) := by
  apply Label.ext
  intro s hs
  rw [← Label.range_proj, ← Label.range_proj, label_proj _ _ hs, label_proj _ _ hs,
    coarsen_mask]
  rfl

theorem label_intertwines {d : ι → Y.End} (hd : Diag d) (f : X ⟶ₒ Y)
    (hf : ∀ i, f.comp (e i) = (d i).comp f) :
    (he.label t).Intertwines f (hd.label t) := by
  intro s hs
  rw [Label.blocks_ev _ _ hs, Label.blocks_ev _ _ hs]
  simp only [Blocks.mask, Hom.map_iSup, blocks_block]
  refine iSup_mono fun i => iSup_mono fun _ => ?_
  rw [← Hom.map_top, ← Hom.comp_map, hf, Hom.comp_map]
  exact Hom.map_le_range ..

theorem label_proj_map (f : X.End →+* Y.End) {s : Set α} (hs : MeasurableSet s) :
    ((he.map f).label t).proj s = f ((he.label t).proj s) := by
  rw [label_proj _ _ hs, label_proj _ _ hs, map_mask]

end Diag

namespace Label

variable {C : Stage} [C.Full] {X : C.Obj}

omit [Fintype ι] in
theorem proj_biUnion_finset (x : Label X.Cut α) (I : Finset ι) (s : ι → Set α)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    x.proj (⋃ i ∈ I, s i) = ∑ i ∈ I, x.proj (s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert, Set.union_comm, Finset.sum_insert hi,
      x.proj_union _ (hs i), ih, add_comm]
    simp only [Set.disjoint_iUnion_left]
    intro j hj
    exact hd (fun h => hi (h ▸ hj))

theorem diag_proj (x : Label X.Cut α) (s : ι → Set α)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hu : ∀ᵐ a ∂x.mass, ∃ i, a ∈ s i) :
    Diag (fun i => x.proj (s i)) := by
  apply Diag.of_orth
  · intro i j h
    rw [← x.proj_inter (hs j), Set.disjoint_iff_inter_eq_empty.mp (hd h), x.proj_empty]
  · rw [finsum_eq_sum_of_fintype, ← x.proj_biUnion_finset _ s hs hd, ← x.proj_univ]
    apply congrArg Cell.proj
    apply x.cell_congr
    filter_upwards [hu] with a ha
    have h : a ∈ ⋃ i ∈ Finset.univ, s i := by simpa
    exact propext ⟨fun _ => True.intro, fun _ => h⟩

end Label
end OAI.NumberTheory.BSD
