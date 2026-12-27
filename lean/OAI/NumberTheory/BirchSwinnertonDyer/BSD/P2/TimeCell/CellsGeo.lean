module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Axis

/-! Geometry and refinement API for time cells. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BSD.P2
namespace TimeCell

variable (c : TimeCell)

/-- Band on the cell's color with time coordinate in s. -/
def band (s : Set ℝ) : Set TimeAxis := {z | z.t ∈ s ∧ c.F.res z.g = c.g}

lemma mem_band {s : Set ℝ} {z : TimeAxis} :
    z ∈ c.band s ↔ z.t ∈ s ∧ c.F.res z.g = c.g := Iff.rfl

lemma set_eq_band : c.set = c.band (Ico c.a c.b) := rfl

lemma a_lt_mid : c.a < c.mid := by unfold mid; linarith [c.lt]
lemma mid_lt_b : c.mid < c.b := by unfold mid; linarith [c.lt]

@[simp] lemma center_mem : c.center ∈ c.set :=
  ⟨⟨c.a_lt_mid.le,c.mid_lt_b⟩, c.res_center_g⟩

lemma nonempty_set : c.set.Nonempty := ⟨_,c.center_mem⟩

lemma preimage_localSet : c.F.resTime ⁻¹' c.localSet = c.set := rfl
lemma resTime_mem_iff (z) : c.F.resTime z ∈ c.localSet ↔ z ∈ c.set := Iff.rfl

/-- Fiber over the cell's color. -/
def fiber : Set GQ := c.F.res ⁻¹' {c.g}

lemma isClopen_fiber : IsClopen c.fiber :=
  (isClopen_discrete _).preimage c.F.continuous_res

lemma band_eq_preimage (s : Set ℝ) :
    c.band s = TimeType.homeo ⁻¹' (s ×ˢ c.fiber) := rfl


lemma measurableSet_band {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet (c.band s) := by
  rw [band_eq_preimage]
  exact (hs.prod c.isClopen_fiber.1.measurableSet).preimage TimeType.homeo.measurable

lemma measurableSet_set : MeasurableSet c.set := c.measurableSet_band measurableSet_Ico

lemma closure_band (s : Set ℝ) : closure (c.band s) = c.band (closure s) := by
  rw [band_eq_preimage, band_eq_preimage, ← Homeomorph.preimage_closure, closure_prod_eq,
    c.isClopen_fiber.isClosed.closure_eq]

lemma interior_band (s : Set ℝ) : interior (c.band s) = c.band (interior s) := by
  rw [band_eq_preimage, band_eq_preimage, ← Homeomorph.preimage_interior, interior_prod_eq,
    c.isClopen_fiber.isOpen.interior_eq]

lemma isCompact_band {s : Set ℝ} (hs : IsCompact s) : IsCompact (c.band s) := by
  rw [band_eq_preimage, Homeomorph.isCompact_preimage]
  exact hs.prod c.isClopen_fiber.isClosed.isCompact

lemma closure_set : closure c.set = c.band (Icc c.a c.b) := by
  rw [set_eq_band, closure_band, closure_Ico c.lt.ne]

lemma interior_set : interior c.set = c.band (Ioo c.a c.b) := by
  rw [set_eq_band, interior_band, interior_Ico]

lemma mem_closure_set (z) : z ∈ closure c.set ↔ z.t ∈ Icc c.a c.b ∧ c.F.res z.g = c.g := by
  rw [closure_set, mem_band]

lemma mem_interior_set (z) : z ∈ interior c.set ↔ z.t ∈ Ioo c.a c.b ∧ c.F.res z.g = c.g := by
  rw [interior_set, mem_band]


lemma isCompact_closure_set : IsCompact (closure c.set) := by
  rw [closure_set]
  exact c.isCompact_band isCompact_Icc

lemma closure_interior_set : closure (interior c.set) = closure c.set := by
  rw [interior_set, closure_band, closure_Ioo c.lt.ne, closure_set]

@[simp] lemma center_mem_interior : c.center ∈ interior c.set := by
  rw [mem_interior_set]
  exact ⟨⟨c.a_lt_mid,c.mid_lt_b⟩, c.res_center_g⟩

lemma abs_t_sub_mid_le {z} (hz : z ∈ closure c.set) : |z.t - c.mid| ≤ c.dur / 2 := by
  obtain ⟨hl,hr⟩ := ((c.mem_closure_set _).mp hz).1
  rw [abs_le, mid, dur]
  constructor <;> linarith

section Translate
variable (u : TimeAxis)

@[simp] lemma translate_F : (c.translate u).F = c.F := rfl
-- Avoid `simp` on `translate_g`? type changes via `translate_F`.
lemma translate_g : (c.translate u).g = (c.g * c.F.res u.g : c.F.G) := rfl
@[simp] lemma translate_a : (c.translate u).a = c.a + u.t := rfl
@[simp] lemma translate_b : (c.translate u).b = c.b + u.t := rfl

@[simp] lemma translate_dur : (c.translate u).dur = c.dur := by simp [dur]
@[simp] lemma translate_mass : (c.translate u).mass = c.mass := by simp [mass]


@[simp] lemma translate_mid : (c.translate u).mid = c.mid + u.t := by
  rw [mid, mid, translate_a, translate_b]
  ring

@[simp] lemma mul_mem_translate_set (z) : z*u ∈ (c.translate u).set ↔ z ∈ c.set := by
  simp [mem_set, translate]

@[simp] lemma mul_mem_closure_translate_set (z) :
    z*u ∈ closure (c.translate u).set ↔ z ∈ closure c.set := by
  simp [mem_closure_set, translate]

lemma mem_translate_set (z) : z ∈ (c.translate u).set ↔ z/u ∈ c.set := by
  rw [← mul_mem_translate_set c u, div_mul_cancel]

lemma mem_closure_translate_set (z) :
    z ∈ closure (c.translate u).set ↔ z/u ∈ closure c.set := by
  rw [← mul_mem_closure_translate_set c u, div_mul_cancel]

@[simp] lemma disjoint_translate_set (d : TimeCell) :
    Disjoint (c.translate u).set (d.translate u).set ↔ Disjoint c.set d.set := by
  constructor
  · intro h
    rw [Set.disjoint_left]
    exact fun z hz hz' => h.notMem_of_mem_left ((c.mul_mem_translate_set u z).mpr hz)
      ((d.mul_mem_translate_set u z).mpr hz')
  · intro h
    rw [Set.disjoint_left]
    exact fun z hz hz' => h.notMem_of_mem_left ((c.mem_translate_set u z).mp hz)
      ((d.mem_translate_set u z).mp hz')

end Translate


@[simp] lemma refines_self : c.Refines c := ⟨le_rfl, subset_rfl⟩

variable {c} {d e : TimeCell}

private lemma ker_eq (F : Level) : F.res.ker = F.toIntermediateField.fixingSubgroup := by
  ext g
  exact (F.field.mem_fixingSubgroup_iff g).symm

lemma refines_iff_subset : c.Refines d ↔ c.set ⊆ d.set := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Level.le_iff, ← InfiniteGalois.fixedField_fixingSubgroup c.F.toIntermediateField,
    IntermediateField.le_iff_le, ← ker_eq, ← ker_eq]
  intro g hg
  rw [MonoidHom.mem_ker] at *
  have hx := h (show c.center * (⟨0,g⟩ : TimeAxis) ∈ c.set by
    rw [mem_set, TimeType.mul_t, add_zero, TimeType.mul_g, map_mul, hg, mul_one]
    exact c.center_mem)
  have he := (h c.center_mem).2
  rw [mem_set, TimeType.mul_g, map_mul, he] at hx
  exact mul_left_cancel (hx.2.trans (mul_one _).symm)


lemma Refines.le (h : c.Refines d) : d.F ≤ c.F := h.1
lemma Refines.subset (h : c.Refines d) : c.set ⊆ d.set := h.2

lemma Refines.bounds (h : c.Refines d) : d.a ≤ c.a ∧ c.b ≤ d.b := by
  rw [← Ico_subset_Ico_iff c.lt]
  intro t ht
  exact (h.2 (show (⟨t,c.center.g⟩ : TimeAxis) ∈ c.set from ⟨ht,c.res_center_g⟩)).1

lemma Refines.dur_le (h : c.Refines d) : c.dur ≤ d.dur :=
  sub_le_sub h.bounds.2 h.bounds.1

lemma Refines.color (h : c.Refines d) : Level.restr h.le c.g = d.g := by
  rw [← c.res_center_g, Level.restr_res]
  exact (h.2 c.center_mem).2

lemma refines_of (h : d.F ≤ c.F) (ha : d.a ≤ c.a) (hb : c.b ≤ d.b)
    (hg : Level.restr h c.g = d.g) : c.Refines d := by
  refine ⟨h, fun z hz => ⟨Ico_subset_Ico ha hb hz.1, ?_⟩⟩
  rw [← Level.restr_res h, hz.2, hg]

lemma Refines.trans (h : c.Refines d) (k : d.Refines e) : c.Refines e :=
  ⟨k.1.trans h.1, h.2.trans k.2⟩

lemma Refines.translate (h : c.Refines d) (u : TimeAxis) : (c.translate u).Refines (d.translate u) :=
  ⟨h.1, fun _ hz => (d.mem_translate_set _ _).mpr (h.2 ((c.mem_translate_set _ _).mp hz))⟩


lemma Refines.antisymm (h : c.Refines d) (k : d.Refines c) : c = d := by
  have hF := le_antisymm k.le h.le
  have ha := le_antisymm k.bounds.1 h.bounds.1
  have hb := le_antisymm h.bounds.2 k.bounds.2
  have hg := h.color
  obtain ⟨F,g,a,b,l⟩ := c
  obtain ⟨F',g',a',b',l'⟩ := d
  dsimp at hF ha hb hg
  subst F' a' b'
  rw [Level.restr_rfl] at hg
  cases hg
  rfl

lemma set_injective : Function.Injective TimeCell.set := by
  intro c d h
  exact (refines_iff_subset.mpr h.subset).antisymm (refines_iff_subset.mpr h.symm.subset)

lemma disjoint_of_le (h : c.b ≤ d.a) : Disjoint c.set d.set :=
  Set.disjoint_left.mpr fun _ hc hd => (hc.1.2.trans_le h).not_ge hd.1.1

lemma disjoint_iff (h : d.F ≤ c.F) : Disjoint c.set d.set ↔
    c.b ≤ d.a ∨ d.b ≤ c.a ∨ Level.restr h c.g ≠ d.g := by
  constructor
  · intro hcd
    by_contra! hn
    obtain ⟨h₁,h₂,hg⟩ := hn
    apply hcd.notMem_of_mem_left (a := ⟨max c.a d.a,c.center.g⟩)
    · exact ⟨⟨le_max_left .., max_lt c.lt h₁⟩, c.res_center_g⟩
    · refine ⟨⟨le_max_right .., max_lt h₂ d.lt⟩, ?_⟩
      change d.F.res c.center.g = d.g
      rw [← Level.restr_res h, c.res_center_g, hg]
  · rintro (h₁ | h₂ | hg)
    · exact disjoint_of_le h₁
    · exact (disjoint_of_le h₂).symm
    rw [Set.disjoint_left]
    intro z hc hd
    apply hg
    rw [← hc.2, Level.restr_res, hd.2]


/-! ## Finite subdivision -/

lemma finite_with_ends (F : Level) {E : Set ℝ} (hE : E.Finite) :
    {d : TimeCell | d.F = F ∧ d.a ∈ E ∧ d.b ∈ E}.Finite := by
  refine Set.Finite.of_finite_image (f := fun d => (F.res d.center.g,d.a,d.b)) ?_ ?_
  · apply ((Set.finite_univ (α := F.G)).prod (hE.prod hE)).subset
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨mem_univ _,hd.2⟩
  · rintro ⟨F',g,a,b,l⟩ ⟨hF,_⟩ ⟨F'',g',a',b',l'⟩ ⟨hF',_⟩ he
    dsimp at hF hF'
    subst F' F''
    simp only [Prod.mk.injEq] at he
    have hg : g = g' := (res_center_g ⟨F,g,a,b,l⟩).symm.trans
      (he.1.trans (res_center_g ⟨F,g',a',b',l'⟩))
    rcases he.2 with ⟨ha,hb⟩
    subst g' a' b'
    rfl


private def Adj (E : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ E ∧ b ∈ E ∧ ∀ x ∈ E, x ≤ a ∨ b ≤ x

private lemma exists_adj {E : Finset ℝ} {a b t : ℝ} (ha : a ∈ E) (hb : b ∈ E) (ht : t ∈ Ico a b) :
    ∃ a' b', Adj E a' b' ∧ t ∈ Ico a' b' := by
  obtain ⟨a',ha',hmax⟩ := (E.filter (· ≤ t)).exists_max_image id
    ⟨a, Finset.mem_filter.mpr ⟨ha,ht.1⟩⟩
  obtain ⟨b',hb',hmin⟩ := (E.filter (t < ·)).exists_min_image id
    ⟨b, Finset.mem_filter.mpr ⟨hb,ht.2⟩⟩
  rw [Finset.mem_filter] at ha' hb'
  refine ⟨a',b',⟨ha'.1,hb'.1,?_⟩,ha'.2,hb'.2⟩
  intro x hx
  rcases le_or_gt x t with h | h
  · exact .inl (hmax x (Finset.mem_filter.mpr ⟨hx,h⟩))
  · exact .inr (hmin x (Finset.mem_filter.mpr ⟨hx,h⟩))

private lemma refines_adj {E : Finset ℝ} (h : c.F ≤ d.F) (ha : c.a ∈ E) (hb : c.b ∈ E)
    (hd : Adj E d.a d.b) (hn : ¬ Disjoint d.set c.set) : d.Refines c := by
  rw [disjoint_iff h] at hn
  push Not at hn
  exact refines_of h ((hd.2.2 _ ha).resolve_right hn.1.not_ge)
    ((hd.2.2 _ hb).resolve_left hn.2.1.not_ge) hn.2.2


private theorem exists_grid (F : Level) (s : Finset TimeCell)
    (hs : ∀ c ∈ s, c.F ≤ F) (E : Finset ℝ) (hE : ∀ c ∈ s, c.a ∈ E ∧ c.b ∈ E) :
    ∃ t : Finset TimeCell,
      (∀ d ∈ t, d.F = F ∧ Adj E d.a d.b ∧ ∃ c ∈ s, d.Refines c) ∧
      Set.PairwiseDisjoint (t : Set TimeCell) TimeCell.set ∧
      (∀ c ∈ s, ∀ d ∈ t, Disjoint d.set c.set ∨ d.Refines c) ∧
      (∀ c ∈ s, c.set ⊆ ⋃ d ∈ t, d.set) := by
  let T := {d : TimeCell | d.F = F ∧ Adj E d.a d.b ∧ ∃ c ∈ s, d.Refines c}
  have hT : T.Finite := (finite_with_ends F E.finite_toSet).subset fun d hd =>
    ⟨hd.1,hd.2.1.1,hd.2.1.2.1⟩
  refine ⟨hT.toFinset, fun d hd => hT.mem_toFinset.mp hd, ?_, ?_, ?_⟩
  · intro c hc d hd hne
    change Disjoint c.set d.set
    obtain ⟨hc,hc',_⟩ := hT.mem_toFinset.mp hc
    obtain ⟨hd,hd',_⟩ := hT.mem_toFinset.mp hd
    by_contra hn
    have r := refines_adj (hd.trans hc.symm).le hd'.1 hd'.2.1 hc' hn
    have r' := refines_adj (hc.trans hd.symm).le hc'.1 hc'.2.1 hd' (fun h => hn h.symm)
    exact hne (r.antisymm r')

  · intro c hc d hd
    obtain ⟨hd,hd',_⟩ := hT.mem_toFinset.mp hd
    exact or_iff_not_imp_left.mpr
      (refines_adj ((hs _ hc).trans hd.ge) (hE _ hc).1 (hE _ hc).2 hd')
  · intro c hc z hz
    obtain ⟨a,b,hadj,hz'⟩ := exists_adj (hE _ hc).1 (hE _ hc).2 hz.1
    let d : TimeCell := ⟨F,F.res z.g,a,b,hz'.1.trans_lt hz'.2⟩
    have hz' : z ∈ d.set := ⟨hz',rfl⟩
    have hn : ¬ Disjoint d.set c.set := fun h => h.notMem_of_mem_left hz' hz
    have hr := refines_adj (d := d) (hs c hc) (hE _ hc).1 (hE _ hc).2 hadj hn
    exact mem_iUnion₂.mpr ⟨d,hT.mem_toFinset.mpr ⟨rfl,hadj,c,hc,hr⟩,hz'⟩

/-- Simultaneous refinement, with arbitrarily small duration. -/
theorem exists_partition (F : Level) (s : Finset TimeCell)
    (hs : ∀ c ∈ s, c.F ≤ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset TimeCell,
      (∀ d ∈ t, d.F = F ∧ d.dur ≤ ε ∧ ∃ c ∈ s, d.Refines c) ∧
      Set.PairwiseDisjoint (t : Set TimeCell) TimeCell.set ∧
      (∀ c ∈ s, ∀ d ∈ t, Disjoint d.set c.set ∨ d.Refines c) ∧
      (∀ c ∈ s, c.set ⊆ ⋃ d ∈ t, d.set) := by
  have hK : IsCompact (⋃ c ∈ s, Icc c.a c.b) := s.isCompact_biUnion fun _ _ => isCompact_Icc
  obtain ⟨k,_,hk,hcover⟩ := hK.finite_cover_balls (half_pos hε)
  let E := s.image TimeCell.a ∪ s.image TimeCell.b ∪ hk.toFinset
  obtain ⟨t,ht,ht'⟩ := exists_grid F s hs E (fun c hc =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))⟩)
  refine ⟨t, ?_, ht'⟩
  intro d hd
  obtain ⟨hF,hA,c,hc,hr⟩ := ht d hd
  refine ⟨hF, ?_, c, hc, hr⟩
  have hm : d.mid ∈ Icc c.a c.b :=
    ⟨hr.bounds.1.trans d.a_lt_mid.le, d.mid_lt_b.le.trans hr.bounds.2⟩

  obtain ⟨x,hx,hball⟩ := mem_iUnion₂.mp (hcover (mem_iUnion₂.mpr ⟨c,hc,hm⟩))
  rw [Metric.mem_ball, Real.dist_eq, mid, abs_lt] at hball
  rw [dur]
  rcases hA.2.2 _ (Finset.mem_union_right _ (hk.mem_toFinset.mpr hx)) with h | h <;>
    linarith only [hball.1,hball.2,h]

theorem exists_refine (c : TimeCell) {F : Level} (h : c.F ≤ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset TimeCell,
      (∀ d ∈ t, d.F = F ∧ d.dur ≤ ε ∧ d.Refines c) ∧
      Set.PairwiseDisjoint (t : Set TimeCell) TimeCell.set ∧
      (⋃ d ∈ t, d.set) = c.set := by
  obtain ⟨t,ht,hdj,_,hcov⟩ := exists_partition F {c} (by simpa) hε
  simp only [Finset.mem_singleton, exists_eq_left] at ht
  exact ⟨t,ht,hdj,Subset.antisymm
    (iUnion₂_subset fun d hd => (ht d hd).2.2.subset) (hcov c (by simp))⟩


theorem exists_refine_level (c : TimeCell) {F : Level} (h : c.F ≤ F) :
    ∃ t : Finset TimeCell,
      (∀ d ∈ t, d.F = F ∧ d.a = c.a ∧ d.b = c.b ∧ d.Refines c) ∧
      Set.PairwiseDisjoint (t : Set TimeCell) TimeCell.set ∧
      (⋃ d ∈ t, d.set) = c.set := by
  obtain ⟨t,ht,hdj,_,hcov⟩ := exists_grid F {c} (by simpa) {c.a,c.b} (by simp)
  simp only [Finset.mem_singleton, exists_eq_left] at ht
  refine ⟨t,?_,hdj,Subset.antisymm
    (iUnion₂_subset fun d hd => (ht d hd).2.2.subset) (hcov c (by simp))⟩
  intro d hd
  obtain ⟨hF,⟨ha,hb,_⟩,hr⟩ := ht d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  exact ⟨hF, ha.resolve_right (d.lt.trans_le hr.bounds.2).ne,
    hb.resolve_left (hr.bounds.1.trans_lt d.lt).ne', hr⟩

end TimeCell
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
