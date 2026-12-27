module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip

/-! # Height and tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

namespace Arena

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  (a : Arena R Γ)
  {h h' : ℝ} {x : R} {z w : ℂ}

lemma delta_tube (i : a.Cusp) (hz : a.bottom < z.im) (n : ℤ) :
    (a.delta i ^ n) • a.tube i z = a.tube i (z + n * a.width i) :=
  (a.tube_eq hz (by simpa using hz) ..).mpr ⟨rfl,n,rfl,rfl⟩

lemma tube_mem_tail_iff (hh : a.bottom ≤ h) (i : a.Cusp) (hz : a.bottom < z.im) :
    a.tube i z ∈ a.tail h ↔ h < z.im := by
  refine ⟨?_,fun he ↦ ⟨_,_,he,1,(one_smul _ _).symm⟩⟩
  rintro ⟨j,w,hw,g,e⟩
  obtain ⟨_,n,rfl,_⟩ := (a.tube_eq (hh.trans_lt hw) hz j i g).mp e.symm
  simpa using hw

@[simp] lemma smul_mem_tail (g : Γ) : g • x ∈ a.tail h ↔ x ∈ a.tail h := by
  constructor
  · rintro ⟨i,z,hz,k,e⟩
    exact ⟨i,z,hz,g⁻¹*k, by rw [mul_smul, ← e,inv_smul_smul]⟩
  · rintro ⟨i,z,hz,k,rfl⟩
    exact ⟨i,z,hz,g*k, (mul_smul ..).symm⟩

lemma ét_sheet (g : Γ) (i : a.Cusp) (hz : a.bottom < z.im) :
    ÉtAt (fun w ↦ g • a.tube i w) z :=
  (a.ét_smul ..).comp (a.ét_tube _ _ hz)

lemma open_tail (hh : a.bottom ≤ h) : IsOpen (a.tail h) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨i,z,hz,g,rfl⟩
  rw [← (a.ét_sheet g i (hh.trans_lt hz)).map_nhds_eq, mem_map]
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz]
    with w hw using ⟨i,w,hw,g,rfl⟩

lemma antitone_tail : Antitone a.tail := by
  rintro _ _ hh _ ⟨i,z,hz,g,rfl⟩
  exact ⟨i,z,hh.trans_lt hz,g,rfl⟩

lemma tail_strip (hh : a.bottom ≤ h) (hx : x ∈ a.tail h) :
    ∃ i, ∃ z ∈ a.strip i h, ∃ g : Γ, x = g • a.tube i z := by
  obtain ⟨i,z,hz,g,rfl⟩ := hx
  obtain ⟨n,hn⟩ := (existsUnique_add_zsmul_mem_Ico (a.width_pos i) z.re 0).exists
  exact ⟨i,z+n*a.width i,⟨by simpa using hz,by simpa using hn⟩,g * (a.delta i ^ n)⁻¹,
    by rw [← a.delta_tube i (hh.trans_lt hz), mul_smul, inv_smul_smul]⟩

lemma strip_eq (hh : a.bottom ≤ h)
    {i j : a.Cusp} (hz : z ∈ a.strip i h) (hw : w ∈ a.strip j h) {g : Γ}
    (e : g • a.tube i z = a.tube j w) :
    i = j ∧ z = w ∧ g = 1 := by
  obtain ⟨rfl,n,rfl,rfl⟩ := (a.tube_eq (hh.trans_lt hz.1) (hh.trans_lt hw.1) i j g).mp e
  have hn : n = 0 := (existsUnique_add_zsmul_mem_Ico (a.width_pos i) z.re 0).unique
    (by simpa using hw.2) (by simpa using hz.2)
  simp [hn]

lemma strip_inj (hh : a.bottom ≤ h) (i : a.Cusp) :
    InjOn (a.tube i) (a.strip i h) :=
  fun _ hz _ hw e ↦ (a.strip_eq hh hz hw ((one_smul Γ _).trans e)).2.1

lemma measurable_strip (i : a.Cusp) : MeasurableSet (a.strip i h) :=
  (Complex.continuous_im.measurable measurableSet_Ioi).inter (Complex.continuous_re.measurable measurableSet_Ico)

lemma tail_escape {s : Set R} (hs : IsCompact s) :
    ∀ᶠ h in atTop, Disjoint s (a.tail h) := by
  obtain ⟨h,_,he⟩ := a.escape s hs
  filter_upwards [eventually_ge_atTop h] with k hk
  apply disjoint_left.mpr
  rintro _ hx ⟨i,z,hz,g,rfl⟩
  exact he i z (hk.trans_lt hz) g hx

def block (h h' : ℝ) : Set R :=
  ⋃ i, a.tube i '' (Icc 0 (a.width i) ×ℂ Icc h h')

lemma compact_block (hh : a.bottom < h) : IsCompact (a.block h h') :=
  isCompact_iUnion fun i ↦ (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    ((a.ét_tube i).holOn.continuousOn.mono fun _ hz ↦ hh.trans_le hz.2.1)

include a in
lemma locallyFinite {s : Set R} (hs : IsCompact s) :
    LocallyFinite (fun g : Γ ↦ (g • ·) '' s) := by
  let := Surface.locallyCompact R
  intro x
  obtain ⟨t,ht,hx⟩ := exists_compact_mem_nhds x
  refine ⟨t,hx,(a.proper _ (hs.union ht)).subset ?_⟩
  rintro g ⟨_,⟨y,hy,rfl⟩,ht⟩
  exact ⟨y,Or.inl hy,Or.inr ht⟩

lemma closure_tail [T2Space R] (hh : a.bottom ≤ h) (h' : ℝ) (hgt : h < h') :
    closure (a.tail h') ⊆ a.tail h := by
  let := Surface.locallyCompact R
  intro x hx
  obtain ⟨s,hs,hx'⟩ := exists_compact_mem_nhds x
  obtain ⟨k,hk⟩ := (a.tail_escape hs).exists
  let S := ⋃ g : Γ, (g • ·) '' a.block h' k
  have hb := a.compact_block (h':=k) (hh.trans_lt hgt)
  have hS : IsClosed S := (a.locallyFinite hb).isClosed_iUnion fun g ↦
    (hb.image (a.continuous_smul g)).isClosed
  have hxS : x ∈ closure S := by
    rw [mem_closure_iff_frequently] at hx ⊢
    refine (hx.and_eventually (eventually_mem_set.mpr hx')).mono ?_
    rintro y ⟨hy,hy'⟩
    obtain ⟨i,z,⟨hz,hz'⟩,g,rfl⟩ := a.tail_strip ((hh.trans_lt hgt).le) hy
    have hz'' : z.im ≤ k := le_of_not_gt fun h ↦ disjoint_left.mp hk hy' ⟨i,z,h,g,rfl⟩
    exact mem_iUnion.mpr ⟨g,_,mem_iUnion.mpr ⟨i,z,⟨⟨hz'.1,hz'.2.le⟩,hz.le,hz''⟩,rfl⟩,rfl⟩
  rw [hS.closure_eq] at hxS
  obtain ⟨g,y,hy,rfl⟩ := mem_iUnion.mp hxS
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
  exact ⟨i,z,hgt.trans_le hz.2.1,g,rfl⟩

/-- Height clipped below at bottom + 1/2. -/
def height (x : R) : ℝ :=
  Classical.epsilon fun y ↦ a.bottom + 1/2 ≤ y ∧
    ∀ h, a.bottom + 1/2 ≤ h → (x ∈ a.tail h ↔ h < y)

lemma height_spec (x : R) : a.bottom + 1/2 ≤ a.height x ∧
    ∀ h, a.bottom + 1/2 ≤ h → (x ∈ a.tail h ↔ h < a.height x) := by
  refine Classical.epsilon_spec (p:=fun y ↦ a.bottom + 1/2 ≤ y ∧
    ∀ h, a.bottom + 1/2 ≤ h → (x ∈ a.tail h ↔ h < y)) ?_
  by_cases hx : x ∈ a.tail (a.bottom + 1/2)
  · obtain ⟨i,z,hz,g,rfl⟩ := hx
    refine ⟨z.im,hz.le,fun h hh ↦ ?_⟩
    rw [a.smul_mem_tail, a.tube_mem_tail_iff (by linarith : a.bottom ≤ h) i (by linarith)]
  · exact ⟨_,le_rfl,fun h hh ↦ iff_of_false (fun he ↦ hx (a.antitone_tail hh he)) hh.not_gt⟩

lemma height_lb (x : R) : a.bottom + 1/2 ≤ a.height x := (a.height_spec x).1

lemma mem_tail_iff (hh : a.bottom + 1/2 ≤ h) : x ∈ a.tail h ↔ h < a.height x :=
  (a.height_spec x).2 h hh

lemma height_le_iff (hh : a.bottom + 1/2 ≤ h) : a.height x ≤ h ↔ x ∉ a.tail h := by
  rw [a.mem_tail_iff hh, not_lt]

@[simp] lemma height_smul (g : Γ) (x : R) : a.height (g • x) = a.height x := by
  apply le_antisymm
  · rw [a.height_le_iff (a.height_lb _), a.smul_mem_tail, ← a.height_le_iff (a.height_lb _)]
  · rw [a.height_le_iff (a.height_lb _), ← a.smul_mem_tail g, ← a.height_le_iff (a.height_lb _)]

lemma height_tube (i : a.Cusp) (hz : a.bottom < z.im) :
    a.height (a.tube i z) = max (a.bottom + 1/2) z.im := by
  have hh : a.bottom ≤ a.bottom + 1/2 := by linarith
  apply le_antisymm
  · rw [a.height_le_iff (le_max_left ..), a.tube_mem_tail_iff (hh.trans (le_max_left ..)) i hz]
    exact (le_max_right ..).not_gt
  · refine max_le (a.height_lb _) (le_of_not_gt fun h ↦ ?_)
    exact ((a.height_le_iff (a.height_lb _)).mp le_rfl) ⟨i,z,h,1,(one_smul _ _).symm⟩

lemma nice_height [T2Space R] (x : R) : NiceAt a.height x := by
  by_cases hx : x ∈ a.tail a.bottom
  · obtain ⟨i,z,hz,g,rfl⟩ := hx
    apply (a.ét_sheet g i hz).niceAt_comp_iff.mp
    apply ((LipschitzWith.const (a.bottom+1/2)).max Complex.imCLM.lipschitzWith).lipAt.niceAt.congr
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
    rw [Function.comp_apply, a.height_smul, a.height_tube i hw]
    rfl
  · apply (niceAt_const (y:=a.bottom+1/2)).congr
    have hx' : x ∉ closure (a.tail (a.bottom+1/2)) := fun he ↦ hx (a.closure_tail le_rfl _ (by linarith) he)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
    exact le_antisymm (a.height_lb _) ((a.height_le_iff le_rfl).mpr fun h ↦ hy (subset_closure h))

lemma continuous_height [T2Space R] : Continuous a.height := continuous_of_nice a.nice_height

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
