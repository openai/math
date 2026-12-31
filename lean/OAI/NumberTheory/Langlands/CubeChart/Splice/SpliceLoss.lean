module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero
public import OAI.NumberTheory.Langlands.CubeChart.Splice.SpliceHall
import OAI.NumberTheory.Langlands.CubeChart.Splice.SpliceBlur

/-!
# Matching clouds at the fastest resolution

Match indices via overlap of translated cubes (at the fastest resolution,
where both clouds are required to cover). A Hall deficiency yields a cover
using no more than the first cloud's size minus deficiency. Comparing mass
then forces the deficiency's cost to vanish.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.CubeChart.Splice

open MeasureTheory.Langlands

open Set _root_.MeasureTheory Topology Filter
open scoped Finset Classical Pointwise

variable {H : Type} {d : ℕ} [Group H]

public abbrev Link (fixed : Prop) (D C : CubeChart H d) {a b : ℝ}
    (q : Patch H d a a) (p : Patch H d a b) :=
  Seam (fun x y => Blurs fixed D C a (p.center x) (q.center y))

private theorem selfLink (C : CubeChart H d) {a : ℝ} (p : Patch H d a a) (fixed : Prop) :
    ∃ F : Link fixed C C p p, F.n = 0 :=
  ⟨⟨0, ⟨_,Sum.inl_injective⟩, Fin.elim0,
    fun _ _ h => Or.inl (congrArg _ (Sum.inl.inj h)), fun _ i => i.elim0⟩, rfl⟩

variable [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] {ν : Measure H} [ν.IsHaarMeasure] [AEMeasurableLeftTranslations ν]

private theorem tiny_cover (ν : Measure H) [ν.IsHaarMeasure] [AEMeasurableLeftTranslations ν]
    {C D : CubeChart H d} {a b : ℝ} {Ω K : Set H} {fixed : Prop}
    {q : Patch H d a a} {p : Patch H d a b} {also : Prop}
    (hq : Ready Ω K also D D q) (hp : Ready Ω K fixed D C p)
    (h : ¬fixed)
    (kc : IsCompact (C.cube a)) (kd : IsCompact (D.cube a))
    {s : Finset (Fin p.n)} {t : Finset (Fin q.n)} {n : ℕ}
    (e : #s = #t + n)
    (block : ∀ x ∈ s, ∀ y, Blurs fixed D C a (p.center x) (q.center y) → y ∈ t)
    {M : ℝ} (mc : ν.real (C.cube a) ≤ M) (md : ν.real (D.cube a) ≤ M) :
    ν.real Ω ≤ (p.n - n : ℝ) * M := by
  let r := sᶜ
  let A : ↥r ⊕ ↥t → Set H := Sum.elim (fun x => p.center x • C.cube a)
    (fun y => q.center y • D.cube a)
  have k : IsCompact (⋃ j, A j) := by
    apply isCompact_iUnion
    rintro (x|y)
    · exact kc.smul _
    · exact kd.smul _
  have sub : Ω ⊆ ⋃ j, A j := by
    intro z hz
    obtain ⟨x,hx⟩ := hp.forMatch z hz
    by_cases m : x ∈ s
    · obtain ⟨y,hy⟩ := hq.forMatch z hz
      exact mem_iUnion.mpr ⟨.inr ⟨y,block x m y (.inr ⟨h,z,hy,hx⟩)⟩,
        mem_smul_set_iff_inv_smul_mem.mpr hy⟩
    exact mem_iUnion.mpr ⟨.inl ⟨x,Finset.mem_compl.mpr m⟩,
      mem_smul_set_iff_inv_smul_mem.mpr hx⟩
  refine (measureReal_mono sub k.measure_ne_top).trans
    ((measureReal_iUnion_fintype_le A).trans ?_)
  have hcard : (Fintype.card (↥r ⊕ ↥t) : ℝ) = p.n - n := by
    rw [eq_sub_iff_add_eq, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    norm_cast
    rw [add_assoc, ← e]
    simp [r]
  rw [← hcard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  have := AEMeasurableLeftTranslations.invariant ν
  rintro (x|y) _
  · simpa [A, Measure.real, measure_smul] using mc
  · simpa [A, Measure.real, measure_smul] using md

-- upper bound M:=α_i*mass(a), α→1

variable {I : Type*} {l : Filter I} {K : Set H} {Ω : Jordan ν}

private theorem linkFew
    {C D : CubeChart H d} (hc : C.OK ν) (hd : D.OK ν) (ce : C.c = D.c)
    {fixed also : Prop} (h : ¬fixed) {a b : I → ℝ} (ha : Tendsto a l (𝓝[>] 0))
    {q : ∀ i, Patch H d (a i) (a i)} {p : ∀ i, Patch H d (a i) (b i)}
    (hq : SetUp Ω K also D D l q) (hp : SetUp Ω K fixed D C l p) :
    ∃ F : ∀ i, Link fixed D C (q i) (p i),
      Tendsto (fun i => (F i).n * D.mass (a i)) l (𝓝 0) := by
  choose F s t e block using fun i => sew (fun x y =>
    Blurs fixed D C (a i) ((p i).center x) ((q i).center y))
  let M i := max (ν.real (C.cube (a i)) / D.mass (a i)) (ν.real (D.cube (a i)) / D.mass (a i))
  have tm : Tendsto M l (𝓝 1) := by
    simpa only [Function.comp_def,M,mass,div_div,mul_comm _ D.c,ce,max_self,
      div_self D.pos.ne'] using
      (((hc.calibrated.div_const D.c).max (hd.calibrated.div_const D.c)).comp ha)
  let u i := (p i).n * C.mass (a i) - ν.real Ω / M i
  have tu : Tendsto u l (𝓝 0) := by
    simpa using hp.cost.sub ((tendsto_const_nhds (x := ν.real Ω)).div tm one_ne_zero)
  refine ⟨F,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tu ?_ ?_⟩
  · exact (small_pos ha).mono fun _ hi => mul_nonneg (Nat.cast_nonneg _) (D.mass_pos hi).le
  filter_upwards [small_pos ha,tm.eventually (lt_mem_nhds one_pos),
    (small_zero ha).eventually hc.toLocal.compact_cube,
    (small_zero ha).eventually hd.toLocal.compact_cube,
    hq.ready,hp.ready] with i ai mi kc kd hqi hpi
  have den := D.mass_pos ai
  change _ ≤ _ - _
  rw [show C.mass (a i) = D.mass (a i) by rw [mass,mass,ce], le_sub_comm,
    div_le_iff₀ mi, ← sub_mul, mul_assoc, mul_comm (D.mass _)]
  exact tiny_cover ν hqi hpi h kc kd (e i) (block i)
    ((div_le_iff₀ den).mp (le_max_left ..)) ((div_le_iff₀ den).mp (le_max_right ..))

public theorem Plan.link
    {T : Type} {f : T} {C : T → CubeChart H d} {s : I → T → ℝ}
    {p : ∀ t i, Patch H d (s i f) (s i t)}
    (h : Plan ν C f l s)
    (hp : ∀ t, SetUp Ω K (t = f) (C f) (C t) l (p t)) (t : T) :
    ∃ F : ∀ i, Link (t = f) (C f) (C t) (p f i) (p t i),
      Tendsto (fun i => (F i).n * (C f).mass (s i f)) l (𝓝 0) := by
  by_cases ht : t = f
  · subst t
    choose F e using fun i => selfLink (C f) (p f i) (f = f)
    exact ⟨F,by simp [e,tendsto_const_nhds]⟩
  exact linkFew (h.ok t) (h.ok f) (h.c t) ht (h.small f) (hp f) (hp t)

end OAI.NumberTheory.Langlands.CubeChart.Splice
