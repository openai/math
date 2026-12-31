module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.QuotientSeparation
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Limit marking

From the simultaneous marking data of Definition fc:axes:second, its
valid *top label*: extend continuously from cylinder events by rank.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AtlasHinge

open MeasureTheory.Langlands

open ArithmeticIntersections Set _root_.MeasureTheory Topology LieQuotient
open scoped Ac RankMetric Pointwise symmDiff

variable {K : Type} [Group K] [TopologicalSpace K]
  [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]

private structure Event (K : Type) [Group K] [TopologicalSpace K] where
  q : LieQuotient K
  s : Set q.G
  m : MeasurableSet s

private def val (e : Event K) : MeasuredSets (haarProb K) :=
  ⟨_, (map_continuous e.q.proj).measurable e.m⟩

private lemma dense [T2Space K] : DenseRange (val (K := K)) := by
  rw [DenseRange, EMetric.dense_iff]
  rintro ⟨s,hs⟩ ε hε
  have h := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨F,hF,cF,ltF⟩ := hs.exists_isClosed_sdiff_lt (measure_ne_top (haarProb K) s) h
  obtain ⟨G,hG,cG,ltG⟩ := hs.compl.exists_isClosed_sdiff_lt (measure_ne_top (haarProb K) sᶜ) h
  have c : IsCompact (F / G) := by
    change IsCompact (image2 (· / ·) F G)
    rw [← image_prod]
    exact (cF.isCompact.prod cG.isCompact).image (continuous_fst.div' continuous_snd)
  have h1 : 1 ∈ (F / G)ᶜ := by
    rintro ⟨x,hx,y,hy,hxy⟩
    exact hG hy (div_eq_one.mp hxy ▸ hF hx)
  obtain ⟨q,hq⟩ := exists_kernel_subset (c.isClosed.isOpen_compl.mem_nhds h1)
  let e : Event K := ⟨q, _, (cF.isCompact.image (map_continuous q.proj)).measurableSet⟩
  refine ⟨val e, ?_, mem_range_self e⟩
  change haarProb K ((q.proj ⁻¹' (q.proj '' F)) ∆ s) < ε
  refine lt_of_le_of_lt ((measure_mono ?_).trans (measure_union_le _ _))
    ((ENNReal.add_lt_add ltG ltF).trans_eq (ENNReal.add_halves _))
  rintro x (⟨⟨f,hf,hfx⟩,hsx⟩|⟨hsx,hx⟩)
  · exact .inl ⟨hsx, fun hx => hq ((q.proj_eq ..).mp hfx) (div_mem_div hf hx)⟩

  · exact .inr ⟨hsx, fun hf => hx ⟨x,hf,rfl⟩⟩


variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  (l : ∀ q : LieQuotient K, t.Label q.G)
  (valid : ∀ q, (l q).Valid)
  (compat : ∀ {q r} (h : q ≤ r) B w {s}, MeasurableSet s →
    (l q).cell B w s = (l r).cell B w (projOfLE h ⁻¹' s))

private def intersect {X : Type} [MeasurableSpace X] {μ : Measure X}
    (a b : MeasuredSets μ) : MeasuredSets μ := ⟨_, a.2.inter b.2⟩

private theorem continuous_intersect {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] :
    Continuous fun p : MeasuredSets μ × MeasuredSets μ => intersect p.1 p.2 := by
  refine LipschitzWith.continuous (K := 2) (.of_dist_le_mul ?_)
  rintro ⟨a,b⟩ ⟨c,d⟩
  refine le_trans (b := dist a c + dist b d) ?_ ?_
  · apply le_trans _ (measureReal_union_le _ _)
    change μ.real (((a : Set X) ∩ b) ∆ ((c : Set X) ∩ d)) ≤ _
    exact measureReal_mono (by grind)
  · simp only [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)

include compat in
private lemma align (e : Event K) {r : LieQuotient K} (h : e.q ≤ r) (B w) :
    ∃ s, ∃ hs : MeasurableSet s, val e = val ⟨r,s,hs⟩ ∧
      (l e.q).cell B w e.s = (l r).cell B w s := by
  refine ⟨_, (map_continuous (projOfLE h)).measurable e.m, ?_, compat h B w e.m⟩
  apply SetLike.coe_injective
  change e.q.proj ⁻¹' e.s = r.proj ⁻¹' (projOfLE h ⁻¹' e.s)
  ext; simp

include valid in
private lemma val_rank (e : Event K) (B w) :
    rk ((l e.q).cell B w e.s) = (t.S B w).rank * (haarProb K).real (val e) := by
  change _ = _ * (haarProb K).real (e.q.proj ⁻¹' e.s)
  rw [(haarProb_preserving _ e.q.proj_surjective).measureReal_preimage e.m.nullMeasurableSet]
  exact (valid e.q).rank B w e.m

include valid compat in
private lemma extend [T2Space K] [LengthComplete R.G] (B : Box L) (w : ℝ) :
    ∃ f : MeasuredSets (haarProb K) → (t.S B w).Cut,
      Continuous f ∧ ∀ e, f (val e) = (l e.q).cell B w e.s := by
  let := PseudoMetricSpace.induced (val (K := K)) inferInstance
  let c (e : Event K) := (l e.q).cell B w e.s
  have hl : LipschitzWith ⟨(t.S B w).rank,R.rank_nonneg _⟩ c := by
    refine .of_dist_le_mul fun e f => ?_
    suffices gap' : ∀ e f : Event K,
        gap (c e) (c f) = (t.S B w).rank * (haarProb K).real ((val e : Set K) \ val f) by
      rw [dist_eq_rdist, rdist, gap', gap', ← mul_add, ← measureReal_union]
      · exact le_rfl
      · exact disjoint_sdiff_sdiff
      · exact (val f).2.diff (val e).2
    intro a b
    rw [← sub_eq_iff_eq_add.mpr (measureReal_sdiff_add_inter (s := val a) (t := val b)
      (μ := haarProb K) (val b).2).symm, mul_sub, ← val_rank l valid, gap]
    congr 1
    let r := a.q ⊔ b.q
    obtain ⟨s,hs,v₁,c₁⟩ := align l compat a (show a.q ≤ r from le_sup_left) B w
    obtain ⟨u,hu,v₂,c₂⟩ := align l compat b (show b.q ≤ r from le_sup_right) B w
    rw [v₁, v₂, show c a = _ from c₁, show c b = _ from c₂, ← (valid _).inter _ _ hs hu]
    exact val_rank l valid ⟨r, _, hs.inter hu⟩ B w
  have h : IsUniformInducing (val (K := K)) := ⟨rfl⟩
  exact ⟨_, (uniformContinuous_uniformly_extend h dense hl.uniformContinuous).continuous,
    fun e => IsDenseInducing.extend_eq _ hl.continuous _⟩

public section

include valid compat in
/-- Compatible labels extend to a single valid top label. -/
theorem limit [T2Space K] [LengthComplete R.G] :
    ∃ m : t.Label K, m.Valid ∧ ∀ q B w {s}, MeasurableSet s →
      m.cell B w ((q : LieQuotient K).proj ⁻¹' s) = (l q).cell B w s := by
  classical
  choose f cf hf using extend l valid compat
  let m : t.Label K := ⟨fun B w s => if h : MeasurableSet s then f B w ⟨s,h⟩ else ⊥⟩
  have cell B w {s} (h : MeasurableSet s) : m.cell B w s = f B w ⟨s,h⟩ := dite_eq_left h
  refine ⟨m, ⟨?_,?_,?_,?_⟩, ?_⟩
  · intro B w s u hs hu
    suffices h : ∀ x y, f B w (intersect x y) = f B w x ⊓ f B w y by
      rw [cell B w (hs.inter hu), cell B w hs, cell B w hu]
      exact h ⟨s,hs⟩ ⟨u,hu⟩
    refine fun x y => dense.induction_on₂ ?_ ?_ x y
    · exact isClosed_eq ((cf _ _).comp continuous_intersect)
        (((cf _ _).comp continuous_fst).inf ((cf _ _).comp continuous_snd))
    intro a b
    let r := a.q ⊔ b.q
    obtain ⟨s,hs,v₁,-⟩ := align l compat a (show a.q ≤ r from le_sup_left) B w
    obtain ⟨u,hu,v₂,-⟩ := align l compat b (show b.q ≤ r from le_sup_right) B w
    rw [v₁, v₂, hf, hf]
    exact (hf B w ⟨r,_,hs.inter hu⟩).trans ((valid r).inter B w hs hu)
  · intro B w s hs
    rw [cell B w hs]
    refine dense.induction_on
      (p := fun x => rk (f B w x) = (t.S B w).rank * (haarProb K).real x) ⟨s,hs⟩ ?_ ?_
    · exact isClosed_eq (continuous_rk.comp (cf _ _))
        (continuous_const.mul MeasuredSets.lipschitzWith_measureReal.continuous)
    · intro a
      rw [hf]; exact val_rank l valid a B w
  · intro B C w s hCB hs
    rw [cell _ _ hs, cell _ _ hs]
    refine dense.induction_on
      (p := fun x => (t.resG B C w).push (f B w x) ≤ f C w x) ⟨s,hs⟩ ?_ ?_
    · exact isClosed_le ((Mor.continuous_push _).comp (cf _ _)) (cf _ _)
    · intro a
      rw [hf, hf]; exact (valid _).res w hCB a.m
  · intro p B u w s hp hw hs
    rw [cell _ _ hs, cell _ _ hs]
    refine dense.induction_on
      (p := fun x => (t.radSG p B u w).push (f B u x) ≤ f B w x) ⟨s,hs⟩ ?_ ?_
    · exact isClosed_le ((Mor.continuous_push _).comp (cf _ _)) (cf _ _)
    · intro a
      rw [hf, hf]; exact (valid _).rad B hp hw a.m
  · intro q B w s hs
    exact (cell _ _ ((map_continuous _).measurable hs)).trans (hf _ _ ⟨q,s,hs⟩)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.AtlasHinge
