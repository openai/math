module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.WideDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan

/-!
# Rapid bounds on a realized entire pair
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3 Vol Paired Dyad

variable {P : Probe} [P.Saturated]

namespace P3.Vol

/-- Strong uniform approximation ⇒ the numerical rapid approximation. -/
lemma wide_of {I : Type} {X Y : Ban ℂ P} {f : I → (X ⟶ Y)}
    {D : I → RankDeck Y} (h : Strong (fun _ => 0) (fun _ => 0) D f) : WideApprox f := by
  obtain ⟨R, _, w⟩ := h.approximate
  let r := Envelope.poly (R.comp (Bound.Growth.id^3))
  refine ⟨r, r.below, 1, ENNReal.one_ne_top, .of_forall fun n i => ?_⟩
  obtain ⟨a, ha, h, _⟩ := w i ((2^n)^3) (by positivity)
  refine ⟨_, (Ban.range a).ι, ?_, fun Z p e hp => ?_⟩
  · simpa [r, Envelope.poly, max_eq_right (show (0:ℝ) ≤ 2^n by positivity)] using! ha
  · have he : a ≫ p = 0 := by
      rw [← Ban.factorRange_ι a, Category.assoc, e, Limits.comp_zero]
    have k := ocost_comp (f i - a) p (0 - (2^n)^3 - 1) 0
    rw [Preadditive.sub_comp, he, sub_zero, hp, add_zero, add_zero] at k
    exact (ocost_mono _ (by linarith [overshoot_le_drive n, drive_cube n])).trans (k.trans h)

lemma StrongEntire.wide {X Y : Entire (Ban ℂ P)} {f : X ⟶ Y} {D}
    (h : StrongEntire D f.series) (R : ℝ) :
    WideApprox (fun z : {z : ℂ // ‖z‖ ≤ R} => (Entire.eval z.val).map f) :=
  wide_of (h.eval (fun z => z.property))

end P3.Vol

namespace P4.Fold

structure RapidBounds (A : Pair (Entire (Ban ℂ P)) ℤ) : Prop where
  coeff_prices (z r : ℂ) (t : Tag) : CoeffPrices (fun j => (coeffPert A z r j).get t)
  pivot_soft : ∃ b > 0, Soft (fun i => ell ‖i.2‖) (fun i => Course b i.2 - |(i.1:ℝ)|)
    (fun i : ℤ × ℂ => (Entire.eval i.2).map (A.blocks.p i.1) - 𝟙 _)
  steps_eval (z : ℂ) : Steps (pπ (baseSeq A.R)) (A.map (Entire.eval z)).blocks
    ((foldPair A).map (Entire.eval z)).blocks
  wide_fold (r : ℝ) t i : WideApprox (fun z : {z : ℂ // ‖z‖ ≤ r} =>
    (Entire.eval z.val).map (((foldPair A).blocks - Blocks.basic _).get t i))

variable {A : Pair (Entire (Ban ℂ P)) ℤ} {D : DeckPile (baseSeq A.R)} {b : ℝ}

lemma RapidBounds.wide (h : RapidBounds A) (r : ℝ) :
    WidePair (fun z : {w : ℂ | ‖w‖ ≤ r} => (foldPair A).map (Entire.eval z.val)) := by
  intro t i
  have w := h.wide_fold r t i
  simp_rw [← Blocks.map_get, Blocks.map_sub, Blocks.map_basic] at w
  exact w

lemma PairBounds.rapidBounds (h : PairBounds A D b) : RapidBounds A where
  coeff_prices := h.rapid.lane_prices
  pivot_soft := ⟨b, h.pos, ((h.course .p).soft.of_le (fun i => by
      linarith [abs_nonneg (i.1:ℝ)])).congr fun i => by
    change (Entire.eval i.2).map (A.blocks.p i.1 - 𝟙 _) = _
    rw [Functor.map_sub, CategoryTheory.Functor.map_id]⟩
  steps_eval := h.rapid.steps_eval
  wide_fold r t i := (h.rapid.fold_strong t i).wide r

end P4.Fold
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
