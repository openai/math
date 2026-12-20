module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Rect
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push

/-!
# External sums of flags in rectangles

The proofs of the pairing formula, interchange (`rectF_cadd`) and flat
extension follow the method of `OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra`.
We work without any positivity or normalization assumption on total
ranks. All flags here can be general (not just finite).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

namespace IsRect
variable {r : L → M → N} (h : IsRect r)
include h

theorem total_eq : total N = total L * total M := by
  simpa only [h.top, total] using h.len ⊤ ⊤

theorem mono {a a' : L} {b b' : M} (ha : a ≤ a') (hb : b ≤ b') : r a b ≤ r a' b' := by
  rw [← inf_eq_left, ← h.inf, inf_eq_left.mpr ha, inf_eq_left.mpr hb]

theorem cross (a : L) (b : M) : r a ⊤ ⊓ r ⊤ b = r a b := by
  rw [← h.inf, inf_top_eq, top_inf_eq]

theorem flip : IsRect (fun b a => r a b) where
  top := h.top
  inf _ _ _ _ := h.inf ..
  len _ _ := (h.len ..).trans (mul_comm ..)

/-- Embedding of the left lattice in the product. -/
theorem embed_left : Embed (total M) (r · ⊤) where
  nonneg := total_nonneg _
  top := h.top
  mono _ _ ha := h.mono ha le_rfl
  len_eq a := (h.len ..).trans (mul_comm ..)
  inf a a' := by rw [← h.inf, inf_idem]

theorem embed_right : Embed (total L) (r ⊤) :=
  h.flip.embed_left

local notation "len₀" => OAI.NumberTheory.HeckeWeil.AR.len

local notation "ℒ" => pushF (r · ⊤)
local notation "ℛ" => pushF (r ⊤)

open MeasureTheory in
private theorem pair_left (x : F L) (z : F N) (c : ℝ)
    (hz : ∀ a : L, pair (indic (r a ⊤)) z = len₀ a * c) :
    pair (ℒ x) z = len₀ x * c := by
  have ht : pair (indic ⊤) z = total L * c := by
    rw [← h.top]
    exact hz ⊤
  rw [← integral_layer_pair, len_eq_cut, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [layer, h.embed_left.toPush.cut_pushF]
  dsimp only
  rw [hz, ht, tailLen, sub_mul, ite_mul, zero_mul]
  rfl

theorem pair_push_push (x : F L) (y : F M) :
    pair (ℒ x) (ℛ y) = len₀ x * len₀ y := by
  apply h.pair_left
  intro a
  rw [pair_comm, mul_comm]
  apply h.flip.pair_left
  intro b
  rw [pair_comm, pair_ind, h.cross, h.len, mul_comm]

theorem rotates_left (x x' : F L) (y : F M) :
    Rotates (ℒ x) (ℒ x') (ℛ y) := by
  rw [Rotates, ← h.embed_left.pushF_cadd, h.pair_push_push, h.pair_push_push,
    h.pair_push_push, len_cadd, add_mul]

theorem rotates_right (y y' : F M) (x : F L) :
    Rotates (ℛ y) (ℛ y') (ℒ x) :=
  h.flip.rotates_left y y' x

theorem rotates_rectF (x x' : F L) (y y' : F M) :
    Rotates (rectF r x y) (ℒ x') (ℛ y') := by
  have h₁ := (h.rotates_right y y' (cadd x x')).cycle.cycle
  rw [h.embed_left.pushF_cadd] at h₁
  rw [rectF, Rotates, move_cadd (h.rotates_left x x' y), h₁,
    h.rotates_left x x' y', (h.rotates_right y y' x).cycle.cycle]
  ring

theorem rectF_cadd (x x' : F L) (y y' : F M) :
    rectF r (cadd x x') (cadd y y') =
      cadd (rectF r x y) (rectF r x' y') := by
  rw [rectF, h.embed_left.pushF_cadd, h.embed_right.pushF_cadd]
  have h₁ := (h.rotates_right y y' (cadd x x')).cycle.cycle.assoc
  rw [h.embed_left.pushF_cadd] at h₁
  rw [← h₁, ← move_cadd (h.rotates_left x x' y)]
  exact (h.rotates_rectF x x' y y').assoc

theorem pair_rectF (x x' : F L) (y y' : F M) :
    pair (rectF r x y) (rectF r x' y') =
      total M * pair x x' + total L * pair y y' + len₀ x * len₀ y' + len₀ x' * len₀ y := by
  have hh := (h.rotates_rectF x x' y y').cycle
  rw [rectF] at hh
  rw [rectF, rectF, pair_comm, hh,
    pair_comm (ℒ x'), pair_comm (ℛ y'), (h.rotates_left x' x y).cycle,
    (h.rotates_right y y' x).cycle.cycle, pair_comm (ℛ y),
    h.pair_push_push, h.pair_push_push, h.embed_left.pair_pushF, h.embed_right.pair_pushF]
  ring

theorem len_rectF (x : F L) (y : F M) :
    len₀ (rectF r x y) = total M * len₀ x + total L * len₀ y := by
  rw [rectF, len_cadd, h.embed_left.len_pushF, h.embed_right.len_pushF]

theorem rectF_zero_right (x : F L) : rectF r x 0 = ℒ x := by
  rw [rectF, h.embed_right.toPush.pushF_zero, cadd_zero]

theorem rectF_zero_left (y : F M) : rectF r 0 y = ℛ y := by
  rw [rectF, h.embed_left.toPush.pushF_zero, zero_cadd]

theorem rectF_zero : rectF r 0 0 = 0 := by
  rw [h.rectF_zero_left, h.embed_right.toPush.pushF_zero]

theorem dil_rectF (t : ℝ) (x : F L) (y : F M) :
    dil t (rectF r x y) = rectF r (dil t x) (dil t y) := by
  rw [rectF, dil_cadd, rectF, h.embed_left.toPush.pushF_dil, h.embed_right.toPush.pushF_dil]

theorem chord_rectF (x x' : F L) (y y' : F M) (t : unitInterval) :
    chord (rectF r x y) (rectF r x' y') t =
      rectF r (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, h.dil_rectF, h.dil_rectF, h.rectF_cadd]

theorem size_rectF_sq (x : F L) (y : F M) :
    size (rectF r x y) ^ 2 =
      total M * size x ^ 2 + total L * size y ^ 2 + 2 * (len₀ x * len₀ y) := by
  rw [rectF, size_sq_cadd, h.embed_left.size_pushF_sq, h.embed_right.size_pushF_sq,
    h.pair_push_push]

theorem dist_rectF_sq (x x' : F L) (y y' : F M) :
    dist (rectF r x y) (rectF r x' y') ^ 2 =
      total M * dist x x' ^ 2 + total L * dist y y' ^ 2 +
        2 * ((len₀ x - len₀ x') * (len₀ y - len₀ y')) := by
  rw [dist_sq_eq, h.size_rectF_sq, h.size_rectF_sq, h.pair_rectF, dist_sq_eq, dist_sq_eq]
  ring

section
variable {L' M' N' : Type*} [RankLat L'] [RankLat M'] [RankLat N']
  {r' : L' → M' → N'} (h' : IsRect r')
include h'

/-- Naturality of external sum under grading. -/
theorem pushF_rectF {f : L → L'} {g : M → M'} {k : N → N'} {a b : ℝ}
    (hf : Grade a f) (hg : Grade b g) (hk : Grade (a*b) k)
    (sq : ∀ A B, k (r A B) = r' (f A) (g B)) (x : F L) (y : F M) :
    pushF k (rectF r x y) = rectF r' (pushF f x) (pushF g y) := by
  have hx : pushF k (ℒ x) = pushF (r' · ⊤) (pushF f x) := by
    refine cut_ext fun t => ?_
    rw [hk.toPush.cut_pushF, h.embed_left.toPush.cut_pushF, sq,
      h'.embed_left.toPush.cut_pushF, hf.toPush.cut_pushF, hg.top]
  have hy : pushF k (ℛ y) = pushF (r' ⊤) (pushF g y) := by
    refine cut_ext fun t => ?_
    rw [hk.toPush.cut_pushF, h.embed_right.toPush.cut_pushF, sq,
      h'.embed_right.toPush.cut_pushF, hg.toPush.cut_pushF, hf.top]
  rw [rectF, rectF, ← hx, ← hy]
  apply hk.toPush.pushF_cadd
  rw [dist_sq_eq, dist_sq_eq, hk.size_pushF_sq, hk.size_pushF_sq, hx, hy,
    h'.pair_push_push, h.pair_push_push, hf.len_pushF, hg.len_pushF]
  ring

end

section

variable {K R S : Type*} [RankLat K] [RankLat R] [RankLat S]
  {s : N → K → R} {r' : M → K → S} {s' : L → S → R}

theorem rectF_assoc (hs : IsRect s) (hr' : IsRect r') (hs' : IsRect s')
    (ha : ∀ U V W, s (r U V) W = s' U (r' V W))
    (x : F L) (y : F M) (z : F K) :
    rectF s (rectF r x y) z = rectF s' x (rectF r' y z) := by
  unfold rectF
  rw [hs.embed_left.pushF_cadd, hs'.embed_right.pushF_cadd,
    (hs.rotates_left _ _ _).assoc]
  congr 1
  · refine cut_ext fun t => ?_
    rw [hs.embed_left.toPush.cut_pushF, h.embed_left.toPush.cut_pushF, ha, hr'.top,
      hs'.embed_left.toPush.cut_pushF]
  · congr 1
    · refine cut_ext fun t => ?_
      rw [hs.embed_left.toPush.cut_pushF, h.embed_right.toPush.cut_pushF, ha,
        hs'.embed_right.toPush.cut_pushF, hr'.embed_left.toPush.cut_pushF]
    · refine cut_ext fun t => ?_
      rw [hs.embed_right.toPush.cut_pushF, hs'.embed_right.toPush.cut_pushF,
        hr'.embed_right.toPush.cut_pushF, ← ha, h.top]

end

theorem exists_maxFlat {X : Set (F L)} {Y : Set (F M)}
    (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F N), MaxFlat Z ∧ (∀ x ∈ X, ℒ x ∈ Z) ∧ (∀ y ∈ Y, ℛ y ∈ Z) := by
  let W := {z | ∃ x ∈ X, ∃ y ∈ Y, rectF r x y = z}
  suffices hw : ConeFlat W by
    obtain ⟨Z,hsub,hZ⟩ := hw.exists_max
    exact ⟨Z,hZ, fun x hx => hsub ⟨x,hx,0,hY.zero_mem,h.rectF_zero_right _⟩,
      fun y hy => hsub ⟨0,hX.zero_mem,y,hy,h.rectF_zero_left _⟩⟩
  constructor
  · exact ⟨0,hX.zero_mem,0,hY.zero_mem,h.rectF_zero⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩ t
    exact ⟨_,hX.dil_mem hx t,_,hY.dil_mem hy t,(h.dil_rectF ..).symm⟩
  · rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨x',hx',y',hy',rfl⟩
    exact ⟨_,hX.cadd_mem hx hx',_,hY.cadd_mem hy hy',h.rectF_cadd ..⟩
  · rintro _ _ _ ⟨x,hx,y,hy,rfl⟩ ⟨x',hx',y',hy',rfl⟩ ⟨u,hu,v,hv,rfl⟩
    rw [← h.rectF_cadd,h.pair_rectF,h.pair_rectF,h.pair_rectF,hX.linear hx hx' hu,
      hY.linear hy hy' hv,len_cadd,len_cadd]
    ring

open MeasureTheory MeasurableSpace Set

section
omit h

private theorem pair_prod {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (he : ∀ a b c d : ℝ, κ ((Ici a ×ˢ Ici b) ×ˢ (Ici c ×ˢ Ici d)) =
        μ (Ici a ×ˢ Ici b) * ν (Ici c ×ˢ Ici d)) : κ = μ.prod ν := by
  let C : Set (Set ℝ) := range Ici
  let D := image2 (· ×ˢ ·) C C
  have s : IsCountablySpanning C := by
    refine ⟨fun n => Ici (-(n:ℝ)), fun _ => ⟨_,rfl⟩, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (-x)
    exact mem_iUnion_of_mem n (mem_Ici.mpr (neg_le.mp hn.le))
  have g := (borel_eq_generateFrom_Ici ℝ).symm
  have gd : generateFrom D = _ := generateFrom_eq_prod g g s s
  have pd : IsPiSystem D := isPiSystem_Ici.prod isPiSystem_Ici
  let span (u : Measure (ℝ × ℝ)) [IsFiniteMeasure u] : u.FiniteSpanningSetsIn D :=
    ⟨fun n => Ici (-(n:ℝ)) ×ˢ Ici (-(n:ℝ)), fun _ => mem_image2_of_mem ⟨_,rfl⟩ ⟨_,rfl⟩,
      fun _ => measure_lt_top .., eq_univ_of_forall fun x => by
        obtain ⟨n,hn⟩ := exists_nat_gt (-min x.1 x.2)
        exact mem_iUnion_of_mem n (le_min_iff.mp (neg_le.mp hn.le))⟩
  symm
  apply Measure.prod_eq_generateFrom gd gd pd pd (span μ) (span ν)
  rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ _ ⟨_,⟨c,rfl⟩,_,⟨d,rfl⟩,rfl⟩
  exact he ..


private def scores (x x' : F L) (ω : F L → ℝ) : ℝ × ℝ := (ω x, ω x')

private theorem mscores (x x' : F L) : Measurable (scores x x') :=
  (measurable_pi_apply x).prodMk (measurable_pi_apply x')

open Filter

private theorem pair_box {X : Set (F L)} {μ} (hX : MaxFlat X) (hμ : ScoreLaw X μ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) (a b : ℝ) :
    ind (X := F L) (cut x a ⊓ cut x' b) ∈ X ∧
    seen (cut x a ⊓ cut x' b) =ᵐ[μ] scores x x' ⁻¹' (Ici a ×ˢ Ici b) := by
  have hu := hX.cut_mem hx a
  have hv := hX.cut_mem hx' b
  exact ⟨hX.patch.inf_mem hu hv, (hμ.seen_inf hu hv).trans
    ((hμ.seen_cut hx a).inter (hμ.seen_cut hx' b))⟩

private theorem mass_box {X : Set (F L)} {μ} (hX : MaxFlat X) (hμ : ScoreLaw X μ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) (a b : ℝ) :
    μ.map (scores x x') (Ici a ×ˢ Ici b) =
      ENNReal.ofReal (len₀ (cut x a ⊓ cut x' b)) := by
  have := hμ.finite
  obtain ⟨hi,he⟩ := pair_box hX hμ hx hx' a b
  rw [Measure.map_apply (mscores ..) (measurableSet_Ici.prod measurableSet_Ici),
    ← measure_congr he, ← ofReal_measureReal, hμ.measure_seen hi, one_mul]

end

/-- In any common flat containing the four pushed flags, the joint
score law is the product of the left and right pair laws. -/
theorem quad_scores {X : Set (F L)} {μ} (hX : MaxFlat X) (hμ : ScoreLaw X μ)
    {Y : Set (F M)} {ν} (hY : MaxFlat Y) (hν : ScoreLaw Y ν)
    {Z : Set (F N)} {κ} (hZ : MaxFlat Z) (hκ : ScoreLaw Z κ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) (hl : ℒ x ∈ Z) (hl' : ℒ x' ∈ Z)
    {y y'} (hy : y ∈ Y) (hy' : y' ∈ Y) (hr : ℛ y ∈ Z) (hr' : ℛ y' ∈ Z) :
    κ.map (fun ω => ((ω (ℒ x), ω (ℒ x')), (ω (ℛ y), ω (ℛ y')))) =
      (μ.map (fun ω => (ω x, ω x'))).prod (ν.map (fun ω => (ω y, ω y'))) := by
  have := hμ.finite
  have := hν.finite
  have := hκ.finite
  let p := scores (ℒ x) (ℒ x')
  let q := scores (ℛ y) (ℛ y')
  change κ.map (fun ω => (p ω, q ω)) = (μ.map (scores x x')).prod (ν.map (scores y y'))
  apply pair_prod
  intro a b c d
  rw [Measure.map_apply ((mscores ..).prodMk (mscores ..))
      ((measurableSet_Ici.prod measurableSet_Ici).prod (measurableSet_Ici.prod measurableSet_Ici)),
    mass_box hX hμ hx hx', mass_box hY hν hy hy', ← ENNReal.ofReal_mul (len_nonneg _)]
  change κ (p ⁻¹' (Ici a ×ˢ Ici b) ∩ q ⁻¹' (Ici c ×ˢ Ici d)) = _
  obtain ⟨hlm,hle⟩ := pair_box hZ hκ hl hl' a b
  obtain ⟨hrm,hre⟩ := pair_box hZ hκ hr hr' c d
  rw [← measure_congr ((hκ.seen_inf hlm hrm).trans (hle.inter hre)), ← ofReal_measureReal,
    hκ.measure_seen (hZ.patch.inf_mem hlm hrm), one_mul]
  rw [h.embed_left.toPush.cut_pushF, h.embed_left.toPush.cut_pushF,
    h.embed_right.toPush.cut_pushF, h.embed_right.toPush.cut_pushF,
    ← h.embed_left.inf, ← h.embed_right.inf, h.cross, h.len]

omit h in
private theorem diff_map {X : Set (F L)} {μ} (hμ : ScoreLaw X μ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) :
    (μ.map (scores x x')).map (fun z => z.2 - z.1) = displ x x' := by
  rw [Measure.map_map (by fun_prop) (mscores ..)]
  simpa [Function.comp_def, scores] using hμ.map_diff hx hx'

theorem displ_rectF (x x' : F L) (y y' : F M) :
    displ (rectF r x y) (rectF r x' y') = (displ x x').conv (displ y y') := by
  obtain ⟨X,hX,hx,hx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨Y,hY,hy,hy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z,hZ,hL,hR⟩ := h.exists_maxFlat hX.flat hY.flat
  obtain ⟨μ,hμ⟩ := hX.scores
  obtain ⟨ν,hν⟩ := hY.scores
  obtain ⟨κ,hκ⟩ := hZ.scores
  have := hμ.finite
  have := hν.finite
  let f := fun ω => (scores (ℒ x) (ℒ x') ω, scores (ℛ y) (ℛ y') ω)
  have hf : Measurable f := (mscores ..).prodMk (mscores ..)
  have hfq : κ.map f = (μ.map (scores x x')).prod (ν.map (scores y y')) :=
    h.quad_scores hX hμ hY hν hZ hκ hx hx' (hL _ hx) (hL _ hx')
      hy hy' (hR _ hy) (hR _ hy')
  have he : κ.map (fun ω => ω (rectF r x' y') - ω (rectF r x y)) =
      displ (rectF r x y) (rectF r x' y') := by
    simpa [rectF] using hκ.map_diff (hZ.flat.cadd_mem (hL _ hx) (hR _ hy))
      (hZ.flat.cadd_mem (hL _ hx') (hR _ hy'))
  rw [← he, ← diff_map hμ hx hx', ← diff_map hν hy hy', Measure.conv,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← hfq, Measure.map_map (by fun_prop) hf, Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [hκ.ae_cadd (hL _ hx) (hR _ hy), hκ.ae_cadd (hL _ hx') (hR _ hy')] with ω e e'
  change ω _ - ω _ = (ω (ℒ x') - ω (ℒ x)) + (ω (ℛ y') - ω (ℛ y))
  rw [rectF, rectF, e, e']
  ring

theorem marginal_rectF (x : F L) (y : F M) :
    displ 0 (rectF r x y) = (displ 0 x).conv (displ 0 y) := by
  rw [← h.rectF_zero, h.displ_rectF]

end IsRect
end OAI.NumberTheory.BSD.RADCOM
