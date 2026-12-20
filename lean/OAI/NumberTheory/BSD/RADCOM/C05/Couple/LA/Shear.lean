module

public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Atom
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.SlotBasic

/-!
# Shear invariance for atomic slots

The three shears all reduce to a comparison criterion: suppose that changing
the active slot preserves width on a tangent space where the spectator
width of **one** color vanishes, and this tangent space doesn't change.
Make the spectator width large on that color to get its response high.
On the other color make it very small to avoid paying anything on the tangent
space. Then compare by total monotonicity after increasing the new active
slot an arbitrarily small amount and adding large spectator width.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology
open scoped Classical

namespace ShearProof

variable {k : Kinds} {ad : Slot k → Prop} {v : Slot k → Slot k → ℝ}
variable {L L' M M' R : Slot k}

theorem scale (M : Slot k) {q : ℚ} (hq : 0 < q) :
    ∃ N, M.Same N ∧ N.width = (q : ℝ) • M.width :=
  ⟨_, Slot.rewidth_strict
    (by rw [Rat.cast_smul_eq_qsmul]; exact M.valid_width.rat_smul q)
    (M.width.strict_smul_self (by positivity))⟩

/-- Boost response while keeping width tiny on the tangent space. -/
theorem boost (r : Response ad v) (h : ad (M + R)) (c : Bool)
    {s : Shape k} (hs : M.shape.Fits s) (ε : ℝ) (he : 0 < ε) :
    ∃ N, M.Same N ∧ (M.shape.part c).I.TLe N.width (ε • s.I) ∧
      1 - ε ≤ v N R := by
  obtain ⟨x, hx, hx'⟩ := (Shape.fits_iff_strict.mp hs).smul he
  obtain ⟨q, hq, hqx⟩ := exists_rat_btwn hx
  obtain ⟨B, hb, hbw⟩ := scale M (show 0 < q by exact_mod_cast hq)
  have hbs : B.width ≤ ε • s.I := by
    rw [hbw]
    refine le_trans ?_ hx'
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr hqx.le) M.nonneg
  obtain ⟨N, hn, hp, hv⟩ := r.cofinal (r.change h (hb.add_right R)) c ε he
  refine ⟨N, hb.trans hn, ?_, hv⟩
  refine HMat.TLe.trans ?_ (.of_le hbs)
  have split (B : Slot k) : (B.shape.part c).I + (B.shape.part (!c)).I = B.width :=
    congrArg Shape.I (B.shape.part_add_part_not c)
  rw [← split, ← split B, hp]
  refine HMat.TLe.add ?_ (.refl ..)
  exact (HMat.teq_zero_of_rowLE (((hb.trans hn).symm.shape.part c).fits)).tle.trans
    (.of_le (B.shape.part c).nonneg)

variable [HMat.RegionTheory]

theorem comparison (r : Response ad v) (h : ad (L + M + R))
    (hs : (L + M).Same (L' + M')) (c : Bool)
    (hm : (M.shape.part c).Fits M'.shape)
    (ht : M'.width.TLe L.width L'.width) :
    v L (M + R) ≤ v L' (M' + R) := by
  by_contra! hgt
  let d := v L (M + R) - v L' (M' + R)
  have hd : 0 < d := sub_pos.mpr hgt
  let δ (x : ℝ) := L'.width.relDelta ((1 + 2*x) • L'.width)
  have hc : Continuous δ := by
    unfold δ
    rw [← funext (HMat.capacity_zero_cost L'.width)]
    exact (HMat.isCost_zero L'.nonneg).continuous_capacity.comp (by fun_prop)
  have h0 : δ 0 < 1 + d/2 := by
    simpa [δ, HMat.relDelta_self L'.nonneg] using half_pos hd
  obtain ⟨a, b, ⟨ha, hb⟩, hg⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {x | δ x < 1 + d/2} ∈ 𝓝 0 from hc.continuousAt (gt_mem_nhds h0))
  obtain ⟨e, he, he'⟩ := exists_rat_btwn (lt_min hb (half_pos hd))
  obtain ⟨heb, hed⟩ := lt_min_iff.mp he'
  have hδ : δ (e : ℝ) < 1 + d/2 := hg ⟨ha.trans he, heb⟩
  have heQ : 0 < e := by exact_mod_cast he
  obtain ⟨Y, hy, hyw⟩ := scale L' (show 0 < 1 + 2*e by positivity)
  push_cast at hyw
  let I := (L' + M').width
  obtain ⟨N, hn, hnt, hnv⟩ := boost r (M := M) (R := L + R)
    (by rwa [← add_assoc, add_comm M]) c
    ((Shape.fits_add_right L.shape M.shape).trans hs.shape.fits) e he
  have hn' := (hn.symm.add_left L).trans hs
  have hcst : I.IsCost M'.width :=
    ⟨(L' + M').nonneg, M'.nonneg, Shape.fits_add_right _ _⟩
  have hz : (L'.width + (e : ℝ) • I).mat.RowLE I.mat :=
    QMat.RowLE.add (Shape.fits_add_left L'.shape M'.shape) ((QMat.RowLE.refl _).smul _)
  have hev := hcst.eventually_le_padding hn'.shape.fits hz
    (ht.add (hnt.mono hm)) he
  obtain ⟨u, hu⟩ := eventually_atTop.mp hev
  obtain ⟨t, ht⟩ := exists_rat_gt (max u 0)
  have ht0 : 0 < t := by exact_mod_cast (max_lt_iff.mp ht).2
  obtain ⟨P, hp, hpw⟩ := scale M' (show 0 < 2*e+t by positivity)
  have hle : (L + N).width ≤ (Y + P).width := by
    refine (hu t (max_lt_iff.mp ht).1.le).trans_eq ?_
    rw [Slot.width_add Y, hyw, hpw]
    push_cast
    change L'.width + (e : ℝ) • (L'.width + M'.width) +
      (e : ℝ) • (L'.width + M'.width) + _ = _
    module
  have h1 : v L (M + R) - e ≤ v Y (M' + R) := by
    have ha := r.change h ((hn.add_left L).add_right R)
    have hsame := hn'.trans (hy.add hp)
    have hb := r.change ha (hsame.add_right R)
    rw [r.spectator (by rwa [← add_assoc]) (hn.add_right R),
      ← r.spectator (by rwa [← add_assoc]) (hp.symm.add_right R)]
    refine le_trans ?_ ((r.split_lower ha).trans ((r.mono ha hsame hle).trans (r.split_upper hb)))
    linarith only [hnv]
  have ha : ad (L' + (M' + R)) := by
    rw [← add_assoc]; exact r.change h (hs.add_right R)
  have hly : L'.width ≤ Y.width := by
    rw [hyw, add_smul, one_smul]
    exact le_add_of_nonneg_right (smul_nonneg (by positivity) L'.nonneg)
  have hdef := r.deficit ha hy hly
  rw [hyw] at hdef
  change _ ≤ δ _ * _ at hdef
  obtain ⟨hlo, hhi⟩ := r.bounds (r.change ha (hy.add_right _))
  have h2 := hdef.trans (mul_le_mul_of_nonneg_right hδ.le (sub_nonneg.mpr hhi))
  linarith only [h1, h2, hed, mul_nonneg hd.le hlo,
    show d = v L (M + R) - v L' (M' + R) from rfl]

theorem invariant (r : Response ad v) (h : ad (L + M + R))
    (hs : (L + M).Same (L' + M')) (c : Bool)
    (hm : (M.shape.part c).I = (M'.shape.part c).I)
    (ht : (M.shape.part c).I.TEq L.width L'.width) :
    v L (M + R) = v L' (M' + R) := by
  have h1 : (M.shape.part c).Fits M'.shape :=
    (Shape.ext hm).symm ▸ M'.shape.part_fits c
  have h2 : (M'.shape.part c).Fits M.shape :=
    Shape.ext hm ▸ M.shape.part_fits c
  exact le_antisymm (comparison r h hs c h1 (ht.mono h1).tle)
    (comparison r (r.change h (hs.add_right R)) hs.symm c h2
      (ht.symm.mono (M.shape.part_fits c)).tle)

variable [AtomAPI] (a b : AtomPair k)

def z : AtomPair k :=
  ⟨a.x, a.y + b.y, a.x_graded, a.y_graded.add b.y_graded⟩

def w : AtomPair k :=
  ⟨b.x - a.x, b.y, b.x_graded.sub a.x_graded, b.y_graded⟩

omit [HMat.RegionTheory] in
theorem first_same (t : ℚ) (Z : Slot k)
    (hi : (Z + a.slot t + b.slot 1).Independent) :
    (Z + a.slot t + b.slot 1).Same (Z + (z a b).slot t + (w a b).slot 1) := by
  rw [add_assoc] at hi
  rw [add_assoc, add_assoc]
  apply Slot.Same.add_left
  apply Slot.Same.of_fits hi.right
  · let T := ((z a b).slot t).shape + ((w a b).slot 1).shape
    have hz (c) : ((z a b).row c).RowLE T.I.mat :=
      ((z a b).le_row t c).trans (Shape.fits_add_left _ _)
    have hw (c) : ((w a b).row c).RowLE T.I.mat :=
      ((w a b).le_row 1 c).trans (Shape.fits_add_right _ _)
    refine Shape.add_fits_iff.mpr ⟨a.fits _ ?_, b.fits _ ?_⟩
    · rintro (_|_)
      · exact hz false
      · simpa [T, z, w, AtomPair.row] using (hz true).sub (hw true)
    · rintro (_|_)
      · simpa [T, z, w, AtomPair.row] using (hw false).add (hz false)
      · exact hw true
  · apply HMat.ext
    simp only [Slot.pair_add, AtomPair.slot_pair, HMat.mat_add, AtomPair.mat_pair,
      z, w, QMat.adj_add, QMat.adj_sub, QMat.add_mul, QMat.sub_mul, QMat.mul_add, QMat.mul_sub]
    abel
  · simp only [Slot.size_add, AtomPair.slot_size]

omit [HMat.RegionTheory] in
theorem teq (Z : Slot k) {t : ℚ} (ht : 0 < t) (s : QRow ℕ)
    (h : ∀ x : QCol ℕ, s * x = 0 → a.x * x = b.x * x ∧ a.y * x = b.y * x) :
    s.sq.TEq (Z + a.slot t).width (Z + b.slot t).width := by
  intro x hx
  have hle : s.RowLE s.sq.mat := QMat.rowLE_gram.mpr (.refl _)
  obtain ⟨h1, h2⟩ := h x (hle.mul_eq_zero hx)
  simp only [Slot.width_add, AtomPair.slot_width _ ht, AtomPair.width,
    ← Rat.cast_smul_eq_qsmul ℝ, HMat.add_quad, HMat.smul_quad, QMat.sq_quad, h1, h2]

variable {Z : Slot k} {t : ℚ}

theorem first (r : Response ad v) (ht : 0 < t)
    (h : ad (Z + a.slot t + b.slot 1 + R)) :
    v (Z + a.slot t) (b.slot 1 + R) =
      v (Z + (z a b).slot t) ((w a b).slot 1 + R) := by
  apply invariant r h (first_same a b t Z (r.independent h).left) true
  · rw [AtomPair.part_width, AtomPair.part_width]
    rfl
  · rw [AtomPair.part_width]
    apply teq _ _ _ ht
    intro x hx
    change b.y * x = 0 at hx
    simp [z, QMat.add_mul, hx]

theorem swap (r : Response ad v) (ht : 0 < t)
    (h : ad (Z + a.slot t + b.slot 1 + R)) :
    v (Z + a.slot t) (b.slot 1 + R) = v (Z + b.slot t) (a.slot 1 + R) := by
  have hs : (Z + a.slot t + b.slot 1).Same (Z + b.slot t + a.slot 1) := by
    rw [add_right_comm Z (a.slot t)]
    exact ((b.same _ _).add_left Z).add (a.same _ _)
  have h' := r.change h (hs.add_right R)
  have hf := first_same a b t Z (r.independent h).left
  have hg := first_same b a t Z (r.independent h').left
  rw [first _ _ r ht h, first _ _ r ht h']
  apply invariant r (r.change h (hf.add_right R)) (hf.symm.trans (hs.trans hg)) false
  · rw [AtomPair.part_width, AtomPair.part_width]
    change (b.x - a.x).sq = (a.x - b.x).sq
    rw [← neg_sub, QMat.sq_neg]
  · rw [AtomPair.part_width]
    apply teq _ _ _ ht
    intro x hx
    change (b.x - a.x) * x = 0 at hx
    rw [QMat.sub_mul, sub_eq_zero] at hx
    exact ⟨hx.symm, congrArg (· * x) (add_comm a.y b.y)⟩

theorem block (r : Response ad v) {ι : Type} (a b : ι → AtomPair k)
    (t : ι → ℚ) (ht : ∀ i, 0 < t i) (s : Finset ι)
    (h : ad (Z + (∑ i ∈ s, (a i).slot (t i)) + (∑ i ∈ s, (b i).slot 1) + R)) :
    v (Z + ∑ i ∈ s, (a i).slot (t i)) ((∑ i ∈ s, (b i).slot 1) + R) =
      v (Z + ∑ i ∈ s, (b i).slot (t i)) ((∑ i ∈ s, (a i).slot 1) + R) := by
  induction s using Finset.induction_on generalizing Z R with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi] at h ⊢
    let A := ∑ i ∈ s, (a i).slot (t i)
    let B := ∑ i ∈ s, (b i).slot 1
    have h1 : ad (Z + A + (a i).slot (t i) + (b i).slot 1 + (B + R)) := by
      rw [add_right_comm Z, add_assoc Z, ← add_assoc _ B, add_assoc _ _ B]
      exact h
    have h2 := r.change h1
      (((((a i).same _ 1).add_left _).add ((b i).same _ (t i))).add_right _)
    have h3 : ad (Z + (b i).slot (t i) + A + B + ((a i).slot 1 + R)) := by
      convert h2 using 1
      ac_rfl
    rw [← add_assoc Z, add_right_comm Z, add_assoc ((b i).slot 1),
      swap _ _ r (ht i) h1, add_right_comm Z, add_left_comm ((a i).slot 1) B, ih h3,
      add_assoc Z, add_assoc ((a i).slot 1), add_left_comm ((a i).slot 1)]

end ShearProof

public theorem shear [HMat.RegionTheory] [AtomAPI] : Shear where
  swap r a b _ ht Z R h := ShearProof.swap a b r ht
    (r.change h ((((a.same _ _).add_left Z).add_right _).add_right R))
  block {k} _ _ r {ι} _ a b t ht R h := by
    have g : (∑ i, (a i).slot 1).Same (∑ i, (a i).slot (t i)) :=
      .sum fun i _ => (a i).same _ _
    have h' := r.change h ((g.add_right _).add_right R)
    simpa only [zero_add] using ShearProof.block (Z := 0) (R := R)
      r a b t ht Finset.univ (by rwa [zero_add])

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
