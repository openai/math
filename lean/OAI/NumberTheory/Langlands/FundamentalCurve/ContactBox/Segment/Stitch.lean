module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Segment.Offer
public import OAI.NumberTheory.Langlands.Calls
public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.Probability.Langlands.CallConvolution

/-!
# Stitching from convolution of displacement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open _root_.MeasureTheory Set Filter

namespace Segment

open Geometry.Langlands

variable {H M c d : ℝ} {L R S : Segment H}

private lemma pin (x : S.W) (f : ℝ → ℝ) (a : ℝ)
    (hf : ∀ t ∈ Icc 0 H, f t = a*t) :
    (∫ t, f t ∂displacement S.o x.val) = rk x * a := by
  have h₁ : ∀ᵐ t ∂displacement S.o x.val, 0 ≤ t := by
    rw [le_ae_displacement, shift_zero]
    exact x.lower
  have h₂ : ∀ᵐ t ∂displacement S.o x.val, t ≤ H := (ae_displacement_le ..).mpr x.upper
  rw [integral_congr_ae (g := fun t => a*t) ((h₁.and h₂).mono fun t => hf t),
    integral_const_mul, integral_displacement, mul_comm]
  rfl

namespace Sewn

def Convolution (T : Sewn L R S) :=
  ∀ x x' y y', displacement (T.mul x y) (T.mul x' y') =
    displacement x x' ∗ displacement y y'

namespace Convolution

open Probability.Langlands

variable {T : Sewn L R S} (h : T.Convolution)

include h

lemma swap : T.swap.Convolution := by
  intro y y' x x'
  rw [swap_mul, swap_mul, h, Measure.conv_comm]

lemma disintegrate (x x' y y' s) :
    gap (T.mul x y) (shift (T.mul x' y') s) =
      ∫ t, gap y (shift y' (s-t)) ∂displacement x' x := by
  rw [← callPayoff_displacement, h, Measure.conv_comm,
    callPayoff_conv (integrable_displacement ..) (integrable_displacement ..)]
  simp_rw [callPayoff_displacement]

lemma pair (x x' y y' s) :
    gap (T.mul x y) (shift (T.mul x' y') (-s)) =
      ∫ a, ∫ b, max (s-(a-b)) 0 ∂displacement y' y ∂displacement x x' := by
  rw [← callPayoff_displacement, h, Measure.conv_comm,
    callPayoff_conv (integrable_displacement ..) (integrable_displacement ..)]
  let f a := callPayoff (displacement y' y) (-s-a)
  have hf : AEStronglyMeasurable f ((displacement x x').map Neg.neg) := by
    rw [map_neg_displacement]
    exact (integrable_callPayoff_sub (integrable_displacement ..)
      (integrable_displacement ..) _).aestronglyMeasurable
  rw [← map_neg_displacement x x', integral_map measurable_neg.aemeasurable hf]
  dsimp only [f,callPayoff]
  simp_rw [show ∀ a b : ℝ, b - (-s - -a) = s-(a-b) by intros; ring]

lemma rank (x y) (hy : R.Pure y) :
    rk (T.zip x y) = rk x * R.density y := by
  change rk (T.zip x y).val - rk S.o = _
  rw [zip_val, ← gap_eq, gap_shift_left, neg_neg, ← T.e, h.disintegrate]
  apply pin
  intro t ht
  have ht' : H-t ∈ Icc 0 H := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  rw [← R.gap_bar _ ht'.1, hy _ ht', sub_sub_cancel]

lemma upper (x y) (hy : R.Pure y) :
    gap (T.left x) (T.right y) = rk x * (1-R.density y) := by
  rw [← S.gap_val, left_val, ← shift_zero (T.right y).val]
  change gap _ (shift (T.mul L.o y.val) _) = _
  rw [h.disintegrate]
  apply pin
  intro t ht
  rw [zero_sub, gap_shift_right, neg_neg]
  have g := gap_sub_gap_swap (shift R.o t) y.val
  rw [← R.gap_bar _ ht.1, hy _ ht, rk_shift, R.mass] at g
  have d : R.density y * H = rk y.val - rk R.o := R.density_mul y
  linarith

lemma sharpOne : T.SharpOne where
  rank := h.rank
  rect x y hy := by
    apply eq_of_le_of_rk_ge (le_inf (T.le_left ..) (T.le_right ..))
    rw [h.rank x y hy]
    have g := h.upper x y hy
    rw [gap, T.left_rank] at g
    linarith

lemma sharp : T.Sharp := ⟨h.sharpOne,h.swap.sharpOne⟩

end Convolution

end Sewn

namespace Offer

variable (A : Offer S M c)

def pay := (A.mask.pad A.p).val
def bid := (A.mask.pad A.q).val

def meter : Meter M where
  d := S.density A.mask.d
  j := S.density A.mask.j
  pos := A.mask.pos
  nonneg := S.density_nonneg _
  law := displacement A.bid A.pay
  mass := by rw [displacement_univ,A.mask.density,S.mass]
  ae := by
    rw [show Icc 0 M = {x | 0 ≤ x ∧ x ≤ M} from rfl]
    simp only [mem_ofPred_eq,eventually_and,le_ae_displacement,ae_displacement_le,shift_zero]
    refine ⟨show A.mask.pad A.q ≤ A.mask.pad A.p from Mask.pad_mono A.le, ?_⟩
    have h : shift A.pay (-M) ≤ A.bid := Mask.pad_floor A.nonneg A.floor
    simpa using (shift_mono_left M h)

variable {t u : ℝ}

lemma high (ht : t ∈ Icc (c+M) H) (hu : u ∈ Icc c H) :
    A.meter.high (t-u) = gap (S.atPrice A.q t) (S.atPrice A.p u) := by
  dsimp only [meter, Meter.high]
  rw [integral_max_sub_displacement, gap_shift_left]
  unfold bid pay
  rw [Mask.cost A.posted' A.posted ht hu, add_sub_cancel_right]

lemma low (ht : t ∈ Icc c H) (hu : u ∈ Icc (c+M) H) :
    A.meter.low (t-u) = gap (S.atPrice A.p t) (S.atPrice A.q u) := by
  dsimp only [meter, Meter.low]
  simp_rw [show ∀ x, t-u+x = x-(-(t-u)) by intros; ring]
  rw [integral_max_displacement]
  unfold bid pay
  rw [Mask.cost A.posted A.posted' ht hu, add_sub_cancel_right]

end Offer

namespace Sewn.Convolution

variable {T : Sewn L R S} (h : T.Convolution)
    (A : Offer L M c) (B : Offer R M d) {t u : ℝ}

include h

lemma left (ht : t ∈ Icc (c+d+M) H) (hu : u ∈ Icc (c+d+M) H) :
    T.atGap A.q B.p A.p B.p t u = B.meter.d * A.meter.high (t-u) := by
  rw [add_right_comm] at ht hu
  rw [T.price_left h.sharp A.posted' (A.posted.mono (le_add_of_nonneg_right A.nonneg))
    B.posted ht hu, A.high]
  · rfl
  · exact ⟨(le_add_of_nonneg_right B.posted.nonneg).trans ht.1, ht.2⟩
  · exact ⟨by linarith [hu.1,B.posted.nonneg,A.nonneg],hu.2⟩

lemma joint (ht : t ∈ Icc (c+d+M) H) (hu : u ∈ Icc (c+d+M) H) :
    T.atGap A.q B.p A.p B.q t u = A.meter.pair B.meter (t-u) := by
  rw [add_right_comm] at ht
  rw [add_assoc] at hu
  have d0 := B.posted.nonneg
  have c0 := A.posted.nonneg
  have m0 := A.nonneg
  rw [Meter.pair, A.high ⟨by linarith [ht.1],ht.2⟩ ⟨by linarith [hu.1],hu.2⟩,
    B.low ⟨by linarith [ht.1],ht.2⟩ ⟨by linarith [hu.1],hu.2⟩]
  dsimp only [Offer.meter,Offer.pay,Offer.bid]
  rw [← h.pair, T.cost h.sharp A.posted' B.posted A.posted B.posted' ht hu]
  ring

theorem stitch : T.Stitch where
  sharp := h.sharp
  calls {M c d} A B := by
    by_cases he : (Ioo (c+d+M) H).Nonempty
    swap; · exact Glued.empty A.nonneg he
    refine A.meter.glued B.meter isOpen_Ioo he (fun _ _ => gap_nonneg ..)
      (fun _ _ => gap_nonneg ..) (fun _ ht _ hu => h.left A B
        (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hu)) ?_
      (fun _ ht _ hu => h.joint A B (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hu))
    rw [add_comm c d]
    exact fun _ ht _ hu => h.swap.left B A (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hu)

end Sewn.Convolution

end Segment

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
