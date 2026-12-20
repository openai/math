module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Frame
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.RetroTheory
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.PlusPrice
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# Price of a trial

Use the mean cone estimate on [0,2 M N h], with enlarged width
on the vertical eye. The depth parameter can be fixed absolutely:
both enlarged vertical (scaled by ν) and horizontal widths were
already bounded by absolute multiples of the threshold scale.
Select on the upper half. Price transfer through the row kernels.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Cones

namespace Kit

variable {B : Box} {M : ℝ}

private theorem harmonic {A C H : ℝ} (h : 0 < H)
    (a : 100 * H ≤ A) (c : 100 * H ≤ C) :
    2 * H ≤ harm A C / 4 := by
  have ap : 0 ≤ A := by linarith
  have cp : 0 ≤ C := by linarith
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), harm, le_div_iff₀ (by linarith : 0 < A + C)]
  linarith [mul_le_mul_of_nonneg_right a cp, mul_le_mul_of_nonneg_right c ap, mul_nonneg ap cp]

private def big (t : Draw) (A : HMat ℕ) :=
  A + (2*t.w.a) • HMat.diagId {t.y}

variable {t : Draw} {A : HMat ℕ} {s : Finset ℕ}

private theorem big_at (ha : t.At s A) : (big t A).diagonal t.y = 3 * (t.w.a : ℝ) := by
  rw [big, HMat.diagonal_add, ha.coord, HMat.diagonal_rat_smul, HMat.diagonal_diagId,
    ite_eq_left (Finset.mem_singleton_self _)]
  push_cast
  ring

private theorem params (ha : t.At s A) (hb : 0 < B.h) (hm : 0 < M)
    (hs : t.w.Sized B M) :
    CostParams s {t.y} (legs {t}) (fun _ => t.z) B A (big t A) (scan {t})
      (2 * B.nuLo) (2 * M * B.nuLo * B.h) 10 := by
  have c := Compatible.singleton.scan_at (Finset.mem_singleton_self t)
  have n := B.nuLo_pos
  have h : 0 < M * B.nuLo * B.h := by positivity
  have y : {t.y} ⊆ s := Finset.singleton_subset_iff.mpr ha.y

  have al := mul_le_mul_of_nonneg_right hs.1.1 n.le
  have au := mul_le_mul_of_nonneg_right hs.1.2 n.le
  exact {
    left := y
    nonempty := Finset.singleton_nonempty _
    bij := by simp
    axes := fun _ => color_leg
    height := hb
    dp := ha.dp
    enlarged := by
      simpa only [big, Finset.union_eq_left.mpr y] using
        ha.dp.add_union ((HMat.DP.diagId {t.y}).rat_smul
          (mul_pos (by norm_num : (0:ℚ) < 2) t.w.a_pos))
    horiz := scan_dp _
    slope := B.nuHi_lt_two_mul_nuLo.le
    pos := by positivity
    small := by
      intro i hi; obtain rfl := Finset.mem_singleton.mp hi
      rw [ha.coord, c, mul_assoc, mul_assoc, ← mul_assoc M]
      apply harmonic h
      · change _ ≤ B.nuLo * _
        linarith
      · linarith [hs.2.1]
    wide := by
      intro i hi; obtain rfl := Finset.mem_singleton.mp hi
      rw [ha.coord, c, big_at ha, ← le_sub_iff_add_le', div_le_iff₀ n]
      linarith [hs.2.2]
    fixed := fun i _ hi => by
      rw [big, HMat.diagonal_add, HMat.diagonal_rat_smul, HMat.diagonal_diagId,
        ite_eq_right hi, mul_zero, add_zero]
    depth := by
      rw [Finset.sum_singleton, big_at ha]
      have ap : 0 < (t.w.a : ℝ) := by exact_mod_cast t.w.a_pos
      linarith [mul_le_mul_of_nonneg_right B.nuHi_lt_two_mul_nuLo.le ap.le]
  }

private def scale (E : Curve) (K M ℓ : ℝ) :=
  10000 * (K+1) * 3 * (101*M * E.jetRate 0 + (1/ℓ + 2*M) * ((10:ℝ)+1)^2)

private theorem cost (E : Curve) (ha : t.At s A) {K : ℝ} (hk : 0 ≤ K)
    (hs : t.w.Sized B M) :
    costBound K {t.y} B A (big t A) (2 * M * B.nuLo * B.h) 10
        (horizontalFee E (scan {t}) (legs {t}) 0) ≤
      scale E K M B.ell * B.nuLo * B.h := by
  have c := Compatible.singleton.scan_at (Finset.mem_singleton_self t)
  have ap : 0 < (t.w.a : ℝ) := by exact_mod_cast t.w.a_pos
  rw [costBound, Finset.prod_singleton, big_at ha, ha.coord, mul_div_cancel_right₀ _ ap.ne',
    horizontalFee, legs_singleton, Finset.sum_singleton, c]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hs.2.2 (E.jetRate_nonneg 0)) le_rfl) (by positivity)).trans ?_
  unfold scale
  push_cast
  exact le_of_eq (by ring)

variable [CostTheory] [PacketRF.RetrofitTheory] [SlotTheory]
  [FrameLaw] [FusionLaw] [Coh.MarkerAPI]

theorem priceLaw : PriceLaw where
  get {T} _ _ _ {W} _ _ _ _ _ k := ⟨by
    intro M hM ℓ _ _
    refine ⟨2 * scale T.E k.K M ℓ * ℓ, ?_⟩
    intro L t h he hb hw
    subst ℓ
    have ht := Finset.mem_singleton_self t
    have hm : 0 < M := lt_of_lt_of_le (by norm_num) hM
    have n := L.B.nuLo_pos
    have ha := h.plays.each ht
    apply h.price_transfer hw t ht
    intro sized
    have mean := CostTheory.cone k.good h.ready.full h.ready.full.retrofit
      (params ha hb hm sized) 0
    let X := (L.v.q.rf L.A).S L.B L.B.mass * W.horiz T.E (scan {t})
    have mean' := mean.mono (by positivity)
      (mul_le_mul_of_nonneg_right (cost T.E ha h.ready.full.K_nonneg sized) (W.r_nonneg X))
    have hp : 0 < M * L.B.nuLo * L.B.h := by positivity
    obtain ⟨e,he,hc⟩ := mean'.get hp.le le_rfl (by linarith)
      (M' := 2 * scale T.E k.K M L.B.ell * L.B.nuLo * L.B.h * W.r X)
      (le_of_eq (by ring))
    refine ⟨e,⟨he.1.le,he.2.le⟩,?_⟩
    rw [Arena.net, hw, batchPair_singleton]
    rw [Pairing.one, ← Pairing.offset_zero]
    exact hc⟩

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
