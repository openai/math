module

public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C07.Cross.Spec
public import OAI.NumberTheory.BSD.C07.Cross.EvalLoss
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.RankCircuits.Cash

public section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD.Masks.Raw
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {x : RDiag A pr} {G : PhaseGroup} {V : PlaceEnv A pr}
  {M : Masks x G} {R : Rot V G} (h : M.Raw R)
  {B : Box} {P Q H : Profile G} {z : Z G} {w : ℝ}

section Upper
variable [A.TorsionComplete] [SharpAPI] [SlotAPI] [GenericAPI]
include h

private theorem price_bound (q : pr) (hw : B.m ≤ w) (hQ : M.SlotGood B Q)
    {J : (x.slot B w).Cut} (hJ : (x.slot B w).Good J) (hle : M.slotKer B w Q ≤ J) :
    (x.slot B w).price J - (x.slot B w).price (M.slotKer B w Q) ≤
      B.depthHi q (w-B.m) * (len J - len (M.slotKer B w Q)) + M.slotCost B B.m Q := by
  let D := x.slot B B.m
  let f := x.srad B q hw
  have hd := h.pre.depth B q hw
  let K := M.slotKer B B.m Q
  let J' := f.fiber.comap J
  have mk : f.fiber.map K = M.slotKer B w Q := h.slot.map_srad ..
  have mj : f.fiber.map J' = J := Hom.map_comap_of_surjective hd.bijective.2 _
  have lk := mk ▸ Hom.len_map_of_injective hd.bijective.1 K
  have lj := mj ▸ Hom.len_map_of_injective hd.bijective.1 J'
  have le : K ≤ J' := (f.fiber.gc ..).mp (mk.trans_le hle)
  have hd' := (hd.gain_sub_gain_bounds (hQ _) (hJ.comap f) le).2
  rw [V.wt_one, one_mul, ← lk, ← lj,
    Bundle.Hom.gain, Bundle.Hom.gain, mj, mk] at hd'
  have hs : D.price J' - D.price K ≤ M.slotCost B B.m Q :=
    sub_le_sub_right (h.pre.slot_price_le_mass le_rfl (hJ.comap f)) _
  cash only [hd', hs]

private theorem upper (q : pr) (hw : B.m ≤ w) (hQ : M.SlotGood B Q)
    {X : (x.tape w).Cut} (hX : (x.tape w).Good X) (t : pr → ℝ) :
    ∑' p, ∫ e, (V.place p).evalLoss e (t p) (x.eval B w) X (M.slotKer B w Q) ∂(V.place p).prob
    ≤ B.depthHi q (w-B.m) * gap ((x.eval B w).fiber.map X) (M.slotKer B w Q) +
      M.slotCost B B.m Q - (x.tape w).price X := by
  refine (V.tsum_evalLoss_le t (x.eval B w) hX (hQ _)).trans ?_
  have hk := (h.pre.tape_neutral w).2 (X ⊓ (x.eval B w).fiber.comap (M.slotKer B w Q))
  rw [(x.tape w).deg_eq (hX.inf ((hQ w).comap _)), WithBot.coe_le_coe, zero_mul] at hk
  apply (add_le_of_nonpos_right hk).trans
  rw [gap_eq_sup, sup_comm ((x.eval B w).fiber.map X)]
  exact sub_le_sub_right (price_bound h q hw hQ ((hQ w).sup (hX.map (x.eval B w))) le_sup_left) _

end Upper

variable [A.Ambient] [ActualAPI] [RawCrossing]
include h

private theorem low_high_profile
    (hb : Q ≤ B.profile G)
    (w : ℝ) (p : pr) (e : (V.place p).Eval) {s : ℝ} (hs : 0 < s)
    (hc : ∀ y, Q y ≠ 0 → s + B.h ≤ P (y * (R.α p e)⁻¹)) :
    let D := primeMass p * B.band.lower * s
    e.slice.gap (M.actualKer (V.place p) D w P) (M.actualKer (V.place p) D w Q) ≤ 0 := by
  intro D
  let U := Function.support Q
  have ms : MeasurableSet U := measurableSet_support Q.measurable
  obtain ⟨hu,hq⟩ := Box.le_profile.mp hb
  have ub : Bornology.IsBounded U := (B.band.isBounded_zone G).subset hu
  have hp := add_pos hs B.pos
  have l : (Profile.box U (s + B.h)).tr (R.α p e)⁻¹ ≤ P := by
    intro y
    rw [Profile.tr_apply, inv_inv, Profile.box_apply _ _ ms ub, max_eq_left hp.le]
    by_cases hy : y * R.α p e ∈ U
    · rw [Set.indicator_of_mem hy]
      simpa only [mul_inv_cancel_right] using hc _ hy
    · rw [Set.indicator_of_notMem hy]
      exact P.nonneg y
  have u : Q ≤ Profile.box U B.h := by
    intro y
    rw [Profile.box_apply _ _ ms ub, max_eq_left B.pos.le]
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      exact hq _
    · rw [Set.indicator_of_notMem hy]
      exact le_of_eq (not_not.mp hy)
  apply (e.slice.gap_mono ((V.place p).isLocal_R _ _)
    ((h.actual p).actualKer_anti _ _ l) ((h.actual p).actualKer_anti _ _ u)).trans
  apply le_of_eq
  exact h.low_high p e D w B.band U ms hu hp B.pos
    (mul_nonneg (mul_pos (primeMass_pos _) B.band.lower_pos).le hs.le)
    (by rw [add_sub_cancel_right])

private theorem loss_bound
    (hb : Q ≤ B.profile G)
    (w : ℝ) (p : pr) (e : (V.place p).Eval) {s S : ℝ} (hs : 0 ≤ s) (hle : s ≤ S)
    (hc : 0 < s → ∀ y, Q y ≠ 0 → s + B.h ≤ P (y * (R.α p e)⁻¹)) :
    primeMass p * B.band.lower * s *
        gap ((x.eval B w).fiber.map (M.tapeKer w P)) (M.slotKer B w Q) ≤
      (V.place p).evalLoss e (primeMass p * B.band.lower * S) (x.eval B w)
        (M.tapeKer w P) (M.slotKer B w Q) := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [mul_zero, zero_mul]
    exact (V.place p).evalLoss_nonneg ..
  have hn := mul_pos (primeMass_pos p) B.band.lower_pos
  apply le_trans _ ((V.place p).evalLoss_mono e (mul_le_mul_of_nonneg_left hle hn.le) ..)
  rw [Place.evalLoss, max_eq_left (mul_pos hn hs).le, le_sub_self_iff,
    e.slice.gap_map ((V.place p).isLocal_R _ _)]
  have d := low_high_profile h hb w p e hs (hc hs)
  dsimp only at d
  rw [(h.actual p).actualKer_one_box _ _ hb] at d
  exact (e.slice.gap_mono_left ((V.place p).isLocal_R _ _)
    ((h.actual p).spec_le_actualKer ..) _).trans d

variable [SharpAPI] [SlotAPI] [GenericAPI]

theorem excess_bound (q : pr) (hw : B.m ≤ w)
    (hP : (x.tape w).Good (M.tapeKer w P)) (hQ : M.SlotGood B Q)
    (hb : Q ≤ B.profile G)
    (hc : ∀ a, 0 < H (z * a) → ∀ y, Q y ≠ 0 → H (z * a) + B.h ≤ P (y * a)) :
    (B.band.lower * R.law.D H z - B.depthHi q (w-B.m)) *
        gap (M.tapeKer w P) (M.tapeKer w Q)
      ≤ M.slotCost B B.m Q - (x.tape w).price (M.tapeKer w P) := by
  rw [h.tape.tapeKer_one_box w hb, ← Hom.gap_map,
    sub_mul, sub_le_iff_le_add, add_comm, ← add_sub_assoc]
  obtain ⟨b, hb'⟩ := H.bounded
  let t (p : pr) := primeMass p * B.band.lower * b
  apply le_trans _ (upper h q hw hQ hP t)
  rw [RotLaw.D, ← tsum_mul_left, ← tsum_mul_right]
  have summ := V.summable_evalLoss t (x.eval B w) hP (hQ w)
  have aux (f g : pr → ℝ) (sg : Summable g) (hf : ∀ p, 0 ≤ f p) (hle : ∀ p, f p ≤ g p) :
      ∑' p, f p ≤ ∑' p, g p := (sg.of_nonneg_of_le hf hle).tsum_le_tsum hle sg
  apply aux _ _ summ
  · intro p
    exact mul_nonneg (mul_nonneg B.band.lower_pos.le
      (mul_nonneg (primeMass_pos _).le (integral_nonneg fun _ => H.nonneg _))) (gap_nonneg ..)
  intro p
  rw [Rot.law_mu, Rot.mu, integral_map (R.meas p).aemeasurable
      (Measurable.aestronglyMeasurable <| by fun_prop),
    ← mul_assoc, mul_comm B.band.lower, ← integral_const_mul, ← integral_mul_const]
  have hi : Integrable (fun e => H (z * (R.α p e)⁻¹)) (V.place p).prob := by
    refine .of_bound (Measurable.aestronglyMeasurable <| by fun_prop) b ?_
    filter_upwards with e
    rw [Real.norm_of_nonneg (H.nonneg _)]
    exact hb' _
  exact integral_mono ((hi.const_mul _).mul_const _) ((V.place p).integrable_evalLoss ..)
    (fun e => loss_bound h hb w p e (H.nonneg _) (hb' _) (hc _))

end OAI.NumberTheory.BSD.Masks.Raw
