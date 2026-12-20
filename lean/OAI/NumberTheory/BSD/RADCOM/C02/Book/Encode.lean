module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Enc
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Reading
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Arrow
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Geometry
import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.StrictCutAPI
import OAI.NumberTheory.HeckeWeil.Information.Law
import OAI.NumberTheory.HeckeWeil.Information.Info

/-!
# Estimates and encoding API
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Book
open OAI.NumberTheory.HeckeWeil AR Information Sheet Filter ProbabilityTheory
open scoped Topology Real
namespace Enc

lemma cut_compl {X : Type*} [Flags X] {x y : X} (h : cadd x y = 0) (t : ℝ) :
    (cut x t ⊓ strictCut y (-t)) = ⊥ ∧ (cut x t ⊔ strictCut y (-t)) = ⊤ := by
  constructor
  · refine tendsto_nhds_unique
      (tendsto_const_nhds.inf_nhds (tendsto_cut_right y (-t))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : -t < u)
    have k := OAI.NumberTheory.ShaFiniteness.inf_le_cut_cadd x y t u
    rw [h, cut_zero, ite_eq_right (show ¬ t+u ≤ 0 by linarith)] at k
    exact (bot_unique k).symm
  · refine tendsto_nhds_unique
      ((tendsto_cut_left x t).sup_nhds tendsto_const_nhds) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    have k := OAI.NumberTheory.ShaFiniteness.cut_cadd_le x y (sub_neg.mpr hs)
    rw [h, cut_zero, ite_eq_left le_rfl] at k
    refine (top_unique (k.trans (iSup_le fun a => ?_))).symm
    rcases le_or_gt s a with h | h
    · exact le_sup_of_le_left (inf_le_of_left_le (antitone_cut x h))
    · exact le_sup_of_le_right (inf_le_of_right_le (cut_le_strictCut y (by linarith)))

variable {W : Coh} [W.Metric]

lemma free_compl [BackAPI] {A : W.C.Ob} {x y : W.G.Back.NFlag}
    (hx : x.host = W.H A) (hy : W.FreeF A y) (h : x + y = (W.H A).anchor 0) :
    ∃ Y : ℝ → W.G.Back.Cut, Monotone Y ∧ ∀ t, W.Free A (Y t) ∧
      Disjoint (x.cut t) (Y t) ∧ x.cut t ⊔ Y t = (W.H A).full := by
  flag_at (W.H A) at h
  rw [anchor_zero] at h
  refine ⟨fun t => (strictCut (y.valAt (W.H A)) (-t)).val,
    fun _ _ a => antitone_strictCut (y.valAt (W.H A)) (neg_le_neg a), fun t => ?_⟩
  have k := cut_compl h t
  rw [NFlag.cut_at _ hx]
  refine ⟨?_, disjoint_iff.mpr (congrArg NC.val k.1), congrArg NC.val k.2⟩
  refine hy.neutral.closed_free.mem_of_tendsto
    ((NC.continuous_val.tendsto _).comp (tendsto_cut_right (y.valAt (W.H A)) (-t)))
    (.of_forall (fun u => ?_))
  have := hy.free u
  rw [NFlag.cut_at _ hy.host] at this; exact this

variable {B : W.Book} {α β γ : Type} (e : B.Enc α)

lemma read_eq' {r : α → β} {s : α → γ} (hr : Uniform r) (hs : Uniform s)
    (hrs : ∀ a b, r a = r b ↔ s a = s b) : e.read r = e.read s := by
  have := e.finite
  have := e.nonempty
  obtain ⟨u,hu⟩ := hr.surjective.hasRightInverse
  obtain ⟨v,hv⟩ := hs.surjective.hasRightInverse
  let g : β ≃ γ := {
    toFun := s ∘ u
    invFun := r ∘ v
    left_inv b := ((hrs _ _).mpr (hv (s (u b)))).trans (hu b)
    right_inv c := ((hrs _ _).mp (hu (r (v c)))).trans (hv c) }
  have eq : (fun a => g (r a)) = s := funext fun a => (hrs _ _).mp (hu (r a))
  rw [← eq, read_map' _ hr g]

variable [BackAPI] [StrikeAPI]

lemma mean_read' {r : α → β} (hr : Uniform r) : (e.read r).mean = 0 := by
  have l := e.law_read' hr
  rw [NFlag.law] at l
  have m := @displ_mean _ inferInstance inferInstance 0 (e.read r).val
  rw [l, integral_id_gaussianReal, len_zero, sub_zero] at m
  exact m.symm

lemma size_read' {r : α → β} (hr : Uniform r) :
    (e.read r).size = √(Real.log (Nat.card β)) := by
  let v := (Real.log (Nat.card β)).toNNReal
  have l : displ 0 (e.read r).val = gaussianReal 0 v := e.law_read' hr
  have z := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 v)
    aemeasurable_id integral_id_gaussianReal
  rw [variance_id_gaussianReal] at z
  have m : size (e.read r).val ^ 2 = v := by
    rw [← dist_origin_left, ← area_bt, ← displ_area, l]
    exact z.symm
  rw [NFlag.size, ← Real.sqrt_sq (size_nonneg _), m, Real.sqrt, Real.sqrt,
    Real.toNNReal_coe]

lemma read_subsingleton' [Subsingleton β] (r : α → β) :
    e.read r = (W.H e.box).anchor 0 := by
  have : Nonempty β := e.nonempty.map r
  have hr : Uniform r := by
    intro i
    rw [show Nat.card β = 1 from Nat.card_unique, mul_one]
    exact Nat.card_congr ⟨Subtype.val, fun a => ⟨a, Subsingleton.elim _ _⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h : (e.read r).size = 0 := by
    rw [size_read' e hr, Nat.card_unique, Nat.cast_one, Real.log_one, Real.sqrt_zero]
  have host := host_read' e r
  flag_at (W.H e.box) at h ⊢
  rw [anchor_zero]; exact size_eq_zero.mp h

omit [BackAPI] [StrikeAPI] in
lemma fourth {x p l : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 ≤ l)
    (h : x ^ 2 ≤ 64 * (2 * √p + p * l)) :
    x ≤ 1000 * (l + 1) * √(√p) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hs : p ≤ √p := Real.le_sqrt_of_sq_le (by nlinarith only [hp,hp'])
  calc
    _ ≤ 64 * (2 * √p + √p * l) := h.trans (by gcongr)
    _ = 64 * (2 + l) * √p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [hl, sq_nonneg l]) (Real.sqrt_nonneg _)

lemma rare {r s : α → β} (hr : Uniform r) (hs : Uniform s) :
    (∀ {δ v : ℝ}, 0 < δ → Nat.card β ≤ v →
      (e.read r).d₂ (e.read s) ^ 2 ≤
        64 * (δ + prob (fun a => r a ≠ s a) * (Real.log v - Real.log δ))) ∧
    (e.read r).d₂ (e.read s) ≤
      1000 * (Real.log (Nat.card β) + 1) * √(√(prob (fun a => r a ≠ s a))) := by
  have := e.finite; have := e.nonempty; have := hr.finite; have := hr.nonempty
  have := NeZero.of_pos (Nat.card_pos (α := β))
  let := (Finite.equivFin β).addCommGroup
  let d (a) := r a - s a
  have pair := pow_le_pow_left₀ (NFlag.d₂_nonneg ..) (d₂_le_info' e hr hs) 2
  rw [mul_pow, Real.sq_sqrt (info_nonneg _), show (8 : ℝ) ^ 2 = 64 by norm_num] at pair
  rw [show (fun a => r a ≠ s a) = (fun a => d a ≠ 0) by simp only [d, ne_eq, sub_eq_zero]]
  constructor
  · intro δ v hδ hv
    exact pair.trans (mul_le_mul_of_nonneg_left
      (info_le_sparse d 0 ((card_range_le_target _).trans hv) hδ) (by norm_num))
  · have hl : 0 ≤ Real.log (Nat.card β) := Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := β))
    exact fourth (prob_nonneg _) (prob_le_one _) hl (pair.trans (mul_le_mul_of_nonneg_left
      (info_le_sqrt d 0 (card_range_le_target d)) (by norm_num)))

lemma laws [W.Strict] [W.TensorCompat] : Laws B where
  register e := register' e
  rank e := rank' e
  arrow_on e f := arrow_on' e f
  arrow_iso e f := arrow_iso' e f
  arrow_refl e := arrow_refl' e
  arrow_trans e f := arrow_trans' e f
  arrow_symm e f := arrow_symm' e f
  arrow_prod e f := arrow_prod' e f
  arrow_prodComm e f := arrow_prodComm' e f
  arrow_prodAssoc e f := arrow_prodAssoc' e f
  arrow_prodPUnit e := arrow_prodPUnit' e
  arrow_punitProd e := arrow_punitProd' e
  arrow_relabel e := arrow_relabel' e
  arrow_move e := arrow_move' e
  act_read e f := act_read' e f
  host_read e := host_read' e
  read_eq e := read_eq' e
  read_map e := read_map' e
  read_joint e := read_joint' e
  read_subsingleton e := read_subsingleton' e
  read_fst e f := read_fst' e f
  read_snd e f := read_snd' e f
  read_prod e f := read_prod' e f
  freeF_read e := freeF_read' e
  law_read e := law_read' e
  mean_read e := mean_read' e
  size_read e := size_read' e
  opp_read e := opp_read' e
  displ_read e := displ_read' e
  d₂_le_info e _ _ _ hr := d₂_le_info' e hr
  compl_read e _ hr := by
    obtain ⟨_,hy,_,h⟩ := opp_read' e hr
    exact free_compl (host_read' ..) hy h
  d₂_sq_le e _ _ hr hs := (rare e hr hs).1
  d₂_le e _ _ hr hs := (rare e hr hs).2

end Enc

public theorem encAPI [BackAPI] [StrikeAPI] : EncAPI where
  laws _ := Enc.laws

end OAI.NumberTheory.BSD.RADCOM.Coh.Book
