module

public import OAI.NumberTheory.BSD.C11.D.Joint.ChartRepeat
public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C05.Sep.StageFlag
import OAI.NumberTheory.BSD.C05.Sep.FlagPi
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C11.D.Surface.Spread
import OAI.NumberTheory.BSD.C11.D.Surface.Layer
public import Mathlib.Topology.Order.WithTop
import OAI.NumberTheory.BSD.Prob.Energy.Area

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {C : Stage} [C.Full] {V : C.Obj} {ι : Type} [Fintype ι]

namespace Degree.PiSplit

open MeasureTheory Filter
variable {X : ι → C.Obj} {D : Degree V.Cut} {E : ∀ i, Degree (X i).Cut}
  {e : V ≅ₒ C.pi X} (h : D.PiSplit E e)
include h

theorem finite (he : ∀ i, (E i).Finite) : D.Finite := by
  rw [finite_iff_area]
  simp only [h.call, h.put, ← Finset.sum_add_distrib]
  exact integrable_finsetSum _ fun i _ => finite_iff_area.mp (he i)

theorem maximizer {P : ∀ i, (X i).Flt} (he : ∀ i, (E i).Maximizer (P i)) :
    D.Maximizer (e.symm.mapF (Flt.pi P)) := by
  rw [(h.finite fun i => (he i).finite).maximizer_iff]
  have ha : ∀ᵐ t, ∀ i, (E i).Opt t (cut (P i) t) :=
    ae_all_iff.mpr fun i => (he i).opt_ae
  filter_upwards [ha] with t ht
  rw [Iso.cut_mapF, Flt.cut_pi]
  exact h.opt ht

end Degree.PiSplit

namespace Paints.MatrixDegree
variable {P : Paint}

private theorem charged {L : Type*} [RankLat L] (D : Degree L)
    {X : P.Swatch} (hX : 0 ≤ X) (G : ι → F L) {a : ι → ℝ} (ha : 0 ≤ a) :
    ∃ E : Degree L, E.reg = D.reg ∧ ∀ A, D.reg A →
      E.d A = D.d A + ∑ i, a i * pair (G i) (indic A) := by
  have hq := ask_nonneg G hX ha
  refine ⟨D.addRegular (fun A => (ask X G a).toll (indic A))
    (by rw [indic, ind_bot, Request.toll_zero])
    (Request.toll_supermod hq) (Request.toll_bdd hq), rfl, fun A hA => ?_⟩
  rw [D.d_addRegular hA, Request.ask_toll]

theorem Maximizer.support_copies
    {H : MatrixDegree P V.Cut} {X} (hX : 0 ≤ X)
    {G : ι → V.Flt} {a} (ha : 0 ≤ a)
    {F} (m : H.Maximizer (ask X G a) F)
    {D : ColumnChart V} (h : D.base = H.view X)
    {J : Type} [Fintype J] {A} (hA : (D.copies J).reg A) :
    (D.copies J).d A + ∑ i, a i * pair (Flt.copies J (G i)) (indic A) ≤
      pair (Flt.copies J F) (indic A) := by
  obtain ⟨E,hr,hd⟩ := charged (D.copies J) hX (fun i => Flt.copies J (G i)) ha
  rw [← hd A hA]
  suffices s : E.PiSplit (fun _ : J => H.channel (ask X G a)) (.refl _) by
    have hm := s.maximizer (fun _ => m.channel)
    rw [Iso.symm_refl, Iso.mapF_refl] at hm
    exact hm.supports.d_le (by rwa [hr])
  have sp := D.piSplit_copies J
  rw [h] at sp
  refine .of (fun B => ?_) fun B hb => ?_
  · rw [hr, sp.reg, H.reg_channel, H.reg_view]
  · rw [H.reg_channel] at hb
    have hbr : ∀ j, (H.view X).reg (B j) := by rwa [H.reg_view]
    rw [hd _ (sp.reg.mpr hbr), sp.d hbr]
    simp only [H.d_channel_ask hX G ha (hb _), H.d_view hX, Finset.sum_add_distrib]
    congr 1
    simp only [Iso.symm_refl, Iso.refl_hom, Hom.id_map, indic, Flt.copies,
      ← Flt.pi_ind, Flt.pair_pi, Finset.mul_sum]
    exact Finset.sum_comm

open MeasureTheory

variable {J : Type} [Fintype J]

private theorem spread_score {A : (C.copies J V).Cut} {n : ℝ} {s : V.Cut → ℝ}
    (hs : ∀ B, s B = len (A ⊓ Cut.pi fun _ => B) - n * len B) (F : V.Flt) :
    ShaFiniteness.spread s F = pair (Flt.copies J F) (indic A) - n * len F := by
  rw [← pair_anchor F n, ← integral_layer_pair, ← integral_layer_pair,
    ← integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [HeckeWeil.AR.layer, indic, pair_ind, pair_anchor, len_ind, Flt.cut_copies,
    hs, Cut.pi_top, inf_comm A]
  split <;> ring

/-- Transport support for an evaluation subobject of a column back
to the original lattice. Subtract a constant slope on both sides,
using the optimizer mean. -/
theorem Maximizer.returns_score
    {H : MatrixDegree P V.Cut} {X} (hX : 0 ≤ X)
    {G : ι → V.Flt} {a} (ha : 0 ≤ a)
    {F} (m : H.Maximizer (ask X G a) F)
    {D : ColumnChart V} (h : D.base = H.view X)
    {A} (hA : (D.copies J).reg A)
    {n b : ℝ} (hb : n * D.base.d ⊤ + b ≤ (D.copies J).d A)
    {s : V.Cut → ℝ} (hs : ∀ B, s B = len (A ⊓ Cut.pi fun _ => B) - n * len B) :
    b + ∑ i, a i * ShaFiniteness.spread s (G i) ≤ ShaFiniteness.spread s F := by
  have he : len F = D.base.d ⊤ + ∑ i, a i * len (G i) := by
    rw [m.channel.supports.len_eq, H.d_channel_ask hX G ha H.reg_top, h, H.d_view hX]
    rw [show indic (⊤ : V.Cut) = anchor 1 from ind_top]
    simp only [pair_anchor, one_mul]
  simp only [spread_score hs, mul_sub, mul_left_comm (a _) n, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [he, mul_add, ← add_sub_assoc, ← sub_sub, sub_le_sub_iff_right,
    le_sub_iff_add_le', ← add_assoc]
  exact (add_le_add_left hb _).trans (m.support_copies hX ha h hA)

end Paints.MatrixDegree

namespace Degree

open MeasureTheory Filter Topology

/-- Transfer support-type lower bounds to a limiting degree. -/
theorem pass_scores {L : Type*} [RankLat L] (D : Degree L)
    (s : ℕ → L → ℝ) (hb : ∀ n, s n ⊥ = 0) (ht : ∀ n, s n ⊤ = D.d ⊤)
    (hlip : ∀ n, ∃ K, LipschitzWith K (s n))
    (ha : Antitone s)
    (hlim : ∀ x, Tendsto (fun n => (s n x : WithBot ℝ)) atTop (𝓝 (D.extd x)))
    {G : ι → F L} (hG : ∀ i, D.Regular (G i)) {a : ι → ℝ} (hp : 0 ≤ a)
    {c : ℝ} {P} (hc : ∀ n, c + ∑ i, a i * ShaFiniteness.spread (s n) (G i) ≤ ShaFiniteness.spread (s n) P) :
    D.Regular P ∧ c + ∑ i, a i * D.spread (G i) ≤ D.spread P := by
  refine D.le_spread_of_scores s hb ht hlip ha hlim P _ fun n => ?_
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)) (hc n)
  obtain ⟨_, hi⟩ := hlip n
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (hG i).int
    (integrable_layer_lipschitz hi (hb n) _) ?_) (hp i)
  filter_upwards [(hG i).reg] with t hr
  rw [layer, layer, ht]
  refine sub_le_sub ?_ le_rfl
  rw [← WithBot.coe_le_coe, ← D.extd_eq hr]
  exact le_of_tendsto (hlim _) ((eventually_ge_atTop n).mono fun _ h =>
    WithBot.coe_le_coe.mpr (ha h _))

end Degree
end OAI.NumberTheory.BSD
