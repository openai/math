module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Approx
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-!
# Returning sensors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Arith Real _root_.Filter _root_.Topology

variable {B : Base} {F : GField} {γ : Additive (PicZero F)}

namespace Approx

variable (r : Base.Home B UFrame.omega) {f : ℕ → Family B F} {g : Family B F}
  (q : Bridge r.p (fun n => (f n).register) g.register)

section

variable [B.Valid] [GoodModelAPI] [HaveCanSpec] [LimitSpecAPI] [IsDense r.p.T]
  (cut : ∀ z l, q.Cut (fun n => (f n).cut z l) (g.cut z l))

include cut

private lemma dir (w : FinPlace F) (t : ℝ) (x y : Z F) (l : ℝ) :
    Tendsto (fun n => (f n).dir w t ((f n).cut x l) ((f n).base y)) UFrame.omega.f
      (𝓝 (g.dir w t (g.cut x l) (g.base y))) := by
  let v := B.place F.toLField (.finite w)
  let b := r.place F.toLField (.finite w)
  have c : b.CanSpec := LimitSpecAPI.dense b (fun _ => v.canSpec) v.canSpec
  let z := fun x l n => v.canSpec.sp 0 t (f n).register ((f n).cut x l)
  have h := (b.tendsto_len_win q (z x l)).sub
    (b.tendsto_len_win q (fun n => z x l n ⊓ z y 0 n))
  erw [b.win_inf, c q (cut x l), c q (cut y 0)] at h
  exact h

private lemma gap (z : Z F) (l w a) :
    Tendsto (fun n => (f n).gap z l w a) UFrame.omega.f (𝓝 (g.gap z l w a)) :=
  ((dir r q cut ..).add (dir r q cut ..)).div_const _

end

variable {C : ℝ}

private theorem cheap_lb (h : Approx f γ C) (z l) :
    ∀ᶠ n in UFrame.omega.f, ↑(-(C * exp z.1)) ≤ (f n).register.d ((f n).cut z l) :=
  ((h.cheap z l).filter_mono UFrame.omega_le_atTop).mono fun _ e => by
    rwa [EReal.coe_neg, EReal.neg_le]

private theorem returned [B.Valid] [GoodModelAPI] [HaveCanSpec] [LimitSpecAPI] [IsDense r.p.T]
    (h : Approx f γ C)
    (cut : ∀ z l, q.Cut (fun n => (f n).cut z l) (g.cut z l)) :
    g.Valid γ C where
  rank := tendsto_nhds_unique q.tendsto_rank (by simp [h.rank])
  neutral := q.neutral (.of_forall h.neutral)
  rational z l _ := Bundle.d_ne_bot.mp
    (lt_of_lt_of_le (EReal.bot_lt_coe _) ((cut z l).le_d (h.cheap_lb z l))).ne'
  le z l hl := (cut z l).mono (cut z 0) (.of_forall (h.le z hl.1))
  near z l hl := le_of_tendsto ((cut z l).tendsto_dist (cut z 0))
    (UFrame.omega_le_atTop (h.near z hl.1))
  cheap z l _ := by
    rw [neg_le]
    have e := (cut z l).le_d (h.cheap_lb z l)
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal e (EReal.coe_ne_bot _) (by simp)
  sep := by
    obtain ⟨δ, hp, e⟩ := h.sep
    exact (dist_pos.mp (hp.trans_le
      (ge_of_tendsto ((cut 0 0).tendsto_dist (cut (0,γ) 0)) (UFrame.omega_le_atTop e)))).symm
  cont ε he := by
    filter_upwards [h.cont _ (half_pos he)] with t ht z
    rw [dist_comm]
    exact lt_of_le_of_lt (le_of_tendsto ((cut z 0).tendsto_dist (cut (z+t) 0))
      (UFrame.omega_le_atTop (ht z))) (half_lt_self he)
  power z l j s a jc hl hs :=
    le_of_tendsto (tendsto_finsetSum _ fun _ _ => (gap r q cut ..).pow 16)
      (UFrame.omega_le_atTop (h.power z s a jc hl.1 hs))

theorem realize [B.Valid] [GoodModelAPI] [Base.HaveHome] [HaveCanSpec] [LimitSpecAPI]
    (h : Approx f γ C) :
    ∃ g : Family B F, g.Valid γ C := by
  obtain ⟨r,d⟩ := B.exists_dense_home UFrame.omega (by simpa using Cardinal.aleph0_lt_continuum.le)
  have ui : UI UFrame.omega (fun n => (f n).register) :=
    UI.of_neutral ⟨1, .of_forall fun n => (h.rank n).le⟩ (.of_forall h.neutral)
  let q := r.p.bridge ui
  choose y cut using fun z l => q.exists_Cut_of_tight
    (tight_of_bdd _ _ (h.cheap_lb z l))
  exact ⟨⟨_, y⟩, returned r q h cut⟩

end Approx
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
