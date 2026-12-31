module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Socket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.TuneLevels

/-! Widening a tape melody. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric
variable [Venue B] {E D X : B.R.Bundle}

variable (e : Alive E)
lemma amp_lft (I u w) :
    (t.amp e).lft I u w = t.lft I u w ⊗ₐ aid E.gen := t.toReed.amp_s ..
lemma amp_rgt (I u w) :
    (t.amp e).rgt I u w = t.rgt I u w ⊗ₐ aid E.gen := t.toReed.amp_s ..
lemma amp_open (I) {w} (h : 0 ≤ w) :
    (t.amp e).openSlot I w = t.openSlot I w ⊗ₐ aid E.gen := by
  conv_rhs => rw [← Mor.seq_aid (_ ⊗ₐ _)]
  erw [← (t.amp e).opened I h]
  rw [amp_lft, ← Mor.seq_assoc, tMap_seq_tMap,t.closed I h,Mor.aid_seq,tMap_aid,Mor.aid_seq]
lemma amp_signal (I) {w} (h : 0 ≤ w) :
    (t.amp e).signal I w = t.signal I w ⊗ₐ aid E.gen := by
  unfold signal
  rw [amp_open _ _ _ h,amp_emitG,tMap_seq_tMap,Mor.aid_seq]

omit [Venue B] in
lemma rational_free {x} (u : E.Clear x) : E.Rational x :=
  Bundle.d_ne_bot.mp (by rw [u]; simp)

omit [Venue B] in
lemma clear_rect {x y} (u : E.Clear x) (v : D.Clear y) :
    (E.tensor D).Clear (x.tensor y) := by
  rw [Bundle.Clear,Bundle.d_tensor (rational_free u) (rational_free v),u,v]
  simp

lemma clear_L (i : Socket E D X) {x} (u : E.Clear x) (d : D.Neutral) : X.Clear (i.L x) := by
  rw [Socket.L_eq,Socket.rect,i.clear]
  exact clear_rect u d.isRankSub_clear.top_mem

variable {t e} {e' : Alive X}
  {F : (t.amp e).Tune} {G : (t.amp e').Tune}
  {z : ℝ}

structure Broad (i : Socket E D X) (F : (t.amp e).Tune) (G : (t.amp e').Tune) (z) : Prop where
  first : Melodic F z
  second : Melodic G z
  neutral : D.Neutral
  wide : ∀ a I {w}, 0 ≤ w → G a I w = (i.pref (t.S I w)).L (F a I w)

namespace Broad
variable {i : Socket E D X} (h : Broad i F G z)
include h

lemma upper {u} (p : 0 ≤ u) :
    play G u ≤ (i.pref (t.T u)).L (play F u) := by
  apply iSup_le
  intro a
  refine tone_le (clear_L (i.pref (t.T u)) (clear_play F p) h.neutral) ?_
  intro s I w k d
  have m : (t.amp e).Hears s I (a+w-u) := ⟨d.prime,d.ordered,d.time⟩
  have b := plays F a s I p k m
  have u1 : (i.pref (t.S I w)).Across (i.pref (t.T w)) ((t.amp e).emitG I w)
      ((t.amp e').emitG I w) := by rw [amp_emitG,amp_emitG]; exact i.pref_across _
  have u2 : (i.pref (t.T w)).Across (i.pref (t.T u)) ((t.amp e).tail u w)
      ((t.amp e').tail u w) := by rw [amp_tail,amp_tail]; exact i.pref_across _
  unfold sample feed Span.sp
  erw [h.wide a I (p.trans k),(i.pref (t.S I w)).spL, (i.pref (t.T u)).spL,
      ←u1.loc_push, ←u2.loc_push]
  exact (i.pref _).locL_mono _ _ _ b

lemma louder (a) : level G a = level F a * D.rank := by
  unfold level
  rw [h.wide _ _ le_rfl,Socket.rk_L,mul_div_right_comm]
  rfl

lemma screen {u} (p : 0 ≤ u) :
    play G u = (i.pref (t.T u)).L (play F u) := by
  let w := max u z
  have k : u ≤ w := le_max_left ..
  have l : z ≤ w := le_max_right ..
  have r : play G w = (i.pref (t.T w)).L (play F w) := by
    apply eq_of_le_of_rk_ge (h.upper (p.trans k))
    rw [Socket.rk_L, h.first.exact_size l,h.second.exact_size l]
    simp only [h.louder, intervalIntegral.integral_mul_const]
    exact le_rfl
  rw [← h.first.law.pre p k, ← h.second.law.pre p k,amp_head,amp_head,r]
  exact ((i.pref_across _).push _).symm

lemma tests (a w) :
    test (play G) a w = (i.pref (t.T w)).L (test (play F) a w) := by
  simp only [test,RankHom.map_iInf]
  refine iInf_congr fun u => iInf_congr fun v => iInf_congr fun p => ?_
  rw [h.screen p.1,amp_block,amp_block]
  exact ((i.pref_across _).pull _).symm

lemma tape {d} (p : 0 ≤ d) (a) :
    tapeNote G d a = (i.pref (t.T d)).L (tapeNote F d a) := by
  rcases le_total a 0 with b|b
  · rw [tape_full _ _ b,tape_full _ _ b,map_top]
  unfold tapeNote tailcode
  have k : d ≤ a+d := by linarith
  rw [amp_late _ _ p k,amp_late _ _ p k,h.tests]
  exact ((i.pref_across _).pull _).symm

lemma tip_eq {d w} (p : 0 ≤ d) (k : d ≤ w) :
    tip (play G) w d = (i.pref (t.T d)).L (tip (play F) w d) := by
  unfold tip
  rw [amp_late _ _ p k, amp_late _ _ p k,h.screen (p.trans k)]
  exact ((i.pref_across _).pull _).symm

lemma slot (I a) :
    slotNote G I a = (i.pref (t.S I 0)).L (slotNote F I a) := by
  simp only [slotNote,resonance,RankHom.map_iInf]
  refine iInf_congr fun w => iInf_congr fun p => ?_
  rw [amp_signal _ _ _ p,amp_signal _ _ _ p,h.tests]
  exact ((i.pref_across _).pull _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Broad
