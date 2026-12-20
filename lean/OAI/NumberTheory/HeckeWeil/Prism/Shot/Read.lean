module

public import OAI.NumberTheory.HeckeWeil.Prism.Shot.Mask
public import OAI.NumberTheory.HeckeWeil.Prism.Mask.Lift
import OAI.NumberTheory.HeckeWeil.Prism.SensorRules

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [SaleAPI]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

open Filter Topology

lemma Mask.Good.ge [WidthRules] [Price.ScoreRules] [KernelAPI] {m : Mask Site}
    (h : m.Good) (y : A) : 1 ≤ m.packet P y := by
  rw [← Mask.shot_play]; exact h.shot.ge y

namespace Bell

variable {m : Mask Site} {x : Bell P A} {y : A} {f : PL Site}

lemma Read.send (h : x.Read y f) (g : A →ₐ[K] B) : (x.send g).Read (g y) f := by
  refine h.map g ?_
  rintro y p ⟨m, h, rfl, e⟩
  exact .basic ⟨m, h, rfl, by rw [← Mask.packet_send, ← send_mul, e]⟩

lemma Read.stay (h : x.Read y f) (w : Bell P A) : (x * w).Read y f := by
  refine h.lift ?_
  rintro y p ⟨m, h, rfl, e⟩
  exact .basic ⟨m, h, rfl, by rw [mul_right_comm, e]⟩

lemma Read.right (h : x.Read y f) (w : Bell P A) : (w * x).Read y f := by
  rw [mul_comm]; exact h.stay w

lemma Sound.add (h : x.Sound y f) (good : m.Good) (lt : m.main.b < f 0) :
    x * m.packet P y ≤ x * cash (excess m.profile f) := by
  rw [← Mask.shot_play, ← Mask.page]
  exact h _ _ good.shot (by rw [Mask.page, good.zero]; exact lt)

omit [SaleAPI] in
private lemma tendsto_pay (a : EReal) (r : ℝ) :
    Tendsto (fun ε => a + (↑(r * ε) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have he : Tendsto (fun ε => r * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.const_mul r
  simpa [Function.comp_def] using
    (EReal.continuousAt_add (p := (a, (↑(0 : ℝ) : EReal))) (by simp) (by simp)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr he))

variable [WidthRules] [Price.ScoreRules] [KernelAPI]

lemma packet_sound (m : Mask Site) : (x * m.packet P y).Sound y m.profile := by
  rw [← Mask.shot_play, ← Mask.page]; exact sound_shot _

lemma Read.sound (h : x.Read y f) : x.Sound y f :=
  sound_infers h (by rintro y f ⟨m, _, rfl, e⟩; rw [← e]; exact packet_sound m)

lemma Sound.free (h : x.Sound y m.profile) (good : m.Good) : x * m.packet P y = x := by
  refine le_antisymm ?_ ((mul_one x).ge.trans (mul_le_mul_right (good.ge y) x))
  apply le_def.mpr; intro L
  rw [Mask.packet, eval_mul_fin]
  refine iSup_le fun t => ?_
  let r : ℕ := t.1.sup fun d : m.Data => d none
  apply ge_of_tendsto (tendsto_pay _ r)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← eval_cash]
  have le : x * (m.lift (-ε)).packet P y ≤ x := by
    have k := h.add (good.lift (-ε))
      (by rw [good.zero]; exact add_lt_of_neg_right _ (neg_lt_zero.mpr hε))
    rwa [excess_zero (by
      rw [Mask.profile_lift]
      exact fun _ => add_le_of_nonpos_right (neg_nonpos.mpr hε.le)), cash_zero, mul_one] at k
  apply le_def.mp
  refine le_trans ?_ (mul_le_mul_left le _)
  rw [mul_assoc]
  apply mul_le_mul_right
  unfold Mask.packet
  refine select_cash Subtype.val Subtype.val_injective (fun _ _ _ => id) ?_
    (fun _ => rfl) ?_
  · exact fun d _ k => ⟨⟨d, t.2 d (fun a => let ⟨e, k⟩ := k a; ⟨_, e.2, k⟩)⟩, rfl⟩
  · rintro ⟨(d : m.Data), hd⟩ _
    change (m.play y).s d ≤ ((m.lift (-ε)).play y).s d + _
    rw [Mask.score_lift, mul_neg, add_assoc]
    rw [add_comm (-_), ← sub_eq_add_neg]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.le_sup (f := fun d : m.Data => d none) hd)) hε.le))

lemma packet_read (good : m.Good) (y : A) :
    (m.packet P y).Read y m.profile := by
  have h : (m.packet P y).Sound y m.profile := by
    simpa using packet_sound (x := (1 : Bell P A)) (y := y) m
  exact .basic ⟨m, good, rfl, h.free good⟩

lemma tap_read (a : Pair Site) (y : A) : (tap P y a).Read y a.pl := by
  rw [← Mask.packet_tap, ← Mask.profile_tap]; exact packet_read (Mask.good_tap _) _

lemma Read.tap_free {a : Pair Site} (h : x.Read y a.pl) : x * tap P y a = x := by
  rw [← Mask.profile_tap] at h
  rw [← Mask.packet_tap]
  exact h.sound.free (Mask.good_tap _)

lemma read_of_tap {a : Pair Site} (h : x * tap P y a ≤ x) : x.Read y a.pl := by
  have e : x * tap P y a = x :=
    le_antisymm h ((mul_one x).ge.trans (mul_le_mul_right (Has.tap_ge _ _) x))
  rw [← e]; exact (tap_read a y).right _

end Bell

end OAI.NumberTheory.HeckeWeil.Prism
