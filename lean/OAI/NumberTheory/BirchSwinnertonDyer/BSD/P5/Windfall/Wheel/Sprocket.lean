module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! # The two finite guard estimates, the arch guard estimate, and detection -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut
open Real Guard Rx
section
variable {F : Level} {p : Profile} {a b S Y : ℝ}
    (hp : 0 ≤ p) (ab : a ≤ b) (zeroS : 0 ≤ S) (zeroY : 0 ≤ Y)
    (span : ∀ z, 0 < p z → z.t ∈ Set.Icc a b)
    (height : ∀ z : TimeAxis, z.R * p z ≤ Y)
include hp ab zeroS zeroY span height

private lemma cost_test {A : Pole} (w : Place F)
    (pin : ∀ g : F.G, A.down F (g • w) ≤ S) :
    cost F w (ofSeam p) (ofX A) ≤
      ENNReal.ofReal (2 * exp b * S + Y * (2 * (b-a) + log (w.below ℚ).size)) := by
  cases w with
  | finite w =>
    let m := ⌊(b-a)/period w⌋₊ + 1
    have l := period_pos w
    have lo : b-a < (m:ℝ) * period w := (div_lt_iff₀ l).mp (by
      simpa [m] using Nat.lt_floor_add_one ((b-a)/period w))
    have hi : (m:ℝ) * period w ≤ b-a + period w := by
      simpa [m,add_mul] using (le_div_iff₀ l).mp
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr ab) l.le))
    refine (cost_fin_count_pin (exp_pos b).le zeroS zeroY pin
      (fun z hz => exp_le_exp.mpr (span z hz).2) height
      (m := m) (fun z z' h k => lt_of_le_of_lt
        (sub_le_sub (span z' k).2 (span z h).1) lo)).trans ?_
    rw [show log (((Place.finite w).below ℚ).size : ℝ) = period w by
      rw [Place.below_finite, Place.size_finite, period, ← FPlace.p_below ℚ w]; rfl,
      mul_assoc Y]
    gcongr
    · linarith [exp_pos b]
    · linarith
  | infinite w =>
    rw [Place.below_infinite]
    refine (cost_arch_span_pin (T := b + log 2) ab
      (lt_add_of_pos_right _ (log_pos (by norm_num))) hp zeroY span height pin).trans ?_
    simp only [exp_add, sub_add_cancel_left, exp_neg, exp_log (by norm_num : (0:ℝ)<2)]
    exact ENNReal.ofReal_le_ofReal (by simp; apply le_of_eq; ring)

/- As in the [guard control proofs](../../../P2/GuardCtrlImpl/CtrlImpl.lean),
pass the cost estimate into guard form. -/
private lemma span_guard (hf : p.AtLevel F) (v : Place ℚ) :
    GuardsAt F (ofSeam p) (ofX (S • Pole.atBase v))
      ((2 * exp b * S + Y * (2 * (b-a) + log v.size)) • Pole.atBase v) := by
  have hlog : 0 ≤ log v.size := log_nonneg (by exact_mod_cast v.size_pos)
  have h := sub_nonneg.mpr ab
  have hv := Pole.atLevel_atBase v F
  refine {
    nonneg := smul_nonneg (by positivity) (Pole.atBase_nonneg _)
    pin := (Pole.isPin_atBase _).smul _
    left := (atLevel_ofSeam ..).mpr hf
    right := (atLevel_ofX ..).mpr (hv.smul _)
    level := hv.smul _
    bound := fun w => ?_
  }
  by_cases e : w.below ℚ = v
  · subst v
    rw [Pole.down_smul, Pole.down_atBase, ite_eq_left rfl, mul_one]
    exact cost_test hp ab zeroS zeroY span height _ (fun g => by
      rw [Pole.down_smul, Pole.down_atBase, Place.below_smul, ite_eq_left rfl, mul_one])
  · rw [cost_zero_pin]
    · exact bot_le
    · intro x _
      rw [Pole.down_smul, Pole.down_atBase, Place.below_smul, ite_eq_right e, mul_zero]
      exact lt_irrefl _

end

variable {α I : Type} {b : Budget α} {t : Track b I} {s : I → α → ℝ} (h : t.Stunt s)

open RefinesPole

private abbrev pin (v : Place ℚ) (a : Span b) :=
  pinCutCtrl Pole (fun _ => v) (.const ..) a

include h

private lemma budget (v : Place ℚ) {a : Span b} (ha : Slate (s t.x) a.val) :
    ∃ d : Span b, Slate (s t.y) d.val ∧
      costPin t.e.val (pin v a).val (pin v d).val := by
  obtain ⟨φ,k,hp,⟨T₀,span⟩,_,p,e⟩ := h.display
  let T := |T₀|
  have hT : 0 ≤ T := abs_nonneg _
  have times z (hz : 0 < φ z) : -T ≤ z.t ∧ z.t ≤ T :=
    abs_le.mp ((span z hz.ne').trans (le_abs_self _))
  obtain ⟨C,l⟩ := Lid.layer hp (fun z hz => (times z hz).2)
  obtain ⟨K,hK,hb⟩ := ha.bound
  let M := 2*exp T*K + exp T*C*(2*(T - -T) + log v.size)
  have hC := l.pos
  have hM : 0 ≤ M := by
    have hlog : 0 ≤ log v.size := log_nonneg (by exact_mod_cast v.size_pos)
    unfold M
    rw [sub_neg_eq_add]
    positivity
  let d : Span b := ⟨_,map_nonneg (h.lin t.y).mult hM⟩
  refine ⟨d, Slate.mult ..,fun i => costPin_of_guards _ _ _ _ _ ?_⟩
  let u := s t.y i - s t.x i
  have uk : s t.y i - k i - (s t.x i - k i) = u := sub_sub_sub_cancel_right ..
  have bd z (hz : 0 < t.e.val i z) : z.t ∈ Set.Icc (-T+u) (T+u) := by
    rw [e,zoom_pos,uk] at hz
    exact ⟨le_sub_iff_add_le.mp (times _ hz).1, sub_le_iff_le_add.mp (times _ hz).2⟩
  let Y := exp (T+u) * (exp (s t.x i)*C)
  have pos : 0 ≤ Y := by unfold Y; positivity
  have height (z : TimeAxis) : z.R * t.e.val i z ≤ Y := by
    rcases le_or_gt (t.e.val i z) 0 with a|a
    · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos z.t).le a).trans pos
    refine mul_le_mul (exp_le_exp.mpr (bd z a).2) ?_ a.le (exp_pos _).le
    rw [e]
    refine (l.zoom_lid _ _ |>.height z).trans ?_
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (sub_le_self _ (p i))) hC
  obtain ⟨_,hf⟩ := (t.e.val i).level
  refine (span_guard (t.e.property i) (by linarith) (a.property i) pos bd height hf v).guards.mono
    (smul_le_smul_of_nonneg_right ?_ (Pole.atBase_nonneg _)) ((Pole.isPin_atBase _).smul _)
  rw [add_sub_add_right_eq_sub]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb i) (by positivity)) le_rfl).trans ?_
  change _ ≤ M * exp (s t.y i)
  apply le_of_eq
  unfold Y M u
  rw [exp_add,exp_sub]
  field_simp

private lemma tip {w : Ctrl b.u ℝ} (hw : Slate (s t.x) w) :
    ∃ d, Slate (s t.y) d ∧ t.Tip w d := by
  let a : Span b := ⟨w ⊔ 0, le_sup_right⟩
  have ha : Slate (s t.x) a.val := hw.sup .zero
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let q : Nat.Primes := ⟨3,Nat.prime_three⟩
  obtain ⟨_,hd,r⟩ := budget h (.finite p) ha
  obtain ⟨_,hd',r'⟩ := budget h (.finite q) ha
  have ne : p ≠ q := by intro h; have := congrArg Subtype.val h; simp [p,q] at this
  refine ⟨_, hd.add hd', _,_,_,_, .costPin t.ne r,.costPin t.ne r',
    ?_,?_, apart_pinCutCtrl _ (fun _ => by simpa) _ _ _ _,?_⟩ <;> simp [pin,a]

private lemma invoice {D : OTb b I} (hw : t.On s D.width) :
    ∃ d : Span b, Slate (s t.y) d.val ∧ t.Invoice D d.val := by
  have tall : t.On s (D.width + D.width) := hw.add hw
  obtain ⟨_,hd,g⟩ := tip h (tall _ t.x_mem)
  exact ⟨⟨_,le_sup_right⟩, (hd.add (tall _ t.y_mem)).sup .zero,
    g.mono le_rfl (le_sub_iff_add_le.mpr le_sup_left)⟩

lemma detect_x {D : OTb b I} (hw : t.On s D.width) :
    ∃ d : Span b, Slate (s t.x) d.val ∧ t.Detect t.x D d.val :=
  let ⟨_,g,q⟩ := invoice h.flip hw.flip
  ⟨_,g,.inl ⟨rfl,q⟩⟩

open Short in
lemma mark_guard [Finite I] [LinearOrder I]
    {R : Realization} [R.World] {B : α → AxBlock ℝ I}
    (S : Station R B (.ord b I)) {a : Span b} (ha : Slate (s t.x) a.val) :
    ∃ d : Span b, Slate (s t.y) d.val ∧ S.Restr [arch t.y d] (t.marked t.x a) := by
  obtain ⟨d,g,r⟩ := budget h (.infinite ratInf) ha
  have m : FrameRule t.cut (arch t.x a) (arch t.y d) := .costPin t.ne r
  refine ⟨d,g,fun j => (j.sense.restr_iff).mpr (fun q hq => ?_)⟩
  simp [Sonde.cuts] at hq
  subst q
  have k : (Panel.ofList (t.marked t.x a)).Guard (arch t.y d) :=
    (Panel.guard_rule m).subset (List.Perm.swap ..).subset
  exact k.killed j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
