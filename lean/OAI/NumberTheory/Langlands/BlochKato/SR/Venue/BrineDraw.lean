module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Brine
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.BlochKato.SR.Stride
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Plus gauge mixed readings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Venue
variable (A : Venue T) (o : Bool) (i : T.I) (s : ℝ)

/-- Probe both the row reading and the meter directly. -/
def double (l : T.Label i) : Tone ((T.reg i T.bed).prod (T.tile i)).lab :=
  (A.row o s i l).product (Tone.full (T.tile i).lab s)

private lemma dbl (hs : 0 ≤ s) (l) (x y) :
    A.double o i s l x y =
      Tone.single (A := ((T.reg i T.bed).prod (T.tile i)).lab)
        (fun z => (A.salt o i l z.1, z.2)) s x y := by
  unfold double
  rw [A.row_salt]
  let v := A.salt o i l
  unfold Tone.product Tone.single Tone.full
  by_cases b : x.2 = y.2
  · by_cases c : v x.1 = v y.1
    · have z : (v x.1,x.2) = (v y.1,y.2) := Prod.ext c b
      rw [ite_eq_left z, ite_eq_left b, ite_eq_left b, ite_eq_left c, ite_self]
    · have z : (v x.1,x.2) ≠ (v y.1,y.2) := fun e => c (congrArg Prod.fst e)
      rw [ite_eq_right z, ite_eq_right (show x.1 ≠ y.1 from fun e => c (congrArg v e)), ite_eq_left b, ite_eq_right c]
  · have z : (v x.1,x.2) ≠ (v y.1,y.2) := fun e => b (Prod.mk.inj e).2
    rw [ite_eq_right z, ite_eq_right b, ite_eq_right b]
    split; · rfl
    split <;> simp [hs]

variable {A} {s}

namespace Good
variable (h : A.Good) (hs : 0 ≤ s)
include h hs

private lemma double_good (l) : (A.double o i s l).Good :=
  (h.row_budget o hs i l).good.product (Tone.good_full ..)

private lemma lengths (l) :
    dist ((A.double o i s l).state (T.E i).X)
        ((A.dose (A.salt o i) l).state (T.E i).X) ^ 2 =
      (s-A.s.d)^2 + s^2 := by
  let Y := T.reg i T.bed
  let Z := T.tile i
  let v := A.salt o i l
  let e : Gate (Y.lab.prod Z.lab) _ := shear Z ⟨v,trivial⟩
  have e₁ : Tone.pull e (A.double o i s l) = A.double o i s l := by
    funext x y
    rw [Tone.pull, A.dbl o i s hs, A.dbl o i s hs]
    have k : (v x.1,x.2 + v x.1) = (v y.1,y.2 + v y.1) ↔ (v x.1,x.2) = (v y.1,y.2) := by
      by_cases c : v x.1 = v y.1 <;> simp [c]
    unfold Tone.single
    split
    · rename_i hz; exact (ite_eq_left (k.mp hz)).symm
    · rename_i hz; exact (ite_eq_right (k.not.mp hz)).symm
  let w := (0 : Tone Y.lab).product (Tone.full Z.lab A.s.d)
  have gw : w.Good := Tone.good_zero.product (Tone.good_full ..)
  have z (x y) : w x y = Tone.full Z.lab A.s.d x.2 y.2 := by
    unfold w Tone.product Tone.full
    split; · rfl
    by_cases k : x.2 = y.2 <;> simp [k,A.s.dpos.le]
  have e₂ : A.dose (A.salt o i) l = Tone.pull e w := by
    funext x y; rw [Tone.pull,z]; rfl
  rw [e₂,← e₁,Tone.state_pull _ _ (h.double_good o i hs l), Tone.state_pull _ _ gw,
      dist_push]

  have p := h.row_budget o hs i l
  unfold double w
  rw [Tone.state_product _ p.good (Tone.good_full ..),
    Tone.state_product _ Tone.good_zero (Tone.good_full ..), Tone.state_zero,
    dist_tens_sq,p.norm,Tone.state_full,Tone.state_full, dist_anchor,
    show (T.E i).X.rate Z.lab = 1 from h.toRunning.rate_block i,Real.sqrt_one,mul_one,sq_abs,
    add_comm]

private lemma listen_double (x) (z : T.Ruler i) :
    A.axis o i (A.double o i s) (x ⊗ₑ z) =
      A.axis o i (A.row o s i) x + s * lon z := by
  have : IsCone (T.view o i).X := (h.sound o i).cone
  obtain ⟨e,p⟩ := h.axis o i false _ h.good
  have g (l) := (h.row_budget o hs i l).good
  unfold axis
  simp only [double, e.J_prism p _ _ (g _)]
  rw [integral_add (h.int_axis o g x) (integrable_const _),integral_const,
    phaseMeasure_real_univ,smul_eq_mul, ← h.prime,add_div,
    mul_div_cancel_left₀ _ A.s.p_pos.ne']

omit hs in
private lemma mixed {v w : T.Label i → Tone X.lab}
    (p : ∀ l, (v l).Good) (q : ∀ l, (w l).Good) {M : ℝ}
    (hd : ∀ l, dist ((v l).state (T.E i).X) ((w l).state (T.E i).X) = M)
    (x y) :
    |(A.axis o i v x - A.axis o i w x) - (A.axis o i v y - A.axis o i w y)| ≤
      dist x y * M := by
  have : IsCone (T.view o i).X := (h.sound o i).cone
  have e := (h.axis o i false _ h.good).1
  unfold axis
  rw [← sub_div, ← sub_div, ← sub_div, abs_div, abs_of_pos A.s.p_pos,
    div_le_iff₀ A.s.p_pos]
  have a := h.int_axis o p
  have b := h.int_axis o q
  have : dist x y * M * A.s.P =
      ∫ _ : Phase (T.Gr i) A.p, dist x y * M ∂phaseMeasure (T.Gr i) A.p := by
    rw [integral_const, phaseMeasure_real_univ,smul_eq_mul, ← h.prime,mul_comm]
  rw [this, ← integral_sub' (a x) (b x), ← integral_sub' (a y) (b y),
    ← integral_sub ((a x).sub (b x)) ((a y).sub (b y)), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun z =>
    (e.J_mixed ..).trans_eq (congrArg (dist x y * ·) (hd _)))

theorem draw (x y r t) :
    ((A.axis o i (A.row o s i) x - A.axis o i (A.row o s i) y) + s*(t-r)
        - T.d * (A.brine o i x r - A.brine o i y t))^2 ≤
      (dist x y ^ 2 + (r-t)^2) * ((s-T.d)^2 + s^2) := by
  rw [← h.temp]
  have d (l) := congrArg Real.sqrt (h.lengths o i hs l)
  simp only [Real.sqrt_sq dist_nonneg] at d
  have k := h.mixed o i (X := (T.reg i T.bed).prod (T.tile i)) (h.double_good o i hs)
    (fun l => (h.dose (A.salt o i) l).good) d
    (x ⊗ₑ T.rule i o r) (y ⊗ₑ T.rule i o t)
  have z := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity), dist_tens_sq,h.toRunning.rule_dist,sq_abs,
    h.listen_double o i hs, h.listen_double o i hs] at z
  refine le_trans (le_of_eq (congrArg (· ^ 2) ?_)) z
  unfold brine gauge probe Screen.rule
  rw [← sub_div, mul_div_cancel₀ _ A.s.dpos.ne', lon_warm, lon_warm,
    show (T.E i).X.rate (T.tile i).lab = 1 from h.toRunning.rate_block i]
  ring

end Good
end Venue
end OAI.NumberTheory.Langlands.BlochKato.SR
