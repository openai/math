module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Room
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.VectorOps

/-!
# K phase estimates

Here we verify the master phase claims (`Master.Law`), including
through-workspace frame jet prices against the horizontal pairing.
Comparing to rates and budgets of each solver: see Pitch.

## Orders and gaps of K aperture phases

An integer combination on the angle lattice (through the terminal
pair with a narrower cap) can't resonate the horizontal frequency,
by strict norm separation using that a nonzero integer has norm ≥ 1.
All applicable globally, not just on stationary sectors.

We also collect here the comparisons for the fixed K solver terms.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion.Phrase

open Analysis.AsymptoticField Set Master
open Real (exp)
open scoped FastCol ShearAmplifier.Estimates

variable [p : Params]

lemma toll_low (i) : p.B 835 ≤ toll i :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (p.B_pos 825).le)

lemma toll_high [Separated p] (i) : toll i ≤ p.B 835.1 := by
  calc
    _ ≤ p.B 835 + 18 * Master.gap :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast i.isLt.le) (p.B_pos 825).le)
    _ ≤ _ := by tfast

lemma toll_lt {i j} (h : i < j) : toll i + p.B 825 ≤ toll j := by
  unfold toll Master.gap
  rw [add_assoc, ← add_one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show i.val + 1 ≤ j.val from h)) (p.B_pos 825).le)

variable [Scale]

lemma ell_pos (i) : 0 < ell i := cpowN_pos _

lemma norm_ell (i) : ‖ell i‖ = exp (-toll i) := norm_cpowN _

lemma norm_freq (i) : ‖freq i‖ = ‖gamma i‖ / ‖pitch i‖ :=
  norm_div _ _

lemma norm_delta : ‖delta‖ = exp (Expo.κ * (-0.02)) := norm_cpowN _

attribute [local trop_rule] norm_ell norm_freq norm_delta

variable [Separated p]

lemma gamma_lo (i) : exp (-(Expo.κ * 1.641)) ≤ ‖gamma i‖ := by
  unfold gamma
  split_ifs <;> trop []

lemma gamma_hi (i) : ‖gamma i‖ ≤ 1 := by
  unfold gamma
  split_ifs <;> trop []

lemma freq_hi (i) : ‖freq i‖ ≤ exp (p.B 836) := by
  trop [gamma_hi i, lin% toll_high (slot i).castSucc]

private lemma freq_strict {i j} (hs : slot i < slot j) :
    exp (p.B 800) * ‖freq i‖ < ‖freq j‖ := by
  have h : (slot i).castSucc < (slot j).castSucc := hs
  trop [gamma_hi i, gamma_lo j, lin% toll_lt h]

omit [Scale] [Params] [Separated p] in
private lemma slot_single {i j} (hne : slot i ≠ 1) (hl : slot i ≠ 16)
    (he : slot j = slot i) : j = i := by
  have aux k (hk : slot k = slot i) : k = lead (slot i) :=
    (sparse hne hk).resolve_right (fun e => hl (hk.symm.trans (e ▸ rfl)))
  exact (aux j he).trans (aux i rfl).symm

/-- Separation also within slot 1. -/
lemma freq_wide {i j} (h : i < j) (hi : i < 17) :
    exp (p.B 800) * ‖freq i‖ < ‖freq j‖ := by
  rcases (slot_mono h.le).lt_or_eq with hs | hs
  · exact freq_strict hs
  have hl : slot i ≠ 16 := mt slot_eq_last.mp (by omega)
  have hone : slot i = 1 := by_contra fun hne => h.ne' (slot_single hne hl hs.symm)
  have hi' := slot_eq_one.mp hone
  have hj' := slot_eq_one.mp (hs.symm.trans hone)
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 2 := by omega
  rw [norm_freq, norm_freq, show gamma 1 = -(delta * ShearAmplifier.α) from rfl,
    show gamma 2 = 1 from rfl, show pitch 1 = pitch 2 from rfl]
  trop []

/-- Through terminal pair; here terminal separation is weaker. -/
lemma freq_gap {i j} (h : i < j) :
    exp (p.B 797) * ‖freq i‖ ≤ ‖freq j‖ := by
  by_cases hi : i < 17
  · exact le_trans (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _)) (freq_wide h hi).le
  obtain ⟨rfl, rfl⟩ : i = 17 ∧ j = 18 := by omega
  rw [norm_freq, norm_freq, show gamma 17 = -ShearAmplifier.α₂ from rfl,
    show gamma 18 = ShearAmplifier.probe from rfl, show pitch 17 = pitch 18 from rfl]
  trop []

lemma freq_low (i) : exp (p.B 835) ≤ ‖freq i‖ := by
  have h : ‖freq 0‖ = exp (p.B 835) := by
    rw [norm_freq, show gamma 0 = 1 from rfl]
    norm_num [pitch, norm_ell, toll, slot_zero, Real.exp_neg]
  rw [← h]
  rcases (Fin.zero_le i).eq_or_lt with rfl | hi
  · exact le_rfl
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by tfast)) (freq_gap hi)

lemma freq_gap_ceiling {i j} (h : i < j) :
    ceiling i * ‖freq i‖ < ‖freq j‖ := by
  unfold ceiling
  split
  · have hp : 0 < ‖freq i‖ := lt_of_lt_of_le (Real.exp_pos _) (freq_low i)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by tfast) hp) (freq_gap h)
  · exact freq_wide h (by omega)

/-- Joint no-cancellation estimate. Applicable globally off occupied sectors too. -/
lemma pair (m : Fin 19 → 𝓡) (hm : ∀ i, m i ∈ cInt) (hc : ∀ i, ‖m i‖ ≤ ceiling i) (i) :
    ‖m i * freq i‖ ≤ ‖m ⬝ᵥ freq‖ := by
  classical
  by_cases hi : m i = 0
  · rw [hi, zero_mul, norm_zero]
    exact norm_nonneg _
  let S : Finset (Fin 19) := {j | m j ≠ 0}
  have hS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hmono {j k} (hk : k ∈ S) (hjk : j < k) :
      ‖m j * freq j‖ < ‖m k * freq k‖ := by
    rw [norm_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)) <|
      lt_of_lt_of_le (freq_gap_ceiling hjk) <|
      le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_int (hm k) (Finset.mem_filter.mp hk).2)
  have e : ∑ j ∈ S, m j * freq j = m ⬝ᵥ freq := by
    refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
    simp [S] at hj
    rw [hj, zero_mul]
  rw [← e, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hS⟩]
  · exact Finset.le_sup' (f := fun j => ‖m j * freq j‖) hS
  · intro j hj k hk hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hmono hk h).ne
    · exact (hmono hj h).ne'

theorem order : Master.Order where
  ell_pos := ell_pos
  norm_ell := norm_ell
  gamma_lo := gamma_lo
  gamma_hi := gamma_hi
  lo := freq_low
  hi := freq_hi
  gap := freq_gap
  wide := freq_wide
  pair := pair

/-! ## Solver target comparisons -/

section
omit [Scale]

lemma row_bounds (i : Fin 18) :
    (33 - (i.val : ℝ)) * p.B 823 ∈ Icc (p.B 819) (p.B 824) := by
  constructor
  · have h : (i.val : ℝ) ≤ 18 := by exact_mod_cast i.isLt.le
    have he := mul_le_mul_of_nonneg_right (sub_le_sub_left h 33) (p.B_pos 823).le
    exact le_trans (by tfast) he
  · calc
      _ ≤ 33 * p.B 823 := mul_le_mul_of_nonneg_right
        (sub_le_self _ (Nat.cast_nonneg _)) (p.B_pos 823).le
      _ ≤ _ := by tfast

lemma target_low (i) : p.B 817 ≤ target i := by
  unfold target
  split_ifs
  · tfast
  · tfast
  · exact le_trans (by tfast) (row_bounds i).1

lemma target_high (i) (hi : i ≠ 0) : target i ≤ p.B 824 := by
  rw [target, ite_eq_right hi]; split
  · tfast
  · exact (row_bounds i).2

lemma target_pos (i) : 0 < target i := lt_of_lt_of_le (p.B_pos _) (target_low i)

lemma target_cap (i : Fin 17) :
    target i.castSucc ≤ (if i = 0 then p.B 831 else p.B 824) := by
  split
  · subst i; simp [target]; tfast
  · exact target_high _ (by simp [*])

lemma target_drop (i : Fin 17) :
    target i.succ + p.B 823 ≤ target i.castSucc := by
  rcases eq_or_ne i 0 with rfl | hi
  · refine le_trans (add_le_add (target_high _ (Fin.succ_ne_zero _)) le_rfl) ?_
    simp [target]; tfast
  rw [target, target, ite_eq_right (Fin.succ_ne_zero _),
    ite_eq_right (show i.castSucc ≠ 0 by simpa using hi),
    ite_eq_right (show i.castSucc ≠ 17 from (show i.castSucc < 17 from i.isLt).ne)]
  refine le_trans (add_le_add (show _ ≤ (33 - (i.succ.val : ℝ)) * p.B 823 from ?_) le_rfl) ?_
  · split
    · exact le_trans (by tfast) (row_bounds _).1
    · exact le_rfl
  · simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc]
    apply le_of_eq; ring

end

open NonlinearStack

theorem terms_ok : terms.OK where
  norm_ell := norm_ell
  p_pos _ := p.B_pos _
  q_pos := p.B_pos _
  floor i := le_trans (by tfast) (target_low i)
  amp_lo i := by
    change target i.succ + 50 * tax (p.B 812.7) ≤
      if i = 16 then p.B 818 else target i.castSucc
    split
    · subst i; change 0.8 * p.B 818 + _ ≤ _; tfast
    · exact le_trans (add_le_add le_rfl (by tfast)) (target_drop i)
  amp_hi i := by
    change (if i = 16 then p.B 818 else target i.castSucc) ≤ target i.castSucc
    split
    · subst i
      change p.B 818 ≤ (33 - ((16 : Fin 18).val : ℝ)) * p.B 823
      exact le_trans (by tfast) (row_bounds _).1
    · exact le_rfl
  gap i := by
    refine le_trans ?_ (show p.B 825 ≤ toll i.succ - toll i.castSucc
      from (le_sub_iff_add_le').mpr (toll_lt (Nat.lt_succ_self i.val)))
    change target i.succ + 100 * tax (p.B 812.7) ≤ _
    exact le_trans (add_le_add (target_high _ (Fin.succ_ne_zero _)) le_rfl) (by tfast)

end PressureFeedback.FinalInsertion.Phrase

/-!
## Estimates for the K carrier frame

Write the two components of a wave normal in terms of the horizontal
row and the pure axial direction. When passing to the varying row
we get a shear: the horizontal-length term times a derivative of
the row. The small rate cost of the moving frame suffices, as does
the small price even of the last pair inverse determinant. Throughout
the room the secular frequency bound upgrades to a jet bound on the
**entire** vector in terms of its horizontal size.
-/

namespace PressureFeedback.FinalInsertion.Master

open Analysis.AsymptoticField

lemma Reed.Ready.axis_norm [Scale] [Params] {r : Reed} (hr : r.Ready)
    (z) : ‖r.axis z‖ = 1 := by
  have he := norm_dot_self (r.axis z)
  rw [hr.unit, norm_one, ← sq] at he
  rw [← Real.sqrt_sq (norm_nonneg _), ← he, Real.sqrt_one]

end PressureFeedback.FinalInsertion.Master

namespace PressureFeedback.FinalInsertion.Phrase

open Analysis.AsymptoticField Set Filter Master
open Real (exp)
open scoped FastCol ShearAmplifier.Estimates Topology

variable [Scale] [p : Params] {r : Reed}

lemma norm_window {v} (hv : v ∈ window) : ‖v‖ ≤ 1 := by
  rw [norm_asymptoticVector3]
  exact max_le hv.1 (hv.2.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (p.B_pos _).le)))

lemma proj (x : AsymptoticVector3) :
    PositiveOrderJetBound window (fun y => y 2) x {v | ‖v‖ ≤ exp (-p.B 810.2)} := by
  have hz : 0 ∈ window := by simp [window, (Real.exp_pos _).le]
  refine (PositiveOrderJetBound.id hz Subset.rfl).clm (.proj 2) ?_
  exact fun v hv => hv.2

variable (hr : r.Ready)
include hr

lemma regular_axis : Regular (fun y : AsymptoticVector3 => r.axis (y 2)) :=
  hr.reg.comp (.apply .id 2) (mapsTo_univ ..)

/-- The same pricing as the input tilts, including at the rigid slots. -/
lemma slope_price (i) : Regular (r.slope i) ∧ ∀ z,
    JetBound {v | ‖v‖ ≤ exp (-p.B 810.2)} (r.slope i) z (exp (Expo.κ * 1.642)) := by
  let Priced (f : 𝓡 → 𝓡) := Regular f ∧ ∀ z,
    JetBound {v | ‖v‖ ≤ exp (-p.B 810.2)} f z (exp (Expo.κ * 1.642))
  have const {c : 𝓡} (hc : ‖c‖ ≤ exp (Expo.κ * 1.642)) : Priced (fun _ => c) :=
    ⟨.const _, fun _ => (JetBound.const _).mono hc⟩
  change Priced (r.slope i)
  unfold Reed.slope
  split_ifs
  · apply const; trop [lin% p.B_pos 800]
  · apply const; trop [norm_delta, lin% p.B_pos 800]
  · apply const; trop [lin% p.B_pos 800]
  · apply const; simp [(Real.exp_pos _).le]
  · exact ⟨hr.tilt_regular _, hr.tilt_jet _⟩

/-- Phase longitude primitive. -/
def bend (r : Reed) (i z) := intervalIntegral 0 z (r.slope i)

lemma regular_bend (i) : Regular (bend r i) :=
  regular_intervalIntegral_right (slope_price hr i).1 _

lemma bend_deriv (i z) : HasDerivAt (bend r i) (r.slope i z) z :=
  hasDerivAt_intervalIntegral (slope_price hr i).1.ni _ _

lemma reg : Regular r.phase := by
  refine RegularOn.pi (fun i => ?_)
  simp only [Reed.phase, div_eq_mul_inv]
  exact ((RegularOn.const _).mul (RegularOn.dot (regular_axis hr) (RegularOn.id.clm _))).add
    (((regular_bend hr i).comp (.apply .id 2) (mapsTo_univ ..)).mul (.const _))

lemma dirDerivWithin_phase (i v x) :
    dirDerivWithin univ v (fun y => r.phase y i) x = v ⬝ᵥ r.grad i x := by
  have hz : HasRegularDerivAlongAt x v (fun y => y 2) (v 2) := .apply .id _
  have he : HasRegularDerivAlongAt x v (fun y => r.axis (y 2))
    (v 2 • dirDerivWithin univ 1 r.axis (x 2)) := by
    refine ((hr.reg.regAt univ_mem).cdat (v 2)).comp hz |>.of_eq ?_
    simpa using (dirDerivWithin_smul_dir (x := x 2) univ r.axis (v 2) 1)
  have hp := (he.dot (HasRegularDerivAlongAt.id.clm hor)).const_mul (freq i)
  have hb : HasRegularDerivAlongAt (x 2) (v 2) (bend r i) (v 2 * r.slope i (x 2)) := by
    refine ⟨(regular_bend hr i).regAt univ_mem, ?_⟩
    rw [← dirDerivWithin_of_hasDerivAt (bend_deriv hr i _), ← smul_eq_mul, ← dirDerivWithin_smul_dir,
      smul_eq_mul, mul_one]
  have hd := (hb.comp (f := fun y : AsymptoticVector3 => y 2) hz).div_const (pitch i)
  refine (hp.add hd).eqn.trans ?_
  unfold Reed.grad Reed.normal
  rw [dotProduct_smul, dotProduct_add]
  rw [dotProduct_hor v (mk3 _ _), dotProduct_hor v (mk3 0 _)]
  simp only [hor_mk3, mk3_two, dotProduct_zero, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (r.axis _) (hor v)]
  unfold freq
  ring

/-- Shear correction. -/
def shear (r : Reed) (x : AsymptoticVector3) := dirDerivWithin univ 1 r.axis (x 2) ⬝ᵥ hor x

lemma regular_shear : Regular (shear r) :=
  RegularOn.dot ((hr.reg.cd uniqueDiffOn_univ 1).comp (.apply .id 2) (mapsTo_univ ..))
    (RegularOn.id.clm _)

lemma grad_regular (i) : Regular (r.grad i) :=
  (RegularOn.const _).smul
    ((RegOn.mk3 ((RegularOn.const _).smul (regular_axis hr))
      ((slope_price hr i).1.comp (.apply .id 2) (mapsTo_univ ..))).add
        (RegOn.mk3 (RegularOn.const _) ((RegularOn.const _).mul (regular_shear hr))))

section

omit hr

lemma sector (i) (x : AsymptoticVector3) (e) (he : r.axis =ᶠ[𝓝 (x 2)] fun _ => e) :
    pitch i • r.grad i x = mk3 (gamma i • e) (r.slope i (x 2)) := by
  have h : dirDerivWithin univ 1 r.axis (x 2) = 0 := by
    simp [dirDerivWithin, he.fderiv_eq]
  rw [Reed.grad, smul_smul, mul_inv_cancel₀ (ell_pos _).ne', one_smul, h]
  simp [Reed.normal, he.self_of_nhds]

lemma grad_h (i x) : hor (r.grad i x) = freq i • r.axis (x 2) := by
  simp only [Reed.grad, Reed.normal, map_add, map_smul, hor_mk3, add_zero, smul_smul]
  rw [freq, div_eq_inv_mul]

lemma combo_h (m x) : hor (r.combo m x) = (m ⬝ᵥ freq) • r.axis (x 2) := by
  simp only [Reed.combo, dotProduct, map_sum, map_smul, grad_h, smul_smul, Finset.sum_smul]

end

/-! ## Whole-frame jet prices -/

variable [Separated p]

omit hr in
lemma proj_axis (x) :
    PositiveOrderJetBound window (fun y => y 2) x {v | ‖v‖ ≤ exp (-p.B 800)} :=
  (proj x).mono fun _ h =>
    le_trans h (show exp (-p.B 810.2) ≤ exp (-p.B 800) by tfast)

lemma jet_axis (x) : JetBound window (fun y => r.axis (y 2)) x 1 :=
  (hr.jet _).comp (proj_axis x)

lemma jet_axis_dirDerivWithin (x) :
    JetBound window (fun y => dirDerivWithin univ 1 r.axis (y 2)) x (exp (p.B 800)) := by
  have hz := (hr.jet (x 2)).dirDerivWithin_of_cost 1 (Real.exp_pos (p.B 800)) (by
    intro c hc
    simpa only [smul_eq_mul, mul_one, Set.mem_ofPred_eq, Real.exp_neg] using hc.le)
  rw [one_mul] at hz
  exact hz.comp (f := fun y : AsymptoticVector3 => y 2) (proj_axis x)

omit hr in
lemma jet_hor {x} (hx : ‖x‖ ≤ exp (p.B 800)) :
    JetBound window hor x (exp (p.B 800)) :=
  CJet.hor (JetBound.id hx (fun _ hv => (norm_window hv).trans (by tfast)))

lemma jet_shear {x} (hx : ‖x‖ ≤ exp (p.B 800)) :
    JetBound window (shear r) x (exp (p.B 800.1)) :=
  (JetBound.dot (jet_axis_dirDerivWithin hr _) (jet_hor hx)).mono (by tfast)

lemma grad_jet (i) {x} (hx : ‖x‖ ≤ exp (p.B 800)) :
    JetBound window (r.grad i) x (exp (p.B 801) / ‖pitch i‖) := by
  have hn := CJet.mk3 ((JetBound.const (gamma i)).smul (jet_axis hr x))
    (((slope_price hr i).2 _).comp (proj x))
  have hs := CJet.mk3 (JetBound.const 0) ((JetBound.const (gamma i)).mul (jet_shear hr hx))
  exact ((JetBound.const (pitch i)⁻¹).smul (hn.add hs)).mono (by trop [gamma_hi i])

lemma jet_bend (i) {z} (hz : ‖z‖ ≤ exp (p.B 800)) :
    JetBound {v | ‖v‖ ≤ exp (-p.B 810.2)} (bend r i) z (exp (p.B 801)) := by
  refine .of_deriv ((regular_bend hr i).regAt univ_mem) ((slope_price hr i).2 z)
    (Eventually.of_forall (bend_deriv hr i)) ?_ ?_
  · exact le_trans (norm_intervalIntegral_le ((slope_price hr i).1.ni.mono (subset_univ _))
      (fun t _ => ((slope_price hr i).2 t).norm)) (by simp only [sub_zero]; trop [hz])
  · intro v hv
    have hv' : ‖v‖ ≤ exp (-p.B 810.2) := hv
    trop [hv']

attribute [local trop_rule] norm_freq norm_ell

lemma jet_phase {x} (hx : ‖x‖ ≤ exp (p.B 800)) :
    JetBound window r.phase x (exp (p.B 836)) := by
  refine JetBound.pi (Real.exp_pos _).le (fun i => ?_)
  simp only [Reed.phase, div_eq_mul_inv]
  have ha := (JetBound.const (freq i)).mul (JetBound.dot (jet_axis hr x) (jet_hor hx))
  have hb := (jet_bend hr i ((norm_le_pi_norm x 2).trans hx)).comp
    (f := fun y : AsymptoticVector3 => y 2) (proj x)
  refine (ha.add (hb.mul (JetBound.const _))).mono ?_
  trop [gamma_hi i, lin% toll_high (slot i).castSucc]

lemma combo_jet (m) (hm : ∀ i, m i ∈ cInt) (hc : ∀ i, ‖m i‖ ≤ ceiling i)
    (x) (hx : ‖x‖ ≤ exp (p.B 800)) :
    JetBound window (r.combo m) x (exp (p.B 802) * ‖m ⬝ᵥ freq‖) := by
  refine JetBound.sum (F := fun i y => m i • r.grad i y) (by positivity) (fun i _ => ?_)
  refine ((JetBound.const _).smul (grad_jet hr i hx)).mono ?_
  trop [pair m hm hc i, gamma_lo i]

/-! ## Slot dual frame -/

omit hr

lemma gamma_ne (j) : gamma j ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) (gamma_lo j))

/-- Desired dual in the unsheared horizontal/vertical coordinates. -/
def Inverse (r : Reed) (i : Fin 19) : Prop :=
  ∃ a b : 𝓡, ‖a‖ ≤ exp (p.B 801) ∧ ‖b‖ ≤ exp (p.B 801) ∧
    ∀ j, slot j = slot i → ∀ z, a * gamma j + b * r.slope j z = if j = i then 1 else 0

/-- Paired slot with second pure horizontal. Solve triangularly. -/
private lemma inverse_pair (i k l) (h : ∀ j, slot j = slot i → j = k ∨ j = l)
    (s : 𝓡) (hk : ∀ z, r.slope k z = s) (hl : ∀ z, r.slope l z = 0)
    (hs : exp (-p.B 800) ≤ ‖s‖) : Inverse r i := by
  let d (j) : 𝓡 := if j = i then 1 else 0
  have hd (j) : ‖d j‖ ≤ 1 := by dsimp [d]; split <;> simp
  have hne : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hs)
  let a := d l / gamma l
  let b := (d k - a * gamma k) / s
  have ha : ‖a‖ ≤ exp (p.B 800.1) := by
    unfold a
    trop [hd l, gamma_lo l]
  refine ⟨a, b, ha.trans (by tfast), ?_, ?_⟩
  · unfold b
    trop [hd k, gamma_hi k, ha, hs]
  · intro j hj z
    change _ = d j
    rcases h j hj with h | h <;> subst j
    · rw [hk]; dsimp only [b]
      rw [div_mul_cancel₀ _ hne, add_sub_cancel]
    · rw [hl, mul_zero, add_zero]
      exact div_mul_cancel₀ _ (gamma_ne _)

lemma inverse (r : Reed) (i) : Inverse r i := by
  by_cases hi : slot i = 1
  · exact inverse_pair i 1 2 (fun j hj => slot_eq_one.mp (hj.trans hi))
      delta (fun _ => rfl) (fun _ => rfl) (by tfast)
  by_cases hi' : slot i = 16
  · exact inverse_pair i 17 18 (fun j hj => slot_eq_last.mp (hj.trans hi'))
      1 (fun _ => rfl) (fun _ => rfl) (by tfast)
  refine ⟨(gamma i)⁻¹, 0, by trop [gamma_lo i], by simp [(Real.exp_pos _).le], ?_⟩
  intro j hj z
  rw [slot_single hi hi' hj, ite_eq_left rfl, zero_mul, add_zero, inv_mul_cancel₀ (gamma_ne _)]

include hr

theorem works : r.Works where
  reg := reg hr
  grad_regular := grad_regular hr
  dirDerivWithin_phase := dirDerivWithin_phase hr
  sector := sector
  combo_h := combo_h
  jet := jet_phase hr
  grad_jet := grad_jet hr
  combo_jet := combo_jet hr
  dual i := by
    obtain ⟨a, b, ha, hb, h⟩ := inverse r i
    -- Pass to physical label coordinates: subtract the shear.
    refine ⟨fun x => mk3 ((a - b * shear r x) • r.axis (x 2)) b, ?_, ?_, ?_⟩
    · exact RegOn.mk3 (((RegularOn.const _).sub ((RegularOn.const _).mul (regular_shear hr))).smul
        (regular_axis hr)) (.const _)
    · intro x hx
      have hj := ((JetBound.const a).sub ((JetBound.const b).mul (jet_shear hr hx))).smul
        (jet_axis hr x)
      exact (CJet.mk3 hj (.const b)).mono (by trop [ha, hb])
    · intro j hj x
      rw [← h j hj (x 2), Reed.grad, Reed.normal, smul_smul, mul_inv_cancel₀ (ell_pos _).ne',
        one_smul, dotProduct_add, dotProduct_mk3, dotProduct_mk3]
      simp only [dotProduct_zero, dotProduct_smul, smul_dotProduct, smul_eq_mul, hr.unit]
      unfold shear
      ring

end PressureFeedback.FinalInsertion.Phrase

namespace PressureFeedback.FinalInsertion

theorem pitch_master : WStep () (: Master.Law) := by
  filter_upwards [SeparatedParameters.eventually_isSeparated] with p hp
  intro _
  exact ⟨Phrase.order, fun _ hr => Phrase.works hr⟩

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
