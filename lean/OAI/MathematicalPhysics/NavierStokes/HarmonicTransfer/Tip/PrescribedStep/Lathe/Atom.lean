module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.PrescribedStep.Forge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wheel
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.PrescribedStep.Lathe

open Analysis.AsymptoticField Set Function Metric
open scoped FastCol

variable [Scale] [Params]

structure Studio where
  C : 𝓡
  R : ℝ
  B : Baton
  W : Wheel
  F : Key → PrescribedStep
  unit : ‖C‖ = 1
  one : 1 < R
  ceiling : trimRate R ≤ poseMax
  ok : W.Ok R
  forged : Forged C R B F

/-- Larger range of amplitudes on which we build the actuator.
Enables Disc estimates. -/
def Warm (R : ℝ) (a : 𝓡) (w : Height) : Prop :=
  ‖a‖ ≤ te (-20) ∧ ∀ b, Actuator R (w b)

namespace Studio

variable (L : Studio)

abbrev r := trimRate L.R
abbrev n := L.W.n
abbrev h := L.W.h
abbrev peak := L.R ^ (6 : ℕ)

theorem peak_one : 1 ≤ L.peak := one_le_pow₀ L.one.le
theorem peak_pos : 0 < L.peak := zero_lt_one.trans_le L.peak_one
theorem peak_le : L.peak ≤ L.r := pow_le_pow_right₀ L.one.le (by decide)
theorem one_r : 1 ≤ L.r := L.peak_one.trans L.peak_le

private theorem high : 4 ≤ L.n := (col_lt L.ok.pos.le
  (by rw [norm_ofNat_col, L.ok.size]; exact one_lt_pow₀ L.one (by decide))).le

def length : Count :=
  ⟨L.n + L.n, add_mem L.ok.int L.ok.int, by
    exact le_add_of_le_of_nonneg ((show (1 : 𝓡) ≤ 4 by norm_num).trans L.high) L.ok.pos.le⟩

abbrev cost := ‖(L.length : 𝓡)‖

theorem cost_le : L.cost ≤ L.peak := um_add L.ok.size.le L.ok.size.le

def mode (i : 𝓡) := -L.n + i
abbrev edge := L.n / 2
def lift (i : 𝓡) := cgate (-L.n) L.n 1 (L.mode i)
def sweep (k : 𝓡) := k * ccut L.edge k
def freq (i : 𝓡) := -L.h * L.sweep (L.mode i)

theorem ni_mode : NearlyInternal L.mode := (NearlyInternalOn.const _).add .id
theorem ni_lift : NearlyInternal L.lift := (cgate.reg _ _ _).ni.after L.ni_mode
theorem ni_freq : NearlyInternal L.freq :=
  (NearlyInternalOn.const _).mul (L.ni_mode.mul ((regular_ccut _).ni.after L.ni_mode))

theorem lift_zero : L.lift 0 = 0 := cgate.zero_left zero_lt_one (add_zero _).le
theorem lift_end : L.lift L.length = 0 := cgate.zero_right zero_lt_one (neg_add_cancel_left ..).ge
theorem lift_le (i) : ‖L.lift i‖ ≤ 1 := (cgate.jetNorm le_rfl).norm

variable {i : 𝓡}

private theorem rim : 0 < L.edge := half_pos L.ok.pos
private theorem width : ‖L.edge‖ = L.peak := by
  rw [edge, norm_div, norm_ofNat_col, div_one, L.ok.size]

private theorem mid (m : ccut L.edge (L.mode i) ≠ 0) :
    L.lift i = 1 ∧ L.lift (i + 1) = 1 := by
  have p : |L.mode i| < L.edge := lt_of_not_ge (mt (ccut_eq_zero L.rim) m)
  have q : |L.mode i| + 1 ≤ L.n - 1 :=
    (add_le_add p.le le_rfl).trans (by unfold edge; linarith only [L.high])
  exact ⟨cgate.one_of_abs_le zero_lt_one ((le_add_of_nonneg_right zero_le_one).trans q),
    cgate.one_of_abs_le zero_lt_one (by
      rw [show L.mode (i + 1) = L.mode i + 1 from (add_assoc ..).symm]
      exact (abs_add_le ..).trans (by rwa [abs_one]))⟩

theorem play (p : ‖L.mode i‖ < ‖L.n‖) :
    L.freq i = -L.h * L.mode i ∧ L.lift i = 1 ∧ L.lift (i + 1) = 1 := by
  have m := ccut_eq_one_of_lt L.rim (p.trans_eq (L.ok.size.trans L.width.symm))
  exact ⟨by rw [freq, sweep, m, mul_one], L.mid (m.symm ▸ one_ne_zero)⟩

theorem lifted (p : L.freq i ≠ 0) : L.lift i = 1 ∧ L.lift (i + 1) = 1 :=
  L.mid (right_ne_zero_of_mul (right_ne_zero_of_mul p))

theorem off (m : L.lift i = 0) : L.freq i = 0 :=
  by_contra fun p => one_ne_zero ((L.lifted p).1.symm.trans m)

private theorem range (k) : ‖L.sweep k‖ ≤ L.peak := by
  rw [sweep, norm_mul]
  rcases le_or_gt ‖k‖ L.peak with h | h
  · exact (mul_le_of_le_one_right (norm_nonneg _) (cjet_ccut L.rim k).norm).trans h
  · rw [ccut_eq_zero_of_lt L.rim (L.width.trans_lt h), norm_zero, mul_zero]
    exact L.peak_pos.le

theorem freq_le (i) : ‖L.freq i‖ ≤ L.peak := by
  rw [freq, norm_mul, norm_neg, L.ok.mesh]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_lt_one_of_one_lt₀ L.one).le).trans (L.range _)

theorem interval (i) : ‖L.freq (i + 1) - L.freq i‖ ≤ L.R⁻¹ := by
  have h := Span.of_jet L.peak_pos (regular_ccut _) (cjet_ccut_of_le L.rim L.width.ge)
  have s : Span L.peak⁻¹⁻¹ L.sweep := by
    rw [inv_inv]
    exact fun x => RigOn.id.mul (h x)
  rw [freq, freq, ← mul_sub, norm_mul, norm_neg, L.ok.mesh]
  apply mul_le_of_le_one_right (inv_nonneg.mpr (zero_lt_one.trans L.one).le)
  exact (s.lip (inv_pos.mpr L.peak_pos) L.range _ _).trans
    (by rw [mul_inv_cancel₀ L.peak_pos.ne', one_mul, mode, mode, ← add_assoc, add_sub_cancel_left,
      norm_one])

/-! ## Feeding the keys -/

def stem : 𝓒 →L[𝓡] AsymptoticVector2 := .pi ![cre, -cim]

omit [Params] in
theorem stem_bound (z : 𝓒) : ‖stem z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  fin_cases k
  · exact norm_cre_le z
  · exact (norm_neg _).trans_le (norm_cim_le z)

/-- Pay amplitude divided by number of atoms, for vertical shears. -/
def fare (a : 𝓡) := a * L.B.s.n⁻¹

theorem fare_le (a) : ‖L.fare a‖ ≤ ‖a‖ := by
  rw [fare, norm_mul, norm_inv]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_lt_one_of_one_lt₀ L.B.s.norm_n).le

def send (a : 𝓡) (w : Height) (i : 𝓡) : Cue :=
  (a * (L.lift (i + 1) - L.lift i), fun b =>
    L.fare a • stem (L.W.c (w b) (L.mode i)))

def key (a : 𝓡) (w : Height) (i : 𝓡) : Key :=
  (L.freq (i + 1) - L.freq i, L.send a w i)

theorem send_zero (w : Height) (i) : L.send 0 w i = 0 := by
  unfold send fare
  simp only [zero_mul, zero_smul]
  rfl

variable {a : 𝓡} {w : Height}

theorem valid (h : Warm L.R a w) (i) : L.key a w i ∈ Keys L.R := by
  refine ⟨L.interval i, LE.le.trans (max_le ?_ ?_ : ‖L.send a w i‖ ≤ ‖a‖) h.1⟩
  · simp only [send, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (um_sub (L.lift_le _) (L.lift_le _))
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun b => ?_
    simp only [send, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((stem_bound _).trans ((L.ok.handles (h.2 b)).cost _))).trans (L.fare_le a)

theorem single (h : Warm L.R a w) (i) : Single (L.key a w i).2 := by
  by_cases m : ‖L.mode i‖ < ‖L.n‖
  · obtain ⟨-, f, g⟩ := L.play m
    exact Or.inl (by simp [key, send, f, g])
  refine Or.inr (funext fun b => ?_)
  simp [key, send, not_ne_iff.mp (mt ((L.ok.handles (h.2 b)).short _) m)]

theorem ni_key (h : Warm L.R a w) : NearlyInternal (L.key a w) := by
  have s := NearlyInternalOn.id (S := univ) |>.add (.const (1 : 𝓡))
  exact ((L.ni_freq.after s).sub L.ni_freq).prod
    (((NearlyInternalOn.const a).mul ((L.ni_lift.after s).sub L.ni_lift)).prod
      (.pi fun b => (NearlyInternalOn.const (L.fare a)).smul
        (((L.ok.handles (h.2 b)).ni.after L.ni_mode).clm stem)))

theorem send_disc {a : 𝓡 → 𝓡} {w : 𝓡 → Height}
    (h : ∀ z, ‖z‖ < 1 → Warm L.R (a z) (w z))
    (d : Disc a) (q : ∀ b x, Disc (fun z => w z b x)) (i) :
    Disc (fun z => L.send (a z) (w z) i) :=
  (d.mul (.const _)).prodMk (.pi fun b =>
    (d.mul (.const _)).smul ((Disc.const stem).clm_apply
      (L.ok.variation (fun z hz => (h z hz).2 b) (q b) (L.mode i))))

end Studio

/-!
## Assemble the atom

The inner-level run of synthesized clips. Prefixes live near the
`spin` for the current `freq`. We use the run lemma, hence only need
the change beyond this baseline at each step.
-/

/-- Remove a high twist at cost (s^2). -/
theorem untwist {s r a b : ℝ} {p q k : Map3}
    (h : Pose s p) (away : ∀ x, 1 < ‖x‖ → p x = x)
    (rot : Rotor s k) (tw : AxialTwist q) (back : LeftInverse k q)
    (close : ∀ x, ‖p x - q x‖ ≤ a)
    (large : s * s ≤ r) (tiny : a < s⁻¹) (bill : s * a ≤ b) :
    Ghost r b (k ∘ p) := by
  have pos : 0 < s := zero_lt_one.trans_le h.one
  have low : s ≤ r := (le_mul_of_one_le_left pos.le h.one).trans large
  have pocket : Pocket s p := {
    toClean := h.toClean
    span := fun x => by
      rcases le_or_gt ‖x‖ 1 with m | m
      · exact h.rig m
      · exact RigOn.id.congr fun y hy => (away y (uout m (inv_le_one_of_one_le₀ h.one) hy)).symm
    outside := away _ }
  refine {
    toClean := rot.toClean.comp h.toClean
    span := rot.span.comp (pocket.span.mono (inv_anti₀ pos low)) ?_
    outside hx := by rw [comp_apply, away _ hx, rot.outside hx]
    bound x := by
      have f := rot.toPocket.lip h.one (p x) (q x)
      rw [back] at f
      exact f.trans ((mul_le_mul_of_nonneg_left (close x) pos.le).trans bill)
    turn {g} wg x := by
      have d : Disc (fun z => conjugate (g z) p x) := by
        rcases le_or_gt ‖x‖ 1 with u | u
        · exact (h.turn wg).disc x u
        · exact (Disc.const x).congr fun z _ => ((pocket.rotate _).outside u).symm
      simp only [rotate_comp, comp_apply, rot.toAxialTwist.fixed wg]
      refine (rot.toPocket.rotate _).span (conjugate (g 0) q x) d fun z _ => ?_
      rw [mem_ball_iff_norm, ← tw.fixed wg z, conjugate, conjugate, O2.norm_sub_act]
      exact (close _).trans_lt tiny }
  intro x y hxy
  refine (pocket.lip h.one x y).trans_lt
    ((mul_lt_mul_of_pos_left (hxy.trans_le (inv_anti₀ (mul_pos pos pos) large)) pos).trans_eq ?_)
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]

namespace Studio

variable (L : Studio)

def stripe (a : 𝓡) (w : Height) (i : 𝓡) : PrescribedStep :=
  (L.F (L.key a w i)).after (spin L.C (L.freq i))

def rows (a : 𝓡) (w : Height) : ClipTrajectory where
  mark i := spin L.C (L.freq i)
  part := L.stripe a w
  push i := spin L.C (-L.freq (i + 1)) ∘ (L.stripe a w i).p 1

def atom (a : 𝓡) (w : Height) : PrescribedStep :=
  (L.rows a w).play L.length

abbrev atomFee := L.cost * lowFee L.B

variable {a : 𝓡} {w : Height}

theorem push_rule (a w i x) :
    spin L.C (L.freq (i + 1)) ((L.rows a w).push i x) =
      (L.F (L.key a w i)).p 1 (spin L.C (L.freq i) x) :=
  spin_right _ _

theorem mark (i) : Rotor L.peak (spin L.C (L.freq i)) :=
  rotor L.unit L.peak_one (L.freq_le i)

theorem rotor_r (i) : Rotor L.r (spin L.C (L.freq i)) :=
  (L.mark i).weaken L.peak_pos L.peak_le

theorem anti (i) : Rotor L.peak (spin L.C (-L.freq i)) :=
  rotor L.unit L.peak_one ((norm_neg _).trans_le (L.freq_le i))

theorem flow (a w i x) :
    spin L.C (L.key a w i).1 (spin L.C (L.freq i) x) =
      spin L.C (L.freq (i + 1)) x := by
  rw [← spin_add, show (L.key a w i).1 = _ - L.freq i from rfl, sub_add_cancel]

theorem nearby (h : Warm L.R a w) (i) (x) :
    ‖(L.stripe a w i).p 1 x - spin L.C (L.freq (i + 1)) x‖ ≤ te (-20) := by
  rw [← L.flow a w i]
  exact L.forged.fees (L.valid h i) _

private theorem tracks (h : Warm L.R a w) :
    NITracks L.length.idx (L.stripe a w) := by
  refine (L.forged.tracks.comp ((L.ni_key h).mono (subset_univ _))
    (fun i _ => L.valid h i)).after (q := fun i => spin L.C (L.freq i)) ?_
  exact ((regular_spin_joint L.C).ni.after
    ((L.ni_freq.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd) :
    NearlyInternalOn _ (L.length.idx ×ˢ univ))

private theorem ni (h : Warm L.R a w) :
    NearlyInternalOn (uncurry (L.rows a w).push) (L.length.idx ×ˢ univ) := by
  simp only [uncurry_def, rows, comp_apply]
  exact ((regular_spin_joint L.C).ni.after
    ((L.ni_freq.after (NearlyInternalOn.id.fst.add (.const 1))).neg.prod
      ((L.tracks h).app NearlyInternalOn.id.fst
        (.const 1) NearlyInternalOn.id.snd (fun _ h => h.1))) :
    NearlyInternalOn _ (L.length.idx ×ˢ (univ : Set AsymptoticVector3)))

theorem peak_fee : L.peak ≤ poseMax := L.peak_le.trans L.ceiling
theorem peak_sq : L.peak * L.peak ≤ L.r := by
  rw [peak, ← pow_add]; exact pow_le_pow_right₀ L.one.le (by decide)

variable [FarApart]

theorem upper : L.r ≤ te 1 := L.ceiling.trans (Real.exp_le_exp.mpr (by separate))

theorem tiny : te (-4) < L.r⁻¹ := by trop [L.upper, L.one_r]

private theorem small : te (-20) < L.peak⁻¹ := by trop [L.peak_fee, L.peak_one]

private theorem bill :
    L.peak * te (-20) ≤ te (-18) * ‖(L.length : 𝓡)⁻¹‖ := by
  trop [L.peak_fee, L.peak_one, L.cost_le.trans L.peak_fee, L.length.cost]

private theorem ghost (h : Warm L.R a w) (i) :
    Ghost L.r (te (-18) * ‖(L.length : 𝓡)⁻¹‖) ((L.rows a w).push i) := by
  have m := L.valid h i
  have p := L.mark i
  have g : Pose L.peak ((L.stripe a w i).p 1) :=
    ((L.forged.clip m).pose 1).rotor p L.peak_one (L.peak_le.trans L.upper)
  exact untwist (q := spin L.C (L.freq (i + 1))) (k := spin L.C (-L.freq (i + 1))) g
    (fun _ hx => by rw [stripe, after_p, comp_apply, p.outside hx, L.forged.outside m _ hx])
    (L.anti (i + 1)) (L.mark (i + 1)).toAxialTwist
    (spin_left _) (L.nearby h i) L.peak_sq L.small L.bill

theorem rows_ok (h : Warm L.R a w) : ClipTrajectory.OK (L.rows a w) L.length L.r (te (-18)) (lowFee L.B) := by
  have light : te (-18) ≤ te (-4) := Real.exp_le_exp.mpr (by separate)
  refine {
    tiny := light.trans_lt L.tiny
    light := light
    nonneg := (Real.exp_pos _).le
    tracks := L.tracks h
    ni := L.ni h
    clip i := (L.forged.clip (L.valid h i)).rotor (L.rotor_r i) L.one_r L.upper
    ghost := L.ghost h
    ends := by simp [rows, L.off L.lift_zero, L.off L.lift_end, spin_zero]
    before i := by simp only [rows, stripe, after_p, L.forged.start (L.valid h i), id_comp]
    after i := (funext (L.push_rule a w i)).symm }

theorem atom_start (h : Warm L.R a w) : (L.atom a w).p 0 = id :=
  (L.rows_ok h).start

theorem atom_end (h : Warm L.R a w) : Ghost L.r (te (-18)) ((L.atom a w).p 1) :=
  (L.rows_ok h).final

theorem atom_clip [HarmCol] (h : Warm L.R a w) : Clip L.r L.atomFee (L.atom a w) :=
  (L.rows_ok h).play_clip

theorem atom_variation {a : 𝓡 → 𝓡} {w : 𝓡 → Height}
    (h : ∀ z, ‖z‖ < 1 → Warm L.R (a z) (w z))
    (d : Disc a) (q : ∀ b x, Disc (fun z => w z b x)) :
    Variation (fun z => L.atom (a z) (w z)) := by
  have v i : Variation (fun z => L.stripe (a z) (w z) i) :=
    (L.forged.variation (k := L.freq (i + 1) - L.freq i)
      (j := fun z => L.send (a z) (w z) i) (fun z hz => L.valid (h z hz) i)
      (L.send_disc h d q i)).fixed (L.mark i).toPocket
  refine ClipTrajectory.OK.variation (a := fun z => L.rows (a z) (w z))
    (fun z hz => L.rows_ok (h z hz)) v fun i x => ?_
  simp only [rows, comp_apply]
  exact (L.anti (i + 1)).span (spin L.C (L.freq (i + 1)) x) ((v i).disc 1 x)
    (fun z hz => mem_ball_iff_norm.mpr ((L.nearby (h z hz) i x).trans_lt L.small))

omit [FarApart] in
theorem atom_zero (w) : L.atom 0 w = L.atom 0 0 := by
  unfold atom rows stripe
  simp only [key, L.send_zero]

omit [FarApart] in
private theorem neutral (h : Warm L.R 0 w) (i) :
    (L.rows 0 w).push i = id := by
  funext x
  apply (L.mark (i + 1)).bijective.injective
  rw [L.push_rule, L.forged.idle (L.valid h i) (L.send_zero w i), L.flow, id_eq]

theorem atom_idle (h : Warm L.R 0 w) :
    (L.atom 0 w).p 1 = id ∧ Cuts L.r L.length (L.atom 0 w).p := by
  obtain ⟨idle, stamp⟩ := (L.rows_ok h).idle (L.neutral h)
  exact ⟨idle, fun i hi => (L.forged.beat (L.valid h i) (L.send_zero w i) L.one_r L.upper
    (L.rotor_r i)).congr fun _ ht => (stamp i hi _ ht).symm⟩

end Studio

end HarmonicTransfer.Tip.PrescribedStep.Lathe

/-!
## On the disks

Compute the endpoint of one atom by the explicit trace. At each active mode
during the sweep the horizontal coordinate (before accumulated twist)
is the translated one. So we get Fourier summation evaluated at the
*translated* squared radius.
-/

namespace HarmonicTransfer.Tip.PrescribedStep.Lathe.Studio

open Analysis.AsymptoticField Set Function
open scoped FastCol

variable [Scale]

section

open StepCount

section
variable [Params] [FarApart]

/-- Reading one run as a shear on a moving vertical fiber.
The kick estimate for push bounds all partial vertical sums,
so we do stay in Deck; then identify by run uniqueness.

Used both for the sweep and for reading the imposed endpoint. -/
theorem shears {p : ClipTrajectory} {n : Count} {r A Q C b} {y : 𝓡 → AsymptoticVector2} {f : 𝓡 → 𝓡}
    (hp : p.OK n r A Q) (ny : NearlyInternalOn y n.times)
    (step : ∀ i z, Deck b z →
      p.push i (pt C (y i) z) = pt C (y (i + 1)) (z + f i)) {z} (d : Deck b z) :
    NearlyInternalOn f n.idx ∧
    (p.play n).p 1 (pt C (y 0) z) = pt C (y n) (z + n.sum f) := by
  let u i := pt C (y i) z
  have hor := (NearlyInternalOn.const C).smul ny
  have nu : NearlyInternalOn u n.times := NearlyInternalOn.mk3 hor (.const _)
  have vert i : f i = (p.push i (u i) - u i) 2 := by
    unfold u
    rw [step i z d, Pi.sub_apply, pt, mk3_two, pt, mk3_two, add_sub_cancel_left]
  have nf : NearlyInternalOn f n.idx := ((hp.small.ni_kick nu).apply 2).congr fun i _ => vert i
  have bound i (hi : i ∈ n.idx) := (congrArg norm (vert i)).trans_le
    ((norm_le_pi_norm _ 2).trans (hp.small.bound i hi (u i)))
  have small : A < 1 := hp.light.trans_lt (Real.exp_lt_one_iff.mpr (by separate))
  have ns : NearlyInternalOn (total f) n.times :=
    n.ni_total (f := fun _ => f) nf.liftRight .id (mapsTo_id _)
  rw [hp.stop]
  refine ⟨nf, hp.small.unique _ (y := fun i => pt C (y i) (z + total f i))
    (NearlyInternalOn.mk3 hor ((NearlyInternalOn.const z).add ns))
      (by rw [total_zero, add_zero]) ?_ n.top⟩
  intro i hi
  have tiny := (n.pay nf bound (n.sub hi)).trans_lt small
  rw [step i _ (d.add tiny), n.total_step nf hi, add_assoc]

end

/-- Project complex amplitude at a horizontal point. -/
def project (x : AsymptoticVector2) : 𝓒 →L[𝓡] 𝓡 := x 0 • cre - x 1 • cim

theorem project_eval (x : AsymptoticVector2) (w : 𝓒) :
    project x w = x 0 * cre w - x 1 * cim w := rfl

theorem project_dot (x : AsymptoticVector2) (w : 𝓒) :
    project x w = stem w ⬝ᵥ x := by
  rw [project_eval, dotProduct, Fin.sum_univ_two]
  change _ = cre w * x 0 + (-cim w) * x 1
  rw [mul_comm _ (x 0), neg_mul, mul_comm _ (x 1), sub_eq_add_neg]

theorem project_real (x : AsymptoticVector2) (u : 𝓡) :
    project x u = x 0 * u := by rw [project_eval, cre_ofReal, cim_ofReal, mul_zero, sub_zero]

theorem project_wave (x : AsymptoticVector2) (w : 𝓒) (k : 𝓡) :
    stem w ⬝ᵥ (via k x).act2 x = project x (w * wave (k * (x ⬝ᵥ x))) := by
  rw [← project_dot, project_eval, project_eval, via, O2.act2_zero, O2.act2_one,
    O2.sign_proper, O2.cos, O2.sin, O2.turn_proper,
    cre_mul, cim_mul, angle, mul_left_comm, mul_inv_cancel₀ tau_ne, mul_one, ccos, csin]
  ring

def shifted (x : AsymptoticVector2) (a : 𝓡) := x + a • e

theorem fog_shift {a} {x} (ha : ‖a‖ < 1) (hx : Fog x) : Fog (shifted x a) :=
  hx.add ((e_fee _).trans_lt ha)

end

variable [Params] (L : Studio)

def wavelet (w : Height) (b : Bool) (y : AsymptoticVector2) (k : 𝓡) :=
  L.W.c (w b) k * wave (-L.h * k * (y ⬝ᵥ y))

variable {w : Height} {b : Bool} {a : 𝓡} {i : 𝓡} {x y : AsymptoticVector2}

/-- Per-mode vertical displacement, evaluated at the translated point. -/
def rise (a : 𝓡) (w : Height) (b : Bool) (y : AsymptoticVector2) (i : 𝓡) :=
  L.fare a * project y (L.wavelet w b y (L.mode i))

/-- Shear amount per unit of the vertical fee. -/
def signal (w : Height) (b : Bool) (x : AsymptoticVector2) :=
  x 0 * L.W.K (w b) (x ⬝ᵥ x)

theorem sum_rise (h : Warm L.R a w) (b) (hy : Fog y) :
    L.length.sum (L.rise a w b y) = L.fare a * L.signal w b y := by
  have k := L.ok.handles (h.2 b)
  have ni : NearlyInternal (L.wavelet w b y) := k.ni.mul
    ((((NearlyInternalOn.const _).mul .id).mul (.const _)).wave)
  have q : L.length.sum (L.wavelet w b y ∘ L.mode) = L.W.K (w b) (y ⬝ᵥ y) := by
    refine (L.length.total_shift (neg_mem L.ok.int) (ni.mono (subset_univ _))).trans ?_
    rw [show -L.n + L.length.n = L.n from neg_add_cancel_left ..]
    exact k.fourier _ (by
      rw [norm_dotProduct_self]; exact pow_le_one₀ (norm_nonneg _) hy.norm)
  let g := (L.fare a • project y).toLinearMap
  have n := ni.after L.ni_mode
  refine (isum_linear (n.mono (subset_univ _)) g).trans ((congrArg g q).trans ?_)
  exact congrArg (L.fare a * ·) (project_real y _)

def pos (a : 𝓡) (x : AsymptoticVector2) (i : 𝓡) := shifted x (a * L.lift i)

/-- Horizontal position after the spin for node i but before the
kick. -/
def seat (i : 𝓡) (y : AsymptoticVector2) := (via (L.freq i) y).act2 y

private theorem still (g : L.freq i = 0) (y : AsymptoticVector2) : L.seat i y = y := by
  simp [seat, via, g, angle]

private theorem hor_step (a w x) (i : 𝓡) :
    L.seat i (L.pos a x i) + (L.key a w i).2.1 • e =
      L.seat i (L.pos a x (i + 1)) := by
  by_cases g : L.freq i = 0
  · simp only [L.still g, pos, key, send, shifted]
    rw [add_assoc, ← add_smul, ← mul_add, add_sub_cancel]
  · obtain ⟨h, k⟩ := L.lifted g
    simp [pos, key, send, h, k]

private theorem ver_step (h : Warm L.R a w) (b x i) :
    (L.key a w i).2.2 b ⬝ᵥ L.seat i (L.pos a x i) = L.rise a w b (shifted x a) i := by
  simp only [rise, key, send, wavelet, smul_dotProduct, smul_eq_mul]
  by_cases e : L.W.c (w b) (L.mode i) = 0
  · rw [e, map_zero, zero_dotProduct, zero_mul, map_zero]
  · obtain ⟨g, p, -⟩ := L.play ((L.ok.handles (h.2 b)).short _ e)
    rw [seat, pos, p, mul_one, g, project_wave]

variable [FarApart]

theorem fee_a (h : Warm L.R a w) : ‖a‖ < 1 :=
  h.1.trans_lt (Real.exp_lt_one_iff.mpr (by separate))

theorem pos_fog (h : Warm L.R a w) (hx : Fog x) (i : 𝓡) :
    Fog (L.pos a x i) := by
  apply fog_shift _ hx
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (L.lift_le _)).trans_lt (L.fee_a h)

private theorem course_step (h : Warm L.R a w) (hx : Fog x)
    (i) (z) (d : Deck b z) :
    (L.rows a w).push i (pt L.C (L.pos a x i) z) =
      pt L.C (L.pos a x (i + 1)) (z + L.rise a w b (shifted x a) i) := by
  apply (L.mark (i + 1)).bijective.injective
  have p := L.valid h i
  have f : Fog (L.seat i (L.pos a x i)) := (L.pos_fog h hx _).rotate _
  have d' := d.add (((shear_cost (L.key a w i).2 f b).trans p.2).trans_lt
    (Real.exp_lt_one_iff.mpr (by separate)))
  have spin (j t) (dt : Deck b t) :
      spin L.C (L.freq i) (pt L.C (L.pos a x j) t) =
        pt L.C (L.seat i (L.pos a x j)) t :=
    spin_pt L.unit (L.pos_fog h hx _) dt _
  rw [L.push_rule, spin i z d, L.forged.point p (L.single h i) f d,
      L.hor_step a w x i, ← spin _ _ d', L.flow, L.ver_step h b x i]

theorem atom_disk (h : Warm L.R a w) (hx : Fog x) {z} (d : Deck b z) :
    (L.atom a w).p 1 (pt L.C x z) =
      pt L.C x (z + L.fare a * L.signal w b (shifted x a)) := by
  have n : NearlyInternal (L.pos a x) := (NearlyInternalOn.const x).add
    (((NearlyInternalOn.const a).mul L.ni_lift).smul (.const _))
  have e := (shears (L.rows_ok h) (n.mono (subset_univ _)) (L.course_step h hx) d).2
  rw [L.sum_rise h b (fog_shift (L.fee_a h) hx)] at e
  unfold atom
  simpa only [pos, L.lift_zero, L.lift_end, mul_zero, shifted, zero_smul, add_zero] using e

end HarmonicTransfer.Tip.PrescribedStep.Lathe.Studio

end

end OAI.MathematicalPhysics.NavierStokes
