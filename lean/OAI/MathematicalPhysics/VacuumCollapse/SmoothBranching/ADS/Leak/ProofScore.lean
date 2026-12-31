module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsAxes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.ProofDock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastLeakCapsInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU

/-!
# The two bandwidths and the score

ADS, Y setup: building bandwidth into the continuation criterion.
This file provides

* the bandwidth calculus itself (`BandProof`): mixed words,
  ordinary regularity consequences, and closure;
* the score (`MeterBuild`): construction, continuity, initialization,
  approximation theorem (assuming the fixed-scale resolver filter).

These are technical tools for later stages of the argument,
in particular for the leakage recovery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

noncomputable section

/-!
# Proof of the bandwidth calculus

ADS chapter Y, setup and leakage. This is the two-axis analogue of the
basic Fréchet bandwidth calculus. The angular and regularity widths here
are *separate* criteria, but we prove the **mixed** word estimate.

We first put regularity width into a more invariant form. Next, by
interpolation, we show the angular generators preserve both criteria
at precise costs. We then push a single regular derivative through
the angular words by commutation, to see the analogous property for
regular derivatives. This gives the mixed estimate. An arbitrary rough
operator is handled by a similar commutation.

For inductions on words we use invariant sets (in essence: generators
send the set into its absolute convex hull up to bounded cost, so the
orbit estimates follow from a uniform cost on the set).
-/

section
namespace BandProof

-- Private proofs share the contracts and field fintypes throughout.

set_option linter.unusedSectionVars false

open RM Micro Ultra

/-! ## Orbit criterion -/

section

variable {I : Type} {α S : Type*} {b : Budget} {A : Hy ℝ}
variable {D : Hy (CField I) → Prop} {G : Hy (α → COp I I)}

/-- Two-branch transitions suffice for the commutator arguments.
`S` parametrizes the invariant set: fields `Y s` for `P s`. -/
theorem via_split (h : ∀ a, Ready D D (G a))
    (P : S → Prop) (Y : S → Hy (CField I))
    (cost : ∀ s, P s → D (Y s) ∧ OBall b 1 (Y s) A)
    (split : ∀ s, P s → ∀ a, ∃ t r, ∃ c d : Hy ℂ,
      P t ∧ P r ∧ ‖c‖ ≲[b] 1 ∧ ‖d‖ ≲[b] 1 ∧ Ev (G a (Y s) = c • Y t + d • Y r))
    (s : S) (hs : P s) :
    Width b A G (Y s) := by
  intro w
  induction w using List.reverseRecOn generalizing s with
  | nil => simpa using (cost s hs).2
  | append_singleton w a ih =>
    obtain ⟨t, r, c, d, ht, hr, hc, hd, he⟩ := split s hs a
    have both := ((ih t ht).smul hc).add ((ih r hr).smul hd)
    simp only [one_mul] at both
    refine both.congr ?_
    filter_upwards [he, wordsOp_append_ap (h a).left h w [a] (cost s hs).1] with _ he happ
    rw [happ]
    simp [he]

theorem via_step (h : ∀ a, Ready D D (G a))
    (P : Hy (CField I) → Prop)
    (cost : ∀ x : Hy (CField I), P x → D x ∧ OBall b 1 x A)
    (step : ∀ x : Hy (CField I), P x → ∀ a, P (G a x))
    {x : Hy (CField I)} (hx : P x) :
    Width b A G x :=
  via_split h P (fun y => y) cost (fun y hy a =>
    ⟨G a y, y, 1, 0, step y hy a, hy, .const _, .const _, .of_forall (by simp)⟩) x hx

end

/-! ## Generators on the test domains -/

variable [Request] [Design] [Scene]
variable [BaseAPI] [RoughAPI] [ConAPI] [SeamAPI] [ZAPI]
variable {I J : Type} [Fintype I] [Fintype J] {i j : Lane}
variable {l p q A B C : Hy ℝ} {x y : Hy (CField I)}
variable {v w : Hy (ESU → V 4)}

structure Allowed (i : Lane) (v : Hy (ESU → V 4)) : Prop where
  coeff : Coeff faint 1 v
  tan : i = .T → Ev (IsTangent v)

/-- `q`-normalized generator for a general vector field. -/
def gen [Period] (q : ℝ) (v : ESU → V 4) : COp I I := (q : ℂ)⁻¹ • momOp v

theorem Allowed.mom_ready (hv : Allowed i v) :
    Ready i.dom i.dom (momOp (I := I) v) := by
  cases i
  · exact hv.coeff.shift_momOp.ready
  · exact hv.coeff.ready_momOp (hv.tan rfl)

theorem Allowed.ready (hv : Allowed i v) :
    Ready i.dom i.dom (gen (I := I) q v) :=
  hv.mom_ready.smul _

theorem dag_gen [Period] (q : ℝ) (v : ESU → V 4) :
    (gen (I := I) q v)† = gen q v := by
  rw [gen, MatOp.dag_smul, dag_momOp, map_inv₀, Complex.conj_ofReal]

theorem allowed_z (k : ZIdx) : Allowed i (Z k) :=
  ⟨ZAPI.coeff k, fun _ => .of_forall (ZAPI.tangent k)⟩

theorem allowed_t (a : Omega) : Allowed i (omegaV a) :=
  ⟨coeff_omegaV a, fun _ => .of_forall (isTangent_omegaV a)⟩

theorem regV_F (a : Fin 4) : regV .F a = frameV a := by
  funext x j
  exact Pi.single_apply _ _ _

theorem allowed_reg (a : RegKey i) : Allowed i (regV i a) := by
  cases i
  · rw [regV_F]
    exact ⟨coeff_frameV a, nofun⟩
  · exact allowed_t a

theorem ready_reg (a : RegKey i) :
    Ready i.dom i.dom (regFamily (I := I) i p a) :=
  (allowed_reg a).ready

theorem ready_z (k : ZIdx) :
    Ready i.dom i.dom (zFamily (I := I) l k) :=
  (allowed_z k).ready

/-! ## Costs -/

theorem loosen : faint ≤ coarse := Budget.subpow_le_poly ..

theorem pow_up (hp : 1 ≲[faint] p) {m n : ℕ} (h : m ≤ n) :
    p ^ m ≲[faint] p ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := (Budget.Bound.refl (p ^ m)).mul (hp.pow k)
  simpa only [one_pow, mul_one, pow_add] using e

theorem nonzero (hp : 1 ≲[faint] p) : Ev (p ≠ 0) :=
  hp.nz (.of_forall one_ne_zero)

theorem norm_inv (q : Hy ℝ) : ‖(q : ℂ)⁻¹‖ ≲[faint] q⁻¹ := by
  simp only [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
  exact Budget.Bound.rfl.abs

theorem norm_inv_one (hq : 1 ≲[faint] q) : ‖(q : ℂ)⁻¹‖ ≲[faint] 1 := by
  have e := (norm_inv q).mul hq
  simp only [mul_one] at e
  exact e.trans (.of_ev_eq ((nonzero hq).mono fun h => inv_mul_cancel₀ h))

theorem cancel (hp : 1 ≲[faint] p) :
    p⁻¹ * (p * A) ≲[faint] A :=
  .of_ev_eq ((nonzero hp).mono fun h => inv_mul_cancel_left₀ h _)

theorem from_sq (h : A ^ 2 ≲[faint] B ^ 2) : A ≲[faint] B := by
  rcases faint.total A B with h' | h'
  · exact h'
  · simp only [sq] at h
    have g := (Budget.Bound.refl (b := faint) (A⁻¹)).mul (h.trans (h'.mul .rfl))
    simp only [← mul_assoc] at g
    refine .trans (.of_ev_eq (.of_forall (by simp))) (g.trans ?_)
    refine .of_abs_le (.of_forall ?_)
    by_cases ha : A = 0
    · simp [ha]
    · rw [inv_mul_cancel₀ ha, one_mul]

/-! ## Sobolev tower -/

def Tower (i : Lane) (p A : Hy ℝ) (x : Hy (CField I)) : Prop :=
  ∀ n : ℕ, OBall faint (i.wt n) x (p ^ n * A)

namespace Tower

theorem ball (h : Tower i p A x) : OBall faint 1 x A := by
  simpa only [Nat.cast_zero, Lane.wt_zero, pow_zero, one_mul] using h 0

theorem full (h : Tower .F p A x) : Full x := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt s
  exact (h n).fits.mono fun hx => Fits.wmono hx (Lane.wt_mono .F hn.le)

theorem shift (h : Tower i p A x) {X : Hy (COp I J)} {m : ℕ}
    (hX : Shift faint B m i j X) :
    Tower j p (B * (p ^ m * A)) (X x) := by
  intro n
  have step := h (n + m)
  simp only [Nat.cast_add, pow_add, mul_assoc] at step
  refine ((hX.bound n).ap step).trans (.of_ev_eq (.of_forall ?_))
  exact mul_left_comm ..

theorem mom (h : Tower .F p A x) (hv : Allowed .F v) :
    Tower .F p (p * A) (momOp v x) := by
  have step := h.shift (m := 1) (B := 1) (X := momOp v) (j := .F)
  simp only [Nat.cast_one, one_mul, pow_one] at step
  exact step hv.coeff.shift_momOp

theorem step (h : Tower .F p A x) (hp : 1 ≲[faint] p) (hv : Allowed .F v) :
    Tower .F p A (gen p v x) := by
  intro n
  simp only [gen, MatOp.smul_ap]
  refine ((h.mom hv n).smul (norm_inv p)).trans (.of_ev_eq ?_)
  exact (nonzero hp).mono fun h => by rw [mul_left_comm, inv_mul_cancel_left₀ h]

end Tower

/-! ## Regularity width -/

structure Regular (i : Lane) (p A : Hy ℝ) (x : Hy (CField I)) : Prop where
  lo : 1 ≲[faint] p
  dom : i.dom x
  width : Width faint A (regFamily i p) x

namespace Regular

theorem cost (h : Regular i p A x) : i.dom x ∧ OBall faint 1 x A :=
  ⟨h.dom, h.width.ball⟩

theorem restore (h : Regular i p A x) (ha : A ≲[coarse] 1)
    (hb : OBall faint 1 x B) (hlo : 1 ≲[coarse] B) :
    Regular i p B x :=
  ⟨h.lo, h.dom, h.width.restore (Lane.dom.testDom i) ready_reg
    (fun a => .of_forall (dag_gen p (regV i a))) h.dom ha hb hlo⟩

theorem of_motif (hp : 1 ≲[faint] p)
    (h : ∀ k : ℕ, MotifOver k faint (p ^ k * A) x) : Regular .T p A x :=
  ⟨hp, (h 0).conorm, .of_word fun l => (h l.length).bound l le_rfl⟩

theorem motif (h : Regular .T p A x) (k : ℕ) :
    MotifOver k faint (p ^ k * A) x :=
  ⟨h.dom, fun l hl =>
    (h.width.word (nonzero h.lo) l).trans ((pow_up h.lo hl).mul .rfl)⟩

theorem of_tower (hp : 1 ≲[faint] p) (h : Tower .F p A x) : Regular .F p A x :=
  ⟨hp, h.full, via_step (ready_reg (i := .F) (p := p)) (Tower .F p A)
    (fun _ hx => ⟨hx.full, hx.ball⟩) (fun _ hx a => hx.step hp (allowed_reg a)) h⟩

/-! ### Full regularity controls the Sobolev tower -/

theorem next_reg (h : Regular i p A x) (a : RegKey i) :
    Regular i p A (regFamily i p a x) :=
  ⟨h.lo, (ready_reg a).ap h.dom, h.width.next_letter ready_reg h.dom a⟩

theorem energy_step (hx : Full x) (s : ℝ) (h : OBall faint (full s) x A)
    (hD : ∀ a, OBall faint (full s) (frameOp a x) A) :
    OBall faint (full (s + 1)) x A := by
  refine RBall.iff.mpr ⟨hx _, from_sq ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ((hx _).mono fun h => (energy_full s).wnorm_sq h)) ?_
  refine (h.norm.pow 2).add ?_
  simp only [Fin.sum_univ_four]
  exact ((((hD 0).norm.pow 2).add ((hD 1).norm.pow 2)).add
    ((hD 2).norm.pow 2)).add ((hD 3).norm.pow 2)

theorem frame (hp : 1 ≲[faint] p) (a : Fin 4) (s : ℝ)
    (h : OBall faint (full s) (regFamily .F p a x) A) :
    OBall faint (full s) (frameOp a x) (p * A) := by
  have hc : ‖Complex.I * (p : ℂ)‖ ≲[faint] p := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact Budget.Bound.rfl.abs
  refine (h.smul hc).congr ?_
  filter_upwards [nonzero hp] with _ hp
  rw [regFamily, regV_F a, momOp_frameV, MatOp.smul_ap, MatOp.smul_ap,
      smul_smul, smul_smul]
  have pne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  rw [mul_assoc Complex.I, mul_inv_cancel₀ pne, mul_one, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul]

theorem tower_F (h : Regular .F p A x) : Tower .F p A x := by
  intro n
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, Lane.wt_zero, pow_zero, one_mul]
    exact h.cost.2
  | succ n ih =>
    simp only [Nat.cast_succ, pow_succ', mul_assoc]
    refine energy_step h.dom n ((ih h).trans ?_) (fun a => frame h.lo a _ (ih (h.next_reg a)))
    simpa only [one_mul] using h.lo.mul (Budget.Bound.refl (p ^ n * A))

theorem tower (h : Regular i p A x) : Tower i p A x := by
  cases i
  · exact h.tower_F
  · exact fun n => (h.motif n).temp

/-! ### Flexible regularity generators -/

theorem toT (h : Regular .F p A x) : Regular .T p A x :=
  of_motif h.lo fun k => .of_full (Full.conorm h.dom) (h.tower k)

theorem mom (h : Regular i p A x) (hv : Allowed i v) :
    Regular i p (p * A) (momOp v x) := by
  cases i
  · exact of_tower h.lo (h.tower.mom hv)
  · refine of_motif h.lo fun k => ?_
    simpa only [one_mul, pow_succ, mul_assoc] using (h.motif (k+1)).mom hv.coeff (hv.tan rfl)

theorem scaled (h : Regular i p A x) (hv : Allowed i v)
    (hn : ‖(q : ℂ)⁻¹‖ ≲[faint] B) (hc : B * (p * A) ≲[faint] C) :
    Regular i p C (gen q v x) :=
  ⟨h.lo, hv.ready.ap h.dom, by
    simp only [gen, MatOp.smul_ap]
    exact ((h.mom hv).width.smul hn).trans hc⟩

theorem next_gen (h : Regular i p A x) (hv : Allowed i v) :
    Regular i p A (gen p v x) :=
  h.scaled hv (norm_inv _) (cancel h.lo)

theorem band (h : Regular i p A x) (hp : Axes p p) (ha : A ≲[coarse] 1) :
    Band i p p x :=
  ⟨hp, h.dom, A, ha, via_step (ready_z (i := i) (l := p)) (Regular i p A)
    (fun _ hx => hx.cost) (fun _ hx k => hx.next_gen (allowed_z k)) h, h.width⟩

end Regular

/-! ## Both widths at once -/

/-- Both criteria at a common amplitude. We require the amplitude in the
polynomial galaxy to simplify the interpolation arguments. -/
structure Held (i : Lane) (l p A : Hy ℝ) (x : Hy (CField I)) : Prop where
  axes : Axes l p
  hi : A ≲[coarse] 1
  lo : 1 ≲[coarse] A
  reg : Regular i p A x
  z : Width faint A (zFamily l) x

namespace Held

theorem band (h : Held i l p A x) : Band i l p x :=
  ⟨h.axes, h.reg.dom, A, h.hi, h.z, h.reg.width⟩

theorem cost (h : Held i l p A x) : i.dom x ∧ OBall faint 1 x A := h.reg.cost

theorem of_band (hb : Band i l p x) : ∃ A : Hy ℝ, Held i l p A x := by
  obtain ⟨ha, hd, A, hi, hz, hr⟩ := hb
  rcases faint.total A 1 with h | h
  · exact ⟨1, ha, .rfl, .rfl, ⟨ha.p_lo, hd, hr.trans h⟩, hz.trans h⟩
  · exact ⟨A, ha, hi, h.mono loosen, ⟨ha.p_lo, hd, hr⟩, hz⟩

theorem toT (h : Held .F l p A x) : Held .T l p A x :=
  ⟨h.axes, h.hi, h.lo, h.reg.toT, h.z⟩

/-! ### Angular step

Taking an angular derivative preserves regularity on the same scale,
at the expense of a polynomial cost. But the bare L² cost is known
precisely thanks to the angular width estimate, so interpolation
restores all regularity estimates with the original amplitude.
-/

theorem next_z (h : Held i l p A x) (k : ZIdx) :
    Held i l p A (zFamily l k x) := by
  have hz := h.z.next_letter ready_z h.reg.dom k
  have hr : Regular i p (p * A) (zFamily l k x) :=
    h.reg.scaled (allowed_z k) (norm_inv_one h.axes.l_lo) (.of_ev_eq (.of_forall (one_mul _)))
  exact ⟨h.axes, h.hi, h.lo, hr.restore (h.axes.p_hi.mul_left h.hi) hz.ball h.lo, hz⟩

end Held

/-! ### Regular step

We now check the angular width estimate after taking a regular
derivative. Commute the derivative out; the commutator terms are of
the same form, by Lie bracket closure of the regular fields.
-/

variable {X : Hy (COp I J)}

theorem commute (q : Hy ℝ) (hX : Ready i.dom j.dom X)
    (hi : Allowed i v) (hj : Allowed j v) (hx : i.dom x) :
    Ev (gen q v (X x) = (1 : ℂ) • X (gen q v x)
      + (q : ℂ)⁻¹ • (momOp v ⊚ X - X ⊚ momOp v) x) := by
  filter_upwards [hj.mom_ready.mul_ap hX hx, hX.mul_ap hi.mom_ready hx] with _ h₁ h₂
  rw [MatOp.sub_ap, h₁, h₂, one_smul, smul_sub]
  simp only [gen, MatOp.smul_ap, map_smul, add_sub_cancel]

theorem Allowed.bracket (hv : Allowed i v) (hw : Allowed i w) :
    Allowed i (vfBracket v w) where
  coeff := by simpa only [one_mul] using hv.coeff.bracket hw.coeff
  tan ht := by
    filter_upwards [hv.tan ht, hw.tan ht, hv.coeff.cm 1, hw.coeff.cm 1] with _ h g a b
    exact h.bracket g a b

theorem commute_mom (q : Hy ℝ) (hv : Allowed i v) (hw : Allowed i w) (hx : i.dom x) :
    Ev (gen q v (momOp w x) = (1 : ℂ) • momOp w (gen q v x)
      + ((q : ℂ)⁻¹ * -Complex.I) • momOp (vfBracket v w) x) := by
  filter_upwards [commute q hw.mom_ready hv hv hx, hv.coeff.mom_comm (I := I) hw.coeff] with _ e f
  rw [e, f, MatOp.smul_ap, smul_smul (q : ℂ)⁻¹]

namespace Held

theorem z_mom (h : Held i l p A x) (hv : Allowed i v) :
    Width faint (p * A) (zFamily l) (momOp v x) := by
  refine via_split (ready_z (i := i) (l := l))
    (fun s : Hy (ESU → V 4) × Hy (CField I) => Allowed i s.1 ∧ Held i l p A s.2)
    (fun s => momOp s.1 s.2) (fun _ hs => (hs.2.reg.mom hs.1).cost)
    ?_ (v, x) ⟨hv, h⟩
  rintro ⟨w, y⟩ ⟨hw, hy⟩ k
  refine ⟨(w, zFamily l k y), (vfBracket (Z k) w, y), 1, (l : ℂ)⁻¹ * -Complex.I,
    ⟨hw, hy.next_z k⟩, ⟨(allowed_z k).bracket hw, hy⟩, .const _, ?_,
    commute_mom l (allowed_z k) hw hy.reg.dom⟩
  simpa only [norm_mul, norm_neg, Complex.norm_I, mul_one] using norm_inv_one h.axes.l_lo

theorem band_mom (h : Held i l p A x) (hv : Allowed i v) :
    Band i l p (momOp v x) :=
  ⟨h.axes, (h.reg.mom hv).dom, p * A, h.axes.p_hi.mul_left h.hi, h.z_mom hv, (h.reg.mom hv).width⟩

theorem next_gen (h : Held i l p A x) (hv : Allowed i v) :
    Held i l p A (gen p v x) :=
  ⟨h.axes, h.hi, h.lo, h.reg.next_gen hv, by
    simp only [gen, MatOp.smul_ap]
    exact ((h.z_mom hv).smul (norm_inv _)).trans (cancel h.axes.p_lo)⟩

/-! ### Precise mixed estimate -/

theorem mix (h : Held i l p A x)
    (hb : OBall faint 1 x B) (hlo : 1 ≲[coarse] B) :
    Width faint B (mixFamily i l p) x := by
  have hr : ∀ a, Ready i.dom i.dom (mixFamily (I := I) i l p a) := by
    rintro (k | a)
    · exact ready_z k
    · exact ready_reg a
  have hd : ∀ a, Ev ((mixFamily (I := I) i l p a)† = mixFamily i l p a) := by
    rintro (k | a)
    · exact .of_forall (dag_gen l (Z k))
    · exact .of_forall (dag_gen p (regV i a))
  refine Width.restore ?_ (Lane.dom.testDom i) hr hd h.reg.dom h.hi hb hlo
  refine via_step hr (Held i l p A) (fun _ hx => hx.cost) ?_ h
  rintro y hy (k | a)
  · exact hy.next_z k
  · exact hy.next_gen (allowed_reg a)

/-! ## Rough operators

A rough operator can change lanes. The Sobolev tower bound is
immediate via the shift estimate. For angular and (if the output
is conormal) regular widths we have wall-tangent generators preserving
the width at the input. We commute those across the rough operator;
the resulting commutators are still rough with the same costs. -/

theorem width_rough (h : Held i l p A x) {n : ℕ}
    (hX : Rough faint C n i j X)
    (hq : 1 ≲[faint] q) {α : Type} (U : α → ESU → V 4)
    (hu : ∀ a r, Allowed r (U a))
    (step : ∀ y : Hy (CField I), Held i l p A y → ∀ a, Held i l p A (gen q (U a) y)) :
    Width faint (C * (p ^ n * A)) (fun a => gen q (U a)) (X x) := by
  refine via_split (fun a => (hu a j).ready (q := q))
    (fun s : Hy (COp I J) × Hy (CField I) => Rough faint C n i j s.1 ∧ Held i l p A s.2)
    (fun s => s.1 s.2) ?_ ?_ (X, x) ⟨hX, h⟩
  · rintro ⟨Y, y⟩ ⟨hY, hy⟩
    exact ⟨hY.ready.ap hy.reg.dom, (hy.reg.tower.shift hY.shift).ball⟩
  rintro ⟨Y, y⟩ ⟨hY, hy⟩ a
  refine ⟨(Y, gen q (U a) y), (momOp (U a) ⊚ Y - Y ⊚ momOp (U a), y), 1, (q : ℂ)⁻¹,
    ⟨hY, step y hy a⟩, ⟨?_, hy⟩, .const _, norm_inv_one hq,
    commute q hY.ready (hu a i) (hu a j) hy.reg.dom⟩
  simpa only [one_mul] using hY.comm_momOp (hu a i).coeff ((hu a .T).tan rfl)

theorem band_rough (h : Held i l p A x) {k : ℝ} (hr : Rough faint C k i j X) (hC : C ≲[coarse] 1) :
    Band j l p (X x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt k
  have hX := hr.order hn.le
  have hz := h.width_rough hX h.axes.l_lo Z (fun a _ => allowed_z a) (fun _ hy => hy.next_z)
  have hp := h.axes.p_hi.pow n
  simp only [one_pow] at hp
  refine ⟨h.axes, hr.ready.ap h.reg.dom, _, hC.mul_left (hp.mul_left h.hi), hz, ?_⟩
  cases j with
  | F => exact (Regular.of_tower h.axes.p_lo (h.reg.tower.shift hX.shift)).width
  | T =>
    exact h.width_rough hX h.axes.p_lo omegaV (fun a _ => allowed_t a)
      (fun _ hy a => hy.next_gen (allowed_t a))

end Held

/-! ## Symmetries -/

theorem Regular.bar (h : Regular i p A x) : Regular i p A (barOp x) := by
  cases i with
  | T => exact of_motif h.lo (fun n => (h.motif n).bar)
  | F =>
    refine of_tower h.lo (fun n => ?_)
    obtain ⟨r, hx, hr⟩ := h.tower n
    exact ⟨r, hx.mono (fun hu => bar_ball (radial_full _) hu), hr⟩

theorem Regular.mirror (h : Regular i p A x) : Regular i p A (mirrorOp x) := by
  cases i with
  | T => exact of_motif h.lo (fun n => (h.motif n).mirror)
  | F =>
    refine of_tower h.lo ?_
    have hs : Shift faint 1 (↑(0 : ℕ)) .F .F (mirrorOp (I := I)) := by
      rw [Nat.cast_zero]
      exact shift_mirrorOp
    simpa only [pow_zero, one_mul] using h.tower.shift hs

/- If the transformation preserves the regular bound, and commutes
(with a possible sign) with angular generators, it preserves both bounds. -/

theorem Held.transform (h : Held i l p A x) (T : Hy (CField I → CField I))
    (hr : ∀ y : Hy (CField I), Regular i p A y → Regular i p A (T y))
    (c : ℂ)
    (he : ∀ y : Hy (CField I), i.dom y → ∀ k,
      Ev (zFamily l k (T y) = c • T (zFamily l k y))) :
    Held i l p A (T x) := by
  refine ⟨h.axes, h.hi, h.lo, hr x h.reg, ?_⟩
  refine via_split (ready_z (i := i)) (Held i l p A) (fun y => T y)
    (fun y hy => (hr y hy.reg).cost) ?_ x h
  intro y hy k
  exact ⟨zFamily l k y, y, c, 0, hy.next_z k, hy, .const _, .const _,
    by simpa only [zero_smul, add_zero] using he y hy.reg.dom k⟩

theorem Held.bar (h : Held i l p A x) : Held i l p A (barOp x) := by
  refine h.transform (fun y => barOp y) (fun _ hy => hy.bar) (-1) (fun y hy k => ?_)
  have hd : FitsDom (i.dom (I := I)) := fun _ hz => hz.l2
  filter_upwards [(ready_z (l := l) k).appOK hd hy] with _ hok
  rw [← barMat_ap_barOp hok]
  simp only [zFamily, zOp, map_smulₛₗ, map_inv₀, Complex.conj_ofReal, barMat_momOp,
    smul_neg, MatOp.neg_ap, neg_one_smul, neg_neg]

theorem mirror_z (k : ZIdx) : vfMirror (Z k) = Z k := by
  funext x
  rw [vfMirror, ZAPI.mirror, Matrix.mulVec_mulVec, ESU.mirrorRot_transpose_mul,
    Matrix.one_mulVec]

theorem Held.mirror (h : Held i l p A x) : Held i l p A (mirrorOp x) := by
  refine h.transform (fun y => mirrorOp y) (fun _ hy => hy.mirror) 1 (fun y hy k => ?_)
  have hz := ready_z (I := I) (i := i) (l := l) k
  have hm := ready_mirrorOp (I := I) i
  filter_upwards [hz.mul_ap hm hy, hm.mul_ap hz hy] with _ e f
  rw [one_smul, ← e, ← f, zFamily, zOp, MatOp.smul_mul, MatOp.mul_smul,
    mirrorOp_momOp (ZAPI.cm k).continuous, mirror_z]

/-! ## Provider -/

public theorem provide : BandAPI where
  mix hx hb hA := by
    obtain ⟨_, h⟩ := Held.of_band hx
    exact h.mix hb hA
  sob hx hb hA := by
    obtain ⟨_, h⟩ := Held.of_band hx
    exact (h.reg.restore h.hi hb hA).tower
  bw hx := by
    obtain ⟨_, h⟩ := Held.of_band hx
    exact h.toT.band
  of_reg hp hx hw hA := Regular.band ⟨hp.p_lo, hx, hw⟩ hp hA
  of_sob hp hw hA := (Regular.of_tower hp.p_lo hw).band hp hA
  mom hx _ hv ht := by
    obtain ⟨_, h⟩ := Held.of_band hx
    exact h.band_mom ⟨hv, ht⟩
  bar hx := by
    obtain ⟨_, h⟩ := Held.of_band hx
    exact h.bar.band
  mirror hx := by
    obtain ⟨_, h⟩ := Held.of_band hx
    exact h.mirror.band
  rough hx hX hC := by
    obtain ⟨_, h⟩ := Held.of_band hx
    exact h.band_rough hX hC

end BandProof
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.BandProof.provide

/-!
# Constructing the leakage score

The filter at a *fixed* pair of widths does not need to depend on run
duration. Thus we don't even need to track continuity in the widths.
To vary widths continuously we just interpolate the metric (a max
over neighboring log-integer widths).
-/

open Ultra Filter
open scoped Topology

namespace MeterBuild

/-! ## Log-lattice blending -/

def grid (x : ℝ) : Finset ℤ := Finset.Icc ⌈x - 3⌉ ⌊x + 3⌋

theorem mem_grid {x : ℝ} {n : ℤ} : n ∈ grid x ↔ |x - n| ≤ 3 := by
  rw [grid, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith only [h, g]

theorem floor_close (x : ℝ) : |x - ⌊x⌋| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  linarith only [Int.lt_floor_add_one x]

theorem floor_grid (x : ℝ) : ⌊x⌋ ∈ grid x :=
  mem_grid.mpr ((floor_close x).trans (by norm_num))

theorem grid_nonempty (x : ℝ) : (grid x).Nonempty := ⟨_, floor_grid x⟩

def taper (x : ℝ) (a : ℤ → ℝ) (n : ℤ) : ℝ :=
  Real.smoothTransition (2 - |x - n|) * |a n|

theorem taper_nn (x a n) : 0 ≤ taper x a n :=
  mul_nonneg (Real.smoothTransition.nonneg _) (abs_nonneg _)

def blend (x : ℝ) (a : ℤ → ℝ) : ℝ := ⨆ n, taper x a n

theorem blend_eq {x y : ℝ} (a : ℤ → ℝ) (h : |y - x| ≤ 1) :
    blend x a = (grid y).sup' (grid_nonempty y) (taper x a) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (grid_nonempty y) (taper x a)
  apply IsGreatest.csSup_eq
  refine ⟨⟨k, hk.symm⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases le_total |x - n| 2 with g | g
  · exact Finset.le_sup' _ (mem_grid.mpr ((abs_sub_le y x _).trans (by linarith only [h, g])))
  · show taper x a n ≤ _
    rw [taper, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr g), zero_mul, hk]
    exact taper_nn ..

theorem blend_here (x a) : blend x a = (grid x).sup' (grid_nonempty x) (taper x a) :=
  blend_eq a (by simp)

theorem le_blend (x a) : |a ⌊x⌋| ≤ blend x a := by
  rw [blend_here]
  refine le_trans ?_ (Finset.le_sup' _ (floor_grid x))
  rw [taper, Real.smoothTransition.one_of_one_le (by linarith only [floor_close x]), one_mul]

theorem blend_nonneg (x a) : 0 ≤ blend x a := (abs_nonneg _).trans (le_blend x a)

theorem blend_le (x : ℝ) (a) : ∃ n : ℤ, |x - n| ≤ 3 ∧ blend x a ≤ |a n| := by
  obtain ⟨n, hn, e⟩ := Finset.exists_mem_eq_sup' (grid_nonempty x) (taper x a)
  refine ⟨n, mem_grid.mp hn, ?_⟩
  rw [blend_here, e]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)

section

variable {α : Type} {l : Filter α}

theorem tendsto_blend {x : α → ℝ} {a : α → ℤ → ℝ} {y : ℝ} {b : ℤ → ℝ}
    (hx : Tendsto x l (𝓝 y)) (ha : ∀ n, Tendsto (a · n) l (𝓝 (b n))) :
    Tendsto (fun t => blend (x t) (a t)) l (𝓝 (blend y b)) := by
  have ht (n : ℤ) (_ : n ∈ grid y) :
      Tendsto (fun t => taper (x t) (a t) n) l (𝓝 (taper y b n)) :=
    (Real.smoothTransition.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (hx.sub tendsto_const_nhds).abs)).mul (ha n).abs
  rw [blend_here]
  refine (Tendsto.finset_sup'_nhds_apply (grid_nonempty y) ht).congr' ?_
  have he : ∀ᶠ t in l, |y - x t| < 1 :=
    ((tendsto_const_nhds (x := y)).sub hx).abs.eventually (eventually_lt_nhds (by simp))
  exact he.mono fun _ h => (blend_eq _ h.le).symm

end

/-! Two widths. -/

def ease (s t : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  blend (Real.log s) fun j =>
    blend (Real.log t) fun k => f (Real.exp j) (Real.exp k)

theorem ease_nonneg (s t f) : 0 ≤ ease s t f := blend_nonneg ..

theorem tendsto_ease {α : Type} {l : Filter α}
    {s t : α → ℝ} {f : α → ℝ → ℝ → ℝ} {S T : ℝ} {F : ℝ → ℝ → ℝ}
    (hs : Tendsto s l (𝓝 S)) (ht : Tendsto t l (𝓝 T))
    (hS : 0 < S) (hT : 0 < T)
    (hf : ∀ r p, Tendsto (fun i => f i r p) l (𝓝 (F r p))) :
    Tendsto (fun i => ease (s i) (t i) (f i)) l (𝓝 (ease S T F)) :=
  tendsto_blend (hs.log hS.ne') fun _ =>
    tendsto_blend (ht.log hT.ne') fun _ => hf ..

theorem close {s : Hy ℝ} (hs : Ev (0 < s)) (j : Hy ℤ)
    (h : Ev (|Real.log s - j| ≤ 3)) : Real.exp j ≐ s := by
  constructor <;> refine Bound.of_at (Real.exp 3) ?_ <;>
    filter_upwards [hs, h] with i hs hj <;>
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos hs]
  · rw [← Real.log_le_log_iff (Real.exp_pos _) (mul_pos (Real.exp_pos _) hs),
        Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp, Real.log_exp]
    linarith only [(abs_le.mp hj).1]
  · rw [← Real.exp_add, ← Real.log_le_log_iff hs (Real.exp_pos _), Real.log_exp]
    linarith only [(abs_le.mp hj).2]

theorem close_floor {s : Hy ℝ} (hs : Ev (0 < s)) : Real.exp ⌊Real.log s⌋ ≐ s :=
  close hs _ (.of_forall ((floor_close _).trans (by norm_num)))

theorem le_ease {s t : Hy ℝ} (hs : Ev (0 < s)) (ht : Ev (0 < t)) (f : Hy (ℝ → ℝ → ℝ)) :
    ∃ l p : Hy ℝ, l ≐ s ∧ p ≐ t ∧ Ev (|f l p| ≤ ease s t f) :=
  ⟨_, _, close_floor hs, close_floor ht, .of_forall <|
    le_trans (le_blend (Real.log t) (fun k => f _ (Real.exp k))) <|
      le_trans (le_abs_self _) (le_blend (Real.log s) fun j =>
        blend (Real.log t) fun k => f (Real.exp j) (Real.exp k))⟩

theorem ease_le {s t : Hy ℝ} (hs : Ev (0 < s)) (ht : Ev (0 < t)) (f : Hy (ℝ → ℝ → ℝ)) :
    ∃ l p : Hy ℝ, l ≐ s ∧ p ≐ t ∧ Ev (ease s t f ≤ |f l p|) := by
  let g : Hy (ℤ → ℤ → ℝ) := fun j k => f (Real.exp j) (Real.exp k)
  obtain ⟨j, hj⟩ := ev_exists.mp (.of_forall (blend_le (Real.log s)
    (fun j => blend (Real.log t) (g j))))
  obtain ⟨k, hk⟩ := ev_exists.mp (.of_forall (blend_le (Real.log t) (g j)))
  refine ⟨_, _, close hs j (hj.mono fun h => h.1), close ht k (hk.mono fun h => h.1), ?_⟩
  filter_upwards [hj, hk] with i hj hk
  exact hj.2.trans ((abs_of_nonneg (blend_nonneg ..)).le.trans hk.2)

/-! ## Score and extremizing widths -/

open Years RM Micro

variable [Request] [Design] [Scene] [Lens] [Pace]

section

variable [UIdx] [Horizon]

def reading (i : Pane) (x : RunField) (l p : ℝ) : ℝ :=
  W (mark i) * weakSize (lens l p (Wide i x))

def paneScore (x : RunField) (i : Pane) : ℝ :=
  ease (bootL (mark i)) (bootP (mark i)) (reading i x)

def worst (x : RunField) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (paneScore x)

theorem reading_nonneg (i x l p) : 0 ≤ reading i x l p :=
  mul_nonneg (W_pos _).le (add_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..))

theorem le_worst (x i) : paneScore x i ≤ worst x :=
  Finset.le_sup' _ (Finset.mem_univ _)

theorem worst_at (x : RunField) : ∃ i, worst x = paneScore x i := by
  obtain ⟨i, _, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (paneScore x)
  exact ⟨i, e⟩

end

@[instance_reducible] public def meter : Meter := ⟨worst⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.MeterBuild.meter
attribute [local instance] meter

public theorem topMeter : TopMeter where
  top x := by
    let i : HPane := (worst_at x).choose
    have h : Ev (worst x = paneScore x i) := .of_forall (worst_at x).choose_spec
    obtain ⟨l, p, hl, hp, hb⟩ := ease_le (.of_forall (bootL_pos (mark i)))
      (.of_forall (bootP_pos (mark i))) (reading i x)
    refine ⟨i, l, p, hl, hp, ?_⟩
    filter_upwards [h, hb] with j e hb
    show 0 ≤ worst x ∧ worst x ≤ reading i x l p
    rw [e]
    rw [abs_of_nonneg (reading_nonneg ..)] at hb
    exact ⟨ease_nonneg .., hb⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.MeterBuild.topMeter

theorem reading_le [Span] (i : HPane) (x : Hy RunField) :
    ∃ l p : Hy ℝ, l ≐ bootL (mark i) ∧ p ≐ bootP (mark i) ∧
      Ev (reading i x l p ≤ score x) := by
  obtain ⟨l, p, hl, hp, h⟩ := le_ease (.of_forall (bootL_pos (mark i)))
    (.of_forall (bootP_pos (mark i))) (reading i x)
  exact ⟨l, p, hl, hp, h.mono fun e => (le_abs_self _).trans (e.trans (le_worst ..))⟩

section

variable [UIdx] [Horizon]

theorem worst_tendsto (hr : Room)
    (hlens : ∀ l p, MBd 1 1 (lens (I := RunIx) l p) 1)
    (hwide : ∀ i, MBd 1 1 (Wide (I := RunIx) i) 1)
    (hwave : MBd 1 1 wavePart 1)
    (hell : MBd 1 (temp (-0.5)) ellPart 1)
    {α : Type} {L : Filter α} {t : α → ℝ}
    {x : RunField} {y : α → RunField}
    (ht : Tendsto t L (𝓝 tT)) (hx : WLimit 1 y L x) :
    Tendsto (fun a => letI : Horizon := ⟨t a⟩; worst (y a)) L (𝓝 (worst x)) := by
  apply Tendsto.finset_sup'_nhds_apply
  intro i _
  have hh := ht.prodMk_nhds (tendsto_const_nhds (x := mark i))
  have hL : Tendsto (fun a => along bootL (t a, mark i)) L (𝓝 (bootL (mark i))) :=
    tendsto_const_nhds.mul <|
      Real.continuous_exp.continuousAt.tendsto.comp
        (((hr.slow_cd _).continuousAt.tendsto.comp hh).const_mul iota)
  have hP : Tendsto (fun a => along bootP (t a, mark i)) L (𝓝 (bootP (mark i))) :=
    ((hr.P_cd _).continuousAt.tendsto.comp hh).mul tendsto_const_nhds
  refine tendsto_ease hL hP (bootL_pos _) (bootP_pos _) ?_
  intro l p
  have h := (hx.map (Bd.maps (hwide i))).map (Bd.maps (hlens l p))
  exact ((hr.W_cd _).continuousAt.tendsto.comp hh).mul <|
    ((h.map (Bd.maps hwave)).norm.add (h.map (Bd.maps hell)).norm)

end

/-! ## Estimates for the score -/

open weakSize Action

-- Sharing the ambient contracts for the remaining auxiliary lemmas.

set_option linter.unusedSectionVars false

variable [LensAPI] [BaseAPI] [RoughAPI] [GalaxyAPI] [BrightSky]
  [Timing] [RatioAPI] [BandAPI]

theorem weaken {s t : Hy ℝ} (h : s ≐ t) : s ≐[faint] t :=
  ⟨faint.of_bound h.1, faint.of_bound h.2⟩

section

variable [Span] [GoodSpan]

theorem w_bound (t : Hy ℝ) : W t ≲[coarse] 1 := by
  have hw := (RatioAPI.W_flow.coeff.val (t, 1)).mono (Budget.subpow_le_poly ..)
  change ‖W t‖ ≲[coarse] _ at hw
  have e : W t ≲[coarse] ‖W t‖ := .of_abs_le (.of_forall (by simp))
  refine (e.trans hw).trans (coarse.bound_one.mpr ⟨3, .const _, .of_forall ?_⟩)
  intro i
  change |m ^ (-3 : ℝ)| ≤ max 2 m⁻¹ ^ (3 : ℝ)
  rw [Real.rpow_neg m_pos.le, ← Real.inv_rpow m_pos.le,
    abs_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr m_pos) _)]
  exact Real.rpow_le_rpow (inv_pos.mpr m_pos).le (le_max_right ..) (by norm_num)

theorem weighted (t : Hy ℝ) {x : Hy RunField} (hx : Moot x) :
    W t * weakSize x ≺[coarse] 1 := by
  intro h
  have g : weakSize x ≲[coarse] wnorm 1 x :=
    .trans (.of_le (.of_forall (weak_nonneg _)) (hx.fits.mono (fun h => weak_le h)))
      ((Budget.Bound.const 2).mul_left .rfl)
  have h' := h.trans ((w_bound t).mul_left g)
  rcases hx.norm with e | lt
  · have hne := h'.nz (.of_forall one_ne_zero)
    obtain ⟨_, he, hn⟩ := (e.and hne).exists
    exact hn he
  · exact lt h'

theorem large (t : Hy ℝ) {l p : Hy ℝ} (hl : l ≐ bootL t) (hp : p ≐ bootP t) :
    LargeAxes l p :=
  (RatioAPI.boot_axes t).congr ⟨(weaken hl).2, (weaken hl).1⟩ ⟨(weaken hp).2, (weaken hp).1⟩

theorem primer {x : Hy RunField} (hx : Bw 1 1 x) : score x ≺[coarse] 1 := by
  let := topMeter
  obtain ⟨i, l, p, hl, hp, h⟩ := TopMeter.top x
  have ha := large (mark i) hl hp
  have hw := hx.smooth_base (smooth_Wide .base i)
  have hm := LensAPI.kills ha hw ha.l_big ha.p_big
  intro g
  exact weighted (mark i) hm
    (g.trans (.of_le (h.mono fun h => h.1) (h.mono fun h => h.2)))

end

variable [AlignedAPI] [JointAPI] [MirrorOK]
  [SplitAPI] [SplitDeepAPI] [ConeAPI] [ConeDeep]

theorem lens_low {i : HPane} {l p : Hy ℝ} (ha : LargeAxes l p)
    {x : Hy RunField} (hx : OBall coarse 1 x 1) (hr : Around x i) :
    Pad l p i (x - lens l p x) := by
  have h : OMB coarse 1 1 (lens (I := RunIx) l p) 1 :=
    ⟨1, LensAPI.mbd.mono (fun h => h l p), .rfl⟩
  exact ⟨LensAPI.smooths ha hx, hr.sub (hr.op (LensAPI.deep ha) h hx)⟩

theorem dock_cost [UIdx] {x : RunField} {Q : COp RunIx RunIx}
    (hx : Fits 1 x) (ha : Aligned 0.03 x) (hQ : MBd 1 1 Q 1) :
    wnorm 1 (dock (x - Q x)) ≤ 6 * wnorm 1 x ∧
    weakSize (x - dock (x - Q x)) ≤ 2 * weakSize (Q x) := by
  have h := contract_ball hQ hx.self
  constructor
  · have h' := (dock_ball (hx.self.sub h)).wnorm_le
    rwa [← two_mul, ← mul_assoc, show (3:ℝ) * 2 = 6 by norm_num] at h'
  · rw [dock_sub, dock_fixed ha, sub_sub_cancel]
    exact weak_dock h.fits

public theorem provide : MeterAPI where
  tendsto_score := by
    filter_upwards [Timing.room_all, LensAPI.mbd (I := RunIx)] with _ hr hm
    intro _ hok α L t x y ht hx
    exact worst_tendsto (hr hok) hm (fun i => (Wide_narrow i).mbd) (mbd_sumLeft 1) mbd_ell ht hx
  primer := primer
  approximate {_ _ x} hx ha i := by
    obtain ⟨l, p, hl, hp, h⟩ := reading_le i x
    have haxes := large (mark i) hl hp
    have hw : OBall coarse 1 (Wide i x) 1 := by
      simpa only [one_mul] using (smooth_Wide coarse i).shift.l2.ap hx
    have hpad := (lens_low haxes hw (around_Wide i hx)).docked
    let b : Hy RunField := dock (Wide i x - lens l p (Wide i x))
    refine ⟨b, hpad.around, .of_forall (dock_aligned _), hpad.bw.change (weaken hl) (weaken hp), ?_⟩
    have both : Ev (wnorm 1 b ≤ 6 * wnorm 1 (Wide i x) ∧
        W (mark i) * weakSize (Wide i x - b) ≤ 2 * score x) := by
      filter_upwards [h, ha, hw.fits, LensAPI.mbd (I := RunIx)] with _ h ha hw hm
      obtain ⟨hb, hc⟩ := dock_cost hw ((ha.aligned_Wide i).mono (by norm_num)) (hm l p)
      refine ⟨hb, (mul_le_mul_of_nonneg_left hc (W_pos _).le).trans ?_⟩
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    constructor
    · exact .trans (.of_le (.of_forall (wnorm_nonneg ..)) (both.mono fun h => h.1))
        ((Budget.Bound.const 6).mul_left .rfl)
    · exact .trans (.of_le (.of_forall (mul_nonneg (W_pos _).le (weak_nonneg _)))
        (both.mono fun h => h.2)) ((Budget.Bound.const 2).mul_left .rfl)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.MeterBuild.provide

end MeterBuild

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
