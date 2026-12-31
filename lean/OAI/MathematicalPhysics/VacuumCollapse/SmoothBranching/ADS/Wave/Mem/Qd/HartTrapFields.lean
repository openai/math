module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd.HartTrapKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The trap as a field

Oscillator multiplier bounds; differentiated versions of the kernel bounds,
including centered and Taylor-subtracted estimates for a narrow receiver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section
open scoped ZoomCalc.KGrow
open Ultra Set Filter
open scoped FastAdd
set_option linter.unusedSectionVars false

variable [Zoom] [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]
  [TransferTheory] [FilterTheory]

open Wt
variable {w v u z V : Y → KC} {s t : K} {p q : ℝ}

variable {j k n : ℕ} {B r : K}

/-! ### Calculus of fields -/

theorem field_at (h : QField p V) (y) : HolAt V y := ⟨_, h.hol y⟩

theorem field_dif (h : QField p V) (x : Y) : QField p (diff x V) := by
  have l := h.lifts.difZ_local (fun y _ => ⟨subset_univ _, h.hol y⟩)
  simp only [univ_prod_univ] at l
  refine ⟨?_, fun y => (h.hol y).hol_difZ_const (.disc ..) x⟩
  exact l.comp (f := fun y => (y, x)) (.pair .id (.const x)) (mapsTo_univ ..)

abbrev term (n : ℕ) (V : Test KC) (y : Y) :=
  (n.factorial:K)⁻¹ • iterZ n V 0 (fun _ => y)

abbrev diag (n : ℕ) : Y →ₗ[K] (Fin n → Y) := LinearMap.pi (fun _ => LinearMap.id)

theorem field_term (h : QField p V) (q n) : QField q (term n V) where
  lifts :=
    .smul (.const _) ((h.lifts.iterZ_local (fun y _ => ⟨subset_univ _, h.hol y⟩) n).comp (f := fun y => (0, fun _ => y))
      (.pair (.const _) (.pi (fun _ => .id))) (fun _ _ => ⟨trivial, trivial⟩))
  hol _ :=
    .smul (.const _) (Hol.multilinear (v := fun y _ => y) (Hol.id.linear (diag n))
      ((field_at h 0).iterZMultilinear n))

theorem tay_step (V : Test KC) (n) :
    qTaylor (n + 1) V = qTaylor n V + term n V :=
  funext fun _ => Finset.sum_range_succ _ _

theorem tay_zero (V : Test KC) : qTaylor 0 V = fun _ => 0 := by funext; simp [qTaylor]

theorem field_tay (h : QField p V) (q n) : QField q (qTaylor n V) := by
  induction n with
  | zero => rw [tay_zero]; exact .const 0
  | succ n ih => rw [tay_step]; exact ih.add (field_term h ..)

theorem iter_slot (h : HolAt V 0) (y v : Y) (i : Fin (n + 1)) :
    HasDifZ (iterZ (n + 1) V 0) (fun _ => y) (Pi.single i v)
      (iterZ n (diff v V) 0 (fun _ => y)) := by
  let L := (h.holAt_iterZ_const n (fun _ => y)).difZLinear
  have e (i : Fin (n + 1)) t :
      iterZ (n + 1) V 0 (Function.update (fun _ => y) i t) = L t := h.iterZ_update ..
  have last := e (Fin.last n) v
  rw [iterZ_succ', Function.update_self] at last
  simp only [Function.update_of_ne (Fin.castSucc_ne_last _)] at last
  have j : HasDifZ L y v (L v) := HasDifZ.id.linear L
  unfold diff
  rw [last]
  refine j.congr_line (Eventually.of_forall fun t => ?_)
  rw [←e i]
  congr 1
  funext k
  by_cases q : k = i <;> simp [q]

theorem iter_diag (h : HolAt V 0) (y v : Y) (n) :
    HasDifZ (fun x => iterZ (n + 1) V 0 (fun _ => x)) y v
      (((n + 1:ℕ) : K) • iterZ n (diff v V) 0 (fun _ => y)) := by
  have g : HolAt (iterZ (n + 1) V 0) (diag _ y) :=
    ⟨0, Hol.id.multilinear (h.iterZMultilinear _)⟩
  refine (((HasDifZ.id (x := y) (v := v)).linear (diag (n + 1))).comp g).congr_value ?_
  change g.difZLinear (fun _ => v) = _
  rw [←Finset.univ_sum_single (fun _ => v), map_sum]
  have e (i : Fin (n + 1)) :
      g.difZLinear (Pi.single i v) = iterZ n (diff v V) 0 (fun _ => y) :=
    (iter_slot h y v i).difZ
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

theorem dif_term (h : HolAt V 0) (y v : Y) (n) :
    HasDifZ (term (n + 1) V) y v (term n (diff v V) y) := by
  refine ((HasDifZ.const (((n + 1).factorial:K)⁻¹)).smul (iter_diag h y v n)).congr_value ?_
  unfold term
  rw [zero_smul, zero_add, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀, mul_one]
  exact_mod_cast Nat.succ_ne_zero n

theorem tay_one (V : Test KC) : qTaylor 1 V = fun _ => V 0 := by
  funext; simp [qTaylor]

theorem dif_tay (h : HolAt V 0) (y v : Y) (n) :
    HasDifZ (qTaylor (n + 1) V) y v (qTaylor n (diff v V) y) := by
  induction n with
  | zero => rw [tay_one, tay_zero]; exact .const _
  | succ n ih =>
    rw [tay_step V (n + 1), tay_step (diff v V)]
    exact ih.add (dif_term h y v n)

/-! ### Taylor subtraction with a scale

Control a tail by jets at positive order k through max(k, j). -/

abbrev tailF (k : ℕ) (V : Test KC) := V - qTaylor k V

theorem field_tail (h : QField p V) (k) : QField p (tailF k V) :=
  h.sub (field_tay h ..)

theorem dif_tail (h : QField p V) (x : Y) (k) :
    diff x (tailF (k + 1) V) = tailF k (diff x V) :=
  funext fun y => (((field_at h y).hasDifZ x).sub (dif_tay (field_at h 0) y x k)).difZ

theorem tail_zero (h : QField p V) (k) : tailF (k + 1) V 0 = 0 := by
  have e (n) : iterZ (n + 1) V 0 (fun _ => 0) = 0 := by
    rw [iterZ_succ]
    exact map_zero (((field_at h 0).holAt_iterZ_const _ _).difZLinear)
  unfold tailF
  induction k with
  | zero => simp [tay_one]
  | succ k ih => rw [tay_step]; simpa only [Pi.sub_apply, Pi.add_apply, term, e, smul_zero, add_zero]

@[expose] def Jet (V : Test KC) (x : Y) (n : ℕ) (c : K) : Prop :=
  ∀ z, (iterZ n V x z).abs ≲ₖ c * ∏ i, knorm (z i)

variable {x : Y}

theorem Jet.weak (h : Jet V x n B) (g : B ≲ₖ r) : Jet V x n r :=
  fun z => (h z).trans (g.mul .rfl)

theorem jet_zero : Jet V x 0 B ↔ (V x).abs ≲ₖ B := by simp [Jet]

theorem jet_succ :
    Jet V x (n + 1) B ↔ ∀ y, Jet (diff y V) x n (B * knorm y) := by
  simp only [Jet, iterZ_succ', Fin.prod_univ_castSucc]
  constructor
  · intro h y z
    rw [mul_assoc, mul_comm (knorm y)]
    unfold Wt.diff
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using h (Fin.snoc z y)
  · intro h z
    rw [mul_comm _ (knorm _), ←mul_assoc]
    exact h _ _

theorem tail_none (V) : tailF 0 V = V := by rw [tailF, tay_zero]; exact sub_zero V

theorem tail_value (h : QField p V) (g : ∀ y, Jet V y k B) (y : Y) :
    (tailF k V y).abs ≲ₖ B * knorm y ^ k := by
  induction k generalizing B V y with
  | zero => rw [pow_zero, mul_one, tail_none]; exact jet_zero.mp (g y)
  | succ k ih =>
    have l := field_tail h (k + 1)
    rw [←sub_zero (tailF _ _ y), ←sub_zero (tailF _ _ y)]
    nth_rw 1 [←tail_zero h k]
    refine line_bound l.lifts (field_at l) _ _ ?_
    intro r hr
    rw [sub_zero]
    change (diff y _ (r • y)).abs ≲ₖ _
    rw [dif_tail h, pow_succ', ←mul_assoc]
    refine (ih (field_dif h y) (fun x => jet_succ.mp (g x) y) _).trans (.mul .rfl (.pow ?_ _))
    rw [knorm_smulK]; kgrow [hr.1, hr.2]

theorem tail_jet (h : QField p V) (g : ∀ y, Jet V y (max n k) B) (x : Y) :
    Jet (tailF k V) x n (B * knorm x ^ (k-n)) := by
  induction n generalizing V k B with
  | zero =>
    rw [jet_zero, Nat.sub_zero]
    exact tail_value h (by simpa using g) _
  | succ n ih =>
    cases k with
    | zero => simpa [tail_none] using g x
    | succ k =>
      rw [Nat.succ_sub_succ, jet_succ]
      intro y
      rw [dif_tail h, mul_right_comm]
      apply ih (field_dif h y)
      intro x
      have t := g x
      rw [Nat.succ_max_succ] at t
      exact jet_succ.mp t y

theorem pow_down {x : K} {n k : ℕ} (h : 1 ≤ x) (e : n ≤ k) :
    x ^ n ≲ₖ x ^ k :=
  KBound.of_le (pow_nonneg (zero_le_one.trans h) _) (pow_le_pow_right₀ h e)

theorem weight_down {n k : ℕ} (h : n ≤ k) (x : Y) :
    knorm x ^ n ≲ₖ (1 + knorm x) ^ k :=
  ((join_right zero_le_one (knorm_nonneg x)).pow _).trans
    (pow_down (le_add_of_nonneg_right (knorm_nonneg x)) h)

theorem fieldBound_tail (h : QField p V)
    (g : ∀ l, k ≤ l → l ≤ max j k → ∀ y, Jet V y l B) :
    QFieldBound j k B (tailF k V) :=
  fun n e x =>
    (tail_jet h (g (max n k) (le_max_right ..) (by omega)) x).weak
      (.mul .rfl (weight_down (Nat.sub_le _ n) _))

/-! ### Sobolev multiplication -/

theorem jet_of (g : QFieldBound j k B V) (e : n ≤ j) (x) :
    Jet V x n (B * (1 + knorm x) ^ k) := g n e x

theorem fieldBound_grad (g : QFieldBound (j + 1) k B V) (i) :
    QFieldBound j k B (diff (yAxis i) V) := by
  intro n e x
  have h := jet_succ.mp (jet_of g (Nat.succ_le_succ e) x) (yAxis i)
  rw [axis_one, mul_one] at h
  exact h

theorem field_l2 (h : QField p V) (hu : SoftZ u)
    (g : ∀ x, (V x).abs ≲ₖ B * (1 + knorm x) ^ k) :
    knorm2 (V * u) ≲ₖ B * sob k u := by
  refine (l2_factor (h.soft_mul hu).integrableZ
    (moment_int hu.integrableZ k) ?_).trans (.mul .rfl (momentB hu _))
  intro x
  rw [Pi.mul_apply, KC.abs_mul, abs_moment, ←mul_assoc]
  exact (g x).mul .rfl

theorem x_right (V u : Test KC) (i) : X i (V * u) = V * X i u :=
  funext fun _ => (mul_smul_comm ..).symm

theorem field_product (h : QField p V) (hu : SoftZ u) (x : Y) :
    diff x (V * u) = diff x V * u + V * diff x u :=
  funext fun y => (((field_at h y).hasDifZ x).mul (hu.hasDifZ y x)).difZ

theorem field_step (h : QField p V) (hu : SoftZ u)
    (l : knorm2 (V * u) ≲ₖ B)
    (m : ∀ i, sob j (V * X i u) ≲ₖ B)
    (d : ∀ i, sob j (V * diff (yAxis i) u) ≲ₖ B)
    (g : ∀ i, sob j (diff (yAxis i) V * u) ≲ₖ B) :
    sob (j + 1) (V * u) ≲ₖ B := by
  refine physB (h.soft_mul hu) l (by simpa only [x_right]) (fun i => ?_)
  rw [field_product h hu]
  exact addB ((field_dif h _).soft_mul hu) (h.soft_mul (softDiff hu _)) (g i) (d i)

theorem field_mul (h : QField p V) (hu : SoftZ u) (g : QFieldBound j k B V) :
    sob j (V * u) ≲ₖ B * sob (j + k) u := by
  induction j generalizing V u with
  | zero =>
    rw [zero_order (h.soft_mul hu), Nat.zero_add]
    exact field_l2 h hu (fun x => jet_zero.mp (jet_of g le_rfl x))
  | succ j ih =>
    have f : QFieldBound j k B V := fun _ e => g _ (le_trans e (Nat.le_succ j))
    rw [Nat.succ_add]
    have b := monoB (B := Budget.base) hu (Nat.le_succ (j + k))
    exact field_step h hu
      (((lowB (h.soft_mul hu) j).trans (ih h hu f)).trans (.mul .rfl b))
      (fun i => (ih h (softX hu i) f).trans (.mul .rfl (xB hu _ i)))
      (fun i => (ih h (softDiff hu _) f).trans (.mul .rfl (diffB hu _ i)))
      (fun i => (ih (field_dif h _) hu (fieldBound_grad g i)).trans (.mul .rfl b))

theorem act_cost (h : QField p V) (hu : SoftZ u) (g : QFieldBound j k B V) (θ) :
    sob j (qAct θ V u) ≲ₖ B * sob (j + k) u := by
  rw [qAct, sob_rot (h.soft_mul (rsoft hu _))]
  simpa only [sob_rot hu] using field_mul h (rsoft hu (-θ)) g

theorem field_ann (h : QField p V) (hu : SoftZ u) (i) :
    kAnnih 1 i (V * u) =
    V * kAnnih 1 i u + ((K.sqrt 2 : KC)⁻¹) • (diff (yAxis i) V * u) := by
  rw [ann_eq, ann_eq, x_right, field_product h hu, mul_smul_comm, mul_add, ←KC.ofK_inv]
  rw [show ∀ c : K, ∀ z : Test KC, (c : KC) • z = c • z from fun _ _ =>
    funext fun _ => (KC.smul_def ..).symm, ←smul_add]
  congr 1; abel

theorem act_ann (h : QField p V) (hu : SoftZ u) (θ i) :
    kAnnih 1 i (qAct θ V u) =
    qAct θ V (kAnnih 1 i u) + (KC.phase (-θ) / K.sqrt 2) • qAct θ (qGrad i V) u := by
  rw [qAct, annrot (h.soft_mul (rsoft hu _)), field_ann h (rsoft hu _), annrot hu,
    mul_smul_comm, qRot_add_state, qRot_smul, qRot_smul, smul_add,
    smul_smul, smul_smul, div_eq_mul_inv, ←KC.phase_add, add_neg_cancel, KC.phase_zero, one_smul]
  rfl

/-! ### Arbitrary positive derivatives of the potential -/

abbrev charge (u : Test KC) := integralZ volumeZ u

/-- Potential with adjustable log constant. -/
@[expose] def P (c : K) (u : Test KC) (x : Y) :=
  logPotential u x + c • charge u

theorem charge_dif (hu : SoftZ u) (y) : charge (diff y u) = 0 :=
  volumeZ_dif hu.integrableZ (softDiff hu y).integrableZ (fun x => hu.hasDifZ x y)

theorem P_add (c) (u v : Test KC) : P c (u + v) = P c u + P c v := by
  funext x
  rw [Pi.add_apply, P, P, P, add_add_add_comm (logPotential u x),
    ←smul_add]
  unfold charge logPotential
  rw [←logPair_add, ←integralZ_add]
  rfl

theorem P_local (hu : SoftZ u) (c x) : HolAt (P c u) x :=
  (pot_local hu x).add (.const _)

theorem P_dif (hu : SoftZ u) (c y) : diff y (P c u) = P c (diff y u) := by
  funext x
  refine ((hasDifZ_logPotential hu x y).add (.const (c • charge u))).difZ.trans ?_
  rw [P, charge_dif hu, smul_zero]
  rfl

theorem P_point (hu : SoftZ u) (hv : SoftZ v) (h : 2 ≤ max j k) (x) :
    (P (-regLog 1 x) (u * v) x).abs ≲ₖ sob j u * sob k v := by
  rw [P, neg_smul, ←sub_eq_add_neg]
  rcases le_max_iff.mp h with h|h
  · exact (pot_ref hu hv x).trans ((monoB hu h).mul (lowB hv k))
  · rw [mul_comm, mul_comm (sob ..)]
    exact (pot_ref hv hu x).trans ((monoB hv h).mul (lowB hu j))

theorem abs_add_cost {a b : KC} (h : a.abs ≲ₖ B) (k : b.abs ≲ₖ B) :
    (a + b).abs ≲ₖ B := by kgrow [h, k]

theorem Jet.add (h : Jet V x n B) (k : Jet v x n B)
    (a : HolAt V x) (b : HolAt v x) : Jet (V + v) x n B := by
  intro z
  change (iterZ n (fun y => V y + v y) x z).abs ≲ₖ _
  rw [a.iterZ_add b]
  exact abs_add_cost (h z) (k z)

/-- Freeze the adjustable constant at -R(x). Then at order zero
we can use the reference bound; and at positive order we can transfer
a derivative to the input. -/
theorem P_jet (hu : SoftZ u) (hv : SoftZ v)
    (a : n ≤ j) (b : n ≤ k) (c : n + 4 ≤ j + k) (x) :
    Jet (P (-regLog 1 x) (u * v)) x n (sob j u * sob k v) := by
  induction n generalizing j k u v with
  | zero => exact jet_zero.mpr (P_point hu hv (by omega) x)
  | succ n ih =>
    cases j with | zero => omega | succ j =>
    cases k with | zero => omega | succ k =>
    rw [jet_succ]
    intro y
    rw [P_dif (u := u * v) (hu.mul hv), diff_mul hu hv, P_add]
    have d := softDiff hu y
    have f := softDiff hv y
    refine Jet.add ?_ ?_ (P_local (d.mul hv) _ _) (P_local (hu.mul f) _ _)
    · rw [mul_comm _ (knorm y), ←mul_assoc]
      exact (ih d hv (by omega) (by omega) (by omega)).weak ((dirB hu _ _).mul .rfl)
    · rw [mul_assoc, mul_comm _ (knorm y)]
      exact (ih hu f (by omega) (by omega) (by omega)).weak (.mul .rfl (dirB hv _ _))

theorem iter_const_add (h : HolAt V x) (p : 1 ≤ n) (c : KC) (z) :
    iterZ n (fun x => c + V x) x z = iterZ n V x z := by
  cases n with
  | zero => omega
  | succ n => rw [(HolAt.const c).iterZ_add h, iterZ_const_succ, zero_add]

theorem P_iter (hu : SoftZ u) (p : 1 ≤ n) (a : K) (x z) :
    iterZ n (P a u) x z = iterZ n (logPotential u) x z := by
  unfold P
  simpa only [add_comm (a • charge u)] using iter_const_add (pot_local hu x) p (a • charge u) z

theorem P_jet_all (hu : SoftZ u) (hv : SoftZ v) (p : 1 ≤ n) (a x) :
    Jet (P a (u * v)) x n (sob (max n 4) u * sob (max n 4) v) := by
  intro z
  have i : SoftZ (u * v) := hu.mul hv
  rw [P_iter i p, ←P_iter i p (-regLog 1 x)]
  exact P_jet hu hv (by omega) (by omega) (by omega) _ z

theorem Jet.scale (r : K) (h : Jet V (r • x) n B) :
    Jet (fun y => V (r • y)) x n (|r|^n * B) := by
  intro z
  have e := iterZ_linear n V (r • LinearMap.id) x z
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at e
  rw [e]
  simpa [knorm_smulK, Finset.prod_mul_distrib, mul_assoc, mul_left_comm B]
    using h (fun i => r • z i)

theorem pot_P (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0) (s θ) :
    qPot s t θ w v = fun y => P (K.log t) (qCross θ w v) ((s/t) • y) :=
  funext fun _ => by rw [pot_eq hw hv ht, P, charge, cross_mass hw hv]

theorem pot_jet (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0) (p : 1 ≤ n) (s θ x) :
    Jet (qPot s t θ w v) x n
      (|s/t|^n * sob (max n 4) w * sob (max n 4) v) := by
  rw [pot_P hw hv ht, cross_pair, mul_assoc]
  apply Jet.scale
  simpa only [sob_rot hw, sob_bra hv] using P_jet_all (rsoft hw (-θ)) (bra_soft hv θ) p (K.log t) ((s/t) • x)

theorem pot_tail (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0) (r : |s/t| ≤ 1)
    (k : ℕ) (p : 1 ≤ k) (θ j) :
    QFieldBound j k (|s/t|^k * sob (max (max j k) 4) w * sob (max (max j k) 4) v)
      (tailF k (qPot s t θ w v)) := by
  refine fieldBound_tail (pot_some hw hv ht s θ).choose_spec (fun n a b x =>
    (pot_jet hw hv ht (p.trans a) _ _ _).weak (.mul (.mul ?_
      (monoB hw (by omega))) (monoB hv (by omega))))
  exact .of_le (by positivity) (pow_le_pow_of_le_one (abs_nonneg _) r a)

/-! ### Reflection and centering -/

theorem even_der (h : HolAt V 0) (g : ∀ y, V (-y) = V y) (y) :
    difZ V 0 y = 0 := by
  have e : HasDifZ V 0 y (difZ V 0 (-y)) := by
    refine (h.hasDifZ (-y)).congr_line ?_
    exact Eventually.of_forall fun _ => by rw [zero_add, zero_add, smul_neg, g]
  have j : difZ V 0 (-y) = - difZ V 0 y := map_neg h.difZLinear y
  rw [j] at e
  exact neg_eq_self.mp e.difZ.symm

theorem even_tay (h : HolAt V 0) (g : ∀ y, V (-y) = V y) :
    qTaylor 2 V = fun _ => V 0 := by
  rw [tay_step, tay_one]
  funext; simp [term, iterZ_succ, even_der h g]

theorem cp_tail (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0)
    (e : QTwin w v) (s θ) :
    qCPot s t θ w v = tailF 2 (qPot s t θ w v) := by
  rw [tailF, even_tay (field_at (pot_some hw hv ht s θ).choose_spec _) (pot_twin hw hv e s t θ)]
  rfl

theorem cp_narrow (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0)
    (e : QTwin w v) (r : |s/t| ≤ 1) (θ j) :
    QFieldBound j 2 ((s/t) ^ 2 * sob (max j 4) w * sob (max j 4) v) (qCPot s t θ w v) := by
  rw [cp_tail hw hv ht e]
  simpa only [sq_abs, max_assoc, show max (2:ℕ) 4 = 4 by decide] using
    pot_tail hw hv ht r 2 (by decide) θ j

theorem center_narrow (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) (e : QTwin w v) (r : |s/t| ≤ 1)
    {d : List TrapD} (f : .angle ∉ d) (θ j) :
    sob j (qCenterβ d s t θ w v u) ≲ₖ
      (s/t) ^ 2 * sob (max j 4 + 2 * d.length) w * sob (max j 4 + 2 * d.length) v * sob (j + 2) u := by
  have ac (x y) : (s/t) ^ 2 * x * y * sob (j + 2) u = (s/t) ^ 2 * sob (j + 2) u * x * y := by ac_rfl
  have m : Good (s, t, θ) := ⟨hs, ht⟩
  rw [ac]
  refine pumping True θ (F := fun d w v => sob j (C d (s, t, θ) w v u))
    hw hv (fun _ => e) f ?_ ?_ ?_
  · intro w v a b h
    have l := (pot_some a b ht s θ).choose_spec
    change sob _ (qCenterβ [] s t θ w v u) ≲ₖ _
    rw [←ac, center_nil a b hu ht]
    exact act_cost (V := qCPot s t θ w v) (l.sub (.const _)) hu (cp_narrow a b ht (h trivial) r θ j) θ
  · intro w v a b d g M h k
    rw [c_t a b hu m g]
    exact addB (c_soft (pump_s a _) b hu m _) (c_soft a (pump_s b _) hu m _) h k
  · intro w v a b d g
    rw [c_s a b hu m g, sob_neg]

/-! ### Reference log and coarse potentials -/

theorem pin_eq (r x) : qPin r x = growth ((r * knorm x) ^ 2) / 2 := by
  rw [qPin, regLog, ←knorm_sq, knorm_smulK, mul_pow, sq_abs, ←mul_pow, one_pow, growth]

theorem pin_nonneg (r x) : 0 ≤ qPin r x := by
  rw [pin_eq]
  exact div_nonneg (growth_nonneg (sq_nonneg _)) zero_le_two

theorem pin_upper (r x) : qPin r x ≤ (r * knorm x) ^ 2 := by
  rw [pin_eq]
  exact (half_le_self (growth_nonneg (sq_nonneg _))).trans (growth_upper (sq_nonneg _))

theorem pin_lower (h : |r| ≤ 1) (x) : r ^ 2 * qPin 1 x ≤ qPin r x := by
  rw [pin_eq, pin_eq, one_mul, mul_pow r, mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (growth_shrink (sq_nonneg _) (sq_nonneg _) (by rw [←sq_abs]; exact pow_le_one₀ (abs_nonneg _) h))
    zero_le_two

theorem pin_ref (x) : qPin 1 x = regLog 1 x := by rw [qPin, one_smul]

theorem pin_linear (x) : qPin 1 x ≲ₖ 1 + knorm x := by
  simpa [pin_ref, ref_zero] using reg_one_mod x 0

theorem pin_floor (r x) :
    (r * knorm x) ^ 2/(1 + (r * knorm x) ^ 2) ≤ 2 * qPin r x := by
  rw [pin_eq, mul_div_cancel₀ _ (by norm_num)]
  exact growth_lower (sq_nonneg _)

theorem growth_compare {a b : K} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    |growth (b * a) - growth a| ≤ |K.log b| := by
  rw [abs_of_nonneg (sub_nonneg.mpr (growth_mono ha (le_mul_of_one_le_left ha hb)))]
  refine le_trans ?_ (le_abs_self _)
  have p := zero_lt_one.trans_le hb
  rw [sub_le_iff_le_add, growth, growth, ←K.log_mul p.ne' (by positivity)]
  exact K.log_le_log (by positivity) (by rw [mul_add, mul_one]; gcongr)

theorem growth_compare' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) :
    |growth (b * a) - growth a| ≤ |K.log b| := by
  rcases le_total 1 b with h|h
  · exact growth_compare ha h
  · rw [abs_sub_comm]
    simpa only [inv_mul_cancel_left₀ hb.ne', K.log_inv, abs_neg] using
      growth_compare (mul_nonneg hb.le ha) ((one_le_inv₀ hb).mpr h)

theorem pin_compare (hr : r ≠ 0) (x) :
    qPin r x - qPin 1 x ≲ₖ K.log r := by
  have h := growth_compare' (sq_nonneg (knorm x)) (sq_pos_of_ne_zero hr)
  rw [K.log_pow] at h
  norm_num at h
  rw [pin_eq, pin_eq, one_mul, mul_pow r, ←sub_div]
  kgrow [h]

theorem charge_bound (hu : SoftZ u) (hv : SoftZ v) (j k) :
    (charge (u * v)).abs ≲ₖ sob j u * sob k v :=
  ((cap_low (S := univ) hu j).mul (cap_low hv k)).integral
    (u := u * v) (hu.mul hv).integrableZ (fun _ _ => trivial)
    (fun y => by rw [Pi.mul_apply, KC.abs_mul])

theorem kip_bound (hu : SoftZ u) (hv : SoftZ v) (j k) :
    (kip2 v u).abs ≲ₖ sob j u * sob k v := by
  rw [←cross_mass hu hv 0, cross_pair, ←sob_bra hv 0, ←sob_rot hu j (-0)]
  exact charge_bound (rsoft hu _) (bra_soft hv _) j k

theorem P_ref (hu : SoftZ u) (hv : SoftZ v) (h : 2 ≤ max j k) (c r x) :
    (P c (u * v) (r • x) - (c + qPin r x) • charge (u * v)).abs ≲ₖ sob j u * sob k v := by
  rw [P, add_smul, add_comm (c • _) (qPin _ _ • _), add_sub_add_right_eq_sub,
    sub_eq_add_neg, ←neg_smul]
  exact P_point hu hv h _

abbrev logs (r c : K) := 1 + |K.log r| + |c|

theorem logs_one (r c) : 1 ≲ₖ logs r c := by kgrow []

theorem pin_growth (hr : r ≠ 0) (c x) :
    c + qPin r x ≲ₖ logs r c * (1 + knorm x) := by
  have e := pin_compare hr x
  rw [←sub_add_cancel (qPin r x) (qPin 1 x)]
  kgrow [e, pin_linear x, knorm_nonneg x]

theorem P_growth (hu : SoftZ u) (hv : SoftZ v) (h : 2 ≤ max j k)
    (hr : r ≠ 0) (c x) :
    (P c (u * v) (r • x)).abs ≲ₖ logs r c * sob j u * sob k v * (1 + knorm x) := by
  rw [←sub_add_cancel (P ..) ((c + qPin r x) • charge (u * v))]
  refine abs_add_cost ((P_ref hu hv h c r x).trans ?_) ?_
  · kgrow [knorm_nonneg x]
  · rw [abs_smulK]
    refine ((pin_growth hr c x).abs.mul (charge_bound hu hv j k)).trans ?_
    kgrow []

theorem pot_ref_pin (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0) (h : 2 ≤ max j k)
    (s θ x) :
    (qPot s t θ w v x - (K.log t + qPin (s/t) x) • kip2 v w).abs ≲ₖ sob j w * sob k v := by
  rw [pot_P hw hv ht, ←cross_mass hw hv θ, cross_pair, ←sob_rot hw j (-θ), ←sob_bra hv θ]
  exact P_ref (rsoft hw _) (bra_soft hv _) h ..

abbrev rate (r : K) := 1 + |r|

theorem rate_one (r : K) : 1 ≤ rate r := le_add_of_nonneg_right (abs_nonneg _)

theorem rate_cost (r : K) (j : ℕ) : 1 ≲ₖ rate r ^ j :=
  KBound.of_le zero_le_one (one_le_pow₀ (rate_one _))

theorem rate_down (r : K) (e : n ≤ j) : |r|^n ≲ₖ rate r ^ j :=
  ((join_right zero_le_one (abs_nonneg r)).pow _).trans (pow_down (rate_one r) e)

theorem logs_div (hs : s ≠ 0) (ht : t ≠ 0) :
    logs (s/t) (K.log t) ≲ₖ logs s (K.log t) := by
  unfold logs
  rw [K.log_div hs ht]; kgrow []

theorem pot_pos_jet (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0)
    (p : 1 ≤ n) (e : n ≤ j) (s θ x) :
    Jet (qPot s t θ w v) x n
      (rate (s/t) ^ j * sob (max j 4) w * sob (max j 4) v) :=
  (pot_jet hw hv ht p s θ x).weak (.mul (.mul (rate_down _ e)
    (monoB hw (by omega))) (monoB hv (by omega)))

theorem field_coarse (hw : SoftZ w) (hv : SoftZ v) (hs : s ≠ 0) (ht : t ≠ 0) (θ j) :
    QFieldBound j 1
      (rate (s/t) ^ j * logs s (K.log t) * sob (max j 4) w * sob (max j 4) v)
      (qPot s t θ w v) := by
  intro n e x
  cases n with
  | zero =>
    apply jet_zero.mpr
    rw [pot_P hw hv ht, cross_pair, pow_one,
      ←sob_rot hw _ (-θ), ←sob_bra hv θ]
    refine (P_growth (rsoft hw _) (bra_soft hv _) ?_ (div_ne_zero hs ht) _ _).trans
      (.mul (.mul (.mul ?_ .rfl) .rfl) .rfl)
    · omega
    · exact (logs_div hs ht).trans (by kgrow [rate_cost (s/t) j])
  | succ n =>
    exact (pot_pos_jet hw hv ht (by omega) e s θ x).weak (by kgrow [knorm_nonneg x])

theorem Jet.minus_charge (h : Jet V x n B) (k : Jet v x n r)
    (a : HolAt V x) (b : HolAt v x) {m : KC} (g : m.abs * r ≲ₖ B)
    (p : 1 ≤ n) (c : KC) :
    Jet (fun y => V y - m * (c + v y)) x n B := by
  intro z
  let L := LinearMap.mul K KC m
  have d := (HolAt.const c).add b
  change (iterZ n (fun y => V y - L (c + v y)) x z).abs ≲ₖ _
  rw [a.iterZ_sub (d.linear L), d.iterZ_linear L, iter_const_add b p]
  change (_ - m * _).abs ≲ₖ _
  kgrow [h z, k z, g]

abbrev refSize (r M : K) := 1 + |K.log r| + M ^ 2

theorem ref_gap (hu : SoftZ u) (e : kip2 u u = 1) (hr : r ≠ 0) (j θ x) :
    (qPin r x - qPot 1 1 θ u u x : KC).abs ≲ₖ refSize r (sob (max j 4) u) := by
  have h := pot_ref_pin hu hu one_ne_zero
    (show 2 ≤ max (max j 4) (max j 4) by omega) 1 θ x
  rw [e, K.log_one, zero_add, div_one, KC.smul_def, mul_one] at h
  rw [←sub_sub_sub_cancel_right (qPin r x : KC) _ (qPin 1 x : KC), ← KC.ofK_sub]
  kgrow [h, pin_compare hr x]

theorem unit_jet (hu : SoftZ u) (p : 1 ≤ n) (e : n ≤ j) (θ x) :
    Jet (qPot 1 1 θ u u) x n (sob (max j 4) u ^ 2) := by
  have h := pot_jet hu hu one_ne_zero p 1 θ x
  rw [div_one, abs_one, one_pow, one_mul, ←sq] at h
  exact h.weak ((monoB hu (by omega)).pow 2)

theorem coarse_ref (hw : SoftZ w) (hv : SoftZ v) (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : SoftZ u) (e : kip2 u u = 1) (θ j) :
    QFieldBound j 0
      (rate (s/t) ^ j * refSize (s/t) (sob (max j 4) u) * sob (max j 4) w * sob (max j 4) v)
      (fun y => qPot s t θ w v y - kip2 v w * (K.log t + qPot 1 1 θ u u y : KC)) := by
  intro n hn x
  rw [pow_zero, mul_one]
  have a := kip_bound hw hv (max j 4) (max j 4)
  have b := rate_cost (s/t) j
  cases n with
  | zero =>
    apply jet_zero.mpr
    rw [← sub_add_sub_cancel (qPot ..) ((K.log t + qPin (s/t) x) • kip2 v w)]
    refine abs_add_cost ((pot_ref_pin hw hv ht
      (show 2 ≤ max (max j 4) (max j 4) by omega) s θ x).trans (by kgrow [b])) ?_
    rw [KC.smul_def, KC.ofK_add, mul_comm, ←mul_sub, add_sub_add_left_eq_sub, KC.abs_mul]
    exact (a.mul (ref_gap hu e (div_ne_zero hs ht) j θ x)).trans (by kgrow [b])
  | succ n =>
    have p : 1 ≤ n + 1 := by omega
    refine Jet.minus_charge ((pot_pos_jet hw hv ht p hn s θ x).weak ?_)
      (unit_jet hu p hn θ x)
      (field_at (pot_some hw hv ht s θ).choose_spec x)
      (field_at (pot_some hu hu one_ne_zero 1 θ).choose_spec x)
      ?_ p _
    · kgrow []
    · kgrow [a, b]

/-! ### Upper bounds matching pin -/

theorem pin_split (r x) :
    1 ≲ₖ qPin r x ∨ (r * knorm x) ^ 2 ≲ₖ qPin r x := by
  kgrow [pin_floor r x]

theorem cp_far (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0) (θ)
    (g : 1 ≲ₖ qPin (s/t) x) :
    (qCPot s t θ w v x).abs ≲ₖ qPin (s/t) x * sob 4 w * sob 4 v := by
  have h := pot_ref_pin hw hv ht (show 2 ≤ max 4 4 by decide) s θ
  have k := h 0
  rw [qPin, smul_zero, ref_zero, add_zero] at k
  let c := (K.log t + qPin (s/t) x) • kip2 v w
  rw [qCPot, ← sub_add_sub_cancel _ c, ←sub_add_sub_cancel c (K.log t • kip2 v w)]
  refine abs_add_cost ((h x).trans (by kgrow [g])) (abs_add_cost ?_ ?_)
  · unfold c
    rw [add_smul, add_sub_cancel_left, abs_smulK, mul_assoc]
    exact (ksame_abs _).bound.mul (kip_bound hw hv 4 4)
  · rw [←neg_sub, KC.abs_neg]; exact k.trans (by kgrow [g])

theorem cp_upper (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0)
    (e : QTwin w v) (s θ x) :
    (qCPot s t θ w v x).abs ≲ₖ qPin (s/t) x * sob 4 w * sob 4 v := by
  rcases pin_split (s/t) x with g|g
  · exact cp_far hw hv ht θ g
  rw [cp_tail hw hv ht e]
  refine (tail_value (pot_some hw hv ht s θ).choose_spec
    (pot_jet hw hv ht (show 1 ≤ 2 by decide) s θ) x).trans ?_
  rw [show max (2:ℕ) 4 = 4 by decide]
  kgrow [g]

theorem jet_dif (h : Jet V x 1 B) (y) :
    (difZ V x y).abs ≲ₖ B * knorm y :=
  jet_zero.mp (jet_succ.mp h y)

theorem cp_dif_upper (hw : SoftZ w) (hv : SoftZ v) (ht : t ≠ 0)
    (e : QTwin w v) (s θ x y) :
    (difZ (qCPot s t θ w v) x y).abs ≲ₖ
    |s/t| * K.sqrt (qPin (s/t) x) * sob 4 w * sob 4 v * knorm y := by
  have l := (pot_some hw hv ht s θ).choose_spec
  have p := pin_nonneg (s/t) x
  rcases pin_split (s/t) x with g|g
  · have d : difZ (qCPot s t θ w v) x y = difZ (qPot s t θ w v) x y :=
      (((field_at l x).hasDifZ y).sub (.const _)).difZ.trans (sub_zero _)
    rw [d]
    refine (jet_dif (pot_jet hw hv ht le_rfl s θ x) y).trans ?_
    rw [show max (1:ℕ) 4 = 4 by decide]
    kgrow [g, p]
  · rw [cp_tail hw hv ht e]
    refine (jet_dif (tail_jet l (pot_jet hw hv ht (by decide) s θ) x) y).trans ?_
    norm_num
    kgrow [g, p]

/-! ### Closing the quadrature menu -/

theorem log_hazy (a : s ≐ₖ[haze] 1) : K.log s ≲ₖ[haze] 1 := by
  have h := abs_pos.mpr (haze_ne a)
  have f := Polar.log_le h
  have g := Polar.log_le (inv_pos.mpr h)
  rw [K.log_abs] at f
  rw [K.log_inv, K.log_abs] at g
  kgrow [a, f, g]

theorem field_low (a : s ≐ₖ[haze] 1) (b : t ≐ₖ[haze] 1) (θ)
    (hw : LowTame w) (hv : LowTame v) (hu : LowTame u) :
    LowTame (logTrap s t θ w v u) := by
  rw [logTrap_qAct, tame]
  rw [tame] at hw hv hu
  have l := (pot_some hw.1 hv.1 (haze_ne b) s θ).choose_spec
  refine ⟨act_s l hu.1 _, fun j => ?_⟩
  refine ((act_cost l hu.1 (field_coarse hw.1 hv.1 (haze_ne a) (haze_ne b) θ j) θ).mono
    (by kgrow [])).trans ?_
  have c : rate (s/t) ≲ₖ[haze] 1 := by kgrow [a, b]
  have d : logs s (K.log t) ≲ₖ[haze] 1 := by kgrow [log_hazy a, log_hazy b]
  simpa only [one_pow, mul_one] using
    ((((c.pow j).mul d).mul (hw.2 (max j 4))).mul (hv.2 (max j 4))).mul (hu.2 (j + 1))

/-! ### Radial lower bound by the Green identity

If p is radial, then along an axis the derivative of r∂ᵣp
is rΔp. Thus for the real part of the potential of a radial
nonnegative density, this flux is nonnegative nondecreasing.
If the density is bounded below near the origin, the flux
dominates that of the reference log. -/

namespace Pin
open scoped ZoomCalc.ZMove

def Invariant (V : Test KC) :=
  ∀ {e}, KOrth e → ∀ y, V (e y) = V y

@[expose] def J (y : Y) := (-y 1) • yAxis 0 + y 0 • yAxis 1

theorem J_zero (y) : J y 0 = -y 1 := by simp [J, yAxis]

theorem J_one (y) : J y 1 = y 0 := by simp [J, yAxis]

theorem orth {c s : K} (h : c ^ 2 + s ^ 2 = 1) :
    KOrth (fun y => c • y + s • J y) := by
  intro x y
  simp only [pairZ_y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, J_zero, J_one]
  linear_combination (x 0 * y 0 + x 1 * y 1) * h

abbrev ax (r : K) := r • yAxis 0

theorem axis (h : Invariant V) (y : Y) :
    V (ax (knorm y)) = V y := by
  by_cases e : y = 0
  · simp [e, ax]
  have n : knorm y ≠ 0 := by simpa
  have g : (y 0 / knorm y) ^ 2 + (y 1 / knorm y) ^ 2 = 1 := by
    rw [div_pow, div_pow, ←add_div, div_eq_one_iff_eq (pow_ne_zero _ n), knorm_sq, pairZ_y, sq, sq]
  rw [←h (orth g) (ax _)]
  congr 1
  ext i; fin_cases i <;> simp [ax, yAxis, J_zero, J_one, n]

theorem angular (h : Invariant V) (l : ∀ x, HolAt V x) (y : Y) :
    (-y 1) • diff (yAxis 0) V y + y 0 • diff (yAxis 1) V y = 0 := by
  have id := HasDifZ.id (x := (0:K)) (v := 1)
  let f t := K.cos t • y + K.sin t • J y
  have d : HasDifZ f 0 1 (J y) := by
    simpa using (id.cos.smul (.const y)).add (id.sin.smul (.const (J y)))
  have a := d.comp (l _)
  have e (t) : V (f t) = V y := h (orth (by rw [add_comm, K.sin_sq_add_cos_sq])) y
  simp only [e, show f 0 = y by simp [f]] at a
  have zero : (l y).difZLinear (J y) = 0 := a.uniq (.const _)
  rw [J, map_add, map_smul, map_smul] at zero
  exact zero

abbrev axisSlope (V : Test KC) (r) := diff (yAxis 0) V (ax r)

abbrev partial2 (V : Test KC) (i) := diff (yAxis i) (diff (yAxis i) V)

theorem axis_curvature (h : Invariant V) (l : QField p V) (r) :
    axisSlope V r = r • partial2 V 1 (ax r) := by
  have d i := (field_at (field_dif l (yAxis i)) (ax r)).hasDifZ (yAxis 1)
  have c i : HasDifZ (fun y : Y => y i) (ax r) (yAxis 1) (yAxis 1 i) :=
    (HasDifZ.id (x := ax r) (v := yAxis 1)).linear (LinearMap.proj i)
  have t := ((c 1).neg.smul (d 0)).add ((c 0).smul (d 1))
  simp only [angular h (field_at l)] at t
  have e := t.uniq (.const _)
  simp [ax, yAxis] at e
  exact neg_add_eq_zero.mp e

theorem axis_flux (h : Invariant V) (l : QField p V) (r) :
    HasDifZ (fun x => x • axisSlope V x) r 1
      (r • ∑ i, partial2 V i (ax r)) := by
  refine (HasDifZ.id.smul ((segment_dif (yAxis 0) r).comp
    (field_at (field_dif l (yAxis 0)) _))).congr_value ?_
  rw [Fin.sum_univ_two, smul_add, ←axis_curvature h l, add_comm, one_smul]
  rfl

variable {F G f g : K → K} {a b : K}

structure Curve (F f : K → K) : Prop where
  lift : Lifts F
  dif (x : K) : HasDifZ F x 1 (f x)

theorem Curve.mono (h : Curve F f) (e : a ≤ b) (p : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    0 ≤ F b - F a := by
  rcases e.eq_or_lt with e|e
  · rw [e, sub_self]
  · obtain ⟨x, hx, t⟩ := mean_valueZ e (h.lift.restrict _) (fun x _ => h.dif x)
    rw [t]; exact mul_nonneg (p x hx) (sub_nonneg.mpr e.le)

theorem Curve.compare (h : Curve F f) (k : Curve G g)
    (e : a ≤ b) (p : ∀ x ∈ Ioo a b, 0 ≤ f x)
    (q : ∀ x ∈ Ioo a b, 0 ≤ g x) (d : ∀ x ∈ Ioo a b, f x ≲ₖ g x) :
    F b - F a ≲ₖ G b - G a := by
  refine to_standard (h.mono e p) (k.mono e q) (fun c hc hl => ?_)
  have l : Curve (fun x => c * G x - F x) (fun x => c * g x - f x) :=
    ⟨((LiftsOn.const c).mul k.lift).sub h.lift, fun x => by
      simpa using ((HasDifZ.const c).mul (k.dif x)).sub (h.dif x)⟩
  have z := l.mono e (fun x hx => sub_nonneg.mpr (to_exact (q x hx) (d x hx) hc hl))
  rw [sub_sub_sub_comm, ←mul_sub] at z
  exact sub_nonneg.mp z

/-- A flux with derivative dominating x at infinitesimal x,
and everywhere nonnegative (on the positive half line). -/
theorem flux (l : Curve G g) (z : G 0 = 0)
    (p : ∀ x, 0 < x → 0 ≤ g x)
    (d : ∀ x, 0 < x → x ≺ₖ 1 → x ≲ₖ g x) (hr : 0 < r) :
    0 ≤ G r ∧ r ^ 2/(1 + r ^ 2) ≲ₖ G r := by
  have mono (a b) (ha : 0 ≤ a) (h : a ≤ b) : G a ≤ G b :=
    sub_nonneg.mp (l.mono h (fun x hx => p x (ha.trans_lt hx.1)))
  have pos (x) (hx : 0 ≤ x) : 0 ≤ G x := z ▸ mono 0 x le_rfl hx
  have near (x) (hx : 0 < x) (hn : x ≺ₖ 1) : x ^ 2 ≲ₖ G x := by
    have c : Curve (fun x => x ^ 2) (fun x => 2 * x) :=
      ⟨by zmove, fun x => by simpa using (HasDifZ.id (x := x) (v := 1)).pow 2⟩
    simpa [z] using c.compare l hx.le (fun y hy => mul_nonneg zero_le_two hy.1.le)
      (fun y hy => p y hy.1)
      (fun y hy => by kgrow [d y hy.1 (by kgrow [hy.1, hy.2, hn])])
  refine ⟨pos r hr.le, to_standard (by positivity) (pos r hr.le) (fun c hc hl => ?_)⟩
  obtain ⟨x, hx, hn, hm, hb⟩ : ∃ x : K, 0 < x ∧ x ≺ₖ 1 ∧ x ≤ r ∧
      r ^ 2/(1 + r ^ 2) ≲ₖ x ^ 2 * K.sqrt c :=
    ⟨r/(1 + r)/K.sqrt (K.sqrt c), by kgrow [hr, hc, hl]⟩
  have a := (near x hx hn).trans (.of_le (pos x hx.le) (mono _ _ hx.le hm))
  kgrow [a, hb, pos r hr.le, hc, hl]

theorem log_curve :
    Curve (fun r => growth (r ^ 2)/2) (fun r => r/(1 + r ^ 2)) where
  lift := by unfold growth; zmove; intro _ _; positivity
  dif x := by
    have h := HasDifZ.id (x := x) (v := 1)
    refine ((((HasDifZ.const (1:K)).add (h.pow 2)).log (by positivity)).div
      (.const 2) (by norm_num)).congr_value ?_
    ring

theorem odelog (l : Curve F f) (k : Curve (fun x => x * f x) g)
    (p : ∀ x, 0 < x → 0 ≤ g x) (d : ∀ x, 0 < x → x ≺ₖ 1 → x ≲ₖ g x)
    (hr : 0 ≤ r) :
    0 ≤ F r - F 0 ∧ growth (r ^ 2)/2 ≲ₖ F r - F 0 := by
  have h x (hx : x ∈ Ioo 0 r) := flux k (zero_mul _) p d hx.1
  have q x hx := nonneg_of_mul_nonneg_right (h x hx).1 hx.1
  refine ⟨l.mono hr q, ?_⟩
  simpa [growth] using log_curve.compare l hr
    (fun x hx => div_nonneg hx.1.le (by positivity)) q
    (fun x hx => by kgrow [(h x hx).2, hx.1])

abbrev lap (V : Test KC) (x : Y) : K := (∑ i, partial2 V i x).re

theorem radial (h : Invariant V) (l : QField p V)
    (pos : ∀ x, 0 ≤ lap V x)
    (low : ∀ r, r ≺ₖ 1 → 1 ≲ₖ lap V (ax r)) (x) :
    0 ≤ (V x - V 0).re ∧ regLog 1 x ≲ₖ (V x - V 0).re := by
  have f : Curve (fun r => (V (ax r)).re) (fun r => (axisSlope V r).re) :=
    ⟨(l.lifts.comp (by unfold ax; zmove) (mapsTo_univ ..)).linear KC.reₗ,
      fun r => ((segment_dif _ r).comp (field_at l _)).linear KC.reₗ⟩
  have d := (field_dif l (yAxis 0)).lifts
  have k : Curve (fun r => r * (axisSlope V r).re) (fun r => r * lap V (ax r)) :=
    ⟨.mul .id ((d.comp (by unfold ax; zmove) (mapsTo_univ ..)).linear KC.reₗ),
      fun r => by simpa only [KC.reₗ_apply, KC.smul_re] using (axis_flux h l r).linear KC.reₗ⟩
  have z : ax 0 = 0 := zero_smul ..
  rw [←pin_ref, pin_eq, one_mul, KC.sub_re, ←axis h x]
  simpa only [z] using odelog f k (fun r hr => mul_nonneg hr.le (pos _))
    (fun r _ hn => by kgrow [low r hn])
    (knorm_nonneg x)

theorem near_state (hu : SoftZ u) (a : sob 4 u ≲ₖ 1) (b : 1 ≲ₖ (u 0).abs)
    (hr : r ≺ₖ 1) :
    1 ≲ₖ (u (ax r)).abs := by
  have g : (u (ax r) - u 0).abs ≲ₖ knorm (ax r) * sob 4 u := by
    rw [←sub_zero (u _ - _)]
    refine line_bound hu.lifts hu.holAt _ _ (fun t _ => ?_)
    rw [sub_zero]
    exact (absB (softDiff hu (ax r)) _).trans
      ((dirB hu 2 _).trans (.mul .rfl (monoB hu (by decide))))
  rw [ax, knorm_smulK, axis_one, mul_one] at g
  unfold ax
  kgrow [a, b, g, hr]

theorem potential_field (hu : SoftZ u) :
    ∃ p, QField p (logPotential u) :=
  let ⟨_, h⟩ := hu
  ⟨_, lifts_logPotential h.softZ.integrableZ, hol_logPotential h⟩

theorem cp_lower {θ : K} (hw : SoftZ w) (ht : t ≠ 0)
    (e : ∀ y z, knorm y = knorm z → qCross θ w w y = qCross θ w w z)
    (a : sob 4 w ≲ₖ 1) (b : 1 ≲ₖ (qRot (-θ) w 0).abs) (s x) :
    0 ≤ (qCPot s t θ w w x).re ∧ qPin (s/t) x ≲ₖ (qCPot s t θ w w x).re := by
  rw [qCPot, pot_eq hw hw ht, pot_eq hw hw ht, smul_zero, add_sub_add_right_eq_sub, qPin]
  have c := cross_s hw hw θ
  have d (y) : lap (logPotential (qCross θ w w)) y =
      (2 * K.pi) * (qRot (-θ) w y).abs ^ 2 := by
    have l := congrArg KC.re (lap_logPotential c y)
    rw [KC.smul_re] at l
    refine l.trans (congrArg ((2 * K.pi) * ·) ?_)
    rw [qCross, mul_comm, KC.mul_conj, KC.ofK_re, KC.sq_abs]
  refine radial ?_ (potential_field c).choose_spec ?_ ?_ _
  · intro g hg y
    rw [←potential_orth c.integrableZ hg]
    rw [show (fun y => qCross θ w w (g y)) = qCross θ w w from
      funext fun y => e _ _ (hg.knorm y)]
  · intro y; rw [d]; kgrow []
  · intro r hr
    rw [d]
    kgrow [near_state (rsoft hw _) ((sob_rot hw 4 (-θ)).symm ▸ a) b hr]

end Pin

end

open Qd
open scoped FastAdd

theorem providesQuad [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]
  [TransferTheory] [FilterTheory] : QuadTheory :=
  toQuad field_low

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Qd.providesQuad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd
