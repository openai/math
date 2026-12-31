module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapSob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Polar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Oscillator weights

Sobolev toolkit for the traps: spectral theory, price, symmetries and ladders.
In particular we have order-by-order estimates via `stepB` (one lifting
step: control by annihilations), `physB` (control by positions and
physical derivatives), and `number_step` (two steps via number).

We also include some tools to be used internally in the force estimates,
including transferring budget bounds on integrands to the integrals and
a radial cap trick for singular-kernel estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Wt

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section
open scoped ZoomCalc.KGrow ZoomCalc.ZMove ZoomCalc.ZMove.Side
open Ultra Matrix
open scoped FastAdd

-- All lemmas here are internal; group related hypotheses,
-- carrying the group of instances through longer calculations.

set_option linter.unusedSectionVars false

variable [Zoom]
variable {u v : Y → KC} {p : ℝ} {j k : ℕ}

/-! ### Weight calculus -/

@[expose] def D (m : Y) := 1 + kDeg m

@[expose] def W (j : ℕ) (m : Y) := (D m).sqrt ^ j

theorem weight_lift (j : ℕ) :
    LiftsOn (fun m => (W j m : KC)) gridZ.set := by
  unfold W D
  zmove [lifts_kDeg (ι := Fin 2)]
  zside

theorem d_one {m} (hm : ModeIndex m) : 1 ≤ D m := le_add_of_nonneg_right hm.deg_nonneg

theorem wn (j m) : 0 ≤ W j m := pow_nonneg (K.sqrt_nonneg _) _

theorem wsq (j) {m} (hm : ModeIndex m) : W j m ^ 2 = D m ^ j := by
  rw [W, pow_right_comm, K.sq_sqrt (zero_le_one.trans (d_one hm))]

theorem op_add (j) (u v : Y → KC) : sobOp j (u + v) = sobOp j u + sobOp j v := by
  rw [sobOp, kSymbolOp, kCoeff_add, mul_add, kSynth_add]; rfl

theorem sob_scale (j) (c : KC) (u : Y → KC) :
    sob j (c • u) = c.abs * sob j u := by
  rw [sob, sobOp, kSymbolOp, kCoeff_smul, mul_smul_comm, kSynth_smul, knorm2_smul]
  rfl

theorem sob_scaleK (j) (c : K) (u : Y → KC) :
    sob j (c • u) = |c| * sob j u := by
  rw [show c • u = (c:KC) • u from funext fun _ => KC.smul_def .., sob_scale, KC.abs_ofK]

theorem sob_zero_state (j) : sob j 0 = 0 := by
  simpa using sob_scaleK j 0 0

variable [ModeTheory]

theorem soft (hu : SoftZ u) (j) : SoftZ (sobOp j u) :=
  softZ_kSymbolOp unitary_one (weight_lift j) hu

theorem band (hu : Band p u) (hp : 0 ≤ p) (j) : Band p (sobOp j u) :=
  band_kSymbolOp unitary_one (weight_lift j) hp hu

theorem coeff (hu : SoftZ u) (j m) : kCoeff 1 (sobOp j u) m = W j m • kCoeff 1 u m := by
  rw [KC.smul_def]
  exact kCoeff_kSymbolOp unitary_one (weight_lift j) hu m

theorem adjoint (hu : SoftZ u) (hv : SoftZ v) (j) :
    kip2 u (sobOp j v) = kip2 (sobOp j u) v := by
  simpa using! kip2_kSymbolOp unitary_one (weight_lift j) hu hv

theorem op_zero (hu : SoftZ u) : sobOp 0 u = u :=
  kCoeff_ext unitary_one (soft hu _) hu fun m _ => by rw [coeff hu, W, pow_zero, one_smul]

theorem op_op (hu : SoftZ u) (j k) : sobOp j (sobOp k u) = sobOp (j + k) u :=
  kCoeff_ext unitary_one (soft (soft hu _) _) (soft hu _) fun m _ => by
    rw [coeff (soft hu _), coeff hu, coeff hu, smul_smul, W, W, W, pow_add]

theorem zero_order (hu : SoftZ u) : sob 0 u = knorm2 u := by rw [sob, op_zero hu]

variable [RotateTheory]

theorem coeff_frame {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (hu : SoftZ u) (j m) :
    kCoeff U (sobOp j u) m = W j m • kCoeff U u m := by
  rw [KC.smul_def]
  exact kCoeff_kSymbolOp_degree hU unitary_one
    (S := fun t => ((K.sqrt (1 + t) ^ j : K):KC)) (weight_lift j) hu m

theorem abs_smulK (c : K) (z : KC) : (c • z).abs = |c| * z.abs := by
  rw [KC.smul_def, KC.abs_mul, KC.abs_ofK]

theorem cabs (hu : SoftZ u) (j m) :
    (kCoeff 1 (sobOp j u) m).abs = W j m * (kCoeff 1 u m).abs := by
  rw [coeff hu, abs_smulK, abs_of_nonneg (wn ..)]

variable [IntegrationTheory] [GenericTheory] [KIPTheory]

theorem sq_formula {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (hu : SoftZ u) (j) :
    sob j u ^ 2 = ∫ᶻ m, D m ^ j * (kCoeff U u m).abs ^ 2 ∂gridZ := by
  rw [sob, knorm2_parseval hU (soft hu j)]
  apply integralZ_congr'
  intro m _
  rw [coeff_frame hU hu, abs_smulK, mul_pow, sq_abs]
  by_cases hm : ModeIndex m
  · rw [wsq j hm]
  · simp [kCoeff_of_not U hm]

theorem add_le (hu : SoftZ u) (hv : SoftZ v) (j) :
    sob j (u + v) ≤ sob j u + sob j v := by
  rw [sob, op_add]
  exact (soft hu j).integrableZ.knorm2_add_le (soft hv j).integrableZ

theorem dom (hu : SoftZ u) (hv : SoftZ v)
    (h : ∀ m, ModeIndex m → (kCoeff 1 u m).abs ≤ (kCoeff 1 v m).abs) :
    knorm2 u ≤ knorm2 v :=
  knorm2_le_of_kCoeff unitary_one hu hv h

theorem domR (hu : SoftZ u) (hv : SoftZ v) {c : K} (hc : 0 ≤ c)
    (h : ∀ m, ModeIndex m → (kCoeff 1 u m).abs ≤ c * (kCoeff 1 v m).abs) :
    knorm2 u ≤ c * knorm2 v := by
  rw [←abs_of_nonneg hc, ← knorm2_smulK]
  exact dom hu (hv.const_smul c) fun m hm => by
    rw [kCoeff_real, Pi.smul_apply, abs_smulK, abs_of_nonneg hc]
    exact h m hm

theorem mono (hu : SoftZ u) (h : j ≤ k) :
    sob j u ≤ sob k u :=
  dom (soft hu j) (soft hu k) fun m hm => by
    rw [cabs hu, cabs hu]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (K.sqrt_one.ge.trans (K.sqrt_mono (d_one hm))) h) (KC.abs_nonneg _)

theorem low (hu : SoftZ u) (j) : knorm2 u ≤ sob j u :=
  (zero_order hu).ge.trans (mono hu (Nat.zero_le _))

theorem eq_zero (hu : SoftZ u) (j) : sob j u = 0 ↔ u = 0 :=
  ⟨fun h => hu.integrableZ.knorm2_eq_zero.mp
    (((low hu j).trans h.le).antisymm (knorm2_nonneg _)),
    fun h => h.symm ▸ sob_zero_state j⟩

theorem proj (hu : SoftZ u) (j r) :
    sob j (kProj r u) ≤ sob j u :=
  dom (soft (softZ_kProj r hu) j) (soft hu j) fun m _ => by
    rw [cabs hu, cabs (softZ_kProj r hu), kCoeff_kProj unitary_one r hu]
    apply mul_le_mul_of_nonneg_left _ (wn ..)
    split
    · exact le_rfl
    · exact KC.abs_zero.le.trans (KC.abs_nonneg _)

theorem wadd (j k m) : W (j + k) m = W k m * W j m :=
  (pow_add ..).trans (mul_comm ..)

theorem weight_mono {x y : K} (h : x ≤ y) (k : ℕ) :
    K.sqrt (1 + x) ^ k ≤ K.sqrt (1 + y) ^ k :=
  pow_le_pow_left₀ (K.sqrt_nonneg _) (K.sqrt_mono (add_le_add le_rfl h)) _

theorem proj_pow (hu : SoftZ u) (j k r) :
    sob (j + k) (kProj r u) ≤ K.sqrt (1 + r) ^ k * sob j u := by
  have hc := pow_nonneg (K.sqrt_nonneg (1 + r)) k
  refine domR (soft (softZ_kProj r hu) _) (soft hu _) hc fun m _ => ?_
  rw [cabs (softZ_kProj r hu), cabs hu, wadd, kCoeff_kProj unitary_one r hu]
  have hs := mul_nonneg (wn j m) (KC.abs_nonneg (kCoeff 1 u m))
  split
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_mono (by assumption) k) hs
  · rw [KC.abs_zero, mul_zero]
    exact mul_nonneg hc hs

theorem tail (hu : SoftZ u) (j k r) :
    K.sqrt (1 + r) ^ k * sob j (u - kProj r u) ≤ sob (j + k) u := by
  have hc := pow_nonneg (K.sqrt_nonneg (1 + r)) k
  have hv : SoftZ (u - kProj r u) := hu.sub (softZ_kProj r hu)
  rw [sob, ←abs_of_nonneg hc, ←knorm2_smulK]
  refine dom ((soft hv j).const_smul _) (soft hu _) fun m _ => ?_
  rw [kCoeff_real, Pi.smul_apply, abs_smulK, abs_of_nonneg hc,
    cabs hv, cabs hu, kCoeff_sub, Pi.sub_apply, kCoeff_kProj unitary_one r hu]
  split
  · rw [sub_self, KC.abs_zero, mul_zero, mul_zero]
    exact mul_nonneg (wn ..) (KC.abs_nonneg _)
  · rw [sub_zero, wadd, mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_mono (le_of_not_ge (by assumption)) k)
      (mul_nonneg (wn ..) (KC.abs_nonneg _))

/-! ### Interpolation -/

omit [Zoom] [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] in
private theorem convex {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : ℕ → R) (pos : ∀ i, 0 < f i) (step : ∀ i, f (i + 1) ^ 2 ≤ f i * f (i + 2))
    (j m n : ℕ) :
    f (j + m) ^ (m + n) ≤ f j ^ n * f (j + m + n) ^ m := by
  have hm : Monotone (fun i => f (i + 1)/f i) := monotone_nat_of_le_succ (fun i =>
    (div_le_div_iff₀ (pos _) (pos _)).mpr
      ((sq _).ge.trans ((step i).trans (mul_comm ..).le)))
  let h := f (j + m + 1)/f (j + m)
  have hp : 0 ≤ h := (div_pos (pos _) (pos _)).le
  have lo (k : ℕ) (hk : k ≤ m) : f (j + k) ≤ f j * h ^ k := by
    induction k with
    | zero => rw [pow_zero, mul_one, add_zero]
    | succ k ih =>
      have hh : k ≤ m := Nat.le_of_succ_le hk
      rw [pow_succ, ←mul_assoc]
      exact ((div_le_iff₀' (pos _)).mp (hm (Nat.add_le_add_left hh j))).trans
        (mul_le_mul_of_nonneg_right (ih hh) hp)
  have hi (k : ℕ) : f (j + m) * h ^ k ≤ f (j + m + k) := by
    induction k with
    | zero => rw [pow_zero, mul_one, add_zero]
    | succ k ih =>
      rw [pow_succ, ←mul_assoc]
      exact (mul_le_mul_of_nonneg_right ih hp).trans
        ((le_div_iff₀' (pos _)).mp (hm (Nat.le_add_right (j + m) k)))
  rw [add_comm m n, pow_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pos _).le (lo m le_rfl) n)
    (pow_nonneg (pos _).le m)).trans ?_
  rw [mul_pow, pow_right_comm h, mul_assoc, mul_comm ((h ^ n) ^ m), ←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (pos _).le (pow_nonneg hp _)) (hi n) m) (pow_nonneg (pos _).le n)

theorem kip_op (hu : SoftZ u) (hv : SoftZ v) (j k) :
    kip2 (sobOp j u) (sobOp k v) = kip2 u (sobOp (j + k) v) := by
  rw [←op_op hv, adjoint hu (soft hv _)]

theorem kip_op_self (hu : SoftZ u) (j) :
    kip2 u (sobOp (j + j) u) = ((sob j u ^ 2 : K) : KC) :=
  (kip_op hu hu j j).symm.trans (soft hu j).integrableZ.kip2_self

theorem interp (hu : SoftZ u) (j m n) :
    sob (j + m) u ^ (m + n) ≤ sob j u ^ n * sob (j + m + n) u ^ m := by
  by_cases h : u = 0
  · rw [h, sob_zero_state, sob_zero_state, sob_zero_state, add_comm m n, pow_add]
  refine convex (fun j => sob j u)
    (fun j => lt_of_le_of_ne (sob_nonneg ..) (Ne.symm (mt (eq_zero hu j).mp h)))
    (fun i => ?_) j m n
  have hs := (soft hu i).integrableZ.kip2_abs_le (soft hu (i + 2)).integrableZ
  rw [kip_op hu hu, show i + (i + 2) = i + 1 + (i + 1) by omega,
    kip_op_self hu, KC.abs_ofK, abs_of_nonneg (sq_nonneg _)] at hs
  exact hs

/-! ### Domination and bandwidth -/

variable {B : Budget} {x y : K}

/-- To turn a homogeneous comparison into a budget comparison. -/
theorem to_budget (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : y = 0 → x = 0) (h : ∀ c, 0 < c → 1 ≺ₖ[B] c → x ≤ c * y) :
    x ≲ₖ[B] y := by
  rcases hy.eq_or_lt with h'|h'
  · rw [hz h'.symm]; exact .zero
  refine not_kstrict.mp fun hlt => ?_
  have hc := h (x/2/y) (by kgrow [hx, h', hlt]) (by kgrow [h', hlt])
  rw [div_mul_cancel₀ _ h'.ne'] at hc
  exact (half_lt_self (lt_of_le_of_ne hx hlt.nz.symm)).not_ge hc

theorem to_exact (hy : 0 ≤ y) (h : x ≲ₖ[B] y)
    {c : K} (hc : 0 < c) (hl : 1 ≺ₖ[B] c) : x ≤ c * y := by
  kgrow [hy, h, hc, hl]

theorem dom_budget (hu : SoftZ u) (hv : SoftZ v)
    (h : ∀ m, ModeIndex m → (kCoeff 1 u m).abs ≲ₖ[B] (kCoeff 1 v m).abs) :
    knorm2 u ≲ₖ[B] knorm2 v := by
  refine to_budget (knorm2_nonneg _) (knorm2_nonneg _) ?_
    (fun _ hc hl => domR hu hv hc.le fun m hm => to_exact (KC.abs_nonneg _) (h m hm) hc hl)
  intro hz
  obtain rfl := hv.integrableZ.knorm2_eq_zero.mp hz
  refine ((dom hu hv fun m hm => ?_).trans hz.le).antisymm (knorm2_nonneg _)
  apply le_of_eq
  simpa [kCoeff_zero, kbound_zero_iff] using (h m hm)

theorem price_order {b : ℝ} (hu : Band p u) (hp : 0 ≤ p)
    (hb : Price b (knorm2 u)) (j : ℕ) :
    Price (b - j * p) (sob j u) := by
  let t := mon (-(j:ℝ) * p)
  have e : sob j u ≲ₖ[thin] knorm2 (t • u) := by
    refine dom_budget (soft hu.softZ _) (hu.softZ.const_smul t) fun m hm => ?_
    rw [cabs hu.softZ, kCoeff_real, Pi.smul_apply, abs_smulK, abs_of_pos (mon_pos _)]
    by_cases hn : kCoeff 1 u m = 0
    · rw [hn, KC.abs_zero, mul_zero]; exact .zero
    have h : Price (-2 * p) (D m) :=
      Price.add (by zprice [hp])
        (hm.price_deg_iff.mpr ((modeBand_kCoeff unitary_one hp hu).support m hn))
    have g : Price (-(j:ℝ) * p) (W j m) := (h.sqrt.pow j).mono (le_of_eq (by ring))
    exact (price_iff_kbound.mp g).mul .rfl
  apply price_iff_kbound.mpr
  apply e.trans
  rw [knorm2_smulK, abs_of_pos (mon_pos _)]
  exact price_iff_kbound.mp (((Price.mon _).mul hb).mono (le_of_eq (by ring)))

theorem band_iff_price (hu : SoftZ u) (hp : 0 ≤ p) :
    Band p u ↔ ∃ b, ∀ j : ℕ, Price (b - j * p) (sob j u) := by
  constructor
  · obtain ⟨b, hb⟩ := exists_price (knorm2 u)
    exact fun h => ⟨b, price_order h hp hb⟩
  rintro ⟨b, hb⟩
  refine (band_iff_kCoeff unitary_one hu hp).mpr fun m hn => ?_
  have hm := valid_kCoeff _ _ _ hn
  have hd : 0 < D m := lt_of_lt_of_le zero_lt_one (d_one hm)
  obtain ⟨d, hd'⟩ := exists_exact (K.sqrt_pos.mpr hd).ne'
  obtain ⟨a, ha⟩ := exists_exact hn
  have h : -p ≤ d := by
    by_contra! h
    obtain ⟨j, hj⟩ := exists_nat_gt ((a - b)/(-p-d))
    rw [div_lt_iff₀ (sub_pos.mpr h)] at hj
    have hc := price_kCoeff unitary_one (soft hu j) (hb j) m
    rw [coeff hu] at hc
    have := hc.le (((hd'.pow j).smul ha).low)
    linarith only [this, hj]
  have g := hd'.price.pow 2
  rw [K.sq_sqrt hd.le] at g
  exact hm.price_deg_iff.mp ((g.of_le hm.deg_nonneg (le_add_of_nonneg_left zero_le_one)).mono
    (by norm_num; linarith only [h]))

/-! ### Rotation and conjugation -/

variable {M : Y × Y → Y × Y} {e : Y → Y}

/-- A multiplier depending only on total degree commutes with the
oscillator rotations. Test against a Hermite state; rotate the test
instead and it's still a number eigenstate. -/
theorem rot_symbol {s : K → KC}
    (hs : LiftsOn (fun m : Y => s (kDeg m)) gridZ.set)
    (hu : SoftZ u) (h : KUnitary M) :
    kSymbolOp 1 (fun m => s (kDeg m)) (kRotate M u) =
      kRotate M (kSymbolOp 1 (fun m => s (kDeg m)) u) := by
  have hv := softZ_kSymbolOp unitary_one hs hu
  refine kCoeff_ext unitary_one (softZ_kSymbolOp unitary_one hs (hu.kRotate h))
    (hv.kRotate h) fun m _ => ?_
  have hx := softZ_kMode unitary_one m
  have move {z} (hz : SoftZ z) :
      kCoeff 1 (kRotate M z) m =
        kip2 (kRotate (Function.invFun M) (kMode 1 m)) z := by
    rw [kCoeff, ←kip2_conj_symm, hz.kip2_kRotate_left hx h, kip2_conj_symm]
  rw [kCoeff_kSymbolOp unitary_one hs (hu.kRotate h), move hu, move hv]
  refine (kip2_kSymbolOp_of_eigen unitary_one hs (hx.kRotate h.invFun) hu
    (r := kDeg m) ?_ _ (fun _ _ e => congrArg s e)).symm
  rw [←hx.kRotate_kNumber h.invFun, kNumber_kMode unitary_one, kRotate_real]

theorem rot_op (hu : SoftZ u) (h : KUnitary M) (j) :
    sobOp j (kRotate M u) = kRotate M (sobOp j u) :=
  rot_symbol (s:= fun t => ((K.sqrt (1 + t) ^ j : K):KC)) (weight_lift j) hu h

theorem rot_proj (hu : SoftZ u) (h : KUnitary M) (r) :
    kProj r (kRotate M u) = kRotate M (kProj r u) :=
  rot_symbol (s:= fun t => if t ≤ r then 1 else 0) (liftsOn_deg_cut r) hu h

theorem rot (hu : SoftZ u) (h : KUnitary M) (j) :
    sob j (kRotate M u) = sob j u := by
  rw [sob, rot_op hu h, (soft hu _).knorm2_kRotate h]; rfl

theorem sob_rot (hu : SoftZ u) (j θ) : sob j (qRot θ u) = sob j u :=
  rot hu (kUnitary_phaseRot _) j

theorem orth_as_rot (hu : SoftZ u) (he : KOrth e) :
    (fun y => u (e y)) =
      kRotate (Prod.map (Function.invFun e) (Function.invFun e)) u :=
  funext fun y => by
    simpa only [Function.leftInverse_invFun he.bijective.1 y] using
      (hu.kRotate_prod_map he.invFun (e y)).symm

theorem sob_orth (hu : SoftZ u) (he : KOrth e) (j) :
    sob j (fun y => u (e y)) = sob j u := by
  rw [orth_as_rot hu he, rot hu he.invFun.kUnitary]

theorem proj_orth (hu : SoftZ u) (he : KOrth e) (r) :
    kProj r (fun y => u (e y)) = fun y => kProj r u (e y) := by
  rw [orth_as_rot hu he, orth_as_rot (softZ_kProj r hu) he, rot_proj hu he.invFun.kUnitary]

theorem conj_coeff (u : Y → KC) (m) :
    kCoeff 1 (fun y => conj (u y)) m = conj (kCoeff 1 u m) := by
  rw [kCoeff, kCoeff, kip2_kc, kip2_kc, conj_integralZ]
  exact integralZ_congr' fun y _ => by
    rw [map_mul, starRingEnd_self_apply,
      show conj (kMode 1 m y) = kMode 1 m y from conj_kHermite ..]

theorem proj_conj (hu : SoftZ u) (r) :
    kProj r (fun y => conj (u y)) = fun y => conj (kProj r u y) :=
  kCoeff_ext unitary_one (softZ_kProj r hu.conj) (softZ_kProj r hu).conj fun m _ => by
    rw [conj_coeff, kCoeff_kProj unitary_one r hu, kCoeff_kProj unitary_one r hu.conj, conj_coeff]
    split
    · rfl
    · rw [map_zero]

theorem sob_conj (hu : SoftZ u) (j) :
    sob j (fun y => conj (u y)) = sob j u := by
  rw [←sq_eq_sq₀ (sob_nonneg ..) (sob_nonneg ..),
    sq_formula unitary_one hu, sq_formula unitary_one hu.conj]
  simp only [conj_coeff, KC.abs_conj]

/-! ### One-step ladder recurrence -/

theorem op_two (hu : SoftZ u) : sobOp 2 u = u + kNumber u :=
  kCoeff_ext unitary_one (soft hu _) (hu.add hu.kNumber) fun m hm => by
    rw [coeff hu, kCoeff_add, Pi.add_apply, kCoeff_kNumber unitary_one hu,
      W, K.sq_sqrt (zero_le_one.trans (d_one hm)), D, add_smul, one_smul]

/-- Order one isometric formula. -/
theorem one_sq (hu : SoftZ u) :
    sob 1 u ^ 2 = knorm2 u ^ 2 + ∑ i, knorm2 (kAnnih 1 i u) ^ 2 := by
  apply KC.ofK_injective
  rw [←kip_op_self hu, show (1:ℕ) + 1=2 from rfl, op_two hu, kip2_add_right,
    kNumber_eq_sum unitary_one hu, kip2_sum_right, KC.ofK_add, KC.ofK_sum, hu.integrableZ.kip2_self]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [←kip2_kAnnih 1 i hu (softZ_kAnnih 1 i hu),
    (softZ_kAnnih 1 i hu).integrableZ.kip2_self]

theorem create_sq (hu : SoftZ u) (i) :
    knorm2 (kCreate 1 i u) ^ 2 = knorm2 (kAnnih 1 i u) ^ 2 + knorm2 u ^ 2 := by
  apply KC.ofK_injective
  rw [←(softZ_kCreate 1 i hu).integrableZ.kip2_self,
    kip2_kCreate 1 i hu (softZ_kCreate 1 i hu), kAnnih_kCreate unitary_one i i hu, ite_eq_left rfl,
    kip2_add_right, ←kip2_kAnnih 1 i hu (softZ_kAnnih 1 i hu),
    (softZ_kAnnih 1 i hu).integrableZ.kip2_self, hu.integrableZ.kip2_self, KC.ofK_add]

theorem ann_one (hu : SoftZ u) (i) : knorm2 (kAnnih 1 i u) ≤ sob 1 u := by
  rw [←sq_le_sq₀ (knorm2_nonneg _) (sob_nonneg ..), one_sq hu]
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  exact Finset.single_le_sum (f := fun i => knorm2 (kAnnih 1 i u) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem one_after (hu : SoftZ u) (j) : sob 1 (sobOp j u) = sob (j + 1) u := by
  rw [sob, op_op hu, Nat.add_comm]; rfl

theorem ann_shift (hu : SoftZ u) (j i m) :
    (kCoeff 1 (kAnnih 1 i (sobOp j u)) m).abs =
      W j (m + Pi.single i 1) * (kCoeff 1 (kAnnih 1 i u) m).abs := by
  rw [kCoeff_kAnnih unitary_one i (soft hu _), kCoeff_kAnnih unitary_one i hu,
    coeff hu, smul_comm, abs_smulK, abs_of_nonneg (wn ..)]

theorem ann (hu : SoftZ u) (j i) :
    sob j (kAnnih 1 i u) ≤ sob (j + 1) u := by
  rw [←one_after hu]
  refine le_trans ?_ (ann_one (soft hu _) i)
  refine dom (soft (softZ_kAnnih 1 i hu) _) (softZ_kAnnih 1 i (soft hu _)) fun m _ => ?_
  rw [cabs (softZ_kAnnih 1 i hu), ann_shift hu]
  refine mul_le_mul_of_nonneg_right (weight_mono ?_ _) (KC.abs_nonneg _)
  rw [kDeg_add, kDeg_single]
  exact le_add_of_nonneg_right zero_le_one

theorem ann_back (hu : SoftZ u) (j i) :
    knorm2 (kAnnih 1 i (sobOp j u)) ≲ₖ sob j (kAnnih 1 i u) := by
  refine dom_budget (softZ_kAnnih 1 i (soft hu _)) (soft (softZ_kAnnih 1 i hu) _) fun m hm => ?_
  rw [ann_shift hu, cabs (softZ_kAnnih 1 i hu)]
  apply KBound.mul _ .rfl
  rw [W, D, kDeg_add, kDeg_single, W, D]
  kgrow [hm.deg_nonneg]

theorem monoB (hu : SoftZ u) (h : j ≤ k) : sob j u ≲ₖ[B] sob k u :=
  .of_le (sob_nonneg ..) (mono hu h)

theorem lowB (hu : SoftZ u) (j) : knorm2 u ≲ₖ[B] sob j u :=
  .of_le (knorm2_nonneg _) (low hu j)

theorem annB (hu : SoftZ u) (j i) : sob j (kAnnih 1 i u) ≲ₖ[B] sob (j + 1) u :=
  .of_le (sob_nonneg ..) (ann hu j i)

theorem addB (hu : SoftZ u) (hv : SoftZ v) (h : sob j u ≲ₖ[B] x) (g : sob j v ≲ₖ[B] x) :
    sob j (u + v) ≲ₖ[B] x :=
  (KBound.of_le (sob_nonneg ..) (add_le hu hv _)).trans (h.add g)

theorem sqB (h : x ^ 2 ≲ₖ[B] y ^ 2) : x ≲ₖ[B] y := by kgrow [h]

/-- Upper recurrence, rooted at the base L² norm plus annihilations.
Iterate internally to also control lower orders. -/
theorem stepB (hu : SoftZ u) (j : ℕ) (h : knorm2 u ≲ₖ[B] x)
    (g : ∀ i, sob j (kAnnih 1 i u) ≲ₖ[B] x) :
    sob (j + 1) u ≲ₖ[B] x := by
  suffices ∀ l, l ≤ j + 1 → sob l u ≲ₖ[B] x from this _ le_rfl
  intro l
  induction l with
  | zero => rw [zero_order hu]; exact fun _ => h
  | succ l ih =>
    intro hl
    apply sqB
    rw [←one_after hu, one_sq (soft hu _)]
    exact ((ih (Nat.le_of_succ_le hl)).pow 2).add (.sum fun i _ =>
      ((ann_back hu _ _).up.trans
        ((monoB (softZ_kAnnih 1 i hu) (Nat.le_of_succ_le_succ hl)).trans (g i))).pow 2)

theorem join_left (hx : 0 ≤ x) (hy : 0 ≤ y) : x ≲ₖ[B] x + y :=
  .of_le hx (le_add_of_nonneg_right hy)
theorem join_right (hx : 0 ≤ x) (hy : 0 ≤ y) : y ≲ₖ[B] x + y :=
  .of_le hy (le_add_of_nonneg_left hx)

theorem join_sum {ι : Type} [Fintype ι] {f : ι → K} (hf : ∀ i, 0 ≤ f i) (i : ι) :
    f i ≲ₖ[B] ∑ i, f i :=
  .of_le (hf i) (Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i))

theorem succ (hu : SoftZ u) (j) :
    sob (j + 1) u ≐ₖ knorm2 u + ∑ i, sob j (kAnnih 1 i u) := by
  have h := knorm2_nonneg u
  have g i := sob_nonneg j (kAnnih 1 i u)
  have gs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => g i)
  exact ⟨stepB hu j (join_left h gs) (fun i => (join_sum g i).trans (join_right h gs)),
    (lowB hu _).add (.sum fun i _ => annB hu j i)⟩

theorem create_low (hu : SoftZ u) (i) :
    knorm2 (kCreate 1 i u) ≲ₖ sob 1 u := by
  apply sqB
  rw [create_sq hu]
  exact ((KBound.of_le (knorm2_nonneg _) (ann_one hu i)).pow 2).add ((lowB hu 1).pow 2)

theorem createB (hu : SoftZ u) (j i) :
    sob j (kCreate 1 i u) ≲ₖ sob (j + 1) u := by
  induction j generalizing u with
  | zero =>
    rw [zero_order (softZ_kCreate 1 i hu)]
    exact create_low hu i
  | succ j ih =>
    refine stepB (softZ_kCreate 1 i hu) j
      ((create_low hu i).trans (monoB hu (by omega))) (fun l => ?_)
    rw [kAnnih_kCreate unitary_one l i hu]
    have hv := softZ_kAnnih 1 l hu
    have e := (ih hv).trans (annB hu _ _)
    split
    · exact addB (softZ_kCreate 1 i hv) hu e (monoB hu (by omega))
    · rw [add_zero]; exact e

theorem op_after (hu : SoftZ u) (j k) :
    sob j (sobOp k u) = sob (j + k) u := by rw [sob, op_op hu]; rfl

theorem number_step (hu : SoftZ u) (j) (h : knorm2 u ≲ₖ[B] x)
    (g : sob j (kNumber u) ≲ₖ[B] x) :
    sob (j + 2) u ≲ₖ[B] x := by
  induction j with
  | zero =>
    rw [←op_after hu, op_two hu]
    refine addB hu hu.kNumber ?_ g
    rwa [zero_order hu]
  | succ j ih =>
    rw [←op_after hu, op_two hu]
    exact addB hu hu.kNumber
      ((monoB hu (Nat.le_succ _)).trans (ih ((monoB hu.kNumber (Nat.le_succ _)).trans g))) g

theorem sob_neg (u : Y → KC) (j) : sob j (-u) = sob j u := by
  simpa using sob_scaleK j (-1) u

theorem subB (hu : SoftZ u) (hv : SoftZ v) (h : sob j u ≲ₖ[B] x) (g : sob j v ≲ₖ[B] x) :
    sob j (u-v) ≲ₖ[B] x := by
  rw [sub_eq_add_neg]
  apply addB hu (show SoftZ (-v) from hv.neg) h
  rwa [sob_neg]

theorem numberB (hu : SoftZ u) (j) :
    sob j (kNumber u) ≲ₖ[B] sob (j + 2) u := by
  rw [show kNumber u = sobOp 2 u - u by rw [op_two hu, add_sub_cancel_left]]
  exact subB (soft hu _) hu (by rw [op_after hu]) (monoB hu (by omega))

theorem number (hu : SoftZ u) (j) :
    sob (j + 2) u ≐ₖ knorm2 u + sob j (kNumber u) :=
  ⟨number_step hu j (join_left (knorm2_nonneg _) (sob_nonneg ..))
    (join_right (knorm2_nonneg _) (sob_nonneg ..)),
    (lowB hu _).add (numberB hu j)⟩

/-! ### Physical derivatives and positions -/

theorem smulB {c : KC} {z : K} (g : c.abs ≲ₖ[B] x) (h : sob j u ≲ₖ[B] y)
    (m : x * y ≲ₖ[B] z) : sob j (c • u) ≲ₖ[B] z := by
  rw [sob_scale]
  exact (g.mul h).trans m

theorem scaleB {c : K} (g : c ≲ₖ[B] x) (h : sob j u ≲ₖ[B] y) :
    sob j (c • u) ≲ₖ[B] x * y := by
  rw [sob_scaleK]
  exact g.abs.mul h

theorem constB {c : K} (h : sob j u ≲ₖ[B] x) (g : c ≲ₖ[B] 1) :
    sob j (c • u) ≲ₖ[B] x := by
  rw [sob_scaleK]
  exact g.abs.mul_left h

@[expose] def X (i : Fin 2) (u : Y → KC) (y : Y) : KC :=
  y i • u y

@[expose] def diff (v : Y) (u : Y → KC) (y : Y) : KC :=
  difZ u y v

theorem softX (hu : SoftZ u) (i) : SoftZ (X i u) := by
  obtain ⟨p, hp⟩ := hu
  exact ⟨p, hp.smul_of_right (by zmove) (by intro; zmove)⟩

theorem ann_eq (u : Y → KC) (i) :
    kAnnih 1 i u = (K.sqrt 2)⁻¹ • (X i u + diff (yAxis i) u) := by
  funext y
  rw [kAnnih_one, Pi.smul_apply, Pi.add_apply, KC.smul_def ((K.sqrt 2)⁻¹), KC.ofK_inv, div_eq_inv_mul]; rfl

theorem ann_plus (u : Y → KC) (i) :
    K.sqrt 2 • kAnnih 1 i u = X i u + diff (yAxis i) u := by
  rw [ann_eq, smul_inv_smul₀ (K.sqrt_pos.mpr zero_lt_two).ne']

theorem create_minus (u : Y → KC) (i) :
    K.sqrt 2 • kCreate 1 i u = X i u - diff (yAxis i) u := by
  have e : kCreate 1 i u = (K.sqrt 2)⁻¹ • (X i u - diff (yAxis i) u) := by
    funext y
    rw [kCreate_one, Pi.smul_apply, Pi.sub_apply, KC.smul_def ((K.sqrt 2)⁻¹), KC.ofK_inv, div_eq_inv_mul]; rfl
  rw [e, smul_inv_smul₀ (K.sqrt_pos.mpr zero_lt_two).ne']

theorem x_sum (u : Y → KC) (i) :
    X i u = ((2:K)⁻¹ * K.sqrt 2) • (kAnnih 1 i u + kCreate 1 i u) := by
  rw [←smul_smul, smul_add (K.sqrt 2), ann_plus, create_minus, add_sub, add_right_comm,
    add_sub_cancel_right, ←two_smul K, inv_smul_smul₀ two_ne_zero]

theorem xB (hu : SoftZ u) (j i) :
    sob j (X i u) ≲ₖ[B] sob (j + 1) u := by
  rw [x_sum]
  exact constB (addB (softZ_kAnnih 1 i hu) (softZ_kCreate 1 i hu)
    (annB hu _ _) (createB hu _ _).up) (by kgrow [])

theorem diffB (hu : SoftZ u) (j i) :
    sob j (diff (yAxis i) u) ≲ₖ[B] sob (j + 1) u := by
  rw [show diff (yAxis i) u = K.sqrt 2 • kAnnih 1 i u - X i u by
    rw [ann_plus, add_sub_cancel_left]]
  exact subB ((softZ_kAnnih 1 i hu).const_smul (K.sqrt 2)) (softX hu i)
    (constB (annB hu j i) (by kgrow [])) (xB hu _ _)

theorem sumB {ι : Type} {s : Finset ι} {f : ι → Y → KC}
    (hf : ∀ i∈s, SoftZ (f i)) (h : ∀ i∈s, sob j (f i) ≲ₖ[B] x) :
    sob j (∑ i∈s, f i) ≲ₖ[B] x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, sob_zero_state]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf h
    rw [Finset.sum_insert hi]
    have he : SoftZ (∑ i∈s, f i) := by
      simpa only [← Finset.sum_fn] using SoftZ.sum hf.2
    exact addB hf.1 he h.1 (ih hf.2 h.2)

theorem axis_one (i) : knorm (yAxis i) = 1 := by
  rw [←sq_eq_sq₀ (knorm_nonneg _) zero_le_one, knorm_sq, pairZ_yAxis_left]
  simp [yAxis]

theorem coord_le (y : Y) (i) : |y i| ≤ knorm y := by
  simpa only [pairZ_yAxis_left, axis_one, one_mul] using abs_pairZ_le (yAxis i) y

variable [ArcTheory] [RenderIntegrationTheory] [ElemTheory]

theorem softDiff (hu : SoftZ u) (v : Y) : SoftZ (diff v u) := hu.difZ v

theorem diff_sum (hu : SoftZ u) (v : Y) :
    diff v u = ∑ i, v i • diff (yAxis i) u :=
  funext fun y => by
    rw [Finset.sum_apply]
    exact (Polar.dif_resolve (hu.holAt y) v).symm

theorem dirB (hu : SoftZ u) (j v) :
    sob j (diff v u) ≲ₖ[B] knorm v * sob (j + 1) u := by
  rw [diff_sum hu]
  refine sumB (fun i _ => (softDiff hu _).const_smul (v i)) fun i _ =>
    scaleB (.of_abs_le ((coord_le v i).trans (le_abs_self _))) (diffB hu j i)

/-- Control one order up by positions and derivatives. -/
theorem physB (hu : SoftZ u) (h : knorm2 u ≲ₖ[B] x)
    (hX : ∀ i, sob j (X i u) ≲ₖ[B] x) (hd : ∀ i, sob j (diff (yAxis i) u) ≲ₖ[B] x) :
    sob (j + 1) u ≲ₖ[B] x := by
  refine stepB hu j h fun i => ?_
  rw [ann_eq]
  exact constB (addB (softX hu _) (softDiff hu _) (hX i) (hd i)) (by kgrow [])

/-! ### Integration and parameters -/

section

variable {α R : Type} [Reps α R] {f : α → Y → KC} {s : Set α}

theorem lift_op
    (hl : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) (h : ∀ t∈s, Band p (f t)) (j) :
    LiftsOn (Function.uncurry (fun t => sobOp j (f t))) (s ×ˢ Set.univ) :=
  liftsOn_kSymbolOp unitary_one
    ((weight_lift j).comp (.snd .id) (fun _ h => h.2)) hl h

theorem band' (hu : Band p u) (j) : Band (max p 0) (sobOp j u) :=
  band (hu.mono (le_max_left ..) (le_max_left ..)) (le_max_right ..) _

theorem lifts
    (hl : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) (h : ∀ t∈s, Band p (f t)) (j) :
    LiftsOn (fun t => sob j (f t)) s :=
  liftsOn_knorm2 (lift_op hl h j) (fun t ht => (band' (h t ht) _).support)

variable {μ : MeasureZ α} [μ.Finite]

theorem ip_integral (hu : SoftZ u)
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (h : ∀ t∈μ.set, Band p (f t)) :
    kip2 u (fun y => ∫ᶻ t, f t y ∂μ) = ∫ᶻ t, kip2 u (f t) ∂μ :=
  kip2_integralZ hu.lifts hl ((supportFamilyZ_of_phaseBand h).uncurry
    (.of_compact μ.compact_set _ _))

theorem integral_band
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (h : ∀ t∈μ.set, Band p (f t)) :
    Band p (fun y => ∫ᶻ t, f t y ∂μ) :=
  phaseBand_integralZ h hl (.of_compact μ.compact_set _ _)

theorem op_integral
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (h : ∀ t∈μ.set, Band p (f t)) (j) :
    sobOp j (fun y => ∫ᶻ t, f t y ∂μ) = (fun y => ∫ᶻ t, sobOp j (f t) y ∂μ) :=
  (packetOp_kSymbolOp unitary_one (weight_lift j)).integralZ h hl
    (.of_compact μ.compact_set _ _) (fun t ht => band' (h t ht) j) (lift_op hl h j)

theorem knorm2_integral [μ.Pos]
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (h : ∀ t∈μ.set, Band p (f t)) :
    knorm2 (fun y => ∫ᶻ t, f t y ∂μ) ≤ ∫ᶻ t, knorm2 (f t) ∂μ := by
  let g := fun y => ∫ᶻ t, f t y ∂μ
  have hg : SoftZ g := (integral_band hl h).softZ
  have ik := (liftsOn_knorm2 hl (fun t ht => (h t ht).support)).integrableZ
  rcases (knorm2_nonneg g).eq_or_lt with hz|hp
  · exact hz.ge.trans (integralZ_nonneg ik fun _ _ => knorm2_nonneg _)
  change knorm2 g ≤ _
  apply le_of_mul_le_mul_left _ hp
  rw [←sq,
    show knorm2 g ^ 2 = knorm (kip2 g (fun y => ∫ᶻ t, f t y ∂μ)) by
      change _ = knorm (kip2 g g)
      rw [knorm_kc, hg.integrableZ.kip2_self, KC.abs_ofK, abs_of_nonneg (sq_nonneg _)],
    ip_integral hg hl h, ←integralZ_const_mul]
  refine Polar.knorm_integral_le (liftsOn_kip2 ?_ hl
    (fun t ht y _ => (h t ht).support y)).integrableZ (ik.mul_left (.const _))
    (fun t ht => (knorm_kc _).le.trans (hg.integrableZ.kip2_abs_le (h t ht).softZ.integrableZ))
  exact hg.lifts.comp (.snd .id) (fun _ _ => trivial)

theorem integral [μ.Pos]
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (h : ∀ t∈μ.set, Band p (f t)) (j) :
    sob j (fun y => ∫ᶻ t, f t y ∂μ) ≤ ∫ᶻ t, sob j (f t) ∂μ := by
  rw [sob, op_integral hl h]
  exact knorm2_integral (lift_op hl h j) (fun t ht => band' (h t ht) j)

end

theorem mean {u v : K → Y → KC} {a b : K}
    (hu : ∀ y, LiftsOn (fun t => u t y) (Set.uIcc a b))
    (hl : LiftsOn (Function.uncurry v) (Set.uIcc a b ×ˢ Set.univ))
    (h : ∀ t ∈ Set.uIcc a b, Band p (v t))
    (hd : ∀ t ∈ Set.uIoo a b, ∀ y, HasDifZ (fun r => u r y) t 1 (v t y))
    (j) : ∃ t ∈ Set.uIcc a b, sob j (u b - u a) ≤ |b - a| * sob j (v t) := by
  wlog hab : a ≤ b generalizing a b
  · rw [Set.uIoo_comm] at hd
    rw [Set.uIcc_comm] at hu hl h ⊢
    rw [abs_sub_comm, ←neg_sub (u a), sob_neg]
    exact this hu hl h hd (le_of_not_ge hab)
  have eq : u b-u a = fun y => ∫ᶻ t in a..b, v t y :=
    funext fun y => (integralZ_eq_sub (hu y)
      (hl.comp (.pair .id (.const y)) (fun _ h => ⟨h, trivial⟩)) (fun t ht => hd t ht y)).symm
  have : (boxZ a b).Pos := boxZ_pos_of_le (fun _ => hab)
  rw [←boxZ_set_k] at hl h ⊢
  have ls := lifts hl h j
  obtain ⟨t, ht, hm⟩ := (boxZ a b).compact_set.exists_isMaxOn
    (by rw [boxZ_set_k]; exact ⟨_, Set.left_mem_uIcc⟩) ls
  rw [eq, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact ⟨t, ht, (integral hl h j).trans (by
    simpa [integralZ_const_boxZ] using integralZ_mono ls.integrableZ
      (LiftsOn.const (sob j (v t))).integrableZ (fun _ hx => hm hx))⟩

/-! ### Trace and embedding -/

/-- FTC to one side of a point, with room at the left endpoint
since both function and majorant have bounded support. -/
theorem half_line {f d g : K → K} (hf : IntegrableZ f volumeZ)
    (hd : Lifts d) (h : ∀ t, HasDifZ f t 1 (d t))
    (hg : IntegrableZ g volumeZ) (hp : ∀ t, 0 ≤ g t) (hm : ∀ t, d t ≤ g t) (t) :
    f t ≤ ∫ᶻ s, g s := by
  obtain ⟨a, ha⟩ := hf.boundSupport
  obtain ⟨b, hb⟩ := hg.boundSupport
  let r := max (mon (min a b-1)) |t|
  have ht : |t| ≤ r := le_max_right ..
  have hl : -r ≤ t := (abs_le.mp ht).1
  have hr : t ≤ r := (abs_le.mp ht).2
  have hz : f (-r) = 0 := by
    by_contra hn
    exact (price_mon_all_iff.mp (ha _ hn) _
      ((sub_lt_self _ zero_lt_one).trans_le (min_le_left a b))).not_ge (by
        rw [abs_neg]; exact (le_max_left ..).trans (le_abs_self r))
  rw [volumeZ_eq_boxZ (a:= -r) (b := r) hg.lifts (fun _ => hl.trans hr)]
  · have : (boxZ (-r) t).Pos := boxZ_pos_of_le (fun _ => hl)
    have : (boxZ t r).Pos := boxZ_pos_of_le (fun _ => hr)
    have lg : Lifts g := hg.lifts
    rw [←boxZ_add_k (b := t) (lg.mono (Set.subset_univ _))]
    refine le_add_of_le_of_nonneg ?_ (integralZ_nonneg (lg.integrableZ _) (fun t _ => hp t))
    refine le_trans ?_ (integralZ_mono (hd.integrableZ _) (lg.integrableZ _) (fun t _ => hm t))
    rw [integralZ_eq_sub (hf.lifts.mono (Set.subset_univ _))
      (hd.mono (Set.subset_univ _)) (fun t _ => h t), hz, sub_zero]
  · rw [boxZ_set_k, Set.uIcc_of_le (hl.trans hr)]
    exact fun s hs => abs_le.mp ((price_mon_all_iff.mp (hb s hs) _
      ((sub_lt_self _ zero_lt_one).trans_le (min_le_right a b))).le.trans (le_max_left ..))

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem soft_square {u : A → KC} (hu : SoftZ u) :
    SoftZ (fun y => pairZ (u y) (u y)) :=
  hu.bilinear hu pairZLinear
end

theorem point_line {u v : K → KC} (hu : SoftZ u) (hv : SoftZ v)
    (h : ∀ t, HasDifZ u t 1 (v t)) (t) :
    pairZ (u t) (u t) ≤ ∫ᶻ s, pairZ (u s) (u s) + pairZ (v s) (v s) := by
  set d := fun s => pairZ (v s) (u s) + pairZ (u s) (v s)
  have ld : Lifts d := (hv.lifts.pairZ hu.lifts).add (hu.lifts.pairZ hv.lifts)
  refine half_line (soft_square hu).integrableZ ld
    (fun t => (h t).bilinear (h t) pairZLinear) ((soft_square hu).add (soft_square hv)).integrableZ
    (fun s => by rw [←knorm_sq, ←knorm_sq]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ t
  intro s
  rw [←sub_nonneg, show pairZ (u s) (u s) + pairZ (v s) (v s) - d s =
    pairZ (u s-v s) (u s-v s) by
      rw [pairZ_sub_left, pairZ_sub_right, pairZ_sub_right]
      unfold d
      abel,
    ←knorm_sq]
  exact sq_nonneg _

@[expose] def turn : K × K →ₗ[K] Y where
  toFun p := arr2 p.2 p.1
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem re_turn : Cart.Reindex turn := by
  let e : (Σ _ : Fin 2, Unit) ≃ Unit ⊕ Unit :=
    { toFun := fun i => if i.1=0 then .inr () else .inl ()
      invFun := Sum.elim (fun _ => ⟨1, ()⟩) (fun _ => ⟨0, ()⟩)
      left_inv := by rintro ⟨i, _⟩; fin_cases i <;> rfl
      right_inv := by rintro (_|_) <;> rfl }
  refine ⟨e, ?_⟩
  rintro p ⟨i, _⟩
  fin_cases i <;> rfl

theorem soft_turn (hu : SoftZ u) : SoftZ (fun p => u (turn p)) :=
  hu.precomp turn (fun _ _ h => Prod.ext (congrFun h 1) (congrFun h 0))

theorem soft_slice (hu : SoftZ u) (t) : SoftZ (fun s => u (arr2 t s)) :=
  (soft_turn hu).fix_snd t

theorem trace_sq (hu : SoftZ u) (t) :
    knorm2 (fun s => u (arr2 t s)) ^ 2 ≤ knorm2 u ^ 2 + knorm2 (diff (yAxis 0) u) ^ 2 := by
  let v := diff (yAxis 0) u
  have hv := softDiff hu (yAxis 0)
  have c (s r : K) : HasDifZ (fun z => u (turn (s, z))) r 1 (v (turn (s, r))) := by
    have hz : HasDifZ (fun z => turn (s, z)) r 1 (yAxis 0) :=
      (((HasDifZ.const s).pair .id).linear turn).congr_value (by ext i; fin_cases i <;> rfl)
    exact hz.comp (hu.holAt _)
  have hg := (soft_square hu).add (soft_square hv)
  have hp := (soft_square (soft_turn hu)).add (soft_square (soft_turn hv))
  rw [(soft_slice hu t).integrableZ.knorm2_sq, hu.integrableZ.knorm2_sq,
    hv.integrableZ.knorm2_sq, ←integralZ_add, ←volumeZ_reindex re_turn hg.integrableZ,
    volumeZ_prod hp.integrableZ]
  exact integralZ_mono (soft_square (soft_slice hu t)).integrableZ hp.integralZ_right.integrableZ
    (fun s _ => point_line ((soft_turn hu).fix_fst s) ((soft_turn hv).fix_fst s) (c s) t)

theorem traceB (hu : SoftZ u) (t) :
    knorm2 (fun s => u (arr2 t s)) ≲ₖ[B] sob 1 u :=
  sqB ((KBound.of_le (sq_nonneg _) (trace_sq hu t)).trans
    (((lowB hu 1).pow 2).add
      (((lowB (softDiff hu _) 0).trans (diffB hu _ _)).pow 2)))

theorem absB (hu : SoftZ u) (y) :
    (u y).abs ≲ₖ[B] sob 2 u := by
  let v := diff (yAxis 1) u
  have hv : SoftZ v := softDiff hu _
  let t := y 0
  have c r : HasDifZ (fun z => u (arr2 t z)) r 1 (v (arr2 t r)) := by
    have hz : HasDifZ (fun z => turn (z, t)) r 1 (yAxis 1) :=
      ((HasDifZ.id.pair (.const t)).linear turn).congr_value (by ext i; fin_cases i <;> rfl)
    exact hz.comp (hu.holAt _)
  have e := point_line (soft_slice hu t) (soft_slice hv t) c (y 1)
  rw [show arr2 t (y 1) = y by ext i; fin_cases i <;> rfl, ←knorm_sq, knorm_kc,
    integralZ_add, ←(soft_slice hu t).integrableZ.knorm2_sq,
    ←(soft_slice hv t).integrableZ.knorm2_sq] at e
  refine sqB ((KBound.of_le (sq_nonneg _) e).trans (.add ?_ ?_))
  · exact ((traceB hu t).trans (monoB hu (by decide))).pow _
  · exact ((traceB hv t).trans (diffB hu _ _)).pow _

theorem lift_coord {z : Y} (h : x ≲ₖ[B] y) (g : ∀ i, |z i| * x ≲ₖ[B] y) :
    (1 + knorm z) * x ≲ₖ[B] y := by
  have e := knorm_sq z
  rw [pairZ_y] at e
  kgrow [h, g 0, g 1, e]

theorem weighted (hu : SoftZ u) (m) (y : Y) :
    (1 + knorm y) ^ m * (u y).abs ≲ₖ[B] sob (m + 2) u := by
  induction m generalizing u with
  | zero =>
    rw [pow_zero, one_mul]
    exact absB hu y
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    refine lift_coord ((ih hu).trans (monoB hu (Nat.le_succ _))) fun i => ?_
    rw [mul_left_comm, ←abs_smulK]
    exact (ih (softX hu i)).trans (xB hu _ _)

theorem iter (hu : SoftZ u) (m n) (y : Y) (v : Fin n → Y) :
    (1 + knorm y) ^ m * (iterZ n u y v).abs ≲ₖ[B] sob (m + n + 2) u * ∏ i, knorm (v i) := by
  induction n generalizing u with
  | zero =>
    rw [iterZ_zero, Fin.prod_univ_zero, mul_one]
    exact weighted hu m y
  | succ n ih =>
    rw [iterZ_succ', Fin.prod_univ_castSucc]
    rw [mul_comm (∏ i : Fin n, _), ←mul_assoc (sob _ u), mul_comm (sob _ u)]
    exact (ih (softDiff hu _) _).trans ((dirB hu _ _).mul .rfl)

/-! ### Absolute estimates in volume -/

abbrev Test (A : Type) := Y → A

@[expose] def energy (u : Test KC) (y : Y) : K := (u y).abs ^ 2

variable {f g : Test K}

theorem int_abs (hu : IntegrableZ u volumeZ) :
    IntegrableZ (fun y => (u y).abs) volumeZ :=
  hu.comp (g := KC.abs) (.norm .id) KC.abs_zero

theorem energy_int (hu : IntegrableZ u volumeZ) :
    IntegrableZ (energy u) volumeZ :=
  (int_abs hu).comp (g := fun x => x ^ 2) (by zmove) (by norm_num)

theorem energy_mass (hu : IntegrableZ u volumeZ) :
    integralZ volumeZ (energy u) = knorm2 u ^ 2 := by
  rw [hu.knorm2_sq]
  exact integralZ_congr' fun y _ => by rw [energy, ←knorm_kc, knorm_sq]

theorem volB (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ)
    (hp : ∀ y, 0 ≤ g y) (h : ∀ y, f y ≲ₖ[B] g y) :
    (∫ᶻ y, f y) ≲ₖ[B] ∫ᶻ y, g y := by
  refine (ksame_abs _).symm.bound.trans (to_budget (abs_nonneg _)
    (volumeZ_nonneg hg hp) ?_ (fun c hc hl => ?_))
  · intro hz
    have e y : f y = 0 := by
      have gy : g y = 0 :=
        (hp y).eq_or_lt.elim Eq.symm fun hn => ((volumeZ_pos hg hp hn).ne' hz).elim
      exact kbound_zero_iff.mp (gy ▸ h y)
    simp [e]
  · rw [←integralZ_const_mul]
    refine abs_le.mpr ⟨?_, integralZ_mono hf (hg.mul_left (.const c))
      (fun y _ => to_exact (hp y) (h y) hc hl)⟩
    rw [neg_le, ←integralZ_neg]
    exact integralZ_mono hf.neg (hg.mul_left (.const c))
      (fun y _ => to_exact (hp y) (h y).neg hc hl)

theorem volB_factor (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ)
    (hp : ∀ y, 0 ≤ g y) {c : K} (h : ∀ y, f y ≲ₖ[B] c * g y) :
    (∫ᶻ y, f y) ≲ₖ[B] c * ∫ᶻ y, g y := by
  refine KBound.trans ?_ ((ksame_abs c).bound.mul .rfl)
  rw [←integralZ_const_mul]
  exact volB hf (hg.mul_left (.const _)) (fun y => mul_nonneg (abs_nonneg _) (hp y))
    (fun y => (h y).trans ((ksame_abs c).symm.bound.mul .rfl))

theorem l2_factor (hu : IntegrableZ u volumeZ) (hv : IntegrableZ v volumeZ)
    {c : K} (h : ∀ y, (u y).abs ≲ₖ[B] c * (v y).abs) :
    knorm2 u ≲ₖ[B] c * knorm2 v := by
  apply sqB
  rw [mul_pow, ←energy_mass hu, ←energy_mass hv]
  exact volB_factor (energy_int hu) (energy_int hv) (fun _ => sq_nonneg _)
    (fun y => by rw [energy, energy, ←mul_pow]; exact (h y).pow 2)

/-! ### Moments -/

@[expose] def moment (m : ℕ) (u : Test KC) (y : Y) : KC :=
  (1 + knorm y) ^ m • u y

attribute [local zmove] LiftsOn.knorm

theorem moment_int (hu : IntegrableZ u volumeZ) (m) :
    IntegrableZ (moment m u) volumeZ :=
  hu.smul_left (by zmove)

theorem abs_moment (u : Test KC) (m y) :
    (moment m u y).abs = (1 + knorm y) ^ m * (u y).abs := by
  rw [moment, abs_smulK, abs_of_nonneg
    (pow_nonneg (add_nonneg zero_le_one (knorm_nonneg y)) _)]

private theorem radial_energy (y : Y) (x : K) :
    ((1 + knorm y) * x) ^ 2 ≲ₖ[B] x ^ 2 + (|y 0| * x) ^ 2 + (|y 1| * x) ^ 2 := by
  have e := knorm_sq y
  rw [pairZ_y] at e
  kgrow [e]

theorem momentB (hu : SoftZ u) (m) :
    knorm2 (moment m u) ≲ₖ[B] sob m u := by
  induction m generalizing u with
  | zero =>
    have e : moment 0 u = u := funext fun _ => by rw [moment, pow_zero, one_smul]
    rw [e]; exact lowB hu _
  | succ m ih =>
    have hs := moment_int hu.integrableZ (m + 1)
    have h := moment_int hu.integrableZ m
    have g i := moment_int (softX hu i).integrableZ m
    apply sqB
    rw [←energy_mass hs]
    refine (volB (energy_int hs)
      (((energy_int h).add (energy_int (g 0))).add (energy_int (g 1)))
      (fun _ => add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) ?_).trans ?_
    · intro y
      have e i : (moment m (X i u) y).abs = |y i| * ((1 + knorm y) ^ m * (u y).abs) := by
        rw [abs_moment, X, abs_smulK, mul_left_comm]
      rw [energy, energy, energy, energy, e, e, abs_moment, abs_moment, pow_succ' _ m, mul_assoc]
      exact radial_energy ..
    · rw [integralZ_add, integralZ_add, energy_mass h, energy_mass (g 0), energy_mass (g 1)]
      have a := ((ih hu).trans (monoB hu (Nat.le_succ m))).pow 2
      have b i := ((ih (softX hu i)).trans (xB hu _ _)).pow 2
      exact (a.add (b 0)).add (b 1)

/-! ### Integrable radial weights -/

private theorem mask (R : K) :
    ∃ χ : K → K, Lifts χ ∧ (∀ r, χ r ∈ Set.Icc (0:K) 1) ∧
      (∀ r, r ≤ R → χ r = 1) ∧ (∀ r, χ r ≠ 0 → r ≤ R + 1) := by
  refine ⟨fun r => max 0 (min 1 (R + 1-r)), by zmove,
    fun _ => ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩, ?_, ?_⟩
  · intro r hr
    beta_reduce
    rw [min_eq_left, max_eq_right zero_le_one]
    rw [le_sub_iff_add_le', add_le_add_iff_right]
    exact hr
  · intro r
    contrapose!
    exact fun h => max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr h.le))

theorem cap_radial {w : K → K} (lw : Lifts w)
    (h : ∀ T, 0 ≤ T → (∫ᶻ r in 0..T, r * w r ^ 2) ≲ₖ[B] 1) {R} (hR : 0 ≤ R) :
    ∃ g : Test K, IntegrableZ g volumeZ ∧
      (∀ y, knorm y ≤ R → g y = w (knorm y)) ∧
      (∫ᶻ y, g y ^ 2) ≲ₖ[B] 1 := by
  obtain ⟨χ, lc, pc, ec, hc⟩ := mask R
  let g := fun y : Y => χ (knorm y) * w (knorm y)
  have lg : Lifts g := by unfold g; zmove [lc, lw]; zside
  have cg : Polar.Cut (R + 1) g := fun _ h => hc _ (left_ne_zero_of_mul h)
  refine ⟨g, Polar.integrable lg cg, (fun y hy => by unfold g; rw [ec _ hy, one_mul]), ?_⟩
  have hp := add_nonneg hR zero_le_one
  have : (boxZ 0 (R + 1)).Pos := boxZ_pos_of_le (fun _ => hp)
  have lz : Lifts (fun y => g y ^ 2) := lg.pow _
  have cz : Polar.Cut (R + 1) (fun y => g y ^ 2) := fun y hy => cg y (fun e => hy (by simp [e]))
  have iz := Polar.integrable lz cz
  have p := volumeZ_nonneg iz (fun y => sq_nonneg _)
  refine (KBound.of_le p (y := (2 * K.pi) * ∫ᶻ r in 0..(R + 1), r * w r ^2) ?_).trans
    (KBound.mul_left (by kgrow []) (h _ hp))
  rw [Polar.radial lz hp cz, ←integralZ_const_mul]
  apply integralZ_mono
  · exact Lifts.integrableZ (.smul .id (Polar.lifts_ringMean lz)) _
  · exact Lifts.integrableZ (.mul (.const _) (.mul .id (lw.pow _))) _
  · rw [boxZ_set_k, Set.uIcc_of_le hp]
    intro r hr
    simp [Polar.ringMean, g, knorm_smulK, abs_of_nonneg hr.1, integralZ_const_boxZ]
    rw [mul_left_comm (2 * K.pi) r]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ Polar.pos_dir.le) hr.1
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pc _).1 (pc _).2)

theorem cap2 {u : Test KC} (hu : IntegrableZ u volumeZ) :
    ∃ g : Test K, IntegrableZ g volumeZ ∧
      (∀ y, u y ≠ 0 → g y = ((1 + knorm y) ^ 2)⁻¹) ∧
      (∫ᶻ y, g y ^ 2) ≲ₖ 1 := by
  obtain ⟨R, hR, hc⟩ := Polar.cut hu
  let w := fun r : K => ((1+|r|) ^ 2)⁻¹
  have lw : Lifts w := by unfold w; zmove; intro _ _; positivity
  suffices h : ∀ T, 0 ≤ T → (∫ᶻ r in 0..T, r * w r ^2) ≲ₖ 1 by
    obtain ⟨g, ig, eg, hg⟩ := cap_radial lw h hR
    exact ⟨g, ig, fun y hy => by rw [eg y (hc _ hy)]; unfold w; rw [abs_of_nonneg (knorm_nonneg _)],
      hg⟩
  intro T hT
  have : (boxZ 0 T).Pos := boxZ_pos_of_le (fun _ => hT)
  let μ := boxZ 0 T
  have pos {r} (hr : r ∈ μ.set) : 0 ≤ r :=
    (show r ∈ Set.Icc 0 T by simpa [μ, boxZ_set_k, Set.uIcc_of_le hT] using hr).1
  have i := Lifts.integrableZ (.mul .id (lw.pow 2)) μ
  refine KBound.trans (KBound.of_le
    (integralZ_nonneg i (fun _ h => mul_nonneg (pos h) (sq_nonneg _)))
    (le_trans ?_ (Polar.tail_kernel zero_lt_one hT))) (by kgrow [])
  refine integralZ_mono i (Lifts.integrableZ (by zmove; intro _ _; positivity) _) (fun r h => ?_)
  have hr := pos h
  unfold w
  rw [abs_of_nonneg hr, inv_pow, ←div_eq_mul_inv, one_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have e : r ≤ (1 + r) ^ 2 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_right hr) (by decide))
  rw [one_mul, sq ((1 + r) ^ 2)]
  refine mul_le_mul e ?_ (by positivity) (sq_nonneg _)
  simpa only [add_sq, one_pow] using
    add_le_add (le_add_of_nonneg_right (show 0 ≤ 2 * (1:K) * r by positivity)) (le_refl (r ^ 2))

theorem l1 (hu : SoftZ u) :
    (∫ᶻ y, (u y).abs) ≲ₖ sob 2 u := by
  obtain ⟨g, ig, eg, hg⟩ := cap2 hu.integrableZ
  have im := moment_int hu.integrableZ 2
  have e y : (u y).abs = g y * (moment 2 u y).abs := by
    rw [abs_moment]
    by_cases hy : u y = 0
    · rw [hy, KC.abs_zero, mul_zero, mul_zero]
    rw [eg y hy, inv_mul_cancel_left₀ (pow_ne_zero _
      (add_pos_of_pos_of_nonneg zero_lt_one (knorm_nonneg _)).ne')]
  simp_rw [e]
  refine sqB ((KBound.of_le (sq_nonneg _) (integralZ_mul_sq_le ig (int_abs im))).trans
    (hg.mul_left ?_))
  rw [show (∫ᶻ y, (moment 2 u y).abs ^ 2) = knorm2 (moment 2 u) ^ 2 from energy_mass im]
  exact (momentB hu 2).pow _

theorem l2_of_weighted (hu : SoftZ u)
    (h : ∀ y, (1 + knorm y) ^ 2 * (u y).abs ≲ₖ[B] x) :
    knorm2 u ≲ₖ[B] x := by
  obtain ⟨g, ig, eg, hg⟩ := cap2 hu.integrableZ
  apply sqB
  rw [←energy_mass hu.integrableZ]
  refine KBound.trans
    (volB_factor (c := x ^ 2) (energy_int hu.integrableZ)
      (ig.comp (g := fun x => x ^ 2) (by zmove) (by norm_num))
      (fun _ => sq_nonneg _) ?_)
    (by simpa using (KBound.refl (b := B) (x ^ 2)).mul hg.up)
  intro y
  rw [energy, ←mul_pow]
  by_cases hy : u y = 0
  · rw [hy, KC.abs_zero]; exact KBound.zero.pow 2
  have a := (h y).mul (KBound.refl (g y))
  rw [mul_comm _ (g y), eg y hy, inv_mul_cancel_left₀ (pow_ne_zero _
    (add_pos_of_pos_of_nonneg zero_lt_one (knorm_nonneg _)).ne')] at a
  rw [eg y hy]
  exact a.pow _

/-! ### Schwartz bounds -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem size_le (z : A) : Cart.size z ≤ knorm z :=
  Cart.size_le_iff.mpr ⟨knorm_nonneg _, fun i => by
    let := Fintype.ofFinite (Cart.Index A)
    rw [←sq_le_sq₀ (abs_nonneg _) (knorm_nonneg _), sq_abs, knorm_sq, pairZ_eq]
    simp only [← sq]
    exact Finset.single_le_sum (f := fun i => Cart.coord z i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)⟩

theorem size_same (z : A) : Cart.size z ≐ₖ[B] knorm z := by
  refine ⟨.of_le (Cart.size_nonneg _) (size_le z), sqB ?_⟩
  let := Fintype.ofFinite (Cart.Index A)
  rw [knorm_sq, pairZ_eq]
  exact .sum fun i _ => (by
    rw [←sq]
    exact (KBound.of_abs_le ((Cart.abs_coord_le_size z i).trans (le_abs_self _))).pow 2)

end

theorem sch_decay (h : SchwartzCap B x u) (m) (y) :
    (1 + knorm y) ^ m * (u y).abs ≲ₖ[B] x := by
  have e := h.bound m 0 y 0 (fun i => i.elim0)
  rw [iterZ_zero] at e
  rw [←knorm_kc]
  have a := Cart.size_nonneg y
  exact KBound.trans ((((join_left zero_le_one a).add ((size_same y).2.trans
    (join_right zero_le_one a))).pow m).mul (size_same (u y)).2) e

theorem sch_diff (h : SchwartzCap B x u) (i) :
    SchwartzCap B x (diff (yAxis i) u) := by
  refine ⟨h.band.difZ _, fun m n y v hv => ?_⟩
  let w : Fin (n + 1) → Y := Fin.snoc v (yAxis i)
  have hw : ∀ j, Cart.size (w j) ≤ 1 := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      simpa [w] using (size_le (yAxis i)).trans (axis_one i).le
    | cast j =>
      simpa [w] using hv j
  have e := h.bound m (n + 1) y w hw
  rw [iterZ_succ'] at e
  unfold diff
  simpa [w] using e

/-- A little cone trick for commuting the ladder derivatives past
monomials. Enlarge the class to be position-closed; show that rapid
decay persists and the enlargement is still derivative-closed. -/
inductive Hull (b : Budget) (x : K) : Test KC → Prop where
  | start {u : Test KC} : SchwartzCap b x u → Hull b x u
  | pos {u : Test KC} : Hull b x u → ∀ i, Hull b x (X i u)
  | add {u v : Test KC} : Hull b x u → Hull b x v → Hull b x (u + v)

theorem Hull.soft (h : Hull B x u) : SoftZ u := by
  induction h with
  | start hu => exact hu.band.softZ
  | pos _ _ ih => exact softX ih _
  | add _ _ hu hv => exact hu.add hv

theorem Hull.d (h : Hull B x u) (i) : Hull B x (diff (yAxis i) u) := by
  induction h with
  | start hu => exact .start (sch_diff hu i)
  | @pos u h j ih =>
    have e : diff (yAxis i) (X j u) =
        yAxis i j • u + X j (diff (yAxis i) u) :=
      funext fun y => (((HasDifZ.id (x := y) (v := yAxis i)).apply j).smul
        (h.soft.hasDifZ _ _)).difZ
    rw [e, yAxis, Pi.single_apply]
    split
    · rw [one_smul]; exact h.add (ih.pos _)
    · rw [zero_smul, zero_add]; exact ih.pos _
  | @add u v h g hu hv =>
    have e : diff (yAxis i) (u + v) = diff (yAxis i) u + diff (yAxis i) v :=
      funext fun _ => ((h.soft.hasDifZ _ _).add (g.soft.hasDifZ _ _)).difZ
    rw [e]; exact hu.add hv

theorem Hull.decay (h : Hull B x u) (m) (y) :
    (1 + knorm y) ^ m * (u y).abs ≲ₖ[B] x := by
  induction h generalizing m with
  | start hu => exact sch_decay hu _ _
  | @pos u _ i ih =>
    rw [X, abs_smulK, ←mul_assoc]
    refine KBound.trans ?_ (ih (m + 1))
    rw [pow_succ]
    exact (.mul (.mul .rfl (.of_le (abs_nonneg _)
      ((coord_le y i).trans (le_add_of_nonneg_left zero_le_one)))) .rfl)
  | @add u v _ _ hu hv =>
    refine KBound.trans ?_ ((hu m).add (hv m))
    rw [←mul_add]
    exact .mul .rfl (.of_le (KC.abs_nonneg _) (KC.abs_add_le ..))

theorem Hull.order (h : Hull B x u) (j) : sob j u ≲ₖ[B] x := by
  induction j generalizing u with
  | zero =>
    rw [zero_order h.soft]; exact l2_of_weighted h.soft (h.decay _)
  | succ j ih =>
    exact physB h.soft (l2_of_weighted h.soft (h.decay _))
      (fun i => ih (h.pos i)) (fun i => ih (h.d i))

theorem prodB {ι : Type} {s : Finset ι} {f g : ι → K}
    (h : ∀ i∈s, f i ≲ₖ[B] g i) : (∏ i∈s, f i) ≲ₖ[B] ∏ i∈s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact h.1.mul (ih h.2)

theorem schwartz : SchwartzCap B x u ↔ Band 0 u ∧ ∀ j, sob j u ≲ₖ[B] x := by
  refine ⟨fun h => ⟨h.band, (Hull.start h).order⟩,
    fun h => ⟨h.1, fun m n y v hv => ?_⟩⟩
  refine KBound.trans ?_ ((iter h.1.softZ m n y v).trans ?_)
  · rw [←knorm_kc]
    exact .mul ((KBound.of_le (add_nonneg zero_le_one (Cart.size_nonneg _))
      (add_le_add le_rfl (size_le y))).pow _) (size_same _).1
  · have e := prodB (B := B) (s := Finset.univ) (g := fun _ => 1)
      (fun i _ => (size_same (v i)).2.trans (.of_le (Cart.size_nonneg _) (hv i)))
    rw [Finset.prod_const_one] at e
    simpa only [mul_one] using (h.2 (m + n + 2)).mul e

theorem tame : LowTame u ↔ SoftZ u ∧ ∀ j, sob j u ≲ₖ[haze] 1 := by
  rw [LowTame, schwartz]
  exact ⟨fun h => ⟨h.1.softZ, h.2⟩, fun h =>
    ⟨(band_iff_price h.1 le_rfl).mpr ⟨0, fun j => by simpa using haze_price (h.2 j)⟩, h.2⟩⟩

/-! ### Product -/

theorem diff_mul (hu : SoftZ u) (hv : SoftZ v) (w : Y) :
    diff w (u * v) = diff w u * v + u * diff w v :=
  funext fun _ => ((hu.hasDifZ _ w).mul (hv.hasDifZ _ w)).difZ

theorem mul_low_left (hu : SoftZ u) (hv : SoftZ v) {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    knorm2 (u * v) ≲ₖ sob a u * sob b v :=
  (l2_factor (u := u * v) (hu.mul hv).integrableZ hv.integrableZ (c := sob a u)
    (fun y => by
      rw [Pi.mul_apply, KC.abs_mul]
      exact .mul ((absB hu y).trans (monoB hu ha)) .rfl)).trans (.mul .rfl (lowB hv _))

theorem mul_low (hu : SoftZ u) (hv : SoftZ v) {a b : ℕ} (h : 4 ≤ a + b) :
    knorm2 (u * v) ≲ₖ sob a u * sob b v := by
  by_cases ha : 2 ≤ a
  · exact mul_low_left hu hv ha b
  rw [mul_comm u, mul_comm (sob a _)]
  exact mul_low_left hv hu (by omega) a

theorem multiply (hu : SoftZ u) (hv : SoftZ v) {a b : ℕ}
    (ha : j ≤ a) (hb : j ≤ b) (h : j + 4 ≤ a + b) :
    sob j (u * v) ≲ₖ sob a u * sob b v := by
  induction j generalizing a b u v with
  | zero =>
    rw [zero_order (show SoftZ (u * v) from hu.mul hv)]
    exact mul_low hu hv h
  | succ j ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have left {u'} (h' : SoftZ u') (h'' : sob a u' ≲ₖ sob (a + 1) u) :=
          (ih h' hv (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le hb) (by omega)).trans
            (h''.mul .rfl)
        refine physB (hu.mul hv) (mul_low hu hv (by omega)) (fun i => ?_) (fun i => ?_)
        · rw [show X i (u * v) = X i u * v from funext fun y => (smul_mul_assoc _ _ _).symm]
          exact left (softX hu _) (xB hu _ _)
        · rw [diff_mul hu hv]
          exact addB ((softDiff hu _).mul hv) (hu.mul (softDiff hv _))
            (left (softDiff hu _) (diffB hu _ _))
            ((ih hu (softDiff hv _) (Nat.le_of_succ_le ha)
              (Nat.le_of_succ_le_succ hb) (by omega)).trans (.mul .rfl (diffB hv _ _)))

end

theorem provides [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
    [ArcTheory] [RenderIntegrationTheory] [ElemTheory] : SobTheory where
  sob_zero := zero_order
  sob_eq_zero := eq_zero
  sob_add_le := add_le
  sob_smul := sob_scale
  sob_smulK := sob_scaleK
  sob_mono hu _ _ := mono hu
  sob_interp := interp
  sob_kProj_le := proj
  sob_kProj_le_pow := proj_pow
  sob_tail := tail
  kCoeff_sobOp := coeff_frame
  sob_sq := sq_formula
  liftsOn_sob := lifts
  sob_integral_le := integral
  mean_sob := mean
  sob_succ := succ
  sob_kCreate := createB
  sob_kAnnih := ann
  sob_number := number
  sob_dif := dirB
  sob_coord := xB
  sob_conj := sob_conj
  sob_qRot := sob_rot
  sob_orth := sob_orth
  abs_sob := absB
  trace_sob := traceB
  moment_sob := momentB
  l1_sob := l1
  iter_sob := iter
  sob_mul hu hv j := multiply hu hv le_rfl (le_max_left ..) (by omega)
  schwartzCap_iff_sob := schwartz
  lowTame_iff_sob := tame
  band_iff_sob := band_iff_price
  price_sob := price_order

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Wt.provides

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Wt
