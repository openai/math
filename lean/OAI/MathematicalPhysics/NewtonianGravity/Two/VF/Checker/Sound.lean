module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Algorithm
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Evaluator
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Density.DensitySound

/-!
# Soundness of the fold checker

This file ties the finite verification to the analytic validation argument.
For the *checks* (including the overall certificate format `Certified`)
see `Algorithm`. Given successful checks, we need to prove the *validity*
conditions on BVPs (see `../BVPData`). With stationarity of the equilibrium,
validity suffices for existence by the solver theorem; this file need not
study actual solutions.

Layout:

* Bounds: simple magnitude arithmetic (e.g. for matrix times vector).
  Linear algebra: invertibility and bounds by strict inclusion on a box.
  Also scalar exponential bounds.
* Parametric interpretation (`Param`): fix local mass parameters on a tile.
  We have to prove bounds on an open set in the (complex) sweep variables
  and a closed real panel-time interval, using polynomial arithmetic in both
  the masses and these variables. See `../Poly` (intro and definitions).
  Our enclosures will use `Param.vars`, with the canonical nilpotent jet or
  its negative in the last argument; actual BVP data use nearby `Param.args`.
* Verification of segments and joints (`Segment.sound`).
* Bridge verification (`Bridge.sound`), including use of the density tests.
* Assembly: unroll chains, handle parameter coverage.
  `verified` proves validity throughout the rectangle given a certificate.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker
open Matrix
open OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Kronecker (scale scale_pos)

variable {α : Type} {b : Box} {v : Vars}

/-- Strict inclusion factor. -/
def η : ℝ := 65535 / 65536

theorem η_mem : η ∈ Set.Ioo 0 1 := by
  constructor <;> norm_num [η]

theorem pos_of_check {n : ℕ} (h : Nat.ble 1 n) : 0 < units n :=
  units.pos (Nat.ble_eq.mp h)

theorem le_prodUp (m n : ℕ) : units m * units n ≤ units (prodUp m n) := by
  rw [units.le_units, ← mul_assoc, units.cancel, ← units.mul, units,
    div_le_iff₀' Kronecker.scale_pos', ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Kronecker.div_succ_cover _ scale_pos)

/-! ## Bounds -/

theorem of_all3 {f} (h : all3 f) : ∀ i, f i = true := by
  simpa only [all3, Bool.and_eq_true, Fin.forall_fin_succ', Fin.forall_fin_zero, true_and] using! h

theorem of_all5 {f} (h : all5 f) : ∀ i, f i = true := by
  simpa only [all5, Bool.and_eq_true, Fin.forall_fin_succ', Fin.forall_fin_zero, true_and] using! h

theorem of_all7 {f} (h : all7 f) : ∀ i, f i = true := by
  simpa only [all7, Bool.and_eq_true, Fin.forall_fin_succ', Fin.forall_fin_zero, true_and] using! h

theorem of_allEnd {f} (h : allEnd f) : ∀ w, f w = true := by
  obtain ⟨_, _⟩ := Bool.and_eq_true_iff.mp h
  intro w
  cases w <;> assumption

theorem sum7_rel [Add α] {p : State α} {x : State Jet}
    (R : α → Jet → Prop)
    (add : ∀ {a b x y}, R a x → R b y → R (a + b) (x + y))
    (h : ∀ i, R (p i) (x i)) :
    R (sum7 p) (∑ i, x i) := by
  rw [Fin.sum_univ_seven]
  exact add (add (add (add (add (add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)

/-- A magnitude bound is guaranteed if `ok`. -/
def Covers (p : Bound) (x : Jet) : Prop :=
  p.ok → ‖x‖ ≤ units p.val

namespace Covers
variable {p q : Bound} {x y : Jet}

theorem lit {r : ℕ} (h : ‖x‖ ≤ units r) : Covers (.lit r) x :=
  fun _ ↦ h

theorem cap {p : Poly b} (hb : b.Good) (hv : v.Valid) (h : Encl v p x) :
    Covers (cap p) x :=
  h.mag hb hv

theorem add (h : Covers p x) (k : Covers q y) : Covers (p + q) (x + y) := by
  intro ok
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp ok
  exact (norm_add_le _ _).trans
    ((add_le_add (h u) (k v)).trans_eq (units.add ..).symm)

theorem neg (h : Covers p x) : Covers p (-x) := by
  intro ok
  rw [norm_neg]
  exact h ok

theorem sub (h : Covers p x) (k : Covers q y) : Covers (p + q) (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Covers p x) (k : Covers q y) : Covers (p * q) (x * y) := by
  intro ok
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp ok
  exact (norm_mul_le _ _).trans
    ((mul_le_mul (h u) (k v) (norm_nonneg _) (units.nonneg _)).trans (le_prodUp ..))

theorem inside (h : Covers p x) {r} (test : p.inside r) : ‖x‖ ≤ η * units r := by
  obtain ⟨ok, t⟩ := Bool.and_eq_true_iff.mp test
  refine (h ok).trans ?_
  have a := units.mono (Nat.ble_eq.mp t)
  rw [units.mul, units.mul, Nat.cast_ofNat, Nat.cast_ofNat] at a
  rwa [η, div_mul_eq_mul_div, le_div_iff₀' (by norm_num)]

end Covers

def CoversVec (p : State Bound) (x : State Jet) : Prop :=
  ∀ i, Covers (p i) (x i)

namespace CoversVec
variable {p q : State Bound} {x y : State Jet} {r : State ℕ}

theorem add (h : CoversVec p x) (k : CoversVec q y) : CoversVec (p + q) (x + y) :=
  fun i ↦ (h i).add (k i)

theorem sub (h : CoversVec p x) (k : CoversVec q y) : CoversVec (p + q) (x - y) :=
  fun i ↦ (h i).sub (k i)

theorem lits (h : Fits (units ∘ r) x) : CoversVec (lits r) x :=
  fun i ↦ .lit (h i)

theorem inside (h : CoversVec p x) (test : inside p r) : ∀ i, ‖x i‖ ≤ η * units (r i) :=
  fun i ↦ (h i).inside (of_all7 test i)

theorem fits (h : CoversVec p x) (test : Checker.inside p r) : Fits (units ∘ r) x :=
  fun i ↦ (h.inside test i).trans (mul_le_of_le_one_left (units.nonneg _) η_mem.2.le)

end CoversVec

def CoversMat (P : Mat Bound) (A : Mat Jet) : Prop :=
  ∀ i j, Covers (P i j) (A i j)

theorem CoversMat.mv {P A p x} (h : CoversMat P A) (k : CoversVec p x) :
    CoversVec (mv P p) (A *ᵥ x) := fun i ↦
  sum7_rel Covers Covers.add (fun j ↦ (h i j).mul (k j))

def EnclMat (v : Vars) (P : Mat (Poly b)) (A : Mat Jet) : Prop :=
  ∀ i j, Encl v (P i j) (A i j)

namespace EnclMat
variable {P Q : Mat (Poly b)} {A B : Mat Jet}

theorem entries (h : EnclMat v P A) (hb : b.Good) (hv : v.Valid) :
    CoversMat (entries P) A :=
  fun i j ↦ .cap hb hv (h i j)

theorem mm (h : EnclMat v P A) (k : EnclMat v Q B) :
    EnclMat v (mm P Q) (A * B) := fun i j ↦
  sum7_rel (Encl v) Encl.add (fun l ↦ (h i l).mul (k l j))

theorem idSub (h : EnclMat v P A) : EnclMat v (idSub P) (1 - A) := by
  intro i j
  rw [Checker.idSub, Matrix.sub_apply, Matrix.one_apply]
  refine .sub ?_ (h i j)
  split
  · exact .one
  · exact .zero

end EnclMat

/-! ## Invertibility from an approximate inverse -/

section Inverse

theorem fits_zero (r : State ℕ) : Fits (units ∘ r) 0 :=
  fun _ ↦ (norm_zero (E := Jet)).trans_le (units.nonneg _)

variable {r : State ℝ}

/-- Scale to the boundary of a box. -/
theorem boundary (hr : ∀ i, 0 < r i) {x : State Jet} (hx : x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ Fits r (a • x) ∧ ∃ i, ‖(a • x) i‖ = r i := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j ↦ ‖x j‖ / r j)
  let s := ‖x i‖ / r i
  have hs : 0 < s := by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := not_forall.mp (fun h ↦ hx (funext h))
    exact (div_pos (norm_pos_iff.mpr hj) (hr j)).trans_le (hi j)
  have ha := inv_pos.mpr hs
  refine ⟨s⁻¹, ha, fun j ↦ ?_, i, ?_⟩
  · rw [Pi.smul_apply, norm_smul_of_nonneg ha.le, inv_mul_le_iff₀ hs]
    exact (div_le_iff₀ (hr _)).mp (hi j)
  · rw [Pi.smul_apply, norm_smul_of_nonneg ha.le, inv_mul_eq_iff_eq_mul₀ hs.ne']
    exact (div_mul_cancel₀ _ (hr i).ne').symm

theorem isUnit_of_kernel {A : Mat Jet} (h : ∀ x, A *ᵥ x = 0 → x = 0) :
    IsUnit A := by
  have : FiniteDimensional ℂ Jet := FiniteDimensional.of_surjective Jet.pairCLM.toLinearMap
    (fun x ↦ ⟨(x.fst, x.snd), rfl⟩)
  let f := (toLin' A).restrictScalars ℂ
  have inj : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  exact mulVec_surjective_iff_isUnit.mp
    ((LinearMap.injective_iff_surjective (f := f)).mp inj)

variable {A B : Mat Jet}

/-- If `1-B*A` maps a box strictly into itself, both matrices are invertible. -/
theorem isUnit_of_approx (hr : ∀ i, 0 < r i)
    (test : ∀ x, Fits r x → ∀ i, ‖((1 - B * A) *ᵥ x) i‖ ≤ η * r i) :
    IsUnit B ∧ IsUnit A := by
  refine IsUnit.mul_iff.mp (isUnit_of_kernel ?_)
  intro x hx
  by_contra h
  obtain ⟨a, _, ha, i, hi⟩ := boundary hr h
  have k := test _ ha i
  rw [sub_mulVec, one_mulVec, mulVec_smul, hx, smul_zero, sub_zero, hi] at k
  exact not_lt_of_ge k (mul_lt_of_lt_one_left (hr i) η_mem.2)

/-- Simultaneous pullback of bounds: `A⁻¹` maps box `s` into box `r`.
A hypothetical violator can be scaled down onto the boundary of box
`r`, so we only need strict inclusion on the boundary. -/
theorem pullback {r s : State ℕ} (hr : ∀ i, 0 < units (r i))
    (test : ∀ x, Fits (units ∘ r) x → ∀ y, Fits (units ∘ s) y →
      ∀ i, ‖(B *ᵥ y + (1 - B * A) *ᵥ x : State Jet) i‖ ≤ η * units (r i)) :
    IsUnit A ∧ ∀ x, Fits (units ∘ s) (A *ᵥ x) → Fits (units ∘ r) x := by
  constructor
  · refine (isUnit_of_approx (B := B) hr (fun x hx ↦ ?_)).2
    have h := test x hx 0 (fits_zero _)
    rwa [mulVec_zero, zero_add] at h
  intro x hx
  by_cases h : x = 0
  · exact h.symm ▸ fits_zero r
  obtain ⟨a, ha, fit, i, hi⟩ := boundary hr h
  rcases le_total 1 a with ha' | ha'
  · intro j
    have h := fit j
    rw [Pi.smul_apply, norm_smul_of_nonneg ha.le] at h
    exact (le_mul_of_one_le_left (norm_nonneg _) ha').trans h
  · have hs : Fits (units ∘ s) (A *ᵥ (a • x)) := by
      intro j
      rw [mulVec_smul, Pi.smul_apply, norm_smul_of_nonneg ha.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans (hx j)
    have k := test _ fit _ hs i
    rw [sub_mulVec, one_mulVec, mulVec_mulVec, add_sub_cancel, hi] at k
    exact False.elim ((mul_lt_of_lt_one_left (hr i) η_mem.2).not_ge k)

end Inverse

/-! ## Exponential bounds -/

namespace Flow
open Lane Real

theorem exp_hint {x : ℝ} {e : ℕ} (h : 1 ≤ units e * (1 - x)) :
    exp x ≤ units e := by
  have k := h.trans (mul_le_mul_of_nonneg_left (one_sub_le_exp_neg x) (units.nonneg _))
  rwa [exp_neg, le_mul_inv_iff₀ (exp_pos _), one_mul] at k

theorem phi_base {a c : ℝ} (h₀ : 1 ≤ c) (h₂ : exp (2 * a) ≤ c) :
    phi a ≤ 2 * c := by
  rw [← J_two]
  calc
    J a 2 ≤ ∫ _ : ℝ in 0..2, c := by
      refine intervalIntegral.integral_mono_on zero_le_two
        ((exp_cont _).intervalIntegrable ..) intervalIntegrable_const ?_
      intro t ht
      rcases le_total a 0 with ha | ha
      · exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha ht.1)).trans h₀
      · rw [mul_comm] at h₂
        exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha)).trans h₂
    _ = 2 * c := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem phi_double (a : ℝ) :
    phi (a + a) = phi a * ((1 + exp (2 * a)) / 2) := by
  by_cases ha : a = 0
  · rw [ha, add_zero, mul_zero, exp_zero, one_add_one_eq_two, div_self two_ne_zero, mul_one]
  have h : a + a ≠ 0 := two_mul a ▸ mul_ne_zero two_ne_zero ha
  rw [phi, ite_eq_right h, phi, ite_eq_right ha, mul_add, exp_add, ← two_mul a,
    div_mul_div_comm, mul_comm a 2]
  ring

theorem half_step (m : ℕ) :
    (1 + units m) / 2 ≤ units ((scale + m) / 2 + 1) := by
  have h := units.mono (Kronecker.div_succ_cover (scale + m) (n := 2) (by decide))
  rw [units.add, units.scale, units.mul, Nat.cast_ofNat] at h
  exact (div_le_iff₀' zero_lt_two).mpr h

theorem grow_spec (n e : ℕ) (a : ℝ) (h : exp (2 / 2 ^ n * a) ≤ units e) :
    exp (2 * a) ≤ units (grow e n).1 ∧ phi a ≤ units (grow e n).2 := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, div_one] at h
    refine ⟨h, ?_⟩
    change phi a ≤ units (2 * max scale e)
    rw [units.mul, Nat.cast_ofNat]
    exact phi_base (units.scale ▸ units.mono (le_max_left ..))
      (h.trans (units.mono (le_max_right ..)))
  | succ n ih =>
    rw [pow_succ, div_mul_eq_div_div, div_mul_eq_mul_div, mul_div_assoc] at h
    obtain ⟨he, hp⟩ := ih _ h
    rw [← add_halves a, phi_double, mul_add, exp_add]
    refine ⟨(mul_le_mul he he (exp_pos _).le (units.nonneg _)).trans (le_prodUp ..), ?_⟩
    have hh := (div_le_div_of_nonneg_right (add_le_add le_rfl he) zero_le_two).trans
      (half_step _)
    exact (mul_le_mul hp hh (div_nonneg (add_nonneg zero_le_one (exp_pos _).le) zero_le_two)
      (units.nonneg _)).trans (le_prodUp ..)

/-- Soundness of the test with signed rate `a`. -/
theorem envelope {p : Poly b} {a : ℝ} {e input output force : ℕ}
    (hb : b.Good) (hv : v.Valid) (ha : Encl v p (Jet.ofReal a))
    (ok : test p e input output force) :
    exp (2 * a) * units input + phi a * units force ≤ units output := by
  obtain ⟨sign, total⟩ := Bool.and_eq_true_iff.mp ok
  have hp : 0 < units e * (1 - units shortTime * a) - 1 := by
    change (Jet.ofReal (units e * (1 - units shortTime * a) - 1)).Pos
    rw [map_sub, map_mul, map_sub, map_mul, map_one]
    exact Encl.pos (.sub (.mul (.lit _) (.sub .one (.mul (.lit _) ha))) .one) hb hv sign
  have h := exp_hint (sub_pos.mp hp).le
  have time : units shortTime = 2 / 2 ^ levels := by
    norm_num [units, shortTime, levels, scale, Kronecker.prec]
  rw [time] at h
  obtain ⟨he, hf⟩ := grow_spec _ _ _ h
  refine le_trans ?_ (units.mono (Nat.ble_eq.mp total))
  rw [units.add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right he (units.nonneg _)).trans (le_prodUp ..))
    ((mul_le_mul_of_nonneg_right hf (units.nonneg _)).trans (le_prodUp ..))

end Flow

/-! ## Parametric interpretation -/

/-- Fix a cell and local coordinates for the masses. -/
structure Param where
  cell : Cell
  m : ℝ
  y : ℝ
  hm : |m| ≤ 1
  hy : |y| ≤ 1

namespace Param

def warp (l r w x : ℝ) :=
  (2 : ℝ)⁻¹ * (l * (1 - x) + r * (1 + x)) + (1 - x * x) * w

def massEval (p : Param) (f : Packed b) :=
  f.evalMass p.m p.y

def params (p : Param) : Model ℝ :=
  let M := warp (units 0) (units (scale / 2)) (p.massEval p.cell.warpM) p.m
  let l := p.cell.lower.eval units M
  let r := p.cell.upper.eval units M
  model M (warp l r (p.massEval p.cell.warpY) p.y)

def q (p : Param) : Model Jet := p.params.lift

theorem warp_hits {l r : ℝ} {f : ℝ → ℝ} (hf : Continuous f) {u}
    (hu : u ∈ Set.Icc l r) :
    ∃ x ∈ interval, warp l r (f x) x = u := by
  have h : Continuous (fun x ↦ warp l r (f x) x) := by
    unfold warp
    fun_prop
  have a : warp l r (f (-1)) (-1) = l := by unfold warp; ring
  have b : warp l r (f 1) 1 = r := by unfold warp; ring
  apply intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) h.continuousOn
  rwa [a, b]

/-- Coverage uses a triangular warp: the first map is independent of the second input. -/
theorem covers {c : Cell} {M Y}
    (hM : M ∈ Set.Icc (units 0) (units (scale / 2)))
    (hY : Y ∈ Set.Icc (c.lower.eval units M) (c.upper.eval units M)) :
    ∃ p : Param, p.cell = c ∧ p.params = model M Y := by
  obtain ⟨m, hm, e⟩ := warp_hits
    (c.warpM.continuous_evalMass continuous_id' (continuous_const (y := 0))) hM
  obtain ⟨y, hy, f⟩ := warp_hits
    (c.warpY.continuous_evalMass (continuous_const (y := m)) continuous_id') hY
  rw [c.warpM.evalMass_y rfl m 0 y] at e
  subst M
  exact ⟨⟨c, m, y, abs_le.mpr hm, abs_le.mpr hy⟩, rfl, congrArg (model _) f⟩

theorem edge_encl (f : Edge) {m : Poly b} {x : ℝ} (h : Encl v m (Jet.ofReal x)) :
    Encl v (f.eval Poly.lit m) (Jet.ofReal (f.eval units x)) := by
  unfold Edge.eval
  induction f with
  | nil =>
    rw [List.foldr_nil, List.foldr_nil, map_zero]
    exact .zero
  | cons n f ih =>
    simp only [List.foldr_cons, map_add, map_sub, map_mul, map_one]
    exact .add (.sub (.lit _) (.lit _))
      (.mul ih (.sub (.add (.add h h) (.add h h)) .one))

theorem chart_encl {l r w x : Poly b} {l' r' u z : ℝ}
    (hl : Encl v l (Jet.ofReal l')) (hr : Encl v r (Jet.ofReal r'))
    (hw : Encl v w (Jet.ofReal u)) (hx : Encl v x (Jet.ofReal z)) :
    Encl v (Cell.chart l r w x) (Jet.ofReal (warp l' r' u z)) := by
  simp only [warp, map_add, map_sub, map_mul, map_one]
  rw [← Algebra.smul_def]
  exact .add
    (.half (.add (.mul hl (.sub .one hx)) (.mul hr (.add .one hx))))
    (.mul (.sub .one (.mul hx hx)) hw)

end Param

theorem mass_good (hb : b.Good) : (mass b).Good := by
  have h : Kronecker.Len 1 := ⟨by decide, by decide⟩
  exact ⟨hb.m, hb.y, h, h⟩

/-- Sweep with small variables bounded by the drift limit. -/
def base := sweepBase driftLimit

variable {z : Sweep ℂ} {t : ℝ}

theorem center_mem {s : ℂ} (hs : ‖s‖ < 1) : ((s, 0), 0) ∈ base.s :=
  ⟨hs, norm_zero.trans_lt driftLimit_pos, norm_zero.trans_lt driftLimit_pos⟩

theorem jump_bound (hz : z ∈ base.s) (i) : ‖jumpJet z i‖ ≤ units 1 := by
  rw [jumpJet, norm_algebraMap']
  exact (norm_le_pi_norm z.2 i).trans (hz.2.2.le.trans driftLimit_le)

theorem zero_mem_interval : 0 ∈ interval := ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩

namespace Param

open Density (nil)

variable (p : Param)

/-- Centered variables used in enclosure arithmetic. -/
def vars (flip : Bool) (z : Sweep ℂ) (t : ℝ) : Vars :=
  ⟨Jet.ofReal p.m, Jet.ofReal p.y, sJet z, Jet.ofReal t, cond flip (-nil) nil⟩

/-- Actual arguments for evaluating input polynomials. -/
def args (flip : Bool) (z : Sweep ℂ) (t : ℝ) : Vars :=
  { p.vars flip z t with h := cond flip (-hJet z) (hJet z) }

theorem valid (flip) (hz : z ∈ base.s) (ht : t ∈ interval) : (p.vars flip z t).Valid := by
  have h : (p.vars false z t).Valid :=
    ⟨(norm_algebraMap' Jet p.m).trans_le p.hm,
      (norm_algebraMap' Jet p.y).trans_le p.hy,
      (norm_algebraMap' Jet z.1.1).trans_le hz.1.le,
      (norm_algebraMap' Jet t).trans_le (abs_le.mpr ht),
      Density.nil_norm.le, Density.nil_sq⟩
  cases flip
  · exact h
  · exact h.flip

theorem reg_args (flip t) : Vars.Reg base (fun z ↦ p.args flip z t) := by
  refine ⟨.ofReal _, .ofReal _, sJet_reg, .ofReal _, ?_⟩
  cases flip
  · exact hJet_reg
  · exact hJet_reg.neg

theorem drift (flip) (hz : z ∈ base.s) (t) :
    ‖(p.args flip z t).h - (p.vars flip z t).h‖ ≤ driftLimit := by
  have h : ‖hJet z - nil‖ ≤ driftLimit := by
    simpa only [Jet.norm_def, Jet.fst_sub, Jet.snd_sub, hJet, nil, Jet.fst_pair, Jet.snd_pair,
      sub_zero, sub_self, norm_zero, add_zero] using hz.2.1.le
  cases flip
  · exact h
  · change ‖-hJet z - -nil‖ ≤ driftLimit
    rwa [← neg_sub', norm_neg]

theorem encl_source (flip) (hz : z ∈ base.s) (t) (x : Packed b) :
    Encl (p.vars flip z t) (source x) (x.eval (p.args flip z t)) :=
  x.encl_shift (p.drift flip hz t)

theorem encl_sourceDt (flip) (hz : z ∈ base.s) (t) (x : Packed b) :
    Encl (p.vars flip z t) (sourceDt x) (x.evalDt (p.args flip z t)) :=
  x.encl_dt_shift (p.drift flip hz t)

variable (flip : Bool) (z : Sweep ℂ) (t : ℝ)

theorem encl_massPart {m y : ℕ} (x : Packed ⟨m, y, 1, 1⟩) :
    Encl (p.vars flip z t) (massPart x) (Jet.ofReal (p.massEval x)) :=
  x.encl_mass rfl rfl rfl rfl

theorem encl_q (b) (i) :
    Encl (p.vars flip z t) (p.cell.q b i) (p.q i) := by
  have hx : xBox.Good := Box.ok_iff.mp (by decide)
  have hy : xyBox.Good := Box.ok_iff.mp (by decide)
  unfold Cell.q
  refine .resize ?_ hy
  have hm := (chart_encl (.lit 0) (.lit (scale / 2))
    (p.encl_massPart flip z t p.cell.warpM) Encl.varM).resize (b := xyBox) hx
  exact encl_model p.cell.hints hm
    (chart_encl (edge_encl _ hm) (edge_encl _ hm)
      (p.encl_massPart flip z t p.cell.warpY) Encl.varY) i

theorem encl_eqm (b) (i) :
    Encl (p.vars flip z t) (p.cell.eqm b i) (equilibrium p.q i) :=
  encl_equilibrium (fun _ ↦ ⟨0⟩) (p.encl_q flip z t b) i

end Param
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker

/-!
## Verification of segments and joints

See `Algorithm` (checks) and `../BVPData` (validity conditions to prove).

For panel verification:

* `basic`: scalar lanes, and test the inverse of the frame to pull back
  bounds in the moving frame to state-error bounds.
* `high`: high degree enclosures to prove defect bounds and positivity.
* `forcing`: check the remaining forcing bounds at lower degree, using
  a secant matrix and the defect bounds.

We use one fixed `flip` (whether we negate the last polynomial argument)
over the chain.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Segment
open Matrix

variable (l : Segment) (a : Param) (flip : Bool)

def lane (i : Index) : Lane where
  stable := stable i
  rate := a.massEval (l.rate i)
  radius := units (l.radius i)
  left := units (l.left i)
  right := units (l.right i)
  force := units (l.force i)

def offset (z : Sweep ℂ) (t : ℝ) (i : Index) :=
  cond l.tail 0 ((l.dx i).eval (a.args flip z t))

def offsetDt (z : Sweep ℂ) (t : ℝ) (i : Index) :=
  cond l.tail 0 ((l.dx i).evalDt (a.args flip z t))

/-- Read the input polynomials as analytic panel data.
For `X`, we offset from the equilibrium. -/
def panel : Panel where
  dt := a.massEval l.dt
  X z t := equilibrium a.q + l.offset a flip z t
  dX := l.offsetDt a flip
  P z t i j := (l.p i j).eval (a.args flip z t)
  dP z t i j := (l.p i j).evalDt (a.args flip z t)
  lane := l.lane a
  errorBound := ∑ i, units (l.r i)

theorem tail_eq (h : l.tail) (z t) :
    (l.panel a flip).X z t = equilibrium a.q := by
  funext i
  change equilibrium a.q i + l.offset a flip z t i = _
  rw [offset, h, Bool.cond_true, add_zero]

theorem good (h : l.basic) : l.hi.Good ∧ l.lo.Good := by
  simp only [basic, Bool.and_eq_true, Box.ok_iff] at h
  exact h.1.1.1.1

theorem offset_deriv (z t i) :
    HasDerivAt (fun r ↦ l.offset a flip z r i) (l.offsetDt a flip z t i) t := by
  unfold offset offsetDt
  cases l.tail
  · exact (l.dx i).deriv_real (a.args flip z t) t
  · exact hasDerivAt_const _ _

theorem encl_dur (z t) :
    Encl (a.vars flip z t) l.dur (Jet.ofReal (l.panel a flip).dt) :=
  a.encl_massPart flip z t l.dt

theorem encl_lam (z t i) :
    Encl (a.vars flip z t) (l.lam i) (Jet.ofReal (l.lane a i).rate) :=
  a.encl_massPart flip z t (l.rate i)

variable {z : Sweep ℂ}

theorem encl_delta (hz : z ∈ base.s) (t i) :
    Encl (a.vars flip z t) (l.delta i) (l.offset a flip z t i) := by
  unfold delta offset
  cases l.tail
  · exact a.encl_source flip hz t (l.dx i)
  · exact .zero

theorem encl_dX (hz : z ∈ base.s) (t i) :
    Encl (a.vars flip z t) (l.dX i) ((l.panel a flip).dX z t i) := by
  change Encl _ _ (l.offsetDt _ _ _ _ _)
  unfold dX offsetDt
  cases l.tail
  · exact a.encl_sourceDt flip hz t (l.dx i)
  · exact .zero

theorem encl_P (hz : z ∈ base.s) (t) :
    EnclMat (a.vars flip z t) l.P ((l.panel a flip).P z t) :=
  fun i j ↦ a.encl_source flip hz t (l.p i j)

/-! ### Basic tests -/

theorem right_le (i) : units (l.right i) ≤ units (l.radius i) :=
  units.mono (le_max_right ..)

theorem setup (h : l.basic) :
    0 < (l.panel a flip).dt ∧ ∀ i, (l.lane a i).Valid := by
  obtain ⟨hhi, hlo⟩ := l.good h
  simp only [basic, Bool.and_eq_true, and_assoc] at h
  obtain ⟨_, _, dur, _, flow, _⟩ := h
  -- Duration and rates are independent of the sweep variables and time;
  -- use their enclosures at zero.
  let z : Sweep ℂ := ((0, 0), 0)
  have hz : z ∈ base.s := center_mem (norm_zero.trans_lt zero_lt_one)
  have hv := a.valid flip hz zero_mem_interval
  refine ⟨(l.encl_dur a flip z 0).pos (mass_good hhi) hv dur, fun i ↦ ?_⟩
  have test := of_all7 flow i
  simp only [laneTest, Bool.and_eq_true] at test
  obtain ⟨⟨hp, hp'⟩, test⟩ := test
  refine ⟨pos_of_check hp, pos_of_check hp', units.nonneg _,
    units.mono (le_max_left ..), l.right_le i, ?_⟩
  have he := l.encl_lam a flip z 0 i
  have hn := he.neg.congr (map_neg _ _).symm
  revert test
  unfold lane
  cases stable i
  · exact fun t ↦ Flow.envelope (mass_good hlo) hv hn t
  · exact fun t ↦ Flow.envelope (mass_good hlo) hv he t

variable {t : ℝ}

theorem inverse (h : l.basic) (hz : z ∈ base.s) (ht : t ∈ interval) :
    let L := l.panel a flip
    IsUnit (L.P z t) ∧ ∀ e, Fits L.radius (L.P z t *ᵥ e) → Fits (units ∘ l.r) e := by
  have hb := (l.good h).2
  simp only [basic, Bool.and_eq_true, and_assoc] at h
  obtain ⟨_, _, _, pos, _, test⟩ := h
  let Q : Mat Jet := fun i j ↦ (l.inv i j).eval (a.args flip z t)
  have hQ : EnclMat (a.vars flip z t) l.Q Q :=
    fun i j ↦ a.encl_source flip hz t (l.inv i j)
  refine pullback (s := l.radius) (B := Q) (fun i ↦ pos_of_check (of_all7 pos i)) ?_
  intro x hx y hy
  have hv := a.valid flip hz ht
  have hI := (hQ.mm (l.encl_P a flip hz t)).idSub
  exact (((hQ.entries hb hv).mv (.lits hy)).add
    ((hI.entries hb hv).mv (.lits hx))).inside test

/-! ### Forcing estimate -/

def defectAt (L : Panel) (q : Model Jet) (z t) :=
  L.dt • rhs q (L.X z t) - L.dX z t

def rateMat (L : Panel) (z : Sweep ℂ) (t : ℝ) : Mat Jet :=
  fun i ↦ (L.lane i).rate • L.P z t i

def errorMat (L : Panel) (z t) (A : Mat Jet) :=
  L.dP z t + L.P z t * (L.dt • A) - rateMat L z t

/-- With secant `A`, split forcing into defect and error terms. -/
theorem forcing_eq {q : Model Jet} {e : State Jet} (L : Panel) {A : Mat Jet}
    (h : rhs q (L.X z t + e) - rhs q (L.X z t) = A *ᵥ e) :
    L.forcing q z t e = L.P z t *ᵥ defectAt L q z t + errorMat L z t A *ᵥ e := by
  have d : L.dt • rhs q (L.X z t + e) - L.dX z t =
      defectAt L q z t + (L.dt • A) *ᵥ e := by
    rw [smul_mulVec, ← h, smul_sub, defectAt]
    abel
  funext i
  have w : (rateMat L z t *ᵥ e) i = (L.lane i).rate • (L.P z t *ᵥ e) i :=
    smul_dotProduct ..
  rw [Panel.forcing, d, mulVec_add, mulVec_mulVec, errorMat,
    sub_mulVec, add_mulVec, ← w]
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

theorem encl_smul {b : Box} {v : Vars} {p q : Poly b} {x : ℝ} {y : Jet}
    (h : Encl v p (Jet.ofReal x)) (k : Encl v q y) :
    Encl v (p * q) (x • y) :=
  (h.mul k).congr (Algebra.smul_def ..).symm

theorem defect_bound (hb : l.hi.Good) (check : l.high a.cell)
    (hz : z ∈ base.s) (ht : t ∈ interval) :
    let L := l.panel a flip
    Fits (units ∘ l.defect) (defectAt L a.q z t) ∧
    ∀ e, Fits (units ∘ l.r) e → ((L.X z t + e) 0).Pos := by
  intro L
  obtain ⟨sign, test⟩ := Bool.and_eq_true_iff.mp check
  have hv := a.valid flip hz ht
  have hx (i) : Encl (a.vars flip z t) (l.approx a.cell i) (L.X z t i) :=
    (a.encl_eqm flip z t l.hi i).add (l.encl_delta a flip hz t i)
  constructor
  · have f := encl_rhs l.hints (a.encl_q flip z t l.hi) hx
    refine CoversVec.fits (fun i ↦ Covers.cap hb hv ?_) test
    exact .sub
      (encl_smul ((l.encl_dur a flip z t).resize (mass_good hb)) (f i))
      (l.encl_dX a flip hz t i)
  · exact fun _ he ↦ ((hx 0).pad_add (he 0)).pos hb hv sign

theorem forcing_bound (hhi : l.hi.Good) (hlo : l.lo.Good) (check : l.forcing a.cell)
    (hz : z ∈ base.s) (ht : t ∈ interval) {e} (he : Fits (units ∘ l.r) e) :
    let L := l.panel a flip
    Fits (units ∘ l.defect) (defectAt L a.q z t) →
    RHSRegular a.q (L.X z t + e) ∧
    ∀ i, ‖L.forcing a.q z t e i‖ ≤ η * (L.lane i).force := by
  intro L hd
  obtain ⟨ok, test⟩ := Bool.and_eq_true_iff.mp check
  let v := a.vars flip z t
  have hv : v.Valid := a.valid flip hz ht
  -- Secant for rhs from X to X + e.
  have hx (i) := (a.encl_eqm flip z t l.lo i).add ((l.encl_delta a flip hz t i).resize hhi)
  obtain ⟨reg, _, A, hA, eq⟩ :=
    secant_rhs (x := L.X z t + e) (y := L.X z t)
      _ _ hlo hv (a.encl_q flip z t l.lo)
      (fun i ↦ (hx i).pad_add (he i)) (fun i ↦ (hx i).pad_self _) (of_all7 ok)
  rw [add_sub_cancel_left] at eq
  -- Error matrix.
  have hP := l.encl_P a flip hz t
  have hE : EnclMat v (l.E a.cell) (errorMat L z t A) := by
    have hdA : EnclMat v
        (fun i j ↦ l.dur.resize l.lo * (l.linearize a.cell i).d j)
        (L.dt • A) := fun i j ↦
      encl_smul ((l.encl_dur a flip z t).resize (mass_good hhi)) (hA i j)
    exact fun i j ↦
      .sub
        (.add (a.encl_sourceDt flip hz t (l.p i j)) (hP.mm hdA i j))
        (encl_smul ((l.encl_lam a flip z t i).resize (mass_good hlo)) (hP i j))
  -- Combine with high-degree defect bound.
  refine ⟨reg, ?_⟩
  rw [forcing_eq L eq]
  exact (((hP.entries hlo hv).mv (.lits hd)).add
    ((hE.entries hlo hv).mv (.lits he))).inside test

/-! ### Putting together a panel -/

theorem valid (hb : l.basic) (hd : l.high a.cell) (hf : l.forcing a.cell) :
    (l.panel a flip).Valid a.q driftLimit η where
  pos := (l.setup a flip hb).1
  lane := (l.setup a flip hb).2
  stable _ := rfl
  test z hz t ht := by
    obtain ⟨hhi, hlo⟩ := l.good hb
    obtain ⟨unit, pull⟩ := l.inverse a flip hb hz ht
    refine ⟨unit, fun e bound ↦ ?_⟩
    have he := pull e bound
    obtain ⟨defect, sign⟩ := l.defect_bound a flip hhi hd hz ht
    obtain ⟨reg, force⟩ := l.forcing_bound a flip hhi hlo hf hz ht he defect
    exact ⟨reg, sign e he, fun i ↦ (he i).trans
      (Finset.single_le_sum (fun j _ ↦ units.nonneg (l.r j)) (Finset.mem_univ i)), force⟩
  derivX z _ t _ i :=
    ((l.offset_deriv a flip z t i).const_add _).hasDerivWithinAt
  contdX z _ i := by
    change ContinuousOn (fun t ↦ l.offsetDt a flip z t i) _
    unfold offsetDt
    cases l.tail
    · exact ((l.dx i).continuous_evalDt (a.args flip z 0)).continuousOn
    · exact continuousOn_const
  regX t _ i := by
    change base.Reg (fun z ↦ equilibrium a.params.lift i + l.offset a flip z t i)
    rw [equilibrium_lift]
    refine .add (.ofReal _) ?_
    unfold offset
    cases l.tail
    · exact (l.dx i).reg_eval (a.reg_args flip t)
    · exact .zero
  regdX t _ i := by
    change base.Reg (fun z ↦ l.offsetDt a flip z t i)
    unfold offsetDt
    cases l.tail
    · exact (l.dx i).reg_evalDt (a.reg_args flip t)
    · exact .zero
  derivP z _ t _ i j :=
    ((l.p i j).deriv_real (a.args flip z t) t).hasDerivWithinAt
  contdP z _ i j :=
    ((l.p i j).continuous_evalDt (a.args flip z 0)).continuousOn
  regP t _ i j := (l.p i j).reg_eval (a.reg_args flip t)
  regdP t _ i j := (l.p i j).reg_evalDt (a.reg_args flip t)

/-! ### Joints -/

theorem encl_edgeDelta (h : l.hi.Good) (hz : z ∈ base.s) (right i) :
    Encl (a.vars flip z 0) (l.edgeDelta right i)
      (l.offset a flip z (cond right 1 (-1)) i) :=
  .edge (l.encl_delta a flip hz _ _) h

theorem encl_edgeP (h : l.lo.Good) (hz : z ∈ base.s) (right) :
    EnclMat (a.vars flip z 0) (l.edgeP right)
      ((l.panel a flip).P z (cond right 1 (-1))) :=
  fun _ _ ↦ .edge (l.encl_P a flip hz _ _ _) h

theorem covers_difference {v : Vars} {b c : Box} {p : Poly b} {q : Poly c} {x y : Jet}
    (hb : b.Good) (hc : c.Good) (hv : v.Valid)
    (h : Encl v p x) (k : Encl v q y) :
    Covers (difference p q) (x - y) := by
  have len {m n} (hm : Kronecker.Len m) (hn : Kronecker.Len n) : Kronecker.Len (max m n) :=
    ⟨hm.1.trans_le (le_max_left ..), max_le hm.2 hn.2⟩
  have hu : (union b c).Good :=
    ⟨len hb.m hc.m, len hb.y hc.y, len hb.s hc.s, len hb.t hc.t⟩
  exact .cap hu hv ((h.resize hb).sub (k.resize hc))

theorem matchSign_encl {v : Vars} {b : Box} {p : Poly b} {x : Jet}
    (h : Encl v p x) (i) : Encl v (l.matchSign i p) (l.matchSign i x) := by
  unfold matchSign
  split
  · exact h.neg
  · exact h

/-- Re-index and sign the old frame coordinates (possible quarter-turn). -/
def align (x : State Jet) (i) := l.matchSign i (x (l.matchIndex i))

theorem norm_align (x : State Jet) (i) : ‖l.align x i‖ = ‖x (l.matchIndex i)‖ := by
  unfold align matchSign
  split
  · exact norm_neg _
  · rfl

theorem align_zero (x : State Jet) : l.align x 0 = x 0 := by
  unfold align matchSign matchIndex
  cases l.tail <;> rfl

def alignMat (A : Mat Jet) : Mat Jet :=
  fun i j ↦ l.matchSign i (A (l.matchIndex i) j)

theorem align_mulVec (A : Mat Jet) (x) : l.align (A *ᵥ x) = l.alignMat A *ᵥ x := by
  funext i
  change l.matchSign _ (_ ⬝ᵥ x) = (fun j ↦ l.matchSign i (A (l.matchIndex i) j)) ⬝ᵥ x
  unfold matchSign
  split
  · exact (neg_dotProduct ..).symm
  · rfl

variable {n : Segment}

/-- The coordinate mismatch is a sum from the changes of base point
and frame, respectively. -/
theorem covers_jump (hl : l.basic) (hn : n.basic) (hz : z ∈ base.s)
    {e} (he : Fits (units ∘ l.r) e) :
    let L := l.panel a flip
    let N := n.panel a flip
    CoversVec (l.jump n) (L.cross N z e - l.align (L.P z 1 *ᵥ e)) := by
  intro L N
  obtain ⟨lh, ll⟩ := l.good hl
  obtain ⟨nh, nl⟩ := n.good hn
  have hv := a.valid flip hz zero_mem_interval
  have hX : CoversVec (l.jumpX n) (L.X z 1 - N.X z (-1)) := by
    change CoversVec _ (equilibrium a.q + _ - (equilibrium a.q + _))
    rw [add_sub_add_left_eq_sub]
    exact fun i ↦ covers_difference lh.edge nh.edge hv
      (l.encl_edgeDelta a flip lh hz true i)
      (n.encl_edgeDelta a flip nh hz false i)
  have hN := n.encl_edgeP a flip nl hz false
  have hP : CoversMat (l.jumpP n) (N.P z (-1) - l.alignMat (L.P z 1)) :=
    fun i j ↦ covers_difference nl.edge ll.edge hv (hN i j)
      (l.matchSign_encl (l.encl_edgeP a flip ll hz true (l.matchIndex i) j) i)
  rw [Panel.cross, mulVec_add, add_sub_assoc, align_mulVec, ← sub_mulVec]
  exact ((hN.entries nl.edge hv).mv hX).add (hP.mv (.lits he))

/- Suppose the left-hand frame coordinate is y (in the right-end box),
and w is where it lands in new coordinates. We now have bounds on
w − align y; use this for stable transfer forward. In the unstable
lane, where alignment is trivial, we're given v in the new box;
use the bound for the update y + (v − w) = v − (w − y). -/
theorem jointTest (hl : l.basic) (hn : n.basic) (test : l.joint n) (hz : z ∈ base.s) :
    (l.panel a flip).JointTest (n.panel a flip) η z := by
  intro e he
  let y := (l.panel a flip).P z 1 *ᵥ e
  let w := (l.panel a flip).cross (n.panel a flip) z e
  have ht : 1 ∈ interval := ⟨by norm_num, le_rfl⟩
  have fit := (l.inverse a flip hl hz ht).2 e (fun i ↦ (he i).trans (l.right_le i))
  have mis (i) : Covers (l.jump n i) (w i - l.align y i) :=
    l.covers_jump a flip hl hn hz fit i
  constructor
  · intro i hi
    have check := of_all7 test i
    rw [stable, decide_eq_true hi, Bool.cond_true] at check
    have bound : ‖l.align y i‖ ≤ units (l.right (l.matchIndex i)) := by
      rw [norm_align]
      exact he _
    have h := ((Covers.lit bound).add (mis i)).inside check
    rw [add_sub_cancel] at h
    exact h
  · intro v hv
    have check := of_all7 test 0
    change ‖v‖ ≤ units (n.left 0) at hv
    change ‖y 0 + (v - w 0)‖ ≤ _
    rw [← align_zero l y, ← add_sub_assoc, add_comm _ v, ← sub_sub_eq_add_sub]
    exact ((Covers.lit hv).sub (mis 0)).inside check

theorem basic_of_link {c} (test : link c l n) : l.basic := by
  simp only [link, Bool.and_eq_true] at test
  exact test.2.1.1

/-- Per-panel and joint verification. For the next panel we only need its
basic checks (in fact, its box-size checks). -/
theorem sound (test : link a.cell l n) (hn : n.basic) :
    (l.panel a flip).Valid a.q driftLimit η ∧
    ∀ z ∈ base.s, (l.panel a flip).JointTest (n.panel a flip) η z := by
  simp only [link, Bool.and_eq_true, and_assoc] at test
  obtain ⟨hd, hb, hf, joint⟩ := test
  exact ⟨l.valid a flip hb hd hf, fun _ ↦ l.jointTest a flip hb hn joint⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Segment

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker
open Matrix Collar

/-! ## Bridge verification -/

/-! ### Signs and indexing -/

theorem pack_rel {α β : Type} {x : Fin 5 → α} {x' : End → α}
    {y : Fin 5 → β} {y' : End → β} (R : α → β → Prop)
    (h : ∀ i, R (x i) (y i)) (k : ∀ w, R (x' w) (y' w)) (i) :
    R (pack x x' i) (pack y y' i) := by
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact k .outgoing
  · exact k .incoming

theorem pack_sub (x y : Fin 5 → Jet) (m n : End → Jet) :
    pack x m - pack y n = pack (x - y) (m - n) := by
  funext i
  fin_cases i <;> rfl

theorem dot_orient (w) (x y : State Jet) :
    x ⬝ᵥ orient w y = orient w x ⬝ᵥ y := by
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  unfold orient
  split
  · rw [mul_neg, neg_mul]
  · rfl

theorem encl_orient {b : Box} {v : Vars} {p : State (Poly b)} {x : State Jet}
    (h : ∀ i, Encl v (p i) (x i)) (w i) :
    Encl v (orient w p i) (orient w x i) := by
  unfold orient
  split
  · exact (h i).neg
  · exact h i

def initialShift (z : Sweep ℂ) : End → State Jet
  | .outgoing => jumpJet z
  | .incoming => 0

theorem initial_eq (w : End) (z x) :
    w.initial z x = orient w x + initialShift z w := by
  cases w
  · rfl
  · rw [initialShift, add_zero, End.initial]
    simp only [reflect, zero_sub]
    funext i
    fin_cases i <;> rfl

theorem initial_add (w : End) (z x e) :
    w.initial z (x + e) = w.initial z x + orient w e := by
  have h : orient w (x + e) = orient w x + orient w e := by
    funext i
    rw [Pi.add_apply]
    unfold orient
    split
    · exact neg_add _ _
    · rfl
  rw [initial_eq, initial_eq, h, add_right_comm]

/-! ### Update identities -/

/-- Linear part of `toPanel`. -/
def launch (p : End → Panel) (z : Sweep ℂ) (w : End) : Mat Jet :=
  fun i ↦ orient w ((p w).P z (-1) i)

theorem toPanel_add (p z x e w) :
    toPanel p z (x + e) w = toPanel p z x w + launch p z w *ᵥ e := by
  have h : (p w).P z (-1) *ᵥ orient w e = launch p z w *ᵥ e :=
    funext (fun _ ↦ dot_orient ..)
  rw [toPanel, toPanel, initial_add, add_sub_right_comm, mulVec_add, h]

def fullMatrix (p : End → Panel) (z : Sweep ℂ) (T : Matrix (Fin 5) Index Jet) : Mat Jet :=
  pack T (fun w ↦ launch p z w 0)

/-- Extend a secant on the seam equations to the full residual,
splitting the update into a linear remainder term and a source term. -/
theorem update_eq (C : Collar) (p : End → Panel)
    {z q e} {T : Matrix (Fin 5) Index Jet}
    (h : seam q (C.uJet z) (C.HJet z) (C.X z + e) -
      seam q (C.uJet z) (C.HJet z) (C.X z) = T *ᵥ e)
    (v) :
    C.update p q z e v =
      (1 - C.B z * fullMatrix p z T) *ᵥ e - C.B z *ᵥ C.residual p q z (C.X z) v := by
  have h' : C.residual p q z (C.X z + e) v - C.residual p q z (C.X z) v =
      fullMatrix p z T *ᵥ e := by
    rw [Collar.residual, Collar.residual, pack_sub, h]
    funext i
    refine pack_rel (fun x r ↦ x = r ⬝ᵥ e) (fun _ ↦ rfl) (fun w ↦ ?_) i
    rw [Pi.sub_apply, sub_sub_sub_cancel_right, toPanel_add, Pi.add_apply,
      add_sub_cancel_left]
    rfl
  rw [update, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← h', mulVec_sub]
  abel

namespace Bridge

/-! ### Analytic collar data -/

def collar (d : Bridge) (a : Param) : Collar where
  u := a.massEval d.u
  H := a.massEval d.H
  du := units d.du
  dH := units d.dH
  X z i := (d.x i).eval (a.args false z 0)
  B z i j := (d.inv i j).eval (a.args false z 0)
  radius := units ∘ d.radius

/-- First panels, using the chosen flips. -/
def first (d : Bridge) (a : Param) (p : End → Segment) (w : End) :=
  (p w).panel a (d.flipped w)

/-- Standing assumptions at a point of the sweep. -/
structure Ready (d : Bridge) (a : Param) (p : End → Segment) (z : Sweep ℂ) : Prop where
  hi : d.hi.Good
  lo : d.lo.Good
  seg : ∀ w, (p w).basic
  mem : z ∈ base.s
  valid : (a.vars false z 0).Valid

namespace Ready
variable {d : Bridge} {a : Param} {p : End → Segment} {z : Sweep ℂ} (h : Ready d a p z)

local notation "C" => d.collar a
local notation "L" => d.first a p
local notation "V" => a.vars false z 0

include h

theorem ctrlU : Encl V d.ctrlU ((C).uJet z) :=
  .add ((a.encl_massPart false z 0 d.u).resize (mass_good h.hi)) (.mul (.lit _) .varS)

theorem ctrlH : Encl V d.ctrlH ((C).HJet z) :=
  .add ((a.encl_massPart false z 0 d.H).resize (mass_good h.hi))
    (.mul (.lit _) (.pad .varH ((a.drift false h.mem 0).trans driftLimit_le)))

theorem X (i) : Encl V (d.X i) ((C).X z i) :=
  a.encl_source false h.mem 0 (d.x i)

theorem B : EnclMat V d.B ((C).B z) :=
  fun i j ↦ a.encl_source false h.mem 0 (d.inv i j)

theorem tube {e} (he : Fits (C).radius e) (i) :
    Encl V (d.tube i) (((C).X z + e) i) :=
  (h.X i).pad_add (he i)

theorem data {e} (he : Fits (C).radius e) (i) :
    Encl V (d.data a.cell i) (seamData a.q ((C).X z + e) i) :=
  encl_data d.hints (a.encl_q false z 0 d.hi) (h.tube he) i

/-! ### Matching the panels -/

omit h in
theorem adjust {w} {b : Box} {f : Poly b} {x : Jet} :
    Encl (a.vars (d.flipped w) z 0) f x → Encl V (d.adjust w f) x := by
  unfold Bridge.adjust
  cases d.flipped w
  · exact id
  · exact Encl.flipH (v := V)

-- For the panel data used here we must account for any flip (see adjust).
theorem P₀ (w) : EnclMat V (d.P₀ p w) ((L w).P z (-1)) := by
  have hb := ((p w).good (h.seg w)).2
  exact fun i j ↦
    (adjust ((p w).encl_edgeP a (d.flipped w) hb h.mem false i j)).resize hb.edge

theorem S (w) : EnclMat V (d.S p w) (launch L z w) :=
  fun i ↦ encl_orient (h.P₀ w i) w

theorem drift (w) : CoversVec (d.drift a.cell p w) (toPanel L z ((C).X z) w) := by
  have init (i) : Encl V (d.start w i) (w.initial z ((C).X z) i) := by
    have hk : ‖initialShift z w i‖ ≤ units 1 := by
      cases w
      · exact jump_bound h.mem i
      · exact norm_zero.trans_le (units.nonneg _)
    rw [initial_eq]
    exact (encl_orient h.X w i).pad_add hk
  have hb := ((p w).good (h.seg w)).1
  have hx (i) : Encl V (d.X₀ a.cell p w i) ((L w).X z (-1) i) :=
    (a.encl_eqm false z 0 d.hi i).add
      ((adjust ((p w).encl_edgeDelta a (d.flipped w) hb h.mem false i)).resize hb.edge)
  exact ((h.P₀ w).entries h.lo h.valid).mv
    (fun i ↦ .cap h.hi h.valid ((init i).sub (hx i)))

theorem src {v : End → Jet} (hv : ∀ w, ‖v w‖ ≤ (L w).left 0) :
    CoversVec (d.src a.cell p) ((C).residual L a.q z ((C).X z) v) :=
  pack_rel Covers
    (fun i ↦ .cap h.hi h.valid
      (encl_seam d.hints (a.encl_q false z 0 d.hi) h.ctrlU h.ctrlH h.X i))
    (fun w ↦ (h.drift w 0).sub (.lit (hv w)))

/-! ### Secant enclosure -/

theorem secant (ok : ∀ i, (d.linearize a.cell i).val.ok = true)
    {e} (he : Fits (C).radius e) :
    SeamRegular a.q ((C).uJet z) ((C).HJet z) ((C).X z + e) ∧
    ∃ A : Mat Jet, EnclMat V (d.A a.cell p) A ∧
      ∀ v, (C).update L a.q z e v =
        (1 - (C).B z * A) *ᵥ e - (C).B z *ᵥ (C).residual L a.q z ((C).X z) v := by
  have hx (i) : Encl V (d.tube i) ((C).X z i) := (h.X i).pad_self _
  obtain ⟨reg, _, T, hT, eq⟩ :=
    secant_seam _ _ h.lo h.valid (a.encl_q false z 0 d.lo)
      (h.ctrlU.resize h.hi) (h.ctrlH.resize h.hi)
      (fun i ↦ (h.tube he i).resize h.hi) (fun i ↦ (hx i).resize h.hi) ok
  rw [add_sub_cancel_left] at eq
  exact ⟨reg, fullMatrix L z T,
    pack_rel (fun (f : State _) (x : State Jet) ↦ ∀ i, Encl V (f i) (x i))
      hT (fun w ↦ h.S w 0),
    update_eq C L eq⟩

theorem rem {A : Mat Jet} (hA : EnclMat V (d.A a.cell p) A)
    {e} (he : Fits (C).radius e) :
    CoversVec (d.rem a.cell p) ((1 - (C).B z * A) *ᵥ e) :=
  ((h.B.mm hA).idSub.entries h.lo h.valid).mv (.lits he)

/-! ### Pointwise seam test -/

theorem check (hr : ∀ i, 0 < (C).radius i)
    (tube : d.tubeTest a.cell) (check : d.collarTest a.cell p) :
    (C).Test L a.q η z := by
  simp only [collarTest, Bool.and_eq_true, and_assoc] at check
  obtain ⟨lin, inv, box, lanes⟩ := check
  have ok := of_all5 lin
  constructor
  · -- For invertibility use any of our secant matrices.
    obtain ⟨_, A, hA, _⟩ := h.secant ok (fits_zero _)
    exact (isUnit_of_approx (A := A) hr
      (fun _ fit ↦ (h.rem hA fit).inside inv)).1
  · -- Regularity and signs.
    intro e he
    simp only [tubeTest, Bool.and_eq_true, and_assoc] at tube
    obtain ⟨vel, vpos, data, dpos⟩ := tube
    have hq := a.encl_q false z 0 d.hi
    exact ⟨(h.secant ok he).1,
      regular_data d.hints h.hi h.valid hq (h.tube he) (of_all3 data),
      regular_rhs d.hints h.hi h.valid hq (h.tube he) (of_all7 vel),
      (h.data he 1).pos h.hi h.valid dpos,
      (encl_rhs d.hints hq (h.tube he) 1).pos h.hi h.valid vpos⟩
  · -- Two inclusion estimates.
    intro e he v hv
    obtain ⟨_, A, hA, eq⟩ := h.secant ok he
    have rem := h.rem hA he
    have src := h.src hv
    rw [eq]
    constructor
    · exact (rem.sub ((h.B.entries h.lo h.valid).mv src)).inside box
    · intro w i hi
      rw [toPanel_add, mulVec_sub, mulVec_mulVec _ _ ((C).B z), ← add_sub_assoc]
      have tests := of_allEnd lanes w
      simp only [stableTest] at tests
      have check := of_all7 tests i
      rw [stable, decide_eq_true hi, Bool.cond_true] at check
      have pos := (h.drift w).add (((h.S w).entries h.lo h.valid).mv rem)
      have neg := (((h.S w).mm h.B).entries h.lo h.valid).mv src
      exact (pos.sub neg i).inside check

end Ready

/-- Overall validity, using the density checker on the collar data. -/
theorem sound (d : Bridge) (a : Param) (p : End → Segment)
    (seg : ∀ w, (p w).basic) (ok : d.test a.cell p) :
    (d.collar a).Valid (d.first a p) a.q driftLimit η := by
  simp only [test, setup, Bool.and_eq_true, Box.ok_iff, and_assoc] at ok
  obtain ⟨hi, lo, hu, hH, r, tube, check, density⟩ := ok
  have ready {z} (hz : z ∈ base.s) : Ready d a p z :=
    ⟨hi, lo, seg, hz, a.valid false hz zero_mem_interval⟩
  have hr (i) := pos_of_check (of_all7 r i)
  refine {
    du_pos := pos_of_check hu
    dH_pos := pos_of_check hH
    radius_pos := hr
    regX := fun i ↦ (d.x i).reg_eval (a.reg_args false 0)
    regB := fun i j ↦ (d.inv i j).reg_eval (a.reg_args false 0)
    test := fun _ hz ↦ (ready hz).check hr tube check
    density := ?_
  }
  intro f hf box
  refine Density.sound hi a.hm a.hy hf ?_ density
  intro s hs i
  obtain ⟨e, he, eq⟩ := box s hs
  have h := (ready (center_mem hs)).data he i
  rw [Param.vars, map_zero] at h
  rw [eq]
  exact h

end Bridge

/-! ## Assembly -/

open Filter Set

/-- Unroll the verified chain to an infinite sequence of panels. -/
theorem Chain.unroll {c l} (h : Chain c l) :
    ∃ f : ℕ → Segment,
      f 0 = l ∧ (∀ k, link c (f k) (f (k + 1)) = true) ∧
      (range f).Finite ∧ ∀ᶠ k in atTop, (f k).tail = true := by
  induction h with
  | tail l last test =>
    refine ⟨fun _ ↦ l, rfl, fun _ ↦ test, ?_, Eventually.of_forall (fun _ ↦ last)⟩
    rw [range_const]
    exact finite_singleton l
  | cons l n test _ ih =>
    obtain ⟨f, rfl, links, finite, last⟩ := ih
    let g : ℕ → Segment
      | 0 => l
      | k+1 => f k
    refine ⟨g, rfl, ?_, (finite.insert l).subset ?_, ?_⟩
    · rintro (_ | k)
      · exact test
      · exact links k
    · rintro _ ⟨(_ | k), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (mem_range_self k)
    · rw [← map_add_atTop_eq_nat 1, eventually_map]
      exact last

/-- Valid BVP at every parameter value of a verified cell. -/
theorem cell_bvp (a : Param) (p : End → Segment) (d : Bridge)
    (chain : ∀ w, Chain a.cell (p w)) (test : d.test a.cell p) :
    ∃ b : BVP, b.Valid a.q := by
  choose f first links finite last using fun w ↦ (chain w).unroll
  have eq : (fun w ↦ f w 0) = p := funext first
  subst p
  have basic (w n) := (f w n).basic_of_link (links w n)
  have verified (w n) := (f w n).sound a (d.flipped w) (links w n) (basic w (n + 1))
  let panel (w) (l : Segment) := l.panel a (d.flipped w)
  let b : BVP := ⟨driftLimit, η, fun w ↦ panel w ∘ f w, d.collar a⟩
  refine ⟨b, {
    εpos := driftLimit_pos
    strict := η_mem
    panel := fun w n ↦ (verified w n).1
    joint := fun w n ↦ (verified w n).2
    finite := ?_
    tail := ?_
    seam := d.sound a _ (fun w ↦ basic w 0) test
  }⟩
  · intro w
    change (range (panel w ∘ f w)).Finite
    rw [range_comp]
    exact (finite w).image _
  · exact fun w ↦ (last w).mono fun n h z _ t _ ↦ (f w n).tail_eq a _ h z t

open OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Kronecker (scale)

theorem Certified.bvp {l r} (h : Certified l r) {m y}
    (hm : m ∈ Icc (units 0) (units (scale / 2)))
    (hy : y ∈ Icc (l.eval units m) (r.eval units m)) :
    ∃ b : BVP, b.Valid (model m y).lift := by
  induction h with
  | tile c f g d hf hg test =>
    obtain ⟨a, rfl, eq⟩ := Param.covers hm hy
    rw [← eq]
    refine cell_bvp a (pair f g) d ?_ test
    intro w
    cases w
    · exact hf
    · exact hg
  | @join _ e _ _ _ left right =>
    rcases Icc_subset_Icc_union_Icc (b := e.eval units m) hy with h | h
    · exact left h
    · exact right h

/-- The certified inequalities, on the entire closed rectangle. -/
public theorem verified (h : Certified [] [scale]) {m y : ℝ} (hm : m ∈ Icc 0 (1 / 2))
    (hy : y ∈ Icc 0 1) :
    ∃ b : BVP, b.Valid (model m y).lift := by
  apply h.bvp
  · rwa [units.zero, units.half]
  · simpa only [Edge.eval, List.foldr_nil, List.foldr_cons, Int.toNat_natCast,
      Int.toNat_neg_natCast, units.zero, units.scale, sub_zero, zero_mul, add_zero] using hy

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker
