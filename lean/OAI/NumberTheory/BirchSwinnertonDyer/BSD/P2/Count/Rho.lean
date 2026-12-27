module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps

/-!
# Normalization of a finite slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Count

variable {σ : Scale} (c : Coords σ) (F : Level) (v : FPlace F)

theorem log_norm_rho_bounds (k : ℕ) (h : ℝ) :
    k*h - Real.log (v.p : ℕ) < Real.log ‖rho F v k h‖ ∧
    Real.log ‖rho F v k h‖ ≤ k*h := by
  have hp : 0 < Real.log (v.p : ℕ) := Real.log_pos (by exact_mod_cast v.p.property.one_lt)
  have hl := (le_div_iff₀ hp).mp (Int.floor_le (k*h / Real.log (v.p : ℕ)))
  have hu := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (k*h / Real.log (v.p : ℕ)))
  have hn : ‖((v.p : ℕ) : v.Completion)‖ = ((v.p : ℕ) : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap', Padic.norm_p]
  rw [rho, norm_zpow, hn, Real.log_zpow, Real.log_inv, Int.cast_neg, neg_mul_neg]
  exact ⟨by linarith,hl⟩

theorem norm_rho_le (k : ℕ) (h : ℝ) :
    ‖rho F v k h‖ ≤ Real.exp (k*h) :=
  (Real.log_le_iff_le_exp (norm_pos_iff.mpr (rho_ne_zero _ _ _ _))).mp
    (log_norm_rho_bounds F v k h).2

theorem rho_mul_le (k : ℕ) (h : ℝ) (x : LocalInt v.Completion) :
    ‖rho F v k h * (x : v.Completion)‖ ≤ Real.exp (k*h) := by
  rw [norm_mul]
  exact le_trans (mul_le_of_le_one_right (norm_nonneg _) x.2) (norm_rho_le ..)

theorem rho_mul_le_of_tail (k : ℕ) (h d : ℝ) (x : LocalInt v.Completion)
    (hx : x ∈ tail F v (tailLog F v k d)) :
    ‖rho F v k h * (x : v.Completion)‖ ≤ Real.exp (k*(h-d)) := by
  rw [norm_mul, sub_eq_add_neg, mul_add, Real.exp_add]
  apply mul_le_mul (norm_rho_le ..) _ (norm_nonneg _) (Real.exp_pos _).le
  apply le_trans (show ‖(x : v.Completion)‖ ≤ ((v.p : ℕ) : ℝ)⁻¹ ^ tailLog F v k d from hx)
  have hp : 0 < ((v.p : ℕ) : ℝ) := by exact_mod_cast v.p.property.pos
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_inv, mul_neg, mul_neg,
    neg_le_neg_iff]
  exact le_trans (mul_le_mul_of_nonneg_left (le_posPart d) (Nat.cast_nonneg k))
    (tailLog_bounds ..).1

def residueMk (k : ℕ) (d : ℝ) :
    LocalInt v.Completion →+ residue F v (tailLog F v k d) :=
  QuotientAddGroup.mk' _

variable (h d : ℝ)

def slotResidue (n : ℕ) : slot c F (.finite v) h d n ≃+
    (c n → residue F v (tailLog F v (σ.k n) d)) :=
  AddEquiv.refl _

def reduceSlot (n : ℕ) :
    (c n → LocalInt v.Completion) →+ slot c F (.finite v) h d n where
  toFun x j := residueMk F v (σ.k n) d (x j)
  map_zero' := by funext j; exact map_zero _
  map_add' _ _ := by funext j; exact map_add _ _ _

def liftSlot (n : ℕ) (z : slot c F (.finite v) h d n) (j : c n) :
    LocalInt v.Completion :=
  Quotient.out (slotResidue c F v h d n z j)

@[simp] theorem reduce_lift (n) (z) :
    reduceSlot c F v h d n (liftSlot c F v h d n z) = z := by
  funext j; exact Quotient.out_eq _

def scaleSlot (n : ℕ) :
    (c n → LocalInt v.Completion) →+ (c n → v.Completion) where
  toFun x j := rho F v (σ.k n) h * (x j : v.Completion)
  map_zero' := by funext j; exact mul_zero _
  map_add' _ _ := by funext j; exact mul_add _ _ _

theorem slotLift_finite (n) (z) :
    slotLift c F (.finite v) h d n z =
      scaleSlot c F v h n (liftSlot c F v h d n z) := rfl

theorem scaleSlot_le (n) (x) (j) :
    ‖scaleSlot c F v h n x j‖ ≤ σ.rad n h :=
  rho_mul_le ..

theorem reduce_eq (n : ℕ) (x y) :
    reduceSlot c F v h d n x = reduceSlot c F v h d n y ↔
      ∀ j, x j - y j ∈ tail F v (tailLog F v (σ.k n) d) := by
  constructor
  · intro e j
    exact QuotientAddGroup.eq_iff_sub_mem.mp (congrFun e j)
  · intro e; funext j; exact QuotientAddGroup.eq_iff_sub_mem.mpr (e j)

theorem scaleSlot_close (n : ℕ) {x y}
    (e : reduceSlot c F v h d n x = reduceSlot c F v h d n y) (j) :
    ‖(scaleSlot c F v h n x - scaleSlot c F v h n y) j‖ ≤ σ.rad n (h-d) := by
  rw [← map_sub]
  exact rho_mul_le_of_tail _ _ _ _ _ _ ((reduce_eq ..).mp e j)

theorem scaleSlot_bound {I : ℕ → Type} (x : Lists I c (LocalInt v.Completion)) :
    LocalBB σ h (fun n i => scaleSlot c F v h n (x n i)) :=
  LocalBound.of_exact (Filter.Eventually.of_forall fun _ _ => scaleSlot_le ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
