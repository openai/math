module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Arc

/-!
# Intrinsic unary jets

The Taylor homomorphism is evaluation of a raw function on a literal arc.
It needs no cohomology, chart presentations or section hypotheses.
For sections this gives the usual Taylor expansion,
natural under base change up to the line multiplier.
-/

@[expose] public noncomputable section
open CategoryTheory PowerSeries

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG AG.Space

variable (E : Curve) {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [E.Smooth A] [E.Smooth B] (P : E.Proj A)

instance : E.Smooth A⟦X⟧ := E.smooth_map PowerSeries.C

/-- Arc centered at P by translation. -/
def arcAt : E.Proj A⟦X⟧ := E.arc A + P.map PowerSeries.C

@[simp] theorem map_constantCoeff_arcAt : (E.arcAt P).map constantCoeff = P := by
  simp [arcAt, Proj.map_map]

@[simp] theorem arcAt_zero : E.arcAt (0 : E.Proj A) = E.arc A := by
  simp [arcAt]

@[simp] theorem map_map_arcAt (φ : A →+* B) :
    (E.arcAt P).map (PowerSeries.map φ) = E.arcAt (P.map φ) := by
  simp [arcAt, Proj.map_map]
  rw [show (PowerSeries.map φ).comp C = C.comp φ by ext a : 1; simp]

/-- Translate by minus P. -/
def minusProj : E.X A ⟶ E.X A := translate (-(ofValue P))

theorem minusProj_apply {R : LR A} (Q : E.X A R) :
    E.minusProj P Q = Q - P.map (algebraMap A R) := by
  rw [minusProj, translate_apply, Hom.neg_apply, sub_eq_add_neg]
  rfl

instance : IsIso (E.minusProj P) := by unfold minusProj; infer_instance

@[simp] theorem minusProj_zero : E.minusProj (0 : E.Proj A) = 𝟙 _ := by
  simp [minusProj]

theorem base_minusProj (φ : A →+* B) :
    (E.minusProj P).base φ = E.minusProj (P.map φ) := by
  apply Hom.ext
  intro R Q
  rw [minusProj_apply, Proj.map_map]
  exact E.minusProj_apply P (R := R.restrict φ) Q

def thetaAt : Line (E.X A) := (E.theta A).pull (E.minusProj P)
def zAt : (E.X A).Fn := (E.minusProj P).comap (E.sz A)
theorem zAt_mem : E.zAt P ∈ (E.thetaAt P).sects :=
  Line.comap_mem _ (E.minusProj P) (E.sz_mem _)

theorem zAt_apply {R : LR A} (Q : E.X A R) :
    E.zAt P Q = (Q - P.map (algebraMap A R)).z := by
  rw [← minusProj_apply]
  rfl

theorem zAt_eq_zero {R : LR A} (Q : E.X A R) :
    E.zAt P Q = 0 ↔ Q = P.map (algebraMap A R) := by
  rw [zAt_apply, Proj.z_eq_zero, sub_eq_zero]

@[simp] theorem zAt_zero : E.zAt (0 : E.Proj A) = E.sz A := by
  rw [zAt, minusProj_zero]
  rfl

@[simp] theorem thetaAt_zero : E.thetaAt (0 : E.Proj A) = E.theta A := by
  rw [thetaAt, minusProj_zero]
  rfl

theorem base_thetaAt (φ : A →+* B) :
    (E.thetaAt P).base φ = E.thetaAt (P.map φ) := by
  rw [thetaAt, thetaAt, ← base_minusProj]
  rfl

theorem extend_zAt (φ : A →+* B) :
    (E.X A).extend φ (E.zAt P) = E.zAt (P.map φ) := by
  rw [zAt, zAt, ← base_minusProj]
  rfl

/-- Taylor hom evaluated in the canonical LR frame. -/
def taylor : (E.X A).Fn →ₐ[A] A⟦X⟧ := Fn.eval (R := LR.of A A⟦X⟧) (E.arcAt P)

theorem taylor_apply (s : (E.X A).Fn) :
    E.taylor P s = @s (LR.of A A⟦X⟧) (E.arcAt P) := rfl

@[simp] theorem taylor_zAt : E.taylor P (E.zAt P) = PowerSeries.X := by
  rw [taylor_apply, zAt_apply]
  change (E.arc A + P.map C - P.map C).z = PowerSeries.X
  simp

@[simp] theorem taylor_zero_sz : E.taylor 0 (E.sz A) = PowerSeries.X := by
  simpa using E.taylor_zAt (0 : E.Proj A)

@[simp] theorem taylor_zero_sx : E.taylor 0 (E.sx A) = (E.arc A).x := by
  rw [taylor_apply, arcAt_zero]
  rfl

@[simp] theorem taylor_zero_sy : E.taylor 0 (E.sy A) = (E.arc A).y := by
  rw [taylor_apply, arcAt_zero]
  rfl

def jet (i : ℕ) : (E.X A).Fn →ₗ[A] A := (coeff i).comp (E.taylor P).toLinearMap

def jetSeq (r : ℕ) : (E.X A).Fn →ₗ[A] (Fin r → A) :=
  LinearMap.pi fun i => E.jet P i.val

theorem jet_def (i : ℕ) (s : (E.X A).Fn) : E.jet P i s = coeff i (E.taylor P s) := rfl

@[simp] theorem jetSeq_apply (r : ℕ) (s : (E.X A).Fn) (i : Fin r) :
    E.jetSeq P r s i = E.jet P i.val s := rfl

@[simp] theorem coeff_taylor (s : (E.X A).Fn) (i : ℕ) :
    coeff i (E.taylor P s) = E.jet P i s := rfl

@[simp] theorem constantCoeff_taylor (s : (E.X A).Fn) :
    constantCoeff (E.taylor P s) = E.jet P 0 s := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylor]

/-- Taylor vanishing to order at least r. -/
def Van (r : ℕ) (s : (E.X A).Fn) : Prop := PowerSeries.X ^ r ∣ E.taylor P s

/-- Vanishing sections on the width-n line. -/
def VanSub (r n : ℕ) : Submodule A (E.X A).Fn :=
  (n • E.theta A).sects.restrictScalars A ⊓ LinearMap.ker (E.jetSeq P r)

variable {E P} {r r' n : ℕ} {s t : (E.X A).Fn}

theorem van_iff : E.Van P r s ↔ ∀ i < r, E.jet P i s = 0 := X_pow_dvd_iff

theorem van_iff_seq : E.Van P r s ↔ E.jetSeq P r s = 0 := by
  simp [van_iff, funext_iff, Fin.forall_iff]

@[simp] theorem mem_VanSub : s ∈ E.VanSub P r n ↔ s ∈ (n • E.theta A).sects ∧ E.Van P r s := by
  rw [van_iff_seq]
  rfl

@[simp] theorem van_zero_order : E.Van P 0 s := by simp [Van]

@[simp] theorem van_one : E.Van P 1 s ↔ E.jet P 0 s = 0 := by simp [van_iff]

@[simp] theorem van_zero : E.Van P r 0 := by simp [Van]

theorem van_zAt : E.Van P 1 (E.zAt P) := by simp [Van]

theorem van_zAt_pow : E.Van P r (E.zAt P ^ r) := by simp [Van]

namespace Van

theorem mono (h : E.Van P r s) (hr : r' ≤ r) : E.Van P r' s := (pow_dvd_pow _ hr).trans h

theorem jet_zero (h : E.Van P r s) (hi : r' < r) : E.jet P r' s = 0 := van_iff.mp h _ hi

theorem succ_iff (h : E.Van P r s) : E.Van P (r+1) s ↔ E.jet P r s = 0 := by
  rw [van_iff, Nat.forall_lt_succ_right]
  exact and_iff_right (van_iff.mp h)

theorem add (hs : E.Van P r s) (ht : E.Van P r t) : E.Van P r (s+t) := by
  rw [Van, map_add]
  exact dvd_add hs ht

theorem sub (hs : E.Van P r s) (ht : E.Van P r t) : E.Van P r (s-t) := by
  rw [Van, map_sub]
  exact dvd_sub hs ht

theorem smul (hs : E.Van P r s) (a : A) : E.Van P r (a • s) := by
  simp [van_iff_seq, van_iff_seq.mp hs]

theorem mul (hs : E.Van P r s) (ht : E.Van P r' t) : E.Van P (r+r') (s*t) := by
  rw [Van, map_mul, pow_add]
  exact mul_dvd_mul hs ht

theorem mul_left (ht : E.Van P r t) (s) : E.Van P r (s*t) := by
  rw [Van, map_mul]
  exact dvd_mul_of_dvd_right ht _

theorem mul_right (hs : E.Van P r s) (t) : E.Van P r (s*t) :=
  mul_comm t s ▸ hs.mul_left t

theorem pow (hs : E.Van P r s) (n : ℕ) : E.Van P (r*n) (s^n) := by
  rw [Van, map_pow, pow_mul]
  exact pow_dvd_pow_of_dvd hs _

end Van

theorem coeff_idx_mul {R : Type*} [CommSemiring R] {a b : R⟦X⟧} {i j : ℕ}
    (ha : PowerSeries.X ^ i ∣ a) (hb : PowerSeries.X ^ j ∣ b) :
    coeff (i+j) (a*b) = coeff i a * coeff j b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have h (k : ℕ) (z : R⟦X⟧) : coeff k (PowerSeries.X ^ k * z) = constantCoeff z := by
    simpa using coeff_X_pow_mul z k 0
  rw [mul_mul_mul_comm, ← pow_add, h, h, h, map_mul]

theorem Van.jet_mul (hs : E.Van P r s) (ht : E.Van P r' t) :
    E.jet P (r+r') (s*t) = E.jet P r s * E.jet P r' t := by
  rw [jet_def, map_mul]
  exact coeff_idx_mul hs ht

theorem Van.jet_mul_left (ht : E.Van P r t) (s) :
    E.jet P r (s*t) = E.jet P 0 s * E.jet P r t := by
  simpa using (van_zero_order (s := s)).jet_mul ht

theorem Van.jet_mul_right (hs : E.Van P r s) (t) :
    E.jet P r (s*t) = E.jet P r s * E.jet P 0 t := by
  rw [mul_comm, hs.jet_mul_left, mul_comm]

theorem Van.jet_pow (hs : E.Van P r s) (n : ℕ) :
    E.jet P (r*n) (s^n) = E.jet P r s ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_zero, jet_def]; simp
  | succ n ih => rw [Nat.mul_succ, pow_succ, (hs.pow n).jet_mul hs, ih, pow_succ]

theorem jet_zAt_pow_mul (i r : ℕ) (s : (E.X A).Fn) :
    E.jet P (i+r) (E.zAt P ^ r * s) = E.jet P i s := by
  rw [jet_def, map_mul, map_pow, taylor_zAt, coeff_X_pow_mul, coeff_taylor]

theorem van_zAt_pow_mul_iff :
    E.Van P (r+r') (E.zAt P ^ r * s) ↔ E.Van P r' s := by
  refine ⟨fun h => van_iff.mpr fun i hi => ?_, fun h => van_zAt_pow.mul h⟩
  rw [← jet_zAt_pow_mul i r]
  exact h.jet_zero (by omega)

theorem van_mul_of_isUnit_left (hs : IsUnit (E.jet P 0 s)) :
    E.Van P r (s*t) ↔ E.Van P r t := by
  have : IsUnit (E.taylor P s) := by simpa [PowerSeries.isUnit_iff_constantCoeff] using hs
  rw [Van, map_mul, this.dvd_mul_left, Van]

end OAI.NumberTheory.BSD.RADCOM.Curve
