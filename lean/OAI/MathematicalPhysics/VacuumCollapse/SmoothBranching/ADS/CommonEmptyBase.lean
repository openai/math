module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Empty geometry: cylinder conventions

`S2` (`S3`) is the round sphere of dimension 2 (3). We use
`ESU`, Einstein's static universe, the time cylinder over `S3`,
as a model on which to study reflecting fields (ADS chapter Q).
The half with last coordinate z positive is the physical AdS model.
We often restrict to fields periodic in time.

Spell four coordinates as (t,x,y,z) for a spacetime vector or
(imaginary triplet, real part) for an ambient spatial quaternion.
Quaternion multiplication on the latter has the usual cross product
for the first three axes. In particular `S3` is the group of unit
quaternions. Use the **right**-invariant orthonormal spatial frame,
so the cyclic brackets have coefficient −2. It gives a global frame
`ESU.frame`, time first.

Physical convention: unit sphere radius; AdS radius one; standard
right-handed orientation at q=1; the third imaginary axis singled out
when an axial rotation axis is needed.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
noncomputable section

open Matrix Set

open scoped RealArith

abbrev S2 := sph 2
abbrev S3 := sph 3
abbrev ESU := line ×ᵐ S3

/-! ## Short coordinates -/

variable {α : Type*}

def arr2 (x y : α) (i : Fin 2) := if i.val == 0 then x else y
def arr3 (x y z : α) (i : Fin 3) := if i.val == 0 then x else if i.val == 1 then y else z
def arr4 (x y z w : α) (i : Fin 4) :=
  if i.val == 0 then x else if i.val == 1 then y else if i.val == 2 then z else w

@[simp] theorem arr2_0 (x y : α) : arr2 x y 0 = x := rfl
@[simp] theorem arr2_1 (x y : α) : arr2 x y 1 = y := rfl
@[simp] theorem arr3_0 (x y z : α) : arr3 x y z 0 = x := rfl
@[simp] theorem arr3_1 (x y z : α) : arr3 x y z 1 = y := rfl
@[simp] theorem arr3_2 (x y z : α) : arr3 x y z 2 = z := rfl
@[simp] theorem arr4_0 (x y z w : α) : arr4 x y z w 0 = x := rfl
@[simp] theorem arr4_1 (x y z w : α) : arr4 x y z w 1 = y := rfl
@[simp] theorem arr4_2 (x y z w : α) : arr4 x y z w 2 = z := rfl
@[simp] theorem arr4_3 (x y z w : α) : arr4 x y z w 3 = w := rfl

/-- Imaginary triplet, real component. -/
def packQ (u : Fin 3 → α) (s : α) := arr4 (u 0) (u 1) (u 2) s
def imQ (q : Fin 4 → α) : Fin 3 → α := fun i => q i.castSucc
def reQ (q : Fin 4 → α) := q 3

@[simp] theorem imQ_packQ (u : Fin 3 → α) (s : α) : imQ (packQ u s) = u := by
  funext i; fin_cases i <;> rfl

@[simp] theorem reQ_packQ (u : Fin 3 → α) (s : α) : reQ (packQ u s) = s := rfl

theorem packQ_castSucc (u : Fin 3 → α) (s : α) (i : Fin 3) :
    packQ u s i.castSucc = u i := congrFun (imQ_packQ u s) i

theorem packQ_imQ_reQ (q : Fin 4 → α) : packQ (imQ q) (reQ q) = q := by
  funext i; fin_cases i <;> rfl

theorem Qext {q r : Fin 4 → α} (hi : imQ q = imQ r) (hr : reQ q = reQ r) : q = r :=
  (packQ_imQ_reQ q).symm.trans ((congr (congrArg packQ hi) hr).trans (packQ_imQ_reQ r))

theorem dot_packQ [AddCommMonoid α] [Mul α] (u v : Fin 3 → α) (s t : α) :
    packQ u s ⬝ᵥ packQ v t = u ⬝ᵥ v + s * t := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [packQ_castSucc]
  rfl

/-- Spacetime vector. -/
def vecT (s : α) (u : Fin 3 → α) := arr4 s (u 0) (u 1) (u 2)
def space (p : Fin 4 → α) : Fin 3 → α := fun i => p i.succ

@[simp] theorem vecT_zero (s : α) (u : Fin 3 → α) : vecT s u 0 = s := rfl

@[simp] theorem space_vecT (s : α) (u : Fin 3 → α) : space (vecT s u) = u := by
  funext i; fin_cases i <;> rfl

theorem vecT_succ (s : α) (u : Fin 3 → α) (i : Fin 3) : vecT s u i.succ = u i :=
  congrFun (space_vecT s u) i

theorem vecT_space (p : Fin 4 → α) : vecT (p 0) (space p) = p := by
  funext i; fin_cases i <;> rfl

/-! ## Quaternions -/

def cross3 [Sub α] [Mul α] (u v : Fin 3 → α) :=
  arr3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

/-- Quaternion product. -/
def mulQ (p q : V 4) : V 4 :=
  packQ (reQ p • imQ q + reQ q • imQ p + cross3 (imQ p) (imQ q))
        (reQ p * reQ q - imQ p ⬝ᵥ imQ q)

def conjQ (p : V 4) : V 4 := packQ (-imQ p) (reQ p)
def oneQ : V 4 := packQ 0 1

theorem mulQ_im (p q : V 4) : imQ (mulQ p q) =
    reQ p • imQ q + reQ q • imQ p + cross3 (imQ p) (imQ q) := imQ_packQ ..

theorem mulQ_re (p q : V 4) :
    reQ (mulQ p q) = reQ p * reQ q - imQ p ⬝ᵥ imQ q := rfl

local macro "expand3" : tactic =>
  `(tactic| (simp only [dotProduct, Fin.sum_univ_three, cross3, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply, arr3_0, arr3_1, arr3_2]
    <;> rarith))

theorem ext3 {f g : Fin 3 → α} (h : f 0 = g 0) (j : f 1 = g 1) (k : f 2 = g 2) :
    f = g := by
  funext i
  fin_cases i
  · exact h
  · exact j
  · exact k

theorem dot_Q (p q : V 4) : p ⬝ᵥ q = imQ p ⬝ᵥ imQ q + reQ p * reQ q := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  rfl

theorem dot_mulQ (p q : V 4) :
    mulQ p q ⬝ᵥ mulQ p q = (p ⬝ᵥ p) * (q ⬝ᵥ q) := by
  rw [dot_Q, dot_Q p, dot_Q q, mulQ_im, mulQ_re]
  expand3

theorem mulQ_assoc (p q r : V 4) : mulQ (mulQ p q) r = mulQ p (mulQ q r) := by
  apply Qext <;> simp only [mulQ_im, mulQ_re]
  · apply ext3 <;> expand3
  · expand3

theorem one_mulQ (q : V 4) : mulQ oneQ q = q := by
  apply Qext <;> simp only [mulQ_im, mulQ_re, oneQ, imQ_packQ, reQ_packQ]
  · apply ext3 <;> expand3
  · expand3

theorem mulQ_one (q : V 4) : mulQ q oneQ = q := by
  apply Qext <;> simp only [mulQ_im, mulQ_re, oneQ, imQ_packQ, reQ_packQ]
  · apply ext3 <;> expand3
  · expand3

theorem conj_mulQ (q : V 4) : mulQ (conjQ q) q = packQ 0 (q ⬝ᵥ q) := by
  rw [dot_Q]
  apply Qext <;> simp only [mulQ_im, mulQ_re, conjQ, imQ_packQ, reQ_packQ]
  · apply ext3 <;> expand3
  · expand3

/-! ## Sphere group and maps -/

/-- Antipodal negation. -/
scoped instance sphNeg {n : ℕ} : Neg (sph n) :=
  ⟨fun q => ⟨-q.1, by rw [neg_dotProduct, dotProduct_neg, neg_neg]; exact q.2⟩⟩

/-- Unit quaternions. Active under the ADS scope. -/
scoped instance s3Group : Group S3 where
  mul p q := ⟨mulQ p.1 q.1, by rw [dot_mulQ, p.2, q.2, one_mul]⟩
  one := ⟨oneQ, by simp [oneQ, dot_packQ]⟩
  inv p := ⟨conjQ p.1, by
    rw [conjQ, dot_packQ, neg_dotProduct, dotProduct_neg, neg_neg, ← dot_Q]; exact p.2⟩
  mul_assoc p q r := Subtype.ext (mulQ_assoc p.1 q.1 r.1)
  one_mul q := Subtype.ext (one_mulQ q.1)
  mul_one q := Subtype.ext (mulQ_one q.1)
  inv_mul_cancel q := Subtype.ext <| (conj_mulQ q.1).trans (congrArg (packQ 0) q.2)

theorem S3.val_mul (p q : S3) : (p * q).1 = mulQ p.1 q.1 := rfl
theorem S3.val_one : (1 : S3).1 = oneQ := rfl
theorem S3.val_inv (p : S3) : p⁻¹.1 = conjQ p.1 := rfl

namespace S3

def z (q : S3) := reQ q.1
def xyz (q : S3) := imQ q.1

/-- Image of the equator. -/
def equator (u : S2) : S3 := ⟨packQ u.1 0, by rw [dot_packQ, u.2, zero_mul, add_zero]⟩

/-- Equatorial reflection. -/
def mirror (q : S3) : S3 := -q⁻¹

end S3

def eps3 (i j k : Fin 3) : ℝ := cross3 (Pi.single i 1) (Pi.single j 1) k

namespace S3

/-- Right-invariant frame map, ambient coordinates. -/
def basisAt (q : S3) (v : V 3) : V 4 := mulQ (packQ v 0) q.1

/-- Right-invariant frame matrix, global components to preferred coordinates. -/
def frame (q : S3) : Mat 3 3 :=
  sph.coframe q * Matrix.of fun i j => basisAt q (Pi.single j 1) i

/-- Right-invariant coframe, preferred to global. -/
def coframe (q : S3) : Mat 3 3 :=
  (Matrix.of fun i j => basisAt q (Pi.single i 1) j) * sph.frame q

end S3

namespace ESU

def z (p : ESU) := S3.z p.2

def phys : Set ESU := {p | 0 < z p}
def half : Set ESU := {p | 0 ≤ z p}

def mirror (p : ESU) : ESU := (p.1, S3.mirror p.2)

/-- Spatial antipode (all four ambient coordinates). -/
def opposite (p : ESU) : ESU := (p.1, -p.2)

/-- Spatial inversion (the three imaginary coordinates). -/
def inversion (p : ESU) : ESU := (p.1, p.2⁻¹)

def shift (s : ℝ) (p : ESU) : ESU := (p.1 + s, p.2)

def spatialBlock (M : Mat 3 3) : Mat 4 4 :=
  Matrix.of (vecT (vecT 1 0) (fun i => vecT 0 (M i)))

/-- Canonical cylinder frame matrix, global components to preferred coordinates. -/
def frame (p : ESU) : Mat 4 4 := spatialBlock (S3.frame p.2)

/-- Canonical cylinder coframe, preferred to global. -/
def coframe (p : ESU) : Mat 4 4 := spatialBlock (S3.coframe p.2)

/-- Minkowski matrix (mostly plus). -/
def eta : Mat 4 4 := Matrix.diagonal (vecT (-1) (fun _ => 1))

/-- Compact Lorentz metric in preferred coordinates. -/
def compact (p : ESU) : Mat 4 4 := (coframe p)ᵀ * eta * coframe p

/-- AdS Lorentz metric in preferred coordinates. -/
def vacuum (p : ESU) : Mat 4 4 := ((z p) ^ 2)⁻¹ • compact p

end ESU

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
