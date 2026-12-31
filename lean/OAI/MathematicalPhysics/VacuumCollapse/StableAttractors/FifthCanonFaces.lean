module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonMode

/-!
# Leading coefficient transfer with twisting

Builds on faces, square-zero laws, and triangular
differentials `Diff.Tri`. Here, for such differentials:

* If a wave input has a face at degree s, applying a linear ledger operation
  gives a face at s as well; its coefficient is given by the same operation
  on the face coefficient, with empty degree as background and frequency
  shift of s on the input.
* If a perturbation of the state has a nonempty face s with metric-only
  coefficient there, then even a nonlinear ledger operation changes according
  to the corresponding rule on this face (linearize first).

See e.g. `Diff.Tri.linF`, `Diff.Tri.F`. The frequency-shifted operators
on the coefficients are `Sheet.slotF`, etc.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open ER

variable {R σ ι : Type} [CommRing R]

namespace Diff

open Nil

/-- Twisted derivatives on arrays. -/
def sh (D : Diff (Fin 4) R) (p : Four R) (x : ι → R) (i : Fin 4) : ι → R :=
  fun k => D.shift p i (x k)

def shh (D : Diff (Fin 4) R) (p : Four R) (x : ι → R) (i j : Fin 4) : ι → R :=
  D.sh p (D.sh p x j) i

variable {D : Diff (Fin 4) R}

theorem Twist.tri (w : D.Twist σ) : w.diff.Tri D w.freqAt :=
  ⟨w.freqAt_empty, fun i _ _ _ h => by rw [w.coeff_diff, h.coeff]; rfl⟩

namespace Tri

variable {δ : Diff (Fin 4) (Nil σ R)} {p : Finset σ → Four R} {s : Finset σ}
variable (h : δ.Tri D p)
include h

theorem diff4 (i : Fin 4) {x : ι → Nil σ R} {a} (hx : FaceV s x a) :
    FaceV s (d4 δ x i) (D.sh (p s) a i) :=
  fun k => h.diff i (hx k)

end Tri
end Diff

open Nil
variable [Algebra ℚ R] {D : Diff (Fin 4) R} {s : Finset σ}

/-! ## Sheet operators at a frequency -/

namespace ER.Sheet

variable (b : Sheet R) (D : Diff (Fin 4) R) (p : Four R)

/-- Wave jet with shifted derivatives. -/
def slotInp (v : Ten R) : Inp R :=
  Inp.mk v (D.sh p v) (D.shh p v) 0

def slotF (v : Ten R) : Ten R :=
  (b.inp D).linF b.u b.r (slotInp D p v)

def slotC (v : Ten R) : Four R :=
  (b.inp D).linC b.u (slotInp D p v)

def slotEin (v : Ten R) : Ten R :=
  (b.inp D).linEin b.u (slotInp D p v)

def slotJ (v : Four R) : Ten R :=
  Raw.J b.g (d4 D b.g) b.z v (D.sh p v)

def slotXAux (v : Four R) : Four R :=
  (b.inp D).xF b.u b.r v (D.sh p v) (D.shh p v)

def slotCAux (v : Four R) : Four R :=
  (b.inp D).cF b.u b.r v (D.sh p v) (D.shh p v)

end ER.Sheet

namespace Diff.Tri

open RateLink

variable {δ : Diff (Fin 4) (Nil σ R)} {p : Finset σ → Four R}
variable (h : δ.Tri D p)
include h

variable {x y : Sheet (Nil σ R)} {b : Sheet R}
variable {t : Sheet (Nil σ R)} {v : Ten R}
variable {u : Four (Nil σ R)} {w : Four R}

omit [Algebra ℚ R] in
theorem inp_base : coeffV (x.inp δ) ∅ = Sheet.inp (coeffV x ∅) D := by
  funext i
  match i with
  | .g _ | .data (.a _) | .data .lam | .data (.f _) => rfl
  | .p .. | .data (.da ..) => exact h.base _ _
  | .q .. => exact (h.base ..).trans (congrArg _ (h.base ..))

omit [Algebra ℚ R] in
theorem inp (f : FaceV s t (Sheet.wave v)) : FaceV s (t.inp δ) (Sheet.slotInp D (p s) v) := by
  intro i
  match i with
  | .g _ | .data (.a _) | .data .lam | .data (.f _) => exact f _
  | .p .. => exact h.diff _ (f _)
  | .q .. => exact h.diff _ (h.diff _ (f _))
  | .data (.da i k) =>
    change Face s (δ i (t.a k)) 0
    rw [← shift_zero (D := D) (p s) i]
    exact h.diff i (f _)

private theorem env (s : Finset σ) (e : coeffV x ∅ = b) (i : IdI) :
    (face D s).rel (0 * (i.weight : ℝ)) (x.inp δ i) (b.inp D i) := by
  rw [zero_mul, face_zero]
  exact congrFun (e ▸ h.inp_base) i

private theorem token (f : FaceV s t (Sheet.wave v)) (i : IdI) :
    (face D s).rel (0 * (i.weight : ℝ) + 1) (t.inp δ i) (Sheet.slotInp D (p s) v i) := by
  rw [zero_mul, zero_add, face_one]
  exact h.inp f i

theorem linF (g : x.Good) (e : coeffV x ∅ = b) (f : FaceV s t (Sheet.wave v)) :
    FaceV s (x.linF δ t) (b.slotF D (p s) v) := by
  have k := face_fields D s g e
  exact vec.toFace (Inp.linF.fee _ 0 1 (h.env s e) k.u k.r (h.token f)) (by simp)

theorem linC (g : x.Good) (e : coeffV x ∅ = b) (f : FaceV s t (Sheet.wave v)) :
    FaceV s (x.linC δ t) (b.slotC D (p s) v) := by
  have k := face_fields D s g e
  exact vec.toFace (Inp.linC.fee _ 0 1 (h.env s e) k.u (h.token f)) (by simp)

theorem linEin (g : x.Good) (e : coeffV x ∅ = b) (f : FaceV s t (Sheet.wave v)) :
    FaceV s (x.linEin δ t) (b.slotEin D (p s) v) := by
  have k := face_fields D s g e
  exact vec.toFace (Inp.linEin.fee _ 0 1 (h.env s e) k.u (h.token f)) (by simp)

private theorem d (f : FaceV s u w) (i) :
    (face D s).vec (1+0) (d4 δ u i) (D.sh (p s) w i) := by
  rw [add_zero, face_vec]
  exact h.diff4 i f

private theorem dd (f : FaceV s u w) (i j) :
    (face D s).vec (1+2*0) (dd4 δ u i j) (D.shh (p s) w i j) := by
  rw [mul_zero, add_zero, face_vec]
  exact h.diff4 i (h.diff4 j f)

theorem xAux (g : x.Good) (e : coeffV x ∅ = b) (f : FaceV s u w) :
    FaceV s (x.xAux δ u) (b.slotXAux D (p s) w) := by
  have k := face_fields D s g e
  exact vec.toFace (Inp.xF.fee _ 0 1 (h.env s e) k.u k.r (face_vec.mpr f) (h.d f) (h.dd f)) (by simp)

theorem cAux (g : x.Good) (e : coeffV x ∅ = b) (f : FaceV s u w) :
    FaceV s (x.cAux δ u) (b.slotCAux D (p s) w) := by
  have k := face_fields D s g e
  exact vec.toFace (Inp.cF.fee _ 0 1 (h.env s e) k.u k.r (face_vec.mpr f) (h.d f) (h.dd f)) (by simp)

theorem J (g : x.Good) (e : coeffV x ∅ = b) (f : FaceV s u w) :
    FaceV s (x.J δ u) (b.slotJ D (p s) w) := by
  have k := face_fields D s g e
  have r (i) : (face D s).vec (0+0) (d4 δ x.g i) (d4 D b.g i) := by
    subst b
    intro j
    rw [add_zero, face_zero]
    exact h.base ..
  exact vec.toFace (Raw.J.fee _ 0 0 1 k.metric r k.z (face_vec.mpr f) (h.d f)) (by simp)

theorem F (hs : s.Nonempty) (gx : x.Good) (gy : y.Good) (e : coeffV y ∅ = b)
    (f : FaceV s (x-y) (Sheet.wave v)) :
    FaceV s (x.F δ - y.F δ) (b.slotF D (p s) v) :=
  h.transfer hs f (·.F gx gy) (h.linF gy e f)

theorem C (hs : s.Nonempty) (gx : x.Good) (gy : y.Good) (e : coeffV y ∅ = b)
    (f : FaceV s (x-y) (Sheet.wave v)) :
    FaceV s (x.C δ - y.C δ) (b.slotC D (p s) v) :=
  h.transfer hs f (·.C gx gy) (h.linC gy e f)

theorem ein (hs : s.Nonempty) (gx : x.Good) (gy : y.Good) (e : coeffV y ∅ = b)
    (f : FaceV s (x-y) (Sheet.wave v)) :
    FaceV s (x.ein δ - y.ein δ) (b.slotEin D (p s) v) :=
  h.transfer hs f (·.ein gx gy) (h.linEin gy e f)

end Diff.Tri

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
