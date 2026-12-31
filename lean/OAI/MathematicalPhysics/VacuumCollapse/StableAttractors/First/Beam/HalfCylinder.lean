module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold

/-!
# Between cylinder and punctured coordinates

Cylindrical fields may be local (on ℝ⁴) or periodized; in either case
we can evaluate them in a zone for return to punctured space.
This file defines the basic operators for transfer both ways.
Also the jets on synthesis rows: normalized punctured derivatives
in cylinder coordinates, taking evolution into account.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam

set_option autoImplicit false

open Torus Roll

/-- Reduce into fundamental cube. Same as `Torus.Fold.rep`; here in the beam namespace,
unfolding directly to an addition. -/
def torCell {d : ℕ} (x : X d) : X d :=
  x + Torus.step (Torus.Fold.wind x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Periodize by restriction and translation. -/
def tile {d : ℕ} : (X d → E) →ₗ[ℝ] (X d → E) where
  toFun f x := f (torCell x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Trial]

def InZone (n : ℕ) (f : X 4 → E) : Prop :=
  ∀ z, f z ≠ 0 → zone n z = 1

def zoom (n : ℕ) (i : ℤ) : (X 4 → E) →ₗ[ℝ] (X 4 → E) where
  toFun f z := zone n z • DSS.patch i f (pun z)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

/-- View on the cylinder of patch `i`, with zone cutoff of index `n`; periodized. -/
def view (n : ℕ) (i : ℤ) : (X 4 → E) →ₗ[ℝ] (X 4 → E) :=
  tile ∘ₗ zoom n i

/-- Sum contributions from patches via zone cutoff of index `n`. -/
def assemble (n : ℕ) : (ℤ → X 4 → E) →ₗ[ℝ] (X 4 → E) where
  toFun f x := ∑ i ∈ patches x, zone n (atPatch i x) • f i (atPatch i x)
  map_add' _ _ := by
    funext x
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' t f := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

/-- The scaled coordinate vector fields. -/
def dir (a : Fin 4) (z : X 4) : X 4 :=
  if a = 0 then c⁻¹ • X.cons 1 ((-C (z 0)) • z.tail) else axis (X 4) a

/-- Punctured derivative, in units ε S. -/
def stroke (ε : ℝ) (w : List (Fin 4)) (f : X 4 → E) (z : X 4) : E :=
  (ε * S (z 0)) ^ w.length • pds w (f ∘ back) (pun z)

/-- Apply one more letter (to a jet of order `n`). -/
def ink (ε : ℝ) (a : Fin 4) (n : ℕ) (f : X 4 → E) (z : X 4) : E :=
  ε • (fderiv ℝ f z (dir a z) - (dir a z 0 * C (z 0) * n) • f z)

variable [NormedSpace ℂ E] {M : ℕ}

/-- Homogeneous row jet assuming evolution by `g`. -/
def stamp (ε : ℝ) (g : Gen M) : List (Fin 4) →
    (Slot M → X 4 → E) → (Slot M → X 4 → E)
  | [], b => b
  | a :: w, b =>
    let d := stamp ε g w b
    fun i z => ink ε a w.length (d i) z +
      (ε * dir a z 0) • ∑ j, g (z 0) i j • d j z

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam
