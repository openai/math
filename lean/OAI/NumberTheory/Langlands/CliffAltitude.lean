module
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
public import Mathlib.Tactic.DeriveFintype

/-!
# Width coordinates for binary contact

We use the **total** horizontal length vector. Geometrically this
sum plus one vertical (aperture) coordinate suffices. To keep track
of budgets for lower bounds, two further (ghost) coordinates track
the amount of each input which is in a designated color.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

set_option backward.isDefEq.respectTransparency.types false in
inductive Beacon
  | j | x | y
  deriving Fintype, DecidableEq

variable {Leg : Type} (c : ClockData Leg)

abbrev PeakPigment := c.Jump ⊕ Beacon

abbrev PeakWidth := c.PeakPigment → ℝ

namespace PeakWidth

variable {c : ClockData Leg}

def total : c.PeakWidth →ₗ[ℝ] (c.Jump → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (.inl i)

def ap : c.PeakWidth →ₗ[ℝ] ℝ := LinearMap.proj (.inr .j)

def mx : c.PeakWidth →ₗ[ℝ] ℝ := LinearMap.proj (.inr .x)

def my : c.PeakWidth →ₗ[ℝ] ℝ := LinearMap.proj (.inr .y)

def mk (z : c.Jump → ℝ) (a x y : ℝ) : c.PeakWidth :=
  Sum.elim z fun
    | .j => a
    | .x => x
    | .y => y

@[simp] theorem total_mk (z : c.Jump → ℝ) a x y : total (mk z a x y) = z := rfl
@[simp] theorem ap_mk (z : c.Jump → ℝ) a x y : ap (mk z a x y) = a := rfl
@[simp] theorem mx_mk (z : c.Jump → ℝ) a x y : mx (mk z a x y) = x := rfl
@[simp] theorem my_mk (z : c.Jump → ℝ) a x y : my (mk z a x y) = y := rfl

theorem ext {u v : c.PeakWidth}
    (ht : total u = total v) (ha : ap u = ap v) (hx : mx u = mx v) (hy : my u = my v) :
    u = v := by
  funext i
  rcases i with k|(_|_|_)
  · exact congrFun ht k
  · exact ha
  · exact hx
  · exact hy

theorem mk_add (z z' : c.Jump → ℝ) a a' x x' y y' :
    mk (z+z') (a+a') (x+x') (y+y') = mk z a x y + mk z' a' x' y' := by
  apply ext <;> simp

theorem mk_smul (r : ℝ) (z : c.Jump → ℝ) a x y :
    mk (r • z) (r * a) (r * x) (r * y) = r • mk z a x y := by
  apply ext <;> simp

def assemble {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (z : M →ₗ[ℝ] (c.Jump → ℝ)) (a x y : M →ₗ[ℝ] ℝ) :
    M →ₗ[ℝ] c.PeakWidth where
  toFun m := mk (z m) (a m) (x m) (y m)
  map_add' _ _ := by rw [map_add, map_add, map_add, map_add, mk_add]
  map_smul' _ _ := by rw [map_smul, map_smul, map_smul, map_smul]; exact mk_smul ..

/-- Raw mass formula (divide by squared reference volume for the
normalized version). -/
def raw [Fintype Leg] (w : c.Panel → ℝ) (z : c.PeakWidth) : ℝ :=
  c.contact w (c.signed (c.span (total z))) (ap z)

end PeakWidth
end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
