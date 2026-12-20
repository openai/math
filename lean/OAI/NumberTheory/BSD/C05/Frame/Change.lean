module
public import OAI.NumberTheory.BSD.C05.Gauss.Frame

/-!
# Changing inputs in a frame problem

The zero-residue proof will reparameterize the two Gaussian halves
separately through linear maps, preserving bilinearity of charges.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame

/-- Linear input substitution with new index type j, old index type i. -/
structure Change (i j : Type*) where
  x : (j → ℝ) →ₗ[ℝ] (i → ℝ)
  y : (j → ℝ) →ₗ[ℝ] (i → ℝ)

namespace Change

variable {i j k : Type*} (L : Change i j)

def map : Pair j →ₗ[ℝ] Pair i := L.x.prodMap L.y

theorem map_apply (z) : L.map z = (L.x z.1, L.y z.2) := rfl

@[simp] theorem fst_map (z) : (L.map z).1 = L.x z.1 := rfl
@[simp] theorem snd_map (z) : (L.map z).2 = L.y z.2 := rfl

def id (i : Type*) : Change i i where
  x := LinearMap.id
  y := LinearMap.id

@[simp] theorem map_id (z) : (id i).map z = z := rfl

def comp (M : Change j k) : Change i k where
  x := L.x.comp M.x
  y := L.y.comp M.y

@[simp] theorem map_comp (M : Change j k) (z) :
    (L.comp M).map z = L.map (M.map z) := rfl

/-- Restore a frame in the original input space. -/
def onFrame {m} (F : Frame j m) : Frame i m :=
  fun a => L.map (F a)

theorem run_onFrame {m} (F : Frame j m) (s) :
    run (L.onFrame F) s = L.map (run F s) := by
  simp [run_def, map_apply, onFrame]

end Change

/-- Input substitution including new index type. -/
structure Setup (i : Type) where
  j : Type
  [fin : Fintype j]
  change : Change i j

attribute [instance] Setup.fin

def Setup.id (i : Type) [Fintype i] : Setup i where
  j := i
  change := Change.id i

def Setup.comp {i j : Type} [Fintype j] (A : Setup i) (L : Change A.j j) : Setup i where
  j := j
  change := A.change.comp L

end OAI.NumberTheory.BSD.GFrame
