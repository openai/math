module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs

/-!
# Matrix coordinates for arithmetic leaves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.BC
open Matrix Module Filter
open scoped TensorProduct Topology

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {ι κ : Type*}

lemma col_tmul' [Finite ι] (a : K) (x : ι → k) :
    col k K ι (a ⊗ₜ x) = a • ((algebraMap k K) ∘ x) :=
  funext fun i ↦ col_tmul a x i

lemma col_mulVec [Fintype ι] [Finite κ]
    (A : Matrix κ ι k) (v : K ⊗[k] (ι → k)) :
    col k K κ (A.mulVecLin.baseChange K v) =
      A.map (algebraMap k K) *ᵥ col k K ι v := by
  induction v with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, col_tmul', col_tmul', mulVec_smul]
    exact congrArg (a • ·) (funext fun i ↦ RingHom.map_mulVec ..)
  | add v w h h' => rw [map_add, map_add, h, h', map_add, mulVec_add]

/-- Coordinates selected by a map. -/
def select (R : Type*) [Semiring R] (f : κ → ι) :
    (ι → R) →ₗ[R] (κ → R) := LinearMap.pi fun i ↦ LinearMap.proj (f i)

lemma select_apply {R : Type*} [Semiring R] (f : κ → ι) (v : ι → R) (i : κ) :
    select R f v i = v (f i) := rfl

lemma col_select [Finite ι] [Finite κ] (f : κ → ι) (v : K ⊗[k] (ι → k)) :
    col k K κ ((select k f).baseChange K v) = select K f (col k K ι v) := by
  funext i
  rw [select_apply, col_apply, col_apply, ← row_comp,
    show LinearMap.proj i ∘ₗ select k f = LinearMap.proj (f i) from rfl]

end BSD.Plate.BC

namespace BSD.P6.PoGeo
open Matrix Module Plate VHS Filter
open scoped TensorProduct Topology

namespace Leaf

variable {ι : Type} [Fintype ι]

/-- Pull a matrix-coordinate flag back to complexified rational columns. -/
def flag (F : Fil ι) (i : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (ι → ℚ)) :=
  (F i).comap (BC.col ℚ ℂ ι).toLinearMap

lemma mem_flag (F : Fil ι) (i : ℤ) (x : ℂ ⊗[ℚ] (ι → ℚ)) :
    x ∈ flag F i ↔ BC.col ℚ ℂ ι x ∈ F i := Iff.rfl

lemma flag_antitone {F : Fil ι} (h : Antitone F) : Antitone (flag F) :=
  fun _ _ hij ↦ Submodule.comap_mono (h hij)

variable [DecidableEq ι]

variable {G : Subgroup (GalAbs ℚ)} (M : Matrix ι ι ℤ)
  (R : G → Matrix ι ι ℤ_[2])

/-- Total retraction onto a subgroup. -/
def nearby (G : Subgroup (GalAbs ℚ)) (g : GalAbs ℚ) : G := by
  classical exact if h : g ∈ G then ⟨g,h⟩ else 1

lemma nearby_coe (g : G) : nearby G g = g := by
  rw [nearby, _root_.dite_eq_left g.prop]

/-- The leaf associated to action matrices in integral coordinates. -/
def mat : Leaf (ι → ℚ) where
  mono := (extendMat ℚ M).mulVecLin
  gal g :=
    let e := BC.col ℚ ℚ_[2] ι
    let A := extendMat ℚ_[2] (R (nearby G g))
    e.symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ e.toLinearMap

lemma mono_mat (x : ι → ℚ) :
    (mat M R).mono x = extendMat ℚ M *ᵥ x := rfl

lemma col_mono_mat {K : Type*} [Field K] [Algebra ℚ K]
    (x : K ⊗[ℚ] (ι → ℚ)) :
    BC.col ℚ K ι ((mat M R).mono.baseChange K x) =
      extendMat K M *ᵥ BC.col ℚ K ι x := by
  rw [show (mat M R).mono = (extendMat ℚ M).mulVecLin from rfl,
    BC.col_mulVec, show (extendMat ℚ M).map _ = extendMat K M from ?_]
  ext i j
  change algebraMap ℚ K (algebraMap ℤ ℚ (M i j)) = algebraMap ℤ K (M i j)
  simp

lemma col_gal_mat (g : GalAbs ℚ) (x : ℚ_[2] ⊗[ℚ] (ι → ℚ)) :
    BC.col ℚ ℚ_[2] ι ((mat M R).gal g x) =
      extendMat ℚ_[2] (R (nearby G g)) *ᵥ BC.col ℚ ℚ_[2] ι x := by
  simp [mat]

lemma col_gal_mat_coe (g : G) (x : ℚ_[2] ⊗[ℚ] (ι → ℚ)) :
    BC.col ℚ ℚ_[2] ι ((mat M R).gal g x) =
      extendMat ℚ_[2] (R g) *ᵥ BC.col ℚ ℚ_[2] ι x := by
  rw [col_gal_mat, nearby_coe]

end Leaf
end BSD.P6.PoGeo

end OAI.NumberTheory.BirchSwinnertonDyer
