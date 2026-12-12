module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ArcExpansion

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Formal expansions of matrix entries
-/

open PowerSeries Matrix

variable {K L : Type} [Field K] [CharZero K] [Field L] {Y : Type*} {I : Type}

variable {n : Type}

namespace ArcCoordinates

variable (w : ArcCoordinates K L Y I) (a : I → K)
variable [Fintype I]

def MatrixExpansion (A : Y → Matrix n n L) (dA : I → Y → Matrix n n L) : Prop :=
  ∀ i j, w.HasExpansion (fun y => A y i j) (fun k y => dA k y i j)

structure ArcMatrix (A : Y → Matrix n n L) (dA : I → Y → Matrix n n L)
    (M : Matrix n n K⟦X⟧) (dM : I → Matrix n n K⟦X⟧) : Prop where
  spec (σ) (hσ : σ ∈ w.picks) :
    MatrixSpecialization σ (fun d : w.ArcPoint a σ => d.s) M (fun d => A d.y)
  deriv (i σ) (hσ : σ ∈ w.picks) :
    MatrixSpecialization σ (fun d : w.ArcPoint a σ => d.s) (dM i) (fun d => dA i d.y)
  chain (D : Derivation ℚ K⟦X⟧ K⟦X⟧) :
    M.map D = ∑ i, D (w.path a i) • dM i

variable {w a} {A : Y → Matrix n n L} {dA : I → Y → Matrix n n L}

lemma MatrixExpansion.arcMatrix (h : w.MatrixExpansion A dA) (a : I → K) : ∃ M dM, w.ArcMatrix a A dA M dM := by
  choose p d hp using fun i j => h i j a
  refine ⟨.of p, fun k => .of fun i j => d i j k,
    fun σ s i j => (hp i j).along σ s, fun k σ s i j => (hp i j).deriv k σ s, fun D => ?_⟩
  ext i j : 1
  rw [Matrix.sum_apply]
  exact (hp i j).chain D

def Wide (w : ArcCoordinates K L Y I) : Prop :=
  ∀ a, (Set.range (fun d : w.ArcPoint a w.home => d.s)).Infinite

variable {M : Matrix n n K⟦X⟧} {dM : I → Matrix n n K⟦X⟧}

lemma ArcMatrix.ini (h : w.ArcMatrix a A dA M dM)
    {m : Matrix n n K} (e : m.map w.home = A w.here) : M.map constantCoeff = m :=
  (h.spec _ w.member).ini_eq (y := w.initialPoint a) rfl e

omit [Fintype I] [CharZero K] in
lemma path_D (w : ArcCoordinates K L Y I) (a : I → K) (i : I) :
    derivative (R := K) (w.path a i) = C (a i) := by simp [path, Derivation.leibniz]

lemma ArcMatrix.zero (h : w.ArcMatrix 0 A dA M dM)
    {m : Matrix n n K} (e : m.map w.home = A w.here) : M = m.map C := by
  have d := h.chain ((derivative (R := K)).restrictScalars ℚ)
  change M.map (derivative (R := K)) = ∑ i, derivative (R := K) (w.path 0 i) • dM i at d
  simp [path_D] at d
  ext i j : 1
  exact derivative.ext (by simpa using congrFun (congrFun d i) j)
    (by simpa using congrFun (congrFun (h.ini e) i) j)

lemma ArcMatrix.resize (h : w.ArcMatrix a A dA M dM) (hw : w.Wide) {b : I → K} {t : K}
    (hb : b = t • a) {N dN} (k : w.ArcMatrix b A dA N dN) :
    M.map (rescale t) = N := by
  let e (d : w.ArcPoint b w.home) : w.ArcPoint a w.home :=
    ⟨w.home t * d.s,d.y,fun i => by
      rw [d.on_arc,congrFun hb i,Pi.smul_apply,smul_eq_mul,map_mul]
      ring⟩
  exact ((h.spec _ w.member).pull e).resize.eq (k.spec _ w.member)
    (hw b) (fun _ => rfl)
