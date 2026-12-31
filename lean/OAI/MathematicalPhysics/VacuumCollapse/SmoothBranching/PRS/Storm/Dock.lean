module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Coast
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Canyon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Weight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Stability contracts for chambers

`BoltAPI`: prolongation of a wave operator (curl-modified) and
inheritance of trapped-ray decay at the next lower level.

`Harbor` (medium) and `Wire` (stabilizing feedback): admissible
perturbations on a chamber, including steep but small-amplitude changes
near moving axes. Geometric and regularity conditions.

`ShelterAPI`: the trapped-ray growth bounds + absence of global
obstructions on the reference imply *energy-level* decay across
periods and continued absence of obstructions on perturbations.
That assertion does **not** require trapped-ray growth bounds on
the perturbed medium. (For high regularity of solutions such
additional bounds will be supplied separately.)
Also a weighted local energy estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set WJ Ha Micro
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section

/-!
## Differentiated chambers

A prolongation of the wave system, for isotropic high estimates
(varies the recovery argument of PRS III.G1). The key term is an added
curl, which will allow us to derive decay of amplitudes on trapped rays
directly from decay for the input system — and so apply low-order
stabilization even to prolonged systems.

This section sets up the operators.
-/

open scoped Kronecker

local notation "D" => Fin 4

/-- Extra first-order term in the prolonged system:
`∂ᵣ Aⁱˢ ∂ᵢ vₛ + M A⁰ⁱ (∂ᵢ vᵣ − ∂ᵣ vᵢ)`. -/
def fork (M : ℝ) (a : Jet1 (Mat 4 4)) (i : D) : Mat 4 4 :=
  .of fun r s => a.2 r i s +
    M * (a.1 0 i * (1 : Mat 4 4) r s - (1 : Mat 4 4) r i * a.1 0 s)

theorem fork_add (M : ℝ) (a b : Jet1 (Mat 4 4)) (i : D) :
    fork M (a + b) i = fork M a i + fork M b i := by
  ext
  simp [fork]
  ring

theorem fork_smul (M c : ℝ) (a : Jet1 (Mat 4 4)) (i : D) :
    fork M (c • a) i = c • fork M a i := by
  ext
  simp [fork]
  ring

theorem fork_affine (M : ℝ) (a : Jet1 (Mat 4 4)) (i : D) :
    fork M a i = fork 0 a i + M • (fork 1 a i - fork 0 a i) := by
  ext
  simp [fork]

variable {I : Type} [Fintype I]

def rodMap : Jet1 (I → ℂ) →L[ℂ] (D × I → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun j i := j.2 i.1 i.2
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

def rod (u : Ground (I → ℂ)) : Ground (D × I → ℂ) :=
  fun t x => rodMap (u.j1 t x)

/-- RHS in the prolonged system, besides differentiated forcing. -/
def spar : Jet1 (LC I ℝ) →L[ℝ] Jet1 (I → ℂ) →L[ℝ] (D × I → ℂ) :=
  bundle₂ (fun a j i => (toComplexL (a.2 i.1)).lower j i.2)
    (fun _ _ _ => by funext; simp [LC.add_lower])
    (fun _ _ _ => by funext; simp [LC.smul_lower])
    (fun _ _ _ => by funext; simp [LC.lower_add])
    (fun _ _ _ => by funext; simp [LC.lower_smul])

theorem spar_csmul (a : Jet1 (LC I ℝ)) (j : Jet1 (I → ℂ)) (z : ℂ) :
    spar a (z • j) = z • spar a j :=
  funext fun i => congrFun (LC.lower_smul (toComplexL (a.2 i.1)) z j) i.2

theorem InBall.rod {r : ℝ} {u : Ground (I → ℂ)} (hu : InBall r u) : InBall r (rod u) :=
  fun t x hx => by rw [Storm.rod, hu.j1 t x hx, map_zero]

theorem Twist.rod {P : ℝ} {z : ℂ} {u : Ground (I → ℂ)} (hu : Twist P z u) :
    Twist P z (rod u) :=
  fun t => funext fun x => by rw [Storm.rod, hu.j1, Pi.smul_apply, map_smul]; rfl

theorem per_rod {u : Ground (I → ℂ)} (hu : u.Per univ) : (rod u).Per univ :=
  fun t ht x k => congrArg rodMap (per_j1 hu t ht x k)

theorem class_rod {s : ℕ} {u : Ground (I → ℂ)} (hu : u.Class (s + 1) univ) :
    (rod u).Class s univ :=
  fun t ht x => ((rodMap (I := I)).restrictScalars ℝ).contDiff.contDiffAt.comp _ (hu.j1 t ht x)

variable [DecidableEq I]

def boltMap (M : ℝ) : LC I ℝ × Jet1 (Mat 4 4) →L[ℝ] LC (D × I) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun a := (a.1.a, fun i => 1 ⊗ₖ a.1.b i + fork M a.2 i ⊗ₖ 1, 1 ⊗ₖ a.1.c)
    map_add' x y := Prod.ext rfl (Prod.ext (funext fun i => by
      simp only [Prod.fst_add, Prod.snd_add, LC.b, Pi.add_apply, Matrix.kronecker_add,
        fork_add, Matrix.add_kronecker]
      exact add_add_add_comm ..) (Matrix.kronecker_add ..))
    map_smul' c x := Prod.ext rfl (Prod.ext (funext fun i => by
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, LC.b, Pi.smul_apply,
        Matrix.kronecker_smul, fork_smul, Matrix.smul_kronecker, smul_add])
      (Matrix.kronecker_smul ..))
  }

theorem boltMap_apply (M : ℝ) (a : LC I ℝ × Jet1 (Mat 4 4)) :
    boltMap M a = (a.1.a, fun i => 1 ⊗ₖ a.1.b i + fork M a.2 i ⊗ₖ 1, 1 ⊗ₖ a.1.c) := rfl

theorem boltMap_affine (M : ℝ) (a : LC I ℝ × Jet1 (Mat 4 4)) :
    boltMap M a = boltMap 0 a + M • (boltMap 1 a - boltMap 0 a) := by
  simp only [boltMap_apply, Prod.mk_add_mk, Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero,
    add_zero]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_sub_add_left_eq_sub]
  rw [fork_affine M, Matrix.add_kronecker, Matrix.smul_kronecker, add_assoc]
  congr 4
  ext
  exact sub_mul ..

/-- System augmented with a curl-price `M`. -/
def bolt (M : ℝ) (L : Ground (LC I ℝ)) : Ground (LC (D × I) ℝ) :=
  fun t x => boltMap M (L t x, (topA L).j1 t x)

theorem bolt_affine (M : ℝ) (L : Ground (LC I ℝ)) :
    bolt M L = bolt 0 L + M • (bolt 1 L - bolt 0 L) :=
  funext fun _ => funext fun _ => boltMap_affine ..

private theorem periodic_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} {P : ℝ} (h : Function.Periodic u P) :
    Function.Periodic u.j1 P := by
  have e : (fun y => u.uncurry (y + tx P 0)) = u.uncurry := by
    funext y
    rw [Ground.uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, h]; rfl
  refine fun t => funext fun x => Prod.ext (congrFun (h t) x) (funext fun i => ?_)
  simpa only [e, ← tx_add, add_zero] using!
    (congrFun (pds_translate (tx P 0) u.uncurry [i]) (tx t x)).symm

variable {L : Ground (LC I ℝ)} {P : ℝ}

theorem topA_bolt (M : ℝ) : topA (bolt M L) = topA L := rfl

theorem class_bolt (M : ℝ) {s : ℕ} (h : L.Class s univ) (ha : (topA L).Class (s + 1) univ) :
    (bolt M L).Class s univ :=
  fun t ht x => (boltMap (I := I) M).contDiff.contDiffAt.comp _
    ((h t ht x).prodMk (ha.j1 t ht x))

theorem Sea.bolt (h : Sea P L) (M : ℝ) : Sea P (bolt M L) where
  period := h.period
  smooth := class_bolt M h.smooth h.high
  per := by
    have ha : (topA L).Per univ := fun t ht x k => congrArg LC.a (h.per t ht x k)
    intro t ht x k; rw [Storm.bolt, h.per t ht, per_j1 ha t ht]; rfl
  high := h.high
  good := h.good
  time := by
    have ha : Function.Periodic (topA L) P :=
      fun t => funext fun x => congrArg LC.a (congrFun (h.time t) x)
    exact fun t => funext fun x => congrArg (boltMap M)
      (Prod.ext (congrFun (h.time t) x) (congrFun (periodic_jet ha t) x))

theorem Coast.bolt {back : Bool} {r : ℝ} (h : Coast back r P L) (M : ℝ) :
    Coast back r P (bolt M L) :=
  ⟨h.toSea.bolt M, h.radius, h.flux⟩

class BoltAPI : Prop where
  wc {I : Type} [Fintype I] [DecidableEq I]
    {L : Ground (LC I ℝ)} {u : Ground (I → ℂ)} (M : ℝ) :
    L.Class 1 univ → u.Class 3 univ →
    wcC (bolt M L) (rod u) =
      rod (wcC L u) + fun t x => spar (L.j1 t x) (u.j1 t x)
  ice {I : Type} [Fintype I] [DecidableEq I]
    {back : Bool} {r P : ℝ} {L : Ground (LC I ℝ)} :
    Coast back r P L →
    ∃ M, ∀ j α : ℝ,
      Icicle back r P L (j + 1) α → Icicle back r P (bolt M L) j α

  region {I : Type} [Fintype I] {L : Ground (LC I ℝ)} {P : ℝ} :
    Sea P L → WC.Region univ 200000 (mach L .off).w

namespace Sea
export BoltAPI (region)
end Sea

end

/-! ## Perturbations and low-order control -/

open Ultra

variable {I : Type} [Fintype I]

structure FIR.Firm (d : FIR I) (r P : ℝ) : Prop where
  nice : d.Nice P base
  held : d.Held (actRegion r ∅)

abbrev freeze (back : Bool) (r P : ℝ) (L : Ground (LC I ℝ)) (d : FIR I) (α : ℝ) : Prop :=
  (mach L (d.toDelay P)).Zero (shop back r) P 32 α

structure Harbor (n : ℕ) (K : Hy ℝ) (back : Bool) (r P : Hy ℝ)
    (L₀ L : Hy (Ground (LC I ℝ))) (R : Hy (V 4 → ℝ)) : Prop where
  huge : Huge n K
  std_r : Std n r
  std_P : Std n P
  std_L : Std n L₀
  raw : Ev (Coast back r P L₀)
  sea : Ev (Sea P L)
  weight : Ev (Weight P R)
  across : Across n K R L₀ L

structure Wire (n : ℕ) (r P : Hy ℝ) (d₀ d : Hy (FIR I)) : Prop where
  std : Std n d₀
  raw : Ev (d₀.Firm r P)
  firm : Ev (d.Firm r P)
  close : ∃ ε : Hy ℝ, ε ≺[Budget.level n] 1 ∧ Ev (d₀.Close d ε)

/-- Weighted estimate for the free equation on one slab. -/
def Bulk (P : ℝ) (L : Ground (LC I ℝ)) (R : V 4 → ℝ) (C : ℝ) : Prop :=
  ∀ u : Ground (I → ℝ), u.Class 2 (Icc 0 P) → u.Per (Icc 0 P) →
    ∀ d : ℝ, Ground.Phase.gauge 1 (u.pair 0) d →
      dn (cell P) R ((mach L .off).op u).uncurry ≤ d →
        Ground.Wave 1 (Icc 0 P) u (C*d) ∧ zn (cell P) R u.uncurry ≤ C*d

/-- Stability for admissible perturbations. -/
structure Shelter (n : ℕ) (K : Hy ℝ) (back : Bool) (r P : Hy ℝ)
    (L₀ L : Hy (Ground (LC I ℝ))) (R : Hy (V 4 → ℝ)) : Prop where
  coast : Ev (Coast back r P L)
  bolt [DecidableEq I] {M : Hy ℝ} : Std n M →
    Harbor n K back r P (bolt M L₀) (bolt M L) R
  bulk : ∃ C : Hy ℝ, C ≲[Budget.subpow n K] 1 ∧ Ev (0 < C) ∧ Ev (Bulk P L R C)
  grid [DecidableEq I] {d₀ d : Hy (FIR I)} {α : Hy ℝ} :
    Wire n r P d₀ d → Std n α →
    Ev (Icicle back r P L₀ 1 α) → Ev (Icicle back r P L₀ 32 α) →
    Ev (freeze back r P L₀ d₀ α) →
    Ev (freeze back r P L d α) ∧
      ∃ β C : Hy ℝ, Std n β ∧ Std n C ∧ Ev (β < α) ∧ Ev (0 < C) ∧
        Ev ((mach L (d.toDelay P)).Grid (shop back r) P 1 univ β C)

class ShelterAPI : Prop where
  shelter {I : Type} [Fintype I] {n : ℕ} {K : Hy ℝ} {back : Bool} {r P : Hy ℝ}
      {L₀ L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)} :
    Harbor n K back r P L₀ L R → Shelter n K back r P L₀ L R
  safe {I : Type} [Fintype I] [DecidableEq I] {back : Bool} {r P α : ℝ}
      {L₀ : Ground (LC I ℝ)} {d₀ : FIR I} :
    Coast back r P L₀ → d₀.Firm r P →
    Icicle back r P L₀ 1 α → Icicle back r P L₀ 32 α → freeze back r P L₀ d₀ α →
    ∃ ε > 0, ∀ {L : Ground (LC I ℝ)} {d : FIR I},
      Coast back r P L → d.Firm r P →
      (∀ t x, ‖L.j1 t x - L₀.j1 t x‖ ≤ ε) →
      d₀.Close d ε →
      freeze back r P L d α

theorem Harbor.shelter [ShelterAPI]
    {n : ℕ} {K : Hy ℝ} {back : Bool} {r P : Hy ℝ}
    {L₀ L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)}
    (h : Harbor n K back r P L₀ L R) : Shelter n K back r P L₀ L R :=
  ShelterAPI.shelter h

theorem Wire.refl {n : ℕ} {r P : Hy ℝ} {d : Hy (FIR I)}
    (h : Std n d) (hf : Ev (d.Firm r P)) : Wire n r P d d := by
  refine ⟨h, hf, hf, 0, fun e => ?_, .of_forall ⟨rfl, by simp, by simp⟩⟩
  exact (e.nz (.of_forall one_ne_zero)).exists.choose_spec rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
