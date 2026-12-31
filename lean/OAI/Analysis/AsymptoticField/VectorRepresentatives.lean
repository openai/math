module

public import OAI.Analysis.AsymptoticField.VectorRepresentation
public import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Growth
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.VectorCalculus.MatrixIdentities
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Vectors and matrices: switching models

Constant linear maps on finite-dimensional spaces have no growth cost
on the logarithmic scale. This gives an isometry between two models:

* the quotient of moderate sequences of Euclidean vectors;
* vectors with entries in the quotient (e.g., `AsymptoticVector d` for real vectors).

Similarly for linear maps (second model: matrices). Thus we can use
Euclidean representatives (`VRep`) for vectors and operator representatives
(`MRep`) for matrices. We provide the representative calculus,
e.g. for growth bounds and matrix algebra.

See also `CEu` (`SmoothRepresentative.Euclid`): underlying vectors as in the second model,
representatives as in the first.
-/

open OAI.Analysis.VectorCalculus OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open scoped Matrix Matrix.Norms.Elementwise FastVector FastCol

variable [Scale] {d e : ℕ}

/-! ## Lifting fixed continuous linear maps to the quotient -/

section
variable {𝕜 : Type} [RCLike 𝕜]

section Lift

variable {X Y : Type} {E F : Type}
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model X (fun _ => E)]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Model Y (fun _ => F)]
variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ModelNorm X (fun _ => E)]
variable [SeminormedAddCommGroup F] [NormedSpace ℝ F] [ModelNorm Y (fun _ => F)]

/-- Lift a fixed continuous linear map to the quotient. -/
theorem exists_const_CLM_repOn (f : E →L[ℝ] F) :
    ∃ A : X →L[𝓡] Y, RepOn (fun _ => f) A Set.univ ∧ ∀ x, ‖A x‖ ≤ ‖x‖ := by
  obtain ⟨A, hA⟩ := exists_CLM_repOn (X := X) (Y := Y) (L := fun _ => f)
    (PolyGrowth.const _)
  refine ⟨A, hA, fun x => (A.le_opNorm x).trans ?_⟩
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [← Real.exp_zero, norm_CLM_repOn (L := fun _ => f) hA, scalePower_zero]
  exact Growth.const _

/-- A fixed continuous linear equivalence lifts to an isometry on the quotient. -/
theorem exists_const_equiv_repOn (f : E ≃L[ℝ] F) :
    ∃ e : X ≃ₗᵢ[𝓡] Y, RepOn (fun _ => f) e Set.univ ∧ RepOn (fun _ => f.symm) e.symm Set.univ := by
  obtain ⟨A, hA, bA⟩ := exists_const_CLM_repOn (X := X) (Y := Y) (f : E →L[ℝ] F)
  obtain ⟨B, hB, bB⟩ := exists_const_CLM_repOn (X := Y) (Y := X) (f.symm : F →L[ℝ] E)
  let e : X ≃ₗ[𝓡] Y := {
    A.toLinearMap with
    invFun := B
    left_inv x := by
      obtain ⟨u, r⟩ := exists_represents x
      exact ((hB trivial (hA trivial r)).congr (holds_of_all fun _ => f.left_inv _)).eq r
    right_inv y := by
      obtain ⟨u, r⟩ := exists_represents y
      exact ((hA trivial (hB trivial r)).congr (holds_of_all fun _ => f.right_inv _)).eq r
  }
  exact ⟨LinearIsometryEquiv.ofBounds e bA bB, hA, hB⟩

end Lift

theorem exists_toVc_ofLp :
    ∃ e : Col (V d 𝕜) ≃ₗᵢ[𝓡] (Fin d → Col 𝕜),
      RepOn (fun _ => WithLp.ofLp) e Set.univ ∧
      RepOn (fun _ => WithLp.toLp 2) e.symm Set.univ :=
  exists_const_equiv_repOn (X := Col (V d 𝕜)) (Y := Fin d → Col 𝕜)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ => 𝕜))

/-- Convert the `Col (V d)` model to `AsymptoticVector d`, also for complex entries.
Bundled as linear over `𝓡`. -/
def toVc : Col (V d 𝕜) ≃ₗᵢ[𝓡] (Fin d → Col 𝕜) := exists_toVc_ofLp.choose

/-- The inverse conversion (using this name instead of `toVc.symm` can help elaboration). -/
abbrev fromVc : (Fin d → Col 𝕜) ≃ₗᵢ[𝓡] Col (V d 𝕜) :=
  (toVc (𝕜 := 𝕜)).symm

theorem Represents.vc {u : RepresentativeSequence (V d 𝕜)} {x : Col (V d 𝕜)} (h : Represents u x) :
    Represents (fun i => (u i).ofLp) (toVc x) :=
  exists_toVc_ofLp.choose_spec.1 trivial h

theorem Represents.ofVc {u : RepresentativeSequence (Fin d → 𝕜)}
    {x : Fin d → Col 𝕜} (h : Represents u x) :
    Represents (fun i => WithLp.toLp 2 (u i)) (fromVc x) :=
  exists_toVc_ofLp.choose_spec.2 trivial h

theorem regular_toVc : Regular (toVc : Col (V d 𝕜) → _) :=
  RegularOn.id.linear (toVc (d := d) (𝕜 := 𝕜)).toLinearEquiv.toLinearMap

theorem regular_ofVc : Regular (fromVc : _ → Col (V d 𝕜)) :=
  RegularOn.id.linear (fromVc (d := d) (𝕜 := 𝕜)).toLinearEquiv.toLinearMap

end

/-! ## Vectors with Euclidean representatives -/

theorem vrep_unitVec (j : Fin d) :
    VRep (fun _ => unitVec j) (asymptoticUnitVec j) := by
  intro k
  rcases eq_or_ne k j with rfl | h
  · simpa [asymptoticUnitVec] using Represents.one (𝕜 := ℝ)
  · simpa [asymptoticUnitVec, h] using Represents.zero (X := 𝓡)

namespace VRep

variable {x y : RepresentativeSequence (V d)} {a b : AsymptoticVector d}

theorem eq (h : VRep x a) (k : VRep x b) : a = b := Represents.eq h k

/-- Switch from coordinate asymptotics to a Euclidean sequence. -/
theorem rep (h : VRep x a) : Represents x (toVc.symm a) :=
  Represents.ofVc h

theorem iff_represents : VRep x a ↔ Represents x (toVc.symm a) := by
  refine ⟨rep, fun h => ?_⟩
  simpa using h.vc

theorem poly (h : VRep x a) : PolyGrowth x := h.rep.poly

theorem exists_rep (a : AsymptoticVector d) : ∃ x, VRep x a := by
  simp_rw [iff_represents]
  exact AsymptoticField.exists_represents _

theorem of_poly (h : PolyGrowth x) : ∃ a, VRep x a :=
  ⟨_, (DCol.represents_lift h).vc⟩

theorem congr (h : VRep x a) (he : Ev i, x i = y i) : VRep y a :=
  iff_represents.mpr (h.rep.congr he)

theorem eq_iff (h : VRep x a) (k : VRep y b) : a = b ↔ Rapid (x - y) := by
  simpa using h.rep.eq_iff k.rep

theorem rapid_sub (hx : VRep x a) (hy : VRep y a) : Rapid (x - y) :=
  (hx.eq_iff hy).mp rfl

theorem congr_rapid (hx : VRep x a) (h : Rapid (y - x)) : VRep y a :=
  iff_represents.mpr (hx.rep.congr_rapid h)

theorem eq_of_eq (hx : VRep x a) (hy : VRep y b) (h : Ev i, x i = y i) : a = b :=
  (hx.congr h).eq hy

theorem norm_le_exp_iff (h : VRep x a) {r : ℝ} : ‖a‖ ≤ Real.exp r ↔ x ≼ scalePower r := by
  simpa only [LinearIsometryEquiv.norm_map] using h.rep.norm_le_exp_iff

theorem norm_lt_exp_iff (h : VRep x a) {r : ℝ} : ‖a‖ < Real.exp r ↔ x ≺ scalePower r := by
  simpa only [LinearIsometryEquiv.norm_map] using h.rep.norm_lt_exp_iff

theorem eventually_lt (h : VRep x a) {r : ℝ} (ha : ‖a‖ < Real.exp r) :
    Ev i, ‖x i‖ < scalePower r i :=
  h.rep.eventually_lt (by rwa [LinearIsometryEquiv.norm_map])

theorem comp (h : VRep x a) (j : Fin d) : Represents (fun i => x i j) (a j) := h j

theorem zero : VRep (fun _ => 0) (0 : AsymptoticVector d) := fun _ => Represents.zero

theorem add (h : VRep x a) (k : VRep y b) : VRep (fun i => x i + y i) (a + b) :=
  fun j => (h.comp j).add (k.comp j)

theorem sub (h : VRep x a) (k : VRep y b) : VRep (fun i => x i - y i) (a - b) :=
  fun j => (h.comp j).sub (k.comp j)

theorem smul (h : VRep x a) {t : RepresentativeSequence ℝ} {c : 𝓡} (ht : Represents t c) :
    VRep (fun i => t i • x i) (c • a) :=
  fun j => ht.mul (h.comp j)

theorem cross {x y : RepresentativeSequence R3}
    {a b : AsymptoticVector3} (h : VRep x a) (k : VRep y b) :
    VRep (fun i => cross (x i) (y i)) (crossProduct a b) := by
  have step (u v : Fin 3) := ((h.comp u).mul (k.comp v)).sub ((h.comp v).mul (k.comp u))
  exact cases_fin_three (step 1 2) (step 2 0) (step 0 1)

end VRep

/-- If a component vanishes, we can achieve exact vanishing at every index. -/
theorem VRep.exists_flat {j : Fin d} {v : AsymptoticVector d}
    (e : v j = 0) : ∃ y, VRep y v ∧ ∀ i, y i j = 0 := by
  obtain ⟨x, r⟩ := VRep.exists_rep v
  refine ⟨fun i => WithLp.toLp 2 (fun k => if k = j then 0 else x i k),
    fun k => ?_, fun _ => ite_eq_left rfl⟩
  change Represents (fun i => if k = j then 0 else x i k) (v k)
  split
  · subst k
    rw [e]
    exact Represents.zero
  · exact r k

theorem VRep.dot {x y : RepresentativeSequence (V d)}
    {a b : AsymptoticVector d} (h : VRep x a) (k : VRep y b) :
    Represents (fun i => dot (x i) (y i)) (a ⬝ᵥ b) :=
  Represents.sum (fun j => (h.comp j).mul (k.comp j)) _

theorem VRep.norm_sq {x : RepresentativeSequence (V d)} {a : AsymptoticVector d} (h : VRep x a) :
    Represents (fun i => ‖x i‖ ^ 2) (a ⬝ᵥ a) := by
  simpa only [dot_self] using h.dot h

/-! ## Approximate vector representatives -/

section
variable {x y : RepresentativeSequence (V d)} {a b : AsymptoticVector d} {r s : ℝ}

/-- Like `ValNear`, with Euclidean representatives. -/
def VNear (x : RepresentativeSequence (V d)) (a : AsymptoticVector d) (r : ℝ) : Prop :=
  ∃ z, VRep x z ∧ ‖z - a‖ ≤ r

theorem VRep.vNear (hx : VRep x a) (hr : 0 ≤ r) : VNear x a r :=
  hx.valNear hr

namespace VNear

theorem valNear (hx : VNear x a r) : ValNear (fun i => (x i).ofLp) a r := hx

theorem zero (hx : VNear x a 0) : VRep x a :=
  hx.valNear.zero

theorem mono (hx : VNear x a r) (hrs : r ≤ s) : VNear x a s :=
  hx.valNear.mono hrs

theorem shift (hx : VNear x a r) (d : ‖a - b‖ ≤ r) : VNear x b r :=
  hx.valNear.shift d

theorem exp_iff (hy : VRep y a) :
    VNear x a (Real.exp r) ↔ x - y ≼ scalePower r := by
  rw [← ValNear.exp_iff hy.rep]
  constructor
  · rintro ⟨_, hx, e⟩
    exact ⟨_, hx.rep, by rwa [← map_sub, LinearIsometryEquiv.norm_map]⟩
  · rintro ⟨z, hx, e⟩
    obtain ⟨_, rfl⟩ := toVc.symm.surjective z
    exact ⟨_, VRep.iff_represents.mpr hx, by rwa [← map_sub, LinearIsometryEquiv.norm_map] at e⟩

end VNear

end

/-! ## Passing matrix operations on scalar arrays to the quotient -/

namespace Represents

variable {m n l : Type} {𝕜 : Type} [RCLike 𝕜]

theorem matEntry {A : RepresentativeSequence (Matrix m n 𝕜)} {a : Matrix m n (Col 𝕜)}
    (h : Represents A a) (j : m) (k : n) :
    Represents (fun i => A i j k) (a j k) :=
  h j k

theorem matMul [Fintype n]
    {A : RepresentativeSequence (Matrix m n 𝕜)} {a : Matrix m n (Col 𝕜)}
    {B : RepresentativeSequence (Matrix n l 𝕜)} {b : Matrix n l (Col 𝕜)}
    (ha : Represents A a) (hb : Represents B b) :
    Represents (fun i => A i * B i) (a * b) := by
  intro j k
  simp only [Matrix.mul_apply]
  exact sum (fun r => (ha.matEntry j r).mul (hb.matEntry r k)) _

theorem mulVec [Fintype n]
    {A : RepresentativeSequence (Matrix m n 𝕜)} {a : Matrix m n (Col 𝕜)}
    {x : RepresentativeSequence (n → 𝕜)} {b : n → Col 𝕜}
    (ha : Represents A a) (hx : Represents x b) :
    Represents (fun i => A i *ᵥ x i) (a *ᵥ b) := by
  intro j
  exact sum (fun r => (ha.matEntry j r).mul (hx r)) _

variable [Fintype n] [DecidableEq n]
    {A : RepresentativeSequence (Matrix n n 𝕜)} {a : Matrix n n (Col 𝕜)}

theorem det (h : Represents A a) : Represents (fun i => (A i).det) a.det := by
  simp only [Matrix.det_apply]
  refine sum (fun σ => ?_) _
  have p := finsetProd (fun j => h.matEntry (σ j) j) Finset.univ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s
  · simpa [s] using p
  · simpa [s] using p.neg

theorem adjugate (h : Represents A a) :
    Represents (fun i => (A i).adjugate) a.adjugate := by
  intro j k
  simp only [Matrix.adjugate_apply]
  apply Represents.det
  intro r s
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact Represents.one
  · exact Represents.zero
  · exact h.matEntry r s

end Represents

/-! ## Matrices with operator representatives -/

theorem exists_toMc :
    ∃ e' : Col (Mat d e) ≃ₗᵢ[𝓡] AsymptoticMatrix d e,
      RepOn (fun _ => matEquiv.symm) e' Set.univ ∧
      RepOn (fun _ => matEquiv) e'.symm Set.univ :=
  exists_const_equiv_repOn (X := Col (Mat d e)) (Y := Fin d → Fin e → 𝓡)
    (F := Fin d → Fin e → ℝ)
    (matEquiv (m := d) (n := e) (𝕜 := ℝ)).symm.toContinuousLinearEquiv

/-- Convert an asymptotic linear map to coordinates. -/
def toMc : Col (Mat d e) ≃ₗᵢ[𝓡] AsymptoticMatrix d e := exists_toMc.choose

theorem Represents.mc {x : RepresentativeSequence (Mat d e)}
    {a : Col (Mat d e)} (h : Represents x a) :
    MRep x (toMc a) :=
  exists_toMc.choose_spec.1 trivial h

theorem Represents.ofMc {x : RepresentativeSequence (Matrix (Fin d) (Fin e) ℝ)}
    {a : AsymptoticMatrix d e} (h : Represents x a) :
    Represents (fun i => matEquiv (x i)) (toMc.symm a) :=
  exists_toMc.choose_spec.2 trivial h

namespace MRep

section
variable {x y : RepresentativeSequence (Mat d e)} {a b : AsymptoticMatrix d e}

theorem eq (h : MRep x a) (k : MRep x b) : a = b := Represents.eq h k

/-- Switch from coordinate asymptotics to an operator sequence. -/
theorem rep (h : MRep x a) : Represents x (toMc.symm a) := by
  simpa only [LinearEquiv.apply_symm_apply] using (Represents.ofMc h)

theorem iff_represents : MRep x a ↔ Represents x (toMc.symm a) := by
  refine ⟨rep, fun h => ?_⟩
  simpa using h.mc

theorem poly (h : MRep x a) : PolyGrowth x := h.rep.poly

theorem exists_rep (a : AsymptoticMatrix d e) : ∃ x, MRep x a := by
  simp_rw [iff_represents]
  exact AsymptoticField.exists_represents _

theorem of_poly (h : PolyGrowth x) : ∃ a, MRep x a :=
  ⟨_, (DCol.represents_lift h).mc⟩

theorem congr (h : MRep x a) (he : Ev i, x i = y i) : MRep y a :=
  iff_represents.mpr (h.rep.congr he)

theorem eq_iff (h : MRep x a) (k : MRep y b) : a = b ↔ Rapid (x - y) := by
  simpa using h.rep.eq_iff k.rep

theorem norm_le_exp_iff (h : MRep x a) {r : ℝ} : ‖a‖ ≤ Real.exp r ↔ x ≼ scalePower r := by
  simpa only [LinearIsometryEquiv.norm_map] using h.rep.norm_le_exp_iff

theorem norm_lt_exp_iff (h : MRep x a) {r : ℝ} : ‖a‖ < Real.exp r ↔ x ≺ scalePower r := by
  simpa only [LinearIsometryEquiv.norm_map] using h.rep.norm_lt_exp_iff

theorem eventually_lt (h : MRep x a) {r : ℝ} (ha : ‖a‖ < Real.exp r) :
    Ev i, ‖x i‖ < scalePower r i :=
  h.rep.eventually_lt (by rwa [LinearIsometryEquiv.norm_map])

theorem zero : MRep (fun _ => 0) (0 : AsymptoticMatrix d e) :=
  iff_represents.mpr (by rw [map_zero]; exact Represents.zero)

theorem add (h : MRep x a) (k : MRep y b) : MRep (fun i => x i + y i) (a + b) :=
  iff_represents.mpr (by rw [map_add]; exact h.rep.add k.rep)

theorem neg (h : MRep x a) : MRep (fun i => -x i) (-a) :=
  iff_represents.mpr (by rw [map_neg]; exact h.rep.neg)

theorem sub (h : MRep x a) (k : MRep y b) : MRep (fun i => x i - y i) (a - b) :=
  iff_represents.mpr (by rw [map_sub]; exact h.rep.sub k.rep)

theorem one : MRep (fun _ => 1) (1 : AsymptoticMatrix d d) := by
  intro i j
  change Represents (fun _ => matEquiv.symm 1 i j) ((1 : AsymptoticMatrix d d) i j)
  simp [Matrix.one_apply]
  split
  · exact Represents.one
  · exact Represents.zero

end

variable {A : RepresentativeSequence (Mat d e)} {a : AsymptoticMatrix d e}

theorem transp (ha : MRep A a) : MRep (fun i => transp (A i)) aᵀ := by
  intro j k
  simp only [matEquiv_symm_transp]
  exact ha k j

theorem apply {x : RepresentativeSequence (V e)}
    {b : AsymptoticVector e} (ha : MRep A a) (hx : VRep x b) :
    VRep (fun i => A i (x i)) (a *ᵥ b) := by
  have eq (i) : (A i (x i)).ofLp = matEquiv.symm (A i) *ᵥ (x i).ofLp := by
    rw [← LinearEquiv.apply_symm_apply matEquiv (A i)]
    simp only [LinearEquiv.symm_apply_apply]
    rfl
  simp_rw [VRep, eq]
  exact Represents.mulVec ha hx

theorem comp {f} {B : RepresentativeSequence (Mat e f)}
    {b : AsymptoticMatrix e f} (ha : MRep A a) (hb : MRep B b) :
    MRep (fun i => (A i).comp (B i)) (a * b) := by
  simp_rw [MRep, matEquiv_symm_comp]
  exact Represents.matMul ha hb

theorem smul (h : MRep A a) {t : RepresentativeSequence ℝ} {c : 𝓡} (ht : Represents t c) :
    MRep (fun i => t i • A i) (c • a) := by
  simp_rw [MRep, map_smul]
  intro j k
  exact ht.mul (Represents.matEntry h j k)

theorem adjug {A : RepresentativeSequence (Mat d d)} {a : AsymptoticMatrix d d} (h : MRep A a) :
    MRep (fun i => adjug (A i)) a.adjugate := by
  simp_rw [MRep, VectorCalculus.adjug, LinearEquiv.symm_apply_apply]
  exact Represents.adjugate h

theorem det {A : RepresentativeSequence (Mat d d)} {a : AsymptoticMatrix d d} (h : MRep A a) :
    Represents (fun i => (A i).det) a.det := by
  simp_rw [det_eq]
  exact Represents.det h

theorem inverse {A : RepresentativeSequence (Mat d d)}
    {a : AsymptoticMatrix d d} (h : MRep A a) (hd : a.det ≠ 0) :
    MRep (fun i => (A i).inverse) a⁻¹ := by
  simp_rw [inverse_eq_adjug, Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.adjug.smul (h.det.inv hd)

theorem inverse_adj_of_det_one {A : RepresentativeSequence (Mat d d)}
    {a : AsymptoticMatrix d d} (h : MRep A a) (hd : a.det = 1) :
    MRep (fun i => (A i).inverse) a.adjugate := by
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, hd, inv_one, one_smul]
    using h.inverse (hd ▸ one_ne_zero)

end MRep

end AsymptoticField

end

end OAI.Analysis
