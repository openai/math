module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Twist
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
A square-zero layer. There is a total space Y, a smaller space X and
a special fiber Z, all with the same points. A principal, square-zero
ideal (t) cuts out X, and t has annihilator cutting out Z.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

variable {Y Z : Scheme.{0}} {n : Type} [Fintype n] [DecidableEq n]

lemma closed_lift (f : X ⟶ Y) [IsClosedImmersion f] {V : Y.Opens} (hv : IsAffineOpen V)
    {a : X.Raw} (r : (1 : X.Line).RegOn (f ⁻¹ᵁ V) a) :
    ∃ b, (1 : Y.Line).RegOn V b ∧ f.rawMap b = a := by
  classical
  obtain ⟨w, ew⟩ := f.app_surjective V hv r.scheme.sectionOf
  obtain ⟨u, eu⟩ := f.rawMap_surjective_of_injective
    (IsClosedImmersion.isClosedEmbedding f).injective (fun x ↦ f.stalkMap_surjective x) a
  refine ⟨fun y ↦ if y ∈ V then Y.rawOf V w y else u y,
    (Y.regOn_rawOf V w).line.congr V.isOpen (fun _ h ↦ (ite_eq_left h).symm), ?_⟩
  funext x
  rw [Scheme.Hom.rawMap_apply]
  split
  · rename_i h
    rw [Y.rawOf_apply w h, f.mapOs_germOs, ew]
    exact r.scheme.germOs_sectionOf x h
  · exact congrFun eu x

abbrev matMap (f : X ⟶ Y) : Matrix n n Y.Raw →+* Matrix n n X.Raw := f.rawMap.mapMatrix

lemma closed_lift_mat (f : X ⟶ Y) [IsClosedImmersion f] {V : Y.Opens} (hv : IsAffineOpen V)
    {a : Matrix n n X.Raw} (r : RMat 1 (f ⁻¹ᵁ V) a) :
    ∃ b, RMat 1 V b ∧ matMap f b = a := by
  choose b rb e using fun i j ↦ closed_lift f hv (r i j)
  exact ⟨of b, rb, Matrix.ext e⟩

lemma matMap_smul (f : X ⟶ Y) (s : Y.Raw) (a : Matrix n n Y.Raw) :
    matMap f (s • a) = f.rawMap s • matMap f a :=
  Matrix.ext fun i j ↦ map_mul f.rawMap s (a i j)

/-- layer cut out by t; q factors through f on the relevant operations. -/
structure Layer (f : X ⟶ Y) (q : Z ⟶ Y) (t : Y.Raw) : Prop where
  onto : Function.Surjective q
  reg : (1 : Y.Line).Reg t
  sq : t ^ 2 = 0
  ker (a : Y.Raw) : f.rawMap a = 0 ↔ t ∣ a
  ann (z : Z) (a) : q.mapOs z a = 0 ↔ t (q z) * a = 0

namespace Layer

variable {f : X ⟶ Y} {q : Z ⟶ Y} {t : Y.Raw}
    (H : Layer f q t)

include H

lemma ann_raw (a : Y.Raw) : q.rawMap a = 0 ↔ t * a = 0 := by
  refine ⟨fun e ↦ funext fun y ↦ ?_, fun e ↦ funext fun z ↦ (H.ann z _).mpr (congrFun e _)⟩
  obtain ⟨z, rfl⟩ := H.onto y
  exact (H.ann z _).mp (congrFun e z)

lemma regular {V : Y.Opens} {a : Y.Raw} (r : (1 : Y.Line).RegOn V (t * a)) :
    (1 : Z.Line).RegOn (q ⁻¹ᵁ V) (q.rawMap a) := by
  intro z hz
  obtain ⟨b, rb, e⟩ := Y.exists_regAt (a (q z))
  have near := (((H.reg (q z)).scheme).mul rb).eventuallyEq (r.scheme (q z) hz)
    (by simp [e])
  refine ((rb.map q z).congr (((q.continuous.tendsto z).eventually near).mono fun z' h ↦ ?_)).line
  rw [Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, ← sub_eq_zero, ← map_sub, H.ann,
    mul_sub]
  exact sub_eq_zero.mpr h

lemma error_mat {a : Matrix n n Y.Raw} {V : Y.Opens}
    (r : RMat 1 V a) (e : matMap f a = 0) :
    ∃ b, a = t • b ∧ RMat 1 (q ⁻¹ᵁ V) (matMap q b) := by
  choose b hb using fun i j ↦ (H.ker _).mp
    (show f.rawMap (a i j) = 0 from congrArg (fun m => m i j) e)
  exact ⟨of b, Matrix.ext hb, fun i j ↦ H.regular (hb i j ▸ r i j)⟩

lemma smul_zero {a : Matrix n n Y.Raw} (e : matMap q a = 0) : t • a = 0 :=
  Matrix.ext fun i j ↦ (H.ann_raw _).mp
    (show q.rawMap (a i j) = 0 from congrArg (fun m => m i j) e)

lemma det (a : Matrix n n Y.Raw) :
    (1 + t • a).det = 1 ↔ (matMap q a).trace = 0 := by
  have : q.rawMap a.trace = (matMap q a).trace := map_sum _ _ _
  rw [det_one_add_smul, H.sq, mul_zero, add_zero, mul_comm _ t, ←this, H.ann_raw]
  simp

lemma sqzero {a : Y.Raw} (h : f.rawMap a = 0) : a ^ 2 = 0 := by
  obtain ⟨c, rfl⟩ := (H.ker _).mp h
  rw [mul_pow, H.sq, zero_mul]

lemma lift_edge [IsClosedImmersion f] {V : Y.Opens} (hv : IsAffineOpen V)
    {a : Matrix n n X.Raw} (ra : RMat 1 (f ⁻¹ᵁ V) a)
    {d : Y.Raw} (rd : (1 : Y.Line).RegOn V d)
    (ud : IsUnit d) (ed : f.rawMap d = a.det) (i : n) :
    ∃ b : Matrix n n Y.Raw, RMat 1 V b ∧ matMap f b = a ∧ b.det = d := by
  obtain ⟨b, rb, rfl⟩ := closed_lift_mat f hv ra
  let e := 1 - b.det * (↑(ud.unit⁻¹) : Y.Raw)
  have re : (1 : Y.Line).RegOn V e := by
    have ru : (1 : Y.Line).RegOn V (ud.unit.val) := rd
    exact (LineBundle.regOn_one _ _).sub (by simpa using rb.det.mul ru.inv)
  have h : f.rawMap e = 0 := by
    rw [show e = _ from rfl, map_sub, map_one, map_mul, f.rawMap.map_det, ← ed, ← map_mul,
      ud.mul_val_inv, map_one, sub_self]
  have ee : b.det = (1-e)*d := by
    unfold e
    rw [sub_sub_cancel, mul_assoc, ud.val_inv_mul, mul_one]
  let E : Matrix n n Y.Raw := single i i 1
  refine ⟨(1 + e • E) * b, (RMat.one.add ?_).lmul rb, ?_, ?_⟩
  · have : RMat 1 V E := RMat.single i i (LineBundle.regOn_one _ _)
    simpa using this.smul re
  · rw [map_mul, map_add, map_one, matMap_smul, h, zero_smul, add_zero, one_mul]
  · have tr : E.trace = 1 := by simp [E]
    rw [det_mul, det_one_add_smul, tr, H.sqzero h, mul_zero, add_zero, one_mul, ee]
    linear_combination (-d) * H.sqzero h

end Layer

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
