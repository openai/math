module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Test

/-!
# Coordinate package

Labels, tests and coordinates, with size bounds under short-loop changes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath
open scoped Analytic
open scoped Matrix

/-- Data in coordinates. -/
structure Chart (X : Sch ℚ) (d : ℕ) (a b : X.pts ℚ)
    (V M : Type) [Fintype V] [Fintype M] [DecidableEq V] [DecidableEq M] where
  L : Label d (cx X a) (cx X b) V
  bas : Module.Basis M ℤ (RatP X ℤ d a a)
  T : Test X d a
  r : V → ℂ
  checks (x) : x ∈ T.F (cx X b) → r ⬝ᵥ L.read ℂ x = 0

variable {X : Sch ℚ} [X.IsAffineCurve] {d : ℕ} {a b : X.pts ℚ}
  {V M : Type} [Fintype V] [Fintype M] [DecidableEq V] [DecidableEq M]

namespace Chart

variable (C : Chart X d a b V M)

abbrev bc := coordsBasis C.bas ℂ

def input (q : RatArc X a a) := C.bas.equivFun (cls ℤ d q.symm)

def out (q : RatArc X a b) : Matrix V M ℤ :=
  Matrix.of fun i j => C.L.z (append q (C.bas j)) i

def val (q : RatArc X a b) := C.L.z (cls ℤ d q)

def deck (g : Loop (cx X a)) : Matrix M M ℤ :=
  LinearMap.toMatrix C.bas C.bas (append (Loop.arc g)).toLinearMap

def testMap : Module.End ℂ (RatP X ℂ d a a) →ₗ[ℂ] Matrix M M ℂ :=
  (LinearMap.toMatrix C.bc C.bc).toLinearMap

def test {z : X.pt incQ} (p : Arc (cx X a) z) := C.testMap (C.T.op p)

def func : Module.Dual ℂ (RatP X ℂ d a b) where
  toFun x := C.r ⬝ᵥ C.L.read ℂ x
  map_add' _ _ := by rw [map_add,dotProduct_add]
  map_smul' _ _ := by rw [map_smul,dotProduct_smul]; rfl

def read (q : RatArc X a b) (i) := C.func (append q (C.bc i))


section
omit [X.IsAffineCurve]

lemma undo (g : Loop (cx X a)) : C.deck g * C.deck g⁻¹ = 1 := by
  rw [deck,deck,← LinearMap.toMatrix_mul,← LinearMap.toMatrix_one C.bas]
  congr 1; apply LinearMap.ext
  intro x
  change append (Loop.arc g) (append (Loop.arc g⁻¹) x) = x
  rw [Loop.arc_inv,← append_symm,LinearEquiv.apply_symm_apply]

lemma deck_mul (g) (x) :
    C.deck g *ᵥ C.bas.equivFun x = C.bas.equivFun (append (Loop.arc g) x) :=
  LinearMap.toMatrix_mulVec_repr C.bas C.bas _ _

lemma out_mul (q) (x) :
    C.out q *ᵥ C.bas.equivFun x = C.L.z (append q x) := by
  rw [show append q x = append q (∑ i, C.bas.equivFun x i • C.bas i) from
    congrArg _ (C.bas.sum_repr x).symm]
  simp only [map_sum,map_smul]
  ext; simp [out,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]

lemma prefix_symm (q : RatArc X a a) (g : Loop (cx X a)) :
    (g • q).symm = q.symm.trans (Loop.arc g⁻¹) := by
  obtain ⟨h,rfl⟩ := Loop.arc.surjective q
  rw [smul_def,← Loop.arc_mul, ← Loop.arc_inv, mul_inv_rev, Loop.arc_mul,Loop.arc_inv]

lemma factor (q : RatArc X a a) (r : RatArc X a b) (g h : Loop (cx X a)) :
    C.val ((g • q).symm.trans (h • r)) =
      (C.out r * C.deck h * C.deck g⁻¹) *ᵥ C.input q := by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,input,deck_mul,deck_mul,out_mul]
  rw [prefix_symm]; simp [val,smul_def,Path.Homotopic.Quotient.trans_assoc]


lemma test_mul {z} (q : Arc (cx X a) z) (x) :
    C.test q *ᵥ C.bc.equivFun x = C.bc.equivFun (C.T.op q x) :=
  LinearMap.toMatrix_mulVec_repr C.bc C.bc _ _

lemma bc_extend (x) (i) :
    C.bc.equivFun (extend ℂ x) i = C.bas.equivFun x i := by
  have h := repr_extend C.bas ℂ x i
  rw [coordsBasis_self] at h
  exact h

lemma input_cast (q) :
    (fun i => (C.input q i : ℂ)) = C.bc.equivFun (cls ℂ d q.symm) := by
  ext i; rw [← extend_cls (R:=ℤ), bc_extend]; rfl

lemma kill (q) :
    C.test q *ᵥ (fun i => (C.input q i : ℂ)) = 0 := by
  rw [input_cast,test_mul,C.T.kill,map_zero]

lemma out_cast (q) (i j) : (C.out q i j : ℂ) =
    C.L.read ℂ (append q (C.bc j)) i := by
  rw [bc,coordsBasis_apply,append_apply,← extend_cls (R:=ℤ),← extend_comp,
    Label.read_extend_int]
  rfl


lemma test_apply {z} (q : Arc (cx X a) z) (i j) :
    C.test q i j = C.bc.repr (C.T.op q (C.bc j)) i :=
  LinearMap.toMatrix_apply ..

lemma recover (q) :
    C.r ᵥ* ((C.out q).map (fun x : ℤ => (x : ℂ))) = C.read q ᵥ* C.test q := by
  ext i
  simp only [Matrix.vecMul,Matrix.map_apply,out_cast]
  change C.func (append q (C.bc i)) = _
  rw [C.T.read q C.func (fun x hx => C.checks x hx)]
  generalize he : C.T.op q (C.bc i) = x
  rw [← C.bc.sum_repr x, map_sum,map_sum]
  simp [dotProduct,test_apply,he,read,mul_comm]

lemma deck_cast (g) (i j) :
    (C.deck g i j : ℂ) = C.bc.equivFun (append (Loop.arc g) (C.bc j)) i := by
  rw [deck,LinearMap.toMatrix_apply]
  have bj : C.bc j = extend ℂ (C.bas j) := coordsBasis_apply ..
  rw [bj,append_apply,← extend_cls (R:=ℤ), ← extend_comp, bc_extend]
  rfl

end


variable (L : Gauge (Loop (cx X a)))

section
omit [X.IsAffineCurve]

lemma input_slow (q) (i) :
    Slow L.size (fun g => |(C.input (g • q) i : ℝ)|) := by
  have h := (modest_arc L d).along (·⁻¹) (s:=L.size)
    (by simpa [Gauge.size,L.inv] using (Slow.self (r:=L.size)))
  refine (Modest.bound ((h.map (comp (cls ℂ d q.symm)))) (C.bc.coord i)).mono fun g => ?_
  rw [comp_cls,← prefix_symm]
  change _ ≤ ‖C.bc.equivFun _ i‖
  rw [← input_cast]; simp

lemma out_slow (q) (i j) :
    Slow L.size (fun g => |(C.out (g • q) i j : ℝ)|) := by
  have h := ((modest_cls L d q).map (comp (C.bc j))).map (C.L.read ℂ)
  refine (Modest.bound h (LinearMap.proj i)).mono fun g => ?_
  change _ ≤ ‖C.L.read ℂ (append (g • q) (C.bc j)) i‖
  rw [← out_cast]; simp

lemma read_slow (q) (i) :
    Slow L.size (fun g => ‖C.read (g • q) i‖) :=
  ((modest_cls L d q).map (comp (C.bc i))) C.func

lemma deck_slow (i j) :
    Slow L.size (fun g => |(C.deck g i j : ℝ)|) := by
  refine (Modest.bound ((modest_arc L d).map (comp (C.bc j))) (C.bc.coord i)).mono fun g => ?_
  change _ ≤ ‖C.bc.equivFun (append _ (C.bc j)) i‖
  rw [← deck_cast]; simp

end


open BSD.P4.Interp Propagation

variable (S : Slice X d a b) {D : Scene S.B.T}

def run (g : Loop (cx X a)) (z : D.D) := C.test (S.pose g z)

def entry (i j : M) : Module.Dual ℂ (Module.End ℂ (RatP X ℂ d a a)) where
  toFun v := C.testMap v i j
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma hol (g i j) : D.Hol (fun z => C.run S g z i j) :=
  C.T.hol S g (C.entry i j)

lemma act (g) (l : D.Word) (z) :
    C.run S g (D.act l z) = C.run S (g*S.turn l) z :=
  congrArg C.testMap (C.T.act S g l z)

lemma run_congr {g h} (e : cls ℂ d (Loop.arc g) = cls ℂ d (Loop.arc h)) :
    C.run S (D:=D) g = C.run S h := by
  funext z
  exact congrArg C.testMap (congrFun (C.T.congr_run S e) z)

lemma run_at (x : Loop (cx X a)) (z : D.D) {w} (h : w = S.mark D z) :
    C.test (S.poseAt x z w) = C.run S x z :=
  congrArg C.testMap (C.T.run_at S x z h)

lemma bound (D : Scene S.B.T) :
    ∃ k : ℕ, ∀ R x, L.size x ≤ R → ∀ z ∈ D.explore R, ∀ i j,
      ‖C.run S x z i j‖ ≤ max 2 R ^ k := by
  obtain ⟨k,h⟩ := C.T.bound S L D (fun ij : M × M => C.entry ij.1 ij.2)
  exact ⟨k,fun R x hx z hz i j => h R x hx z hz (i,j)⟩

end Chart
end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
