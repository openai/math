module

public import OAI.AlgebraicTopology.PathDescent.Transport

namespace OAI

@[expose] public section

/-! # Fundamental group in path order, rebasing lemmas -/
set_option autoImplicit false

namespace AlgebraicTopology.PathDescent
open Set unitInterval
open MulOpposite
open Path.Homotopic.Quotient

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x y z w : X}

-- optionally use our scoped notation for arrow calculations
scoped[PathOrder] infixl:70 " ◇> " => Path.Homotopic.Quotient.trans
open scoped PathOrder

noncomputable section
-- simp set?
@[simp] theorem pathClass_trans_symm (a : PathClass x y) (b : PathClass y z) : (a ◇> b).symm = b.symm ◇> a.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b => simp [←Path.trans_symm, ←mk_symm, ←mk_trans]
@[simp] theorem pathClass_symm_symm (a : PathClass x y) : a.symm.symm = a := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => simp [←mk_symm]
@[simp] theorem pathClass_symm_refl (x : X) : (refl x).symm = refl x := rfl
@[simp] theorem pathClass_map_trans (a : PathClass x y) (b : PathClass y z) (f : C(X, Y)) :
    (a ◇> b).map f = a.map f ◇> b.map f := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
    simp only [←mk_trans, ←mk_map, Path.map_trans]
@[simp] theorem pathClass_map_symm (a : PathClass x y) (f : C(X, Y)) : (a.map f).symm = a.symm.map f := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl
@[simp] theorem pathClass_map_refl (x : X) (f : C(X, Y)) : (refl x).map f = refl (f x) := rfl
@[simp] theorem pathClass_map_id (a : PathClass x y) : a.map (ContinuousMap.id X) = a := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl

@[simp] theorem pathClass_cancel_left (a : PathClass x y) (b : PathClass x z) : a ◇> (a.symm ◇> b) = b := by
  rw [← trans_assoc, trans_symm, refl_trans]
@[simp] theorem pathClass_symm_cancel_left (a : PathClass x y) (b : PathClass y z) : a.symm ◇> (a ◇> b) = b := by
  rw [← trans_assoc, symm_trans, refl_trans]
@[simp] theorem pathClass_symm_cast {x' y' : X} (p : PathClass x y) (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).symm = p.symm.cast hy hx := by
  subst hx hy; simp
@[simp] theorem pathClass_cast_trans {x' y' z' : X} (p : PathClass x y) (q : PathClass y z) (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    p.cast hx hy ◇> q.cast hy hz = (p ◇> q).cast hx hz := by
  subst hx hy hz; simp
lemma pathClass_cast_trans_right {y' : X} (p : PathClass x y) (q : PathClass y z) (hy : y' = y) :
    p.cast rfl hy ◇> q.cast hy rfl = p ◇> q := by rw [pathClass_cast_trans, cast_rfl_rfl]
lemma pathClass_cast_trans_mid {y' : X} (p : PathClass x y) (q : PathClass y' z) (hy : y = y') :
    p ◇> q.cast hy rfl = p.cast rfl hy.symm ◇> q := by
  subst hy; simp

/-- Basing nomenclature: take an arrow observation `x→y` and parents at the same base `o`, and
report the loop. -/
def basedLoop {o : X} (a : PathClass o x) (b : PathClass o y) (p : PathClass x y) : LoopGroup X o :=
  op (FundamentalGroup.fromPath (a ◇> p ◇> b.symm))

namespace LoopGroup
/-- Turn an element of the path-order group into an arrow. -/
def pathClass (g : LoopGroup X x) : PathClass x x := FundamentalGroup.toPath g.unop
/-- Turn an arrow into an element of the group. -/
def mk (g : PathClass x x) : LoopGroup X x := op (FundamentalGroup.fromPath g)
@[simp] theorem pathClass_one (x : X) : pathClass (1 : LoopGroup X x) = refl x := rfl
@[simp] theorem mk_refl (x : X) : mk (refl x) = 1 := rfl
@[simp] theorem pathClass_mk (p : PathClass x x) : pathClass (mk p) = p := rfl
@[simp] theorem mk_pathClass (p : LoopGroup X x) : mk (pathClass p) = p := rfl
@[ext] theorem ext {g h : LoopGroup X x} (e : pathClass g = pathClass h) : g = h := congrArg mk e
lemma mk_injective : Function.Injective (mk (x := x)) := fun _ _ h => congrArg pathClass h
@[simp] theorem pathClass_mul (g h : LoopGroup X x) : pathClass (g * h) = pathClass g ◇> pathClass h := rfl
@[simp] theorem mul_pathClass (g h : PathClass x x) : mk (g ◇> h) = mk g * mk h := rfl
@[simp] theorem pathClass_inv (g : LoopGroup X x) : pathClass g⁻¹ = (pathClass g).symm := rfl
@[simp] theorem mk_symm (g : PathClass x x) : mk g.symm = (mk g)⁻¹ := rfl
end LoopGroup

@[simp] theorem pathClass_basedLoop {o : X} (a : PathClass o x) (b : PathClass o y) (p : PathClass x y) :
    LoopGroup.pathClass (basedLoop a b p) = a ◇> p ◇> b.symm := rfl
@[simp] theorem basedLoop_refl (p : PathClass x y) : basedLoop p p (refl y) = 1 := by apply LoopGroup.ext; simp
-- direction for computations `observe a c (p∎q)` -> product with chosen b when needed via rw
lemma basedLoop_trans {o : X} (a : PathClass o x) (b : PathClass o y) (c : PathClass o z)
    (p : PathClass x y) (q : PathClass y z) :
    basedLoop a c (p ◇> q) = basedLoop a b p * basedLoop b c q := by apply LoopGroup.ext; simp
@[simp] theorem basedLoop_symm {o : X} (a : PathClass o x) (b : PathClass o y) (p : PathClass x y) :
    basedLoop b a p.symm = (basedLoop a b p)⁻¹ := by apply LoopGroup.ext; simp
lemma gaugeTransform_basedLoop {o : X} (a a' : PathClass o x) (b b' : PathClass o y)
    (p : PathClass x y) :
    basedLoop a b p = basedLoop a a' (refl x) * basedLoop a' b' p * basedLoop b' b (refl y) := by apply LoopGroup.ext; simp

/-- Map of fundamental groups, opposite convention (encoded using actual opposite group).
The lemma `map_apply_pathClass` identifies the arrow behind its output. -/
def mapLoops (f : C(X, Y)) (x : X) : LoopGroup X x →* LoopGroup Y (f x) :=
  MonoidHom.op (FundamentalGroup.map f x)

@[simp] lemma map_apply_pathClass (f : C(X, Y)) (p : LoopGroup X x) : LoopGroup.pathClass (mapLoops f x p) =
    (LoopGroup.pathClass p).map f := rfl

/-- Change base **backwards** along an arrow `x → y` in the fundamental groupoid. -/
def changeBasepoint (p : PathClass x y) : LoopGroup X y ≃* LoopGroup X x where
  toFun a := basedLoop p p (LoopGroup.pathClass a)
  invFun a := basedLoop p.symm p.symm (LoopGroup.pathClass a)
  left_inv a := by apply LoopGroup.ext; simp
  right_inv a := by apply LoopGroup.ext; simp
  map_mul' a b := basedLoop_trans p p p _ _

@[simp] lemma changeBasepoint_apply (p : PathClass x y) (a : LoopGroup X y) : changeBasepoint p a = basedLoop p p (LoopGroup.pathClass a) := rfl

lemma changeBasepoint_surj (p : PathClass x y) : Function.Surjective (changeBasepoint p) :=
    (changeBasepoint p).surjective

/-- Include a based loop using the indicated basepoints and path. -/
def mapBasedLoops (f : C(X, Y)) {b : Y} (a : X) (p : PathClass b (f a)) :
    LoopGroup X a →* LoopGroup Y b :=
  (changeBasepoint p).toMonoidHom.comp (mapLoops f a)

@[simp] lemma mapBasedLoops_apply (f : C(X, Y)) {b : Y} (a : X) (p : PathClass b (f a)) (g : LoopGroup X a) :
    mapBasedLoops f a p g = basedLoop p p ((LoopGroup.pathClass g).map f) := rfl

end
end AlgebraicTopology.PathDescent

end

end OAI
