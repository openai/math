module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Node
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Box.BoxMat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame

/-!
# A strict transport of valid looms and safe arrows

Common abstraction for the two generic deck applications. Wire objects
are modeled in a clock frame.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open scoped Ac
open Filter

variable {I : Type} {c : Clock I} {C D : Ac.{0}} [Tensor C] [Tensor D] {k : Kit C}

abbrev Cable.send [QLinear C] (C₀ : Cable c) (C₁ : Cable c) (m : C₀.wire.Mat C₁.wire)
    (i : I) := (C₀.box i).mat C (C₁.box i) (m i)

/-- Image object of a node, from the modeling of horizontal and vertical leaves. -/
abbrev mark (F : Frame c D) (v : Jug (marks c k) → D) : Arbor c k → D :=
  Node.ind (motive := fun _ ↦ D) (tUnit D) (fun a ↦ F a.wire) v
    (fun _ _ x y ↦ x ⊗ₒ y)

structure Motor (k : Kit C) (F : Frame c D) where
  vert : Jug (marks c k) → D
  send (X Y : Arbor c k) (f : Arr X.obj Y.obj) : Mor (mark F vert X) (mark F vert Y)

namespace Motor

variable {F : Frame c D} (M : Motor k F)

abbrev obj := mark F M.vert

structure Law [QLinear C] : Prop where
  cong {X Y} {f g} (hf : SafeMap X Y f) (h : ∀ᶠ i in c.timer.fl, f i = g i) :
    M.send X Y f = M.send X Y g
  add {X Y} {f g} (hf : SafeMap X Y f) (hg : SafeMap X Y g) :
    M.send X Y (f + g) = M.send X Y f + M.send X Y g
  id X : M.send X X (fun _ ↦ aid _) = aid _
  seq {X Y Z} {f g} (hf : SafeMap X Y f) (hg : SafeMap Y Z g) :
    M.send X Z (fun i ↦ f i ≫ₐ g i) = M.send X Y f ≫ₐ M.send Y Z g
  tensor {X Y Z P} {f g} (hf : SafeMap X Y f) (hg : SafeMap Z P g) :
    M.send (X.pair Z) (Y.pair P) (fun i ↦ f i ⊗ₐ g i) =
      M.send X Y f ⊗ₐ M.send Z P g
  assoc (X Y Z : Arbor c k) :
    M.send ((X.pair Y).pair Z) (X.pair (Y.pair Z))
      (fun i ↦ (tAssoc (X.obj i) (Y.obj i) (Z.obj i)).hom) =
        (tAssoc (M.obj X) (M.obj Y) (M.obj Z)).hom
  braid (X Y : Arbor c k) :
    M.send (X.pair Y) (Y.pair X) (fun i ↦ (tBraid (X.obj i) (Y.obj i)).hom) =
      (tBraid (M.obj X) (M.obj Y)).hom
  lunit (X : Arbor c k) :
    M.send (.pair .one X) X (fun i ↦ (tLUnit (X.obj i)).hom) =
      (tLUnit (M.obj X)).hom
  runit (X : Arbor c k) :
    M.send (.pair X .one) X (fun i ↦ (tRUnit (X.obj i)).hom) =
      (tRUnit (M.obj X)).hom
  fuse (a b : Cable c) :
    M.send (.pair (.hor a) (.hor b)) (.hor (a.pair b)) (fun _ ↦ aid _) =
      (F.mul a.wire b.wire).hom
  matrix (a b : Cable c) (he : a.energy = b.energy) (m) :
    M.send (.hor a) (.hor b) (a.send b m) = F.map a.wire b.wire m

namespace Law

variable {M} [QLinear C] (l : M.Law)

include l

lemma zero {X Y : Arbor c k} (hf : SafeMap X Y 0) : M.send X Y 0 = 0 := by
  simpa using l.add hf hf

lemma neg {X Y : Arbor c k} {f} (hf : SafeMap X Y f) :
    M.send X Y (-f) = -M.send X Y f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← l.add (f := -f) ⟨hf.1, hf.2.neg⟩ hf, neg_add_cancel,
    l.zero ⟨hf.1, temp_zero ..⟩]

lemma inv {X Y : Arbor c k} (he : X.energy = Y.energy)
    (f : ∀ i, IsoA (X.obj i) (Y.obj i))
    (h : ∀ i, k.Free (f i).hom ∧ k.Free (f i).inv)
    (g : IsoA (M.obj X) (M.obj Y))
    (hg : M.send X Y (fun i ↦ (f i).hom) = g.hom) :
    M.send Y X (fun i ↦ (f i).inv) = g.inv := by
  have h1 : SafeMap X Y (fun i ↦ (f i).hom) :=
    ⟨he, Temp.of_free (.of_forall fun i ↦ (h i).1)⟩
  have h2 : SafeMap Y X (fun i ↦ (f i).inv) :=
    ⟨he.symm, Temp.of_free (.of_forall fun i ↦ (h i).2)⟩
  have e : g.hom ≫ₐ M.send Y X (fun i ↦ (f i).inv) = aid _ := by
    rw [← hg, ← l.seq h1 h2]
    simpa using l.id X
  simpa using congrArg (fun p ↦ g.inv ≫ₐ p) e

lemma assoc_inv (X Y Z : Arbor c k) :
    M.send (X.pair (Y.pair Z)) ((X.pair Y).pair Z)
        (fun i ↦ (tAssoc (X.obj i) (Y.obj i) (Z.obj i)).inv) =
      (tAssoc (M.obj X) (M.obj Y) (M.obj Z)).inv :=
  l.inv (add_assoc X.energy Y.energy Z.energy) _
    (fun i ↦ k.free_assoc (X.obj i) (Y.obj i) (Z.obj i)) _ (l.assoc ..)

lemma braid_inv (X Y : Arbor c k) :
    M.send (Y.pair X) (X.pair Y) (fun i ↦ (tBraid (X.obj i) (Y.obj i)).inv) =
      (tBraid (M.obj X) (M.obj Y)).inv :=
  l.inv (add_comm X.energy Y.energy) _
    (fun i ↦ k.free_braid (X.obj i) (Y.obj i)) _ (l.braid ..)

lemma lunit_inv (X : Arbor c k) :
    M.send X (.pair .one X) (fun i ↦ (tLUnit (X.obj i)).inv) = (tLUnit (M.obj X)).inv :=
  l.inv (zero_add X.energy) _ (fun i ↦ k.free_lunit (X.obj i)) _ (l.lunit X)

lemma runit_inv (X : Arbor c k) :
    M.send X (.pair X .one) (fun i ↦ (tRUnit (X.obj i)).inv) = (tRUnit (M.obj X)).inv :=
  l.inv (add_zero X.energy) _ (fun i ↦ k.free_runit (X.obj i)) _ (l.runit X)

lemma fuse_inv (a b : Cable c) :
    M.send (.hor (a.pair b)) (.pair (.hor a) (.hor b)) (fun _ ↦ aid _) =
      (F.mul a.wire b.wire).inv :=
  l.inv (X := .pair (.hor a) (.hor b)) (Y := .hor (a.pair b)) rfl
    (fun _ ↦ .refl _) (fun _ ↦ ⟨k.free_id _, k.free_id _⟩) _ (l.fuse a b)

end Law

end Motor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
