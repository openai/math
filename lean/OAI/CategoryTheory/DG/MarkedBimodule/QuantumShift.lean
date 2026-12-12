import OAI.CategoryTheory.DG.MarkedBimodule.Evaluation

/-!
Quantum shifts pass through marked composition, splitting and opposition by shifted diagonal
bimodules.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory

namespace MarkedBimodule

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  (n : ℤ)

namespace ShiftedDouble

def shiftedHom (a b : Bool) (X : Cochain) : Cochain :=
  { X with
    cx := { X.cx with
      toGrading := match a, b with
        | false, true => (Morita.quantumShift n X).cx.toGrading
        | true, false => (Morita.quantumShift (-n) X).cx.toGrading
        | _, _ => X.cx.toGrading
      d_mem := by
        cases a <;> cases b
        · exact fun _ _ h => X.cx.d_mem h
        · exact fun _ _ h => (Morita.quantumShift n X).cx.d_mem h
        · exact fun _ _ h => (Morita.quantumShift (-n) X).cx.d_mem h
        · exact fun _ _ h => X.cx.d_mem h
    }
  }

def degreeShift (a : Bool) : Degree := if a then (0, n) else 0

lemma mem (a b : Bool) (X : Cochain) {x : shiftedHom n a b X} {i} :
    x ∈ (shiftedHom n a b X).G i ↔ (show X from x) ∈ X.G (i - degreeShift n b +
        degreeShift n a) := by
  cases a <;> cases b <;> simp [degreeShift] <;> try rfl
  rw [show i + ((0, n) : Degree) = i - (0, -n) from by ext <;> simp]; rfl

def shiftedPair (a b c : Bool) {X Y Z : Cochain} (p : Pairing X Y Z) :
    Pairing (shiftedHom n b c X) (shiftedHom n a b Y) (shiftedHom n a c Z) where
  e := p.e
  deg i j x y hx hy := by
    rw [mem] at hx hy ⊢
    rw [show i+j-degreeShift n c+degreeShift n a =
        (i-degreeShift n c+degreeShift n b)+(j-degreeShift n b+degreeShift n a) from by abel]
    exact p.deg hx hy
  diff := by
    intro i x hx y
    rw [mem] at hx
    rw [show sign ℂ i = sign ℂ (i-degreeShift n c+degreeShift n b) from by cases c <;> cases b <;> simp [degreeShift, sign]]
    exact p.diff hx y

def double (A : Morita.IndexedCategory I) : Morita.IndexedCategory (Bool × I) where
  homComplex i j := shiftedHom n i.1 j.1 (A.homComplex i.2 j.2)
  compPair _ _ _ := shiftedPair n _ _ _ (A.compPair ..)
  assoc x y z := A.assoc x y z
  id i := A.id i.2
  id_degree i := by erw [mem, sub_add_cancel]; exact A.id_degree _
  id_closed i := A.id_closed i.2
  id_comp i j := A.id_comp i.2 j.2
  comp_id i j := A.comp_id i.2 j.2

def restrictedDiag (A : Morita.IndexedCategory I) : Morita.Bimodule (double n A) A :=
  (double n A).diagonal.resR ((double n A).inclusionFunctor (fun i => (false, i)))

def copyIso (A : Morita.IndexedCategory I) (i : I) (a b : Bool) :
    (double n A).cohomHom (a, i) (b, i) :=
  ((double n A).homComplex (a, i) (b, i)).cl (A.id i) (A.id_closed i)

lemma copyIso_square (A : Morita.IndexedCategory I) (i : I) (a b : Bool) :
    copyIso n A i a b ⋄ copyIso n A i b a = (double n A).one (b, i) := by
  unfold copyIso
  erw [Morita.IndexedCategory.mul, Pairing.H_cl, Morita.IndexedCategory.one]
  exact Cochain.cl_congr ((double n A).homComplex (b, i) (b, i)) (A.id_comp i i (A.id i))

def point (A : Morita.IndexedCategory I) (i : I) (a : Bool) :
    (restrictedDiag n A).cohomology (a, i) i :=
  copyIso n A i false a

lemma act (A : Morita.IndexedCategory I) (i : I) :
    copyIso n A i false true ▷ point n A i false = point n A i true :=
  Morita.cohomComp_id _

variable (P : Morita.Bimodule A B) (i : I) (j : J)
open Function

def SurjectiveEval (U : BigradedDG.RightModule A.semicategory) (x : Morita.Cohomology (U.C i)) :
    Prop :=
  Surjective (fun y : P.cohomology i j => ((U.barData (P.underlying.left j)).at0 i).H.e x y)

lemma surjective_eval_iff (W : Morita.Bimodule C A) (k : K) (x : W.cohomology k i) :
    SurjectiveEval P i j (W.underlying.right k) x ↔
      Surjective (fun y : P.cohomology i j => x ⋈ y) := Iff.rfl

lemma insert_left_surjective :
    Surjective (fun x : P.cohomology i j => point n A i false ⋈ x) :=
  (surjective_eval_iff P i j (restrictedDiag n A) _ _).mp
    ((surjective_eval_iff P i j A.diagonal i (A.diagonalUnit i)).mpr
        (Morita.IndexedCategory.diagonalUnit_bijective_left P i j).surjective)

lemma insert_right_surjective :
    Surjective (fun x : P.cohomology i j => point n A i true ⋈ x) := by
  intro y
  obtain ⟨x, hx⟩ := insert_left_surjective n P i j (copyIso n A i true false ▷ y)
  use x
  dsimp only at hx ⊢
  rw [← act, ← Morita.barPairing_leftAction, hx, ← Morita.leftAction_assoc, copyIso_square,
      Morita.one_leftAction]

lemma tilted :
    Surjective (fun x : P.cohomology i j => A.diagonal.shiftQClass n (A.diagonalUnit i) ⋈ x) :=
  (surjective_eval_iff P i j (A.diagonal.shiftQ n) _ _).mp
    ((surjective_eval_iff P i j (restrictedDiag n A) (true, i) (point n A i true)).mpr
        (insert_right_surjective n P i j))

end ShiftedDouble

variable (P : Morita.Bimodule A B) {i : I} {j : J}

def shiftDiagLeft : Morita.BalancedPairing (A.diagonal.shiftQ n) P (P.shiftQ n) where
  pairing i' i j := Morita.shiftPairLeft n (P.pairLeft i i' j)
  balance := P.leftBalancedPairing.balance
  left := P.leftBalancedPairing.left
  right := P.leftBalancedPairing.right

lemma shiftDiagLeft_barPair (a : A.diagonal.cohomology i i) (x : P.cohomology i j) :
    (shiftDiagLeft n P).barMap.mapCohomology (A.diagonal.shiftQClass n a ⋈ x) =
      P.shiftQClass n ((show A.cohomHom i i from a) ▷ x) := by
  rw [Morita.BalancedPairing.barPairing]
  obtain ⟨_, _, rfl⟩ := (A.diagonal.c ..).surj a
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  rfl

private lemma shift_bij (X : Cochain) :
    Function.Bijective (fun x : Morita.Cohomology X => (show Morita.Cohomology
          (Morita.quantumShift n X) from x)) :=
  Function.bijective_id

private lemma h_quasi {p q : Morita.Bimodule A B} (f : Morita.BimoduleMap p q) :
    (∀ i j, Function.Bijective (f.mapCohomology (i := i) (j := j))) → f.QuasiIso :=
  fun h i j => (quasi_iff_total _).mpr (h i j)

lemma shiftDiagLeft_quasi : (shiftDiagLeft n P).barMap.QuasiIso := by
  refine h_quasi _ (fun i j => ?_)
  have h (x : P.cohomology i j) :
      (shiftDiagLeft n P).barMap.mapCohomology (A.diagonal.shiftQClass n (A.diagonalUnit i) ⋈ x) =
        P.shiftQClass n x := by
    rw [shiftDiagLeft_barPair]
    exact congrArg (P.shiftQClass n) (Morita.one_leftAction x)
  have g : Function.Bijective (P.shiftQClass n (i := i) (j := j)) := shift_bij n (P.c i j)
  constructor
  · intro a b e
    obtain ⟨_, rfl⟩ := ShiftedDouble.tilted n P i j a
    obtain ⟨_, rfl⟩ := ShiftedDouble.tilted n P i j b
    dsimp only at e ⊢
    rw [h, h] at e; rw [g.1 e]
  · intro x
    obtain ⟨y, rfl⟩ := g.2 x
    exact ⟨_, h y⟩

def shiftDiagLeftEquiv : Morita.DerivedEquivalence ((A.diagonal.shiftQ n) ⊚ P) (P.shiftQ n) :=
  Morita.BimoduleMap.toDerivedIso _ (shiftDiagLeft_quasi n P)

end MarkedBimodule

namespace GrassmannH
variable {X Y Z : Cochain} (n : ℤ)

lemma post_tint₁ (p : Pairing X Y Z) (x y) :
    post (Morita.shiftPairLeft n p) (shift n x) y = shift n (post p x y) := by
  apply (((represents_rep x).shift n).bi (represents_rep y) _).unique
  rw [Grassmann.bi_shiftQ₁]
  exact ((represents_rep x).bi (represents_rep y) p).shift n

end GrassmannH

namespace MarkedBimodule
open GrassmannH
variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
    {i : I} {j : J} {k : K} (n : ℤ)

lemma barAugmentation_grassmann {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C}
    {R : Morita.Bimodule A C}
    (d : Morita.BalancedPairing P Q R) (x : P.grassmannH i j) (y : Q.grassmannH j k) :
    DerivedHom.mapGrassmannH (ho d.barMap.asHom) (x ⋈ₕ y) = post (d.pairing i j k) x y := by
  refine post_change ?_ x y
  intro a b
  exact (DerivedHom.fiberH_ho ..).trans (d.barPairing a b)

lemma shiftDiagLeft_apply (P : Morita.Bimodule A B) (x : P.grassmannH i j) :
    DerivedHom.mapGrassmannH (shiftDiagLeftEquiv n P).derivedIso.hom
      ((show (A.diagonal.shiftQ n).grassmannH i i from shift n (one A i)) ⋈ₕ x) = shift n x :=
  (barAugmentation_grassmann (shiftDiagLeft n P) _ x).trans <|
    (post_tint₁ n (P.pairLeft i i j) (one A i) x).trans (congrArg (shift n)
        (GrassmannH.one_leftAct x))

variable {S : Type*} {X Y Z : PointedDGCat S}

def shiftQ (P : MarkedBimodule X Y) : MarkedBimodule X Y :=
  ⟨P.bimodule.shiftQ n, fun s => shift n (P.mark s)⟩

lemma shift_id_comp (P : MarkedBimodule X Y) : (id X).shiftQ n ◆ₛ P ≈ₛ P.shiftQ n :=
  derivedIso_of_fiber (X := X) (Y := Y) (shiftDiagLeftEquiv n P.bimodule).derivedIso
    (fun s => (show (X.dg.diagonal.shiftQ n).grassmannH (X.mark s) (X.mark s) from shift n
          (one X.dg (X.mark s))) ⋈ₕ P.mark s)
    (fun s => shift n (P.mark s))
    (fun s => shiftDiagLeft_apply n P.bimodule (P.mark s))

lemma DerivedIso.shiftQ {P Q : MarkedBimodule X Y} (h : P ≈ₛ Q) : P.shiftQ n ≈ₛ Q.shiftQ n :=
  (shift_id_comp ..).symm.trans <| (h.comp_left _).trans (shift_id_comp ..)

lemma shiftQ_left (P : MarkedBimodule X Y) (Q : MarkedBimodule Y Z) :
    P.shiftQ n ◆ₛ Q ≈ₛ (P ◆ₛ Q).shiftQ n :=
  ((shift_id_comp ..).symm.comp_right _).trans <| (assoc ..).trans (shift_id_comp ..)

lemma ofBimodule_quasiIso {p q : Morita.Bimodule X.dg Y.dg}
    (f : Morita.BimoduleMap p q)
    (x : ∀ s, p.grassmannH (X.mark s) (Y.mark s))
    (y : ∀ s, q.grassmannH (X.mark s) (Y.mark s))
    (b : ∀ i j, Function.Bijective (GrassmannH.arrow (f.app i j)))
    (h : ∀ s, GrassmannH.arrow (f.app (X.mark s) (Y.mark s)) (x s) = y s) :
    mk (X := X) (Y := Y) p x ≈ₛ mk q y := by
  have hf : f.QuasiIso := fun i j => (GrassmannH.arrow_bij _).mp (b i j)
  exact derivedIso_of_fiber (f.toDerivedIso hf).derivedIso x y fun s => (DerivedHom.mapGrassmannH_ho
      f.asHom (x s)).trans (h s)

namespace ShiftComparison
variable (V : Cochain)
local notation "τ" => Morita.quantumShift

def addShift (m : ℤ) : Hom (τ n (τ m V)) (τ (m+n) V) where
  map := LinearMap.id
  comm _ := rfl
  preservesDegree := by
    intro i x hx
    change x ∈ V.G (i - (0, m+n))
    rw [show i-(0, m+n) = i-(0, n)-(0, m) from by ext <;> simp; omega]
    exact hx

lemma addShift_apply (m : ℤ) (x : GrassmannH V) :
    GrassmannH.arrow (addShift n V m) (shift n (shift m x)) = shift (m+n) x := by
  apply ((((represents_rep x).shift m).shift n).map _).unique
  have h : Grassmann.map (addShift n V m) (Grassmann.shift n (Grassmann.shift m (rep x))) =
      Grassmann.shift (m+n) (rep x) :=
    Grassmann.ext fun s => by rw [Grassmann.coeff_map,Grassmann.coeff_shift,Grassmann.coeff_shift,Grassmann.coeff_shift]; rfl
  rw [h]
  exact (represents_rep x).shift _

lemma addShift_apply_bij (m : ℤ) : Function.Bijective (GrassmannH.arrow (addShift n V m)) := by
  refine ((shift_bijective n (X := τ m V)).comp (shift_bijective m)).of_comp_iff _ |>.mp ?_
  simp only [Function.comp_def, addShift_apply]
  exact shift_bijective _

def addShiftHom (m : ℤ) (P : Morita.Bimodule A B) :
    Morita.BimoduleMap ((P.shiftQ m).shiftQ n) (P.shiftQ (m+n)) where
  underlying := {
    f := fun j i => addShift n (P.c i j) m
    left_natural := by intros; rfl
    right_natural := by intros; rfl
  }

end ShiftComparison

lemma shiftQ_add (P : MarkedBimodule X Y) (n m : ℤ) :
    (P.shiftQ n).shiftQ m ≈ₛ P.shiftQ (n+m) :=
  ofBimodule_quasiIso (X := X) (Y := Y) (ShiftComparison.addShiftHom m n P.bimodule)
    (fun s => shift m (shift n (P.mark s)))
    (fun s => shift (n+m) (P.mark s))
    (fun i j => ShiftComparison.addShift_apply_bij m (P.bimodule.c i j) n)
    (fun s => ShiftComparison.addShift_apply m _ n (P.mark s))

namespace ShiftComparison
variable (V : Cochain)

def zeroShift : Hom (Morita.quantumShift 0 V) V where
  map := LinearMap.id
  comm _ := rfl
  preservesDegree := by
    intro i x hx
    change x ∈ V.G (i-0) at hx
    rw [sub_zero] at hx
    exact hx

lemma zeroShift_apply (x : GrassmannH V) :
    GrassmannH.arrow (zeroShift V) (shift 0 x) = x := by
  apply (((represents_rep x).shift 0).map _).unique
  have h : Grassmann.map (zeroShift V) (Grassmann.shift 0 (rep x)) = rep x :=
    Grassmann.ext fun s => by rw [Grassmann.coeff_map,Grassmann.coeff_shift]; rfl
  rw [h]
  exact represents_rep x

lemma zeroShift_apply_bij : Function.Bijective (GrassmannH.arrow (zeroShift V)) := by
  refine ((shift_bijective 0).of_comp_iff _).mp ?_
  simp only [Function.comp_def, zeroShift_apply]
  exact Function.bijective_id

def zeroShiftHom (P : Morita.Bimodule A B) : Morita.BimoduleMap (P.shiftQ 0) P where
  underlying := {
    f := fun j i => zeroShift (P.c i j)
    left_natural := by intros; rfl
    right_natural := by intros; rfl
  }

end ShiftComparison

lemma shiftQ_zero (P : MarkedBimodule X Y) : P.shiftQ 0 ≈ₛ P :=
  ofBimodule_quasiIso (X := X) (Y := Y) (ShiftComparison.zeroShiftHom P.bimodule)
    (fun s => shift 0 (P.mark s))
    P.mark
    (fun i j => ShiftComparison.zeroShift_apply_bij (P.bimodule.c i j))
    (fun s => ShiftComparison.zeroShift_apply _ (P.mark s))

end MarkedBimodule

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {I J I' J' : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
    {S : Type*}

namespace MarkedBimodule
open GrassmannH

variable (a : S → I) (b : S → J)

/-- Identity-on-points change of action. -/
lemma ofBimodule_idIso {p q : Morita.Bimodule A B}
    (f : Morita.BimoduleMap p q)
    (x : ∀ s, p.grassmannH (a s) (b s)) (y : ∀ s, q.grassmannH (a s) (b s))
    (e : ∀ i j, Function.Bijective (GrassmannH.arrow (f.app i j)))
    (h : ∀ s, GrassmannH.arrow (f.app (a s) (b s)) (x s) = y s) :
    ofBimodule a b p x ≈ₛ ofBimodule a b q y :=
  ofBimodule_quasiIso (X := ⟨A.toCategory, a⟩) (Y := ⟨B.toCategory, b⟩) f x y e h

lemma arrow_id_bij (X : Cochain) :
    Function.Bijective (GrassmannH.arrow X.id) := by
  change Function.Bijective (GrassmannH.arrow (𝟙 X))
  rw [funext GrassmannH.arrow_id]
  exact Function.bijective_id

namespace DoubleOp

lemma twice {X Y Z : Cochain} (p : Pairing X Y Z) (x y) :
    p.braided.braided.e x y = p.e x y := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ hx =>
    induction y using Y.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ hy =>
      rw [Pairing.braided_apply _ hy hx, Pairing.braided_apply _ hx hy, smul_smul, koszulSign_comm,
          koszulSign_sq, one_smul]

abbrev doubleOpMap (A : Morita.IndexedCategory I) : Morita.DGFunctor A A.op.op :=
  DGCat.oppSquare.hom.app A.toCategory

abbrev res (R : Morita.Bimodule A.op.op B.op.op) : Morita.Bimodule A B :=
  R.res (doubleOpMap A) (doubleOpMap B)

def unopMap (P : Morita.Bimodule A B) : Morita.BimoduleMap (DoubleOp.res P.transpose.transpose) P :=
  Morita.BimoduleMap.ofComponents
    (fun i j => (P.c i j).id)
    (fun i i' j => twice (P.pairLeft i i' j))
    (fun i j j' => twice (P.pairRight i j j'))

abbrev restrictClass (P : Morita.Bimodule A B) {i j} (x : P.grassmannH i j) :
    (DoubleOp.res P.transpose.transpose).grassmannH i j := x

lemma doubleOp_iso (P : Morita.Bimodule A B) (x : ∀ s, P.grassmannH (a s) (b s)) :
    ofBimodule a b _ (fun s => restrictClass P (x s)) ≈ₛ ofBimodule a b P x :=
  ofBimodule_idIso a b (unopMap P) (fun s => restrictClass P (x s)) x
    (fun i j => arrow_id_bij (P.c i j))
    (fun s => GrassmannH.arrow_id (x s))

lemma res_derivedIso {P Q : Morita.Bimodule A.op.op B.op.op}
    (x : ∀ s, P.grassmannH (a s) (b s))
    (y : ∀ s, Q.grassmannH (a s) (b s))
    (h : ofBimodule a b P x ≈ₛ ofBimodule a b Q y) :
    ofBimodule a b (DoubleOp.res P) x ≈ₛ ofBimodule a b (DoubleOp.res Q) y := by
  obtain ⟨e, he⟩ : ∃ e : Ho.of P ≅ Ho.of Q, ∀ s, DerivedHom.mapGrassmannH e.hom (x s) = y s := h
  refine ofBimodule_iso a b (asIso (DerivedHom.restrictBimodule (doubleOpMap A)
        (doubleOpMap B) e.hom)) x y (fun s => ?_)
  simp only [asIso_hom, DerivedHom.mapGrassmannH, DerivedHom.fiberH_restrictBimodule]
  exact he s

lemma cancel_doubleOp {P Q : Morita.Bimodule A B}
    (x : ∀ s, P.grassmannH (a s) (b s))
    (y : ∀ s, Q.grassmannH (a s) (b s))
    (h : ofBimodule a b P.transpose.transpose (fun s => GrassmannH.opBimodule
          (GrassmannH.opBimodule (x s))) ≈ₛ
      ofBimodule a b Q.transpose.transpose (fun s => GrassmannH.opBimodule (GrassmannH.opBimodule (y s)))) :
    ofBimodule a b P x ≈ₛ ofBimodule a b Q y :=
  (doubleOp_iso a b P x).symm.trans <|
    (res_derivedIso a b (fun s => GrassmannH.opBimodule (GrassmannH.opBimodule (x s)))
      (fun s => GrassmannH.opBimodule (GrassmannH.opBimodule (y s))) h).trans (doubleOp_iso a b Q y)

end DoubleOp

variable {X Y Z : PointedDGCat S} (n : ℤ)

lemma of_opBimodule {P Q : MarkedBimodule X Y} (h : P.opBimodule ≈ₛ Q.opBimodule) :
    P ≈ₛ Q :=
  DoubleOp.cancel_doubleOp X.mark Y.mark (P := P.bimodule) (Q := Q.bimodule) P.mark Q.mark
    h.opBimodule

namespace ShiftComparison

local notation "τ" => Morita.quantumShift

private lemma compare {X Y Z : Cochain} (f g : Y →ₗ[ℂ] X →ₗ[ℂ] Z)
    (h : ∀ i j (x : X) (y : Y), x ∈ X.G i → y ∈ Y.G j → f y x = g y x)
    (x y) : f y x = g y x := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ hx =>
    induction y using Y.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ hy => exact h _ _ _ _ hx hy

lemma exchange₁ {X Y Z : Cochain} (p : Pairing X Y Z) (x : X) (y : Y) :
    (Morita.shiftPairLeft n p).braided.e y x = p.braided.e y x := by
  refine compare (X := X) (Y := Y) (Z := Z) (Morita.shiftPairLeft n p).braided.e p.braided.e ?_ x y
  intro _ i a b hx hy
  refine (Pairing.braided_apply (Morita.shiftPairLeft n p) (shiftQ_mem n hx) hy).trans ?_
  rw [add_koszulSign, show koszulSign (0, n) i = 1 from by simp [koszulSign], _root_.mul_one]
  exact (Pairing.braided_apply p hx hy).symm

lemma exchange₂ {X Y Z : Cochain} (p : Pairing X Y Z) (x : X) (y : Y) :
    (Morita.shiftPairRight n p).braided.e y x = p.braided.e y x := by
  refine compare (X := X) (Y := Y) (Z := Z) (Morita.shiftPairRight n p).braided.e p.braided.e ?_ x y
  intro i _ a b hx hy
  refine (Pairing.braided_apply (Morita.shiftPairRight n p) hx (shiftQ_mem n hy)).trans ?_
  rw [koszulSign_add, show koszulSign i (0, n) = 1 from by simp [koszulSign], _root_.mul_one]
  exact (Pairing.braided_apply p hx hy).symm

def opShiftHom (P : Morita.Bimodule A B) :
    Morita.BimoduleMap (P.shiftQ n).transpose (P.transpose.shiftQ n) :=
  Morita.BimoduleMap.ofComponents
    (fun j i => (τ n (P.c i j)).id)
    (fun j j' i y x => exchange₁ n (P.pairRight i j j') x y)
    (fun j i i' x y => exchange₂ n (P.pairLeft i i' j) y x)

abbrev shiftMark (P : Morita.Bimodule A B) {i j} (x : P.grassmannH i j) :
    (P.shiftQ n).grassmannH i j := shift n x

lemma opBimodule_shiftQ (P : Morita.Bimodule A B) (x : ∀ s, P.grassmannH (a s) (b s)) :
    ofBimodule b a _ (fun s => GrassmannH.opBimodule (shiftMark n P (x s))) ≈ₛ
      ofBimodule b a _ (fun s => shiftMark n _ (GrassmannH.opBimodule (x s))) :=
  ofBimodule_idIso b a (opShiftHom n P)
    (fun s => GrassmannH.opBimodule (shiftMark n P (x s))) (fun s => shiftMark n _
        (GrassmannH.opBimodule (x s)))
    (fun j i => arrow_id_bij (τ n (P.c i j)))
    (fun s => GrassmannH.arrow_id (shift n (x s)))

def splitShiftHom (U : Morita.LeftModule (A ⊠ B)) :
    Morita.BimoduleMap ((U.shiftQ n).split ()) ((U.split ()).shiftQ n) :=
  Morita.BimoduleMap.ofComponents
    (fun i j => (τ n (U.c (i, j) ())).id)
    (fun _ _ _ _ _ => rfl)
    (fun i j j' x y => exchange₂ n ((U.resL (A.rightFactor B i)).pairLeft j j' ()) y x)

lemma split_shiftQ (U : Morita.LeftModule (A ⊠ B)) (x : ∀ s, U.grassmannH (a s, b s) ()) :
    ofBimodule a b _ (fun s => GrassmannH.split (shiftMark n U (x s))) ≈ₛ
      ofBimodule a b _ (fun s => shiftMark n _ (GrassmannH.split (x s))) :=
  ofBimodule_idIso a b (splitShiftHom n U)
    (fun s => GrassmannH.split (shiftMark n U (x s))) (fun s => shiftMark n _
        (GrassmannH.split (x s)))
    (fun i j => arrow_id_bij (τ n (U.c (i, j) ())))
    (fun s => GrassmannH.arrow_id (shift n (x s)))

end ShiftComparison

lemma opBimodule_shiftQ (P : MarkedBimodule X Y) :
    (P.shiftQ n).opBimodule ≈ₛ P.opBimodule.shiftQ n :=
  ShiftComparison.opBimodule_shiftQ X.mark Y.mark n P.bimodule P.mark

lemma split_shiftQ (P : MarkedBimodule (X.tensor Y) .unitCat) :
    (P.shiftQ n).split ≈ₛ P.split.shiftQ n :=
  ShiftComparison.split_shiftQ (A := X.dg) (B := Y.dg) X.mark Y.mark n P.bimodule P.mark

lemma shiftQ_right (P : MarkedBimodule X Y) (Q : MarkedBimodule Y Z) :
    P ◆ₛ Q.shiftQ n ≈ₛ (P ◆ₛ Q).shiftQ n := by
  apply of_opBimodule
  calc
    _ ≈ₛ Q.opBimodule.shiftQ n ◆ₛ P.opBimodule :=
      (opBimodule_comp ..).trans ((opBimodule_shiftQ ..).comp_right _)
    _ ≈ₛ (P ◆ₛ Q).opBimodule.shiftQ n :=
      (shiftQ_left ..).trans ((opBimodule_comp ..).symm.shiftQ _)
    _ ≈ₛ _ := (opBimodule_shiftQ ..).symm

lemma shiftQ_neg_cancel' (P : MarkedBimodule X Y) : (P.shiftQ n).shiftQ (-n) ≈ₛ P :=
  (shiftQ_add ..).trans (by rw [add_neg_cancel]; exact shiftQ_zero _)

lemma of_shiftQ {P Q : MarkedBimodule X Y} {n : ℤ} (h : P.shiftQ n ≈ₛ Q.shiftQ n) :
    P ≈ₛ Q :=
  (shiftQ_neg_cancel' n P).symm.trans ((h.shiftQ _).trans (shiftQ_neg_cancel' n Q))

lemma ofBimodule_shiftQ (P : Morita.Bimodule A B) (x : ∀ s, P.grassmannH (a s) (b s)) :
    (ofBimodule a b P x).shiftQ n = ofBimodule a b _ (fun s => ShiftComparison.shiftMark n P
        (x s)) := rfl

end MarkedBimodule

end

end OAI.CategoryTheory.DG
