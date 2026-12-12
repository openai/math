import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison
import OAI.CategoryTheory.BigradedDG.Morita.SplitKernels

/-!
A criterion for representing the row and column at the two basepoints by the same kernel class.
-/

/-! Row/column tests for split weights. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

section Mat
variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {g : I × J → K}
  {i : I} {j : J}

private lemma unwrap_r (a : QuasiFunctor (A ⊠ B) C g) (L : Morita.LeftModule C)
    (x : L.cohomology (g (i, j)) ()) (hx : Homogeneous 0 x) {j'} (f : B.cohomHom j j') :
    a.intoPullback L x ◁ opposite B f = a.intoPullback L (a.mapCohomology₂ (A.one i) f ▷ x) := by
  induction f using (B.homComplex _ _).coh.cx.toGrading.induction with
  | A u v h k =>
    simp [h, k]
    simp [QuasiFunctor.mapCohomology₂]
  | H d f hf => rw [a.intoPullback_rightAction L hf hx, koszulSign_zero, one_smul]

lemma rep_unwrap (a : QuasiFunctor (A ⊠ B) C g) (L : Morita.LeftModule C)
    (x : L.cohomology (g (i, j)) ()) (hx : Homogeneous 0 x)
    (right : ∀ j', Bijective (fun f : B.cohomHom j j' => a.mapCohomology₂ (A.one i) f ▷ x)) :
    Bimodule.RepresentsRow (a.intoPullback L x) := by
  refine ⟨(a.intoPullback L).map_degree hx, fun j' => ?_⟩
  change Bijective (fun f : B.cohomHom j j' => a.intoPullback L x ◁ opposite B f)
  rw [funext (unwrap_r a L x hx)]
  exact (a.intoPullback_bij L).comp (right j')

lemma corep_unwrap (a : QuasiFunctor (A ⊠ B) C g) (L : Morita.LeftModule C)
    (x : L.cohomology (g (i, j)) ()) (hx : Homogeneous 0 x)
    (left : ∀ i', Bijective (fun f : A.cohomHom i i' => a.mapCohomology₂ f (B.one j) ▷ x)) :
    Bimodule.RepresentsColumn (a.intoPullback L x) := by
  refine ⟨(a.intoPullback L).map_degree hx, fun i' => ?_⟩
  simp only [← QuasiFunctor.intoPullback_leftAction]
  exact (a.intoPullback_bij L).comp (left i')

private lemma right_action (m : Morita.LeftModule (A ⊠ B)) (x : (m.split ()).cohomology i j)
    (hx : Homogeneous 0 x)
    {j'} (f : B.cohomHom j j') :
    x ◁ opposite B f =
      (m.resL (A.rightFactor B i)).leftAction (j := ()) f x := by
  induction f using (B.homComplex _ _).coh.cx.toGrading.induction with
  | A u v h k => simp [h,k]
  | H d f hf =>
    refine (((m.resL (A.rightFactor B i)).pairLeft j j' ()).braided_H hf hx).trans ?_
    rw [koszulSign_zero, one_smul]
    rfl

lemma rep_of_corep_snd (m : Morita.LeftModule (A ⊠ B)) (x : (m.split ()).cohomology i j)
    (h : Bimodule.RepresentsColumn (P := m.resL (A.rightFactor B i)) (i := j) (j := ()) x) :
    Bimodule.RepresentsRow x := by
  refine ⟨h.gr, fun j' => ?_⟩
  change Bijective (fun f : B.cohomHom j j' => x ◁ opposite B f)
  rw [funext (right_action m x h.gr)]
  exact h.bij _

end Mat

variable {X Y Z : PointedCategory}

def PointedCategory.basepointRow (X : PointedCategory) : PointedLeftModule X.A X.basepoint :=
  ⟨X.A.diagonal.resR (X.A.scalar X.basepoint), X.A.diagonalUnit X.basepoint,
      X.A.one_degree X.basepoint⟩

lemma PointedCategory.basepointRow_kernelClass (X : PointedCategory) :
    X.basepointRow.kernelClass = X.basepointEvaluation :=
  X.basepointEvaluation_eq.symm

lemma PointedCategory.basepointRow_corep (X : PointedCategory) :
    Bimodule.RepresentsColumn X.basepointRow.point := by
  refine ⟨X.basepointRow.point_degree, fun x => ?_⟩
  change Bijective (fun f : X.A.cohomHom X.basepoint x => f ⋄ X.A.one X.basepoint)
  simp only [cohomComp_id]
  exact bijective_id

lemma PointedCategory.corep_of_basepointRow {P : PointedLeftModule X.A X.basepoint}
    (h : P.kernelClass = X.basepointEvaluation) :
    Bimodule.RepresentsColumn P.point := by
  obtain ⟨e⟩ := KernelClass.eq_iff.mp (X.basepointRow_kernelClass.trans h.symm)
  exact e.map_point ▸ X.basepointRow_corep.map e.map

lemma KernelClass.split_representsBasepoint {c : KernelClass (X.tensor Y) atObjectUnit}
    (h : (PointedFunctor.snd X Y).kernel ≫ᶜ c = Y.basepointEvaluation) :
    c.split.RepresentsBasepoint := by
  induction c using ind with | pt P =>
  rw [← split_eq, representsBasepoint_iff]
  let q : PointedLeftModule Y.A Y.basepoint :=
    ⟨P.bimodule.resL (X.A.rightFactor Y.A X.basepoint), P.point, P.point_degree⟩
  have e : q.kernelClass = Y.basepointEvaluation :=
    (PointedFunctor.kernel_restrict (X.A.rightFactor Y.A X.basepoint) Y.basepoint P).symm.trans h
  exact rep_of_corep_snd P.bimodule P.point (PointedCategory.corep_of_basepointRow e)

namespace KernelClass

def BirepresentableAt (c : KernelClass X Y) (x : X) (y : Y) :=
  ∃ t : c.rep.bimodule.cohomology x y, Bimodule.RepresentsRow t ∧ Bimodule.RepresentsColumn t

lemma birepresentableAt {P : PointedBimodule X.A Y.A X.basepoint Y.basepoint} {x y}
    {t : P.bimodule.cohomology x y}
    (p : Bimodule.RepresentsRow t) (q : Bimodule.RepresentsColumn t) :
    P.kernelClass.BirepresentableAt x y := by
  obtain ⟨e⟩ := eq_iff.mp P.kernelClass.rep_eq.symm
  exact ⟨_, p.map e.map, q.map e.map⟩

lemma BirepresentableAt.represents {c : KernelClass X Y} {x y} (h : c.BirepresentableAt x y) :
    c.Represents x y :=
  let ⟨_, p, _⟩ := h
  ⟨_, p⟩

lemma contains_of_birepresentableAt {c : KernelClass X Y} (h : ∀ x, ∃ y, c.BirepresentableAt x y) :
    c.Contains := by
  intro x y t r
  obtain ⟨_, _, p, q⟩ := h x
  obtain ⟨e, rfl⟩ := p.compare_right r
  exact q.change_right e

private def RepresentsBoth {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
    (M : Morita.Bimodule A B) (x y) :=
  ∃ t : M.cohomology x y, Bimodule.RepresentsRow t ∧ Bimodule.RepresentsColumn t

private lemma birepresentableAt_representsBoth {P : PointedBimodule X.A Y.A X.basepoint Y.basepoint}
    {x y} (h : RepresentsBoth P.bimodule x y) :
    P.kernelClass.BirepresentableAt x y :=
  let ⟨_, p, q⟩ := h
  birepresentableAt p q

private lemma representsBoth_basepointRow {g : X × Y → Z} (a : QuasiFunctor (X.A ⊠ Y.A) Z.A g)
    (x : X) (y : Y) (t : Z.A.cohomHom Z.basepoint (g (x, y))) (ht : Homogeneous 0 t)
    (left : ∀ i', Bijective (fun f : X.A.cohomHom x i' => a.mapCohomology₂ f (Y.A.one y) ⋄ t))
    (right : ∀ j', Bijective (fun f : Y.A.cohomHom y j' => a.mapCohomology₂ (X.A.one x) f ⋄ t)) :
    RepresentsBoth (a.pullbackBimodule Z.basepointRow.bimodule) x y :=
  ⟨_, rep_unwrap a Z.basepointRow.bimodule t ht right, corep_unwrap a Z.basepointRow.bimodule t ht
      left⟩

private lemma birepresentableAt_split {P : PointedLeftModule (X.A ⊠ Y.A) (X.basepoint, Y.basepoint)}
    {x y} (t : RepresentsBoth (P.bimodule.split ()) x y) :
    P.kernelClass.split.BirepresentableAt x y := by
  rw [← split_eq]
  exact birepresentableAt_representsBoth (X := X) (Y := Y.op) (P := P.split) t

private lemma birepresentableAt_compose (P : PointedBimodule (X.A ⊠ Y.A) Z.A (X.basepoint,
        Y.basepoint) Z.basepoint)
    (Q : PointedLeftModule Z.A Z.basepoint) {x y} (t : RepresentsBoth
        ((P.bimodule ⊚ Q.bimodule).split ()) x y) :
    (P.kernelClass ≫ᶜ Q.kernelClass).split.BirepresentableAt x y :=
  birepresentableAt_split (P := P.comp Q) t

private lemma birepresentableAt_representsBoth_comp {g : X × Y → Z}
    (a : QuasiFunctor (X.A ⊠ Y.A) Z.A g)
    (h : g (X.basepoint, Y.basepoint) = Z.basepoint)
    (Q : PointedLeftModule Z.A Z.basepoint)
    {x y} (t : RepresentsBoth (a.pullbackBimodule Q.bimodule) x y) :
    ((PointedFunctor.of (X.tensor Y) Z a h).kernel ≫ᶜ Q.kernelClass).split.BirepresentableAt x
      y := by
  rcases Z with ⟨T, z⟩
  change X × Y → T at g
  change g (X.basepoint, Y.basepoint) = z at h
  subst z
  erw [PointedFunctor.kernel_pointedFunctor a]
  exact birepresentableAt_compose _ Q t

lemma birepresentableAt_of_bijective {g : X × Y → Z} (a : QuasiFunctor (X.A ⊠ Y.A) Z.A g)
    (h : g (X.basepoint, Y.basepoint) = Z.basepoint)
    (x : X) (y : Y) (t : Z.A.cohomHom Z.basepoint (g (x, y))) (ht : Homogeneous 0 t)
    (left : ∀ i', Bijective (fun f : X.A.cohomHom x i' => a.mapCohomology₂ f (Y.A.one y) ⋄ t))
    (right : ∀ j', Bijective (fun f : Y.A.cohomHom y j' => a.mapCohomology₂ (X.A.one x) f ⋄ t)) :
    ((PointedFunctor.of (X.tensor Y) Z a h).kernel ≫ᶜ Z.basepointEvaluation).split.BirepresentableAt
      x y := by
  rw [← Z.basepointRow_kernelClass]
  exact birepresentableAt_representsBoth_comp a h Z.basepointRow
    (representsBoth_basepointRow a x y t ht left right)

end KernelClass

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed
