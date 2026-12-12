import OAI.CategoryTheory.DG.DerivedHom.Interchange
import OAI.CategoryTheory.DG.GraphBaseChange.BarCriterion
import OAI.CategoryTheory.DG.ProjectorLift.Telescope

/-!
The Beck–Chevalley factorization preserves vanishing of bimodule composites and hence allows
projectors to lift.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! ## Projector acyclics -/

namespace ProjectorLift
open GraphBaseChange DerivedHom MoritaObj.Coherence MonoidalCategory Limits
variable {A B C D A' B' C' : DG.DGCat}
namespace BimoduleClass

def externalProduct : BimoduleClass A B → BimoduleClass A' B' → BimoduleClass (A ⊗ A') (B ⊗ B') :=
  Quotient.lift₂ (fun (P : ProjectorLift.Bimodule A B) (Q : ProjectorLift.Bimodule A' B') => @mk (A ⊗ A') (B ⊗ B') (let t := P.tensor Q; t)) (by
    rintro _ _ _ _ ⟨i⟩ ⟨j⟩
    let t := asIso (DerivedHom.externalTensor i.hom j.hom)
    exact of_iso t)

theorem mk_externalProduct (P : ProjectorLift.Bimodule A B) (Q : ProjectorLift.Bimodule A' B') :
    (mk P).externalProduct (mk Q) = @mk (A ⊗ A') (B ⊗ B') (let t := P.tensor Q; t) := rfl

theorem externalProduct_comp (x : BimoduleClass A B) (y : BimoduleClass B C)
    (x' : BimoduleClass A' B') (y' : BimoduleClass B' C') :
    x.externalProduct x' ≫ₛ y.externalProduct y' = (x ≫ₛ y).externalProduct (x' ≫ₛ y') := by
  induction x using ind with | h P =>
  induction y using ind with | h Q =>
  induction x' using ind with | h P' =>
  induction y' using ind with | h Q' =>
  let t := asIso (shuffle P P' Q Q')
  exact of_iso t

private theorem externalProduct_corners (f : A ⟶ C) (g : B ⟶ C)
    (f' : A' ⟶ C') (g' : B' ⟶ C') :
    (mk (restrictedDiag f g)).externalProduct (mk (restrictedDiag f' g')) =
      mk (restrictedDiag (f ⊗ₘ f') (g ⊗ₘ g')) := by
  let m :=
    ((DerivedBimodule.BimoduleMapOver.res (Morita.IndexedCategory.ofCategory C).diagonal (strict f)
          (strict g)).externalTensor
    (DerivedBimodule.BimoduleMapOver.res (Morita.IndexedCategory.ofCategory C').diagonal (strict f') (strict g'))).toBimoduleHom
  have w : WeakEq m.asHom := fun i j => Tensor.quasi _ _
    (WeakEq.id ((restrictedDiag f g).c i.1 j.1)) (WeakEq.id ((restrictedDiag f' g').c i.2 j.2))
  have := w.isIso
  let t := asIso (ho m.asHom)
  exact of_iso t

theorem externalProduct_graph (f : A ⟶ B) (f' : A' ⟶ B') :
    (BimoduleClass.graph f).externalProduct (BimoduleClass.graph f') = BimoduleClass.graph
      (f ⊗ₘ f') := by
  have h := externalProduct_corners f (𝟙 _) f' (𝟙 _)
  rw [id_tensorHom_id] at h
  exact h

theorem externalProduct_rightGraph (f : A ⟶ B) (f' : A' ⟶ B') :
    (rightGraph f).externalProduct (rightGraph f') = rightGraph (f ⊗ₘ f') := by
  have h := externalProduct_corners (𝟙 _) f (𝟙 _) f'
  rw [id_tensorHom_id] at h
  exact h

private theorem externalProduct_right_aux {Y : Cochain} (h : Subsingleton (Morita.Cohomology Y))
    (X : Cochain) :
    Subsingleton (Morita.Cohomology (X ⊗ Y)) := by
  have z (a : Morita.Cohomology (tensor X Y)) : a = 0 := by
    induction a using Morita.Kunneth.induction with
    | zero => rfl
    | add => simp [*]
    | outer x y => rw [show y = 0 by exact h.elim ..,map_zero]
  exact ⟨fun a b => (z a).trans (z b).symm⟩

theorem Vanishes.externalProduct_left {y : BimoduleClass A' B'} (h : y.Vanishes)
    (x : BimoduleClass A B) :
    (x.externalProduct y).Vanishes := by
  induction x using ind with | h P =>
  induction y using ind with | h Q =>
  rw [vanishes_mk_iff] at h
  rw [mk_externalProduct, vanishes_mk_iff]
  exact fun (i, i') (j, j') => externalProduct_right_aux (h i' j') (P.c i j)

private theorem externalProduct_detect_aux (Y : Cochain)
    (h : Subsingleton (Morita.Cohomology (𝟙_ Cochain ⊗ Y))) :
    Subsingleton (Morita.Cohomology Y) :=
  Chains.acyclic_iff.mp ((Chains.weakEq_acyclic (WeakEq.iso (λ_ Y).hom)).mp
    (Chains.acyclic_iff.mpr h))

theorem externalProduct_detect {y : BimoduleClass A B}
    (h : ((unit (𝟙_ DG.DGCat)).externalProduct y).Vanishes) :
    y.Vanishes := by
  induction y using ind with | h Q =>
    rw [unit, mk_externalProduct, vanishes_mk_iff] at h
    rw [vanishes_mk_iff]
    exact fun i j => externalProduct_detect_aux (Q.c i j) (h ((), i) ((), j))

/-! ## Scalar insertion -/

def graphComposite (f : A ⟶ B) : BimoduleClass A A := BimoduleClass.graph f ≫ₛ rightGraph f

theorem graphComposite_id (A : DG.DGCat) : graphComposite (𝟙 A) = unit A := unit_comp _

theorem graphComposite_post (f : A ⟶ B) {e : B ⟶ C} (h : DGCat.QuasiFullyFaithful e) :
    graphComposite f = graphComposite (f ≫ e) := by
  rw [graphComposite, graphComposite, graph_comp, rightGraph_comp, assoc,
    ← assoc (BimoduleClass.graph e), graph_rightGraph h, unit_comp]

theorem externalProduct_graphComposite (f : A ⟶ B) (f' : A' ⟶ B') :
    (graphComposite f).externalProduct (graphComposite f') = graphComposite (f ⊗ₘ f') := by
  unfold graphComposite
  rw [← externalProduct_comp, externalProduct_graph, externalProduct_rightGraph]

local notation "I" => 𝟙_ DG.DGCat

theorem externalProduct_graphComposite_insert {L : DG.DGCat} (l : L.Obj) (A : DG.DGCat) :
    (unit I).externalProduct (graphComposite (DGCat.leftPt l A)) =
      (graphComposite (DGCat.point l)).externalProduct (unit A) := by
  rw [← graphComposite_id, ← graphComposite_id A, externalProduct_graphComposite,
      externalProduct_graphComposite,
    graphComposite_post _ (DGCat.dk_iso (λ_ (L ⊗ A)).hom).1,
    id_tensorHom, leftUnitor_naturality, DGCat.leftPt, Iso.hom_inv_id_assoc]

theorem externalProduct_triple (k : BimoduleClass I I) (x : BimoduleClass A B)
    (y : BimoduleClass B C) :
    (unit I).externalProduct x ≫ₛ k.externalProduct (unit B) ≫ₛ (unit I).externalProduct y =
      k.externalProduct (x ≫ₛ y) := by
  rw [externalProduct_comp, externalProduct_comp, unit_comp, comp_unit, unit_comp]

theorem externalProduct_left_comp (x : BimoduleClass A B) (y : BimoduleClass B C) :
    (unit I).externalProduct (x ≫ₛ y) = (unit I).externalProduct x ≫ₛ (unit I).externalProduct
      y := by
  rw [externalProduct_comp, unit_comp]

/-- Insertion preserves pairing-vanishing. -/
def PreservesVanishing (i : B ⟶ D) : Prop :=
  ∀ ⦃A C : DG.DGCat⦄ (x : BimoduleClass A B) (y : BimoduleClass B C), (x ≫ₛ y).Vanishes →
    (x ≫ₛ graphComposite i ≫ₛ y).Vanishes

theorem preservesVanishing_of_tensor {L : DG.DGCat} {l : L.Obj} {i : B ⟶ D} {e : D ⟶ L ⊗ B}
    (he : DGCat.MoritaEquivalence e) (h : i ≫ e = DGCat.leftPt l B) : PreservesVanishing i := by
  intro A C x y v
  rw [graphComposite_post i he.1, h]
  apply externalProduct_detect
  rw [externalProduct_left_comp, externalProduct_left_comp, externalProduct_graphComposite_insert,
      externalProduct_triple]
  exact v.externalProduct_left _

theorem PreservesVanishing.stable {i : B ⟶ D} (s : PreservesVanishing i) (x : BimoduleClass A D)
    (y : BimoduleClass D C)
    (v : (x ≫ₛ rightGraph i ≫ₛ BimoduleClass.graph i ≫ₛ y).Vanishes) :
    (x ≫ₛ rightGraph i ≫ₛ BimoduleClass.graph i ≫ₛ rightGraph i ≫ₛ BimoduleClass.graph i ≫ₛ
        y).Vanishes := by
  simpa only [graphComposite, assoc] using
    s (x ≫ₛ rightGraph i) (BimoduleClass.graph i ≫ₛ y) (by rwa [assoc])

theorem PreservesVanishing.detectsVanishing_of_generates {i : B ⟶ D} (s : PreservesVanishing i)
    (h : DGCat.SplitGenerates i)
    (x : BimoduleClass A D) (y : BimoduleClass D C)
    (v : (x ≫ₛ rightGraph i ≫ₛ BimoduleClass.graph i ≫ₛ y).Vanishes) :
    (x ≫ₛ y).Vanishes := by
  induction x using ind with | h P =>
  induction y using ind with | h Q =>
  exact detectsVanishing (graphAdjunction C i)
    (sums_prepending _) (exact_prepending _) (exact_prepending _)
    (fun y => graph_detect h (x := mk y.obj))
    (sums_prepending P) (exact_prepending P)
    (fun y => s.stable (mk P) (mk y.obj)) (Ho.of Q) v

/-! ## `BeckChevalley`, composition and gap -/

theorem PreservesVanishing.beckChevalley {s t : A ⟶ D} {j : D ⟶ C} {i : D ⟶ A}
    (p : PreservesVanishing i) (h : DGCat.SplitGenerates i)
    (is : i ≫ s = 𝟙 D) (it : i ≫ t = 𝟙 D)
    (bc : BeckChevalley s t j j) :
    PreservesVanishing j := by
  intro _ _ x y v
  rw [graphComposite, of_beckChevalley bc, assoc, ← assoc]
  apply p.detectsVanishing_of_generates h
  rw [assoc x, ← assoc (rightGraph t), ← rightGraph_comp, it, rightGraph_id, unit_comp,
    ← assoc (BimoduleClass.graph i), ← graph_comp, is, graph_id, unit_comp]
  exact v

theorem PreservesVanishing.comp {b : A ⟶ B} {j : B ⟶ C}
    (p : PreservesVanishing b) (q : PreservesVanishing j) :
    PreservesVanishing (b ≫ j) := by
  intro _ _ x y v
  rw [graphComposite, graph_comp, rightGraph_comp]
  simpa only [graphComposite, assoc] using
    q (x ≫ₛ BimoduleClass.graph b) (rightGraph b ≫ₛ y) (by simpa only [graphComposite, assoc] using p x y v)

theorem PreservesVanishing.preservesVanishingOnRetracts {u : A ⟶ B} (p : PreservesVanishing u) :
    PreservesVanishingOnRetracts u := by
  intro _ _ q q' e k y v
  simpa only [graphComposite, assoc] using
    p (k ≫ₛ q) (q' ≫ₛ y) (by rw [assoc, ← assoc q, e, unit_comp]; exact v)

end BimoduleClass

variable {M Z : DG.DGCat} {u : M ⟶ Z}

theorem BeckChevalleyFactorization.fills (g : BeckChevalleyFactorization u) :
    DGCat.SplitGenerates g.sectionMap := by
  refine DGCat.SplitGenerates.left ?_ g.tensorRight_morita.1
  rw [g.section_tensorRight, DGCat.leftPt]
  have h : DGCat.SplitGenerates (DGCat.point g.rightPoint) := g.generates
  exact DGCat.SplitGenerates.comp (DGCat.dk_iso _).morita.2
    (h.tensor (DGCat.dk_iso _).morita.2)

theorem BeckChevalleyFactorization.preservesVanishing (g : BeckChevalleyFactorization u) :
    BimoduleClass.PreservesVanishing u := by
  rw [← g.fac]
  exact (BimoduleClass.preservesVanishing_of_tensor g.tensorLeft_morita g.first_tensorLeft).comp
    ((BimoduleClass.preservesVanishing_of_tensor g.tensorRight_morita g.section_tensorRight).beckChevalley g.fills g.section_source g.section_target g.beckChevalley)

instance projectorLiftCriterion : ProjectorLiftCriterion where
  liftsProjectors q q' right left _ h g := g.preservesVanishing.preservesVanishingOnRetracts.liftsProjectors q q' right left h

end ProjectorLift

end

end OAI.CategoryTheory.DG
