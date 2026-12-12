import OAI.CategoryTheory.DG.BarBaseChange
import OAI.CategoryTheory.DG.DerivedHom.Interchange
import OAI.CategoryTheory.DG.MarkedBimodule.Equivalences
import OAI.CategoryTheory.DG.MarkedDG.TensorArrows

/-!
Spans of pointed quasi-equivalences give inverse marked bimodules and comparisons of the induced
maps on cohomology.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

open DG.GrassmannH

variable {I J K I' J' K' : Type}
    {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {C : Morita.IndexedCategory K}
      {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
      {C' : Morita.IndexedCategory K'}
    {P P₁ : Morita.Bimodule A B} {Q Q₁ : Morita.Bimodule B C} {P' P₁' : Morita.Bimodule A' B'}
      {Q' : Morita.Bimodule B' C'}
    {U : Morita.Bimodule A C} {U' : Morita.Bimodule A' C'}
    {i : I} {j : J} {k : K} {i' : I'} {j' : J'} {k' : K'}

abbrev DG.GrassmannH.bimodulePair (x : P.grassmannH i j) (y : P'.grassmannH i' j') :
    (P.tensor P').grassmannH (i, i') (j, j') := pair x y

abbrev DG.GrassmannH.homPair {a : I} {b : I'} (x : A.grassmannHom i a) (y : A'.grassmannHom i' b) :
    (A ⊠ A').grassmannHom (i, i') (a, b) := pair x y

namespace DG.DerivedHom
open MoritaObj.Coherence

lemma mapGrassmannH_horiz (p : DerivedHom P P₁) (q : DerivedHom Q Q₁) (x : P.grassmannH i j)
    (y : Q.grassmannH j k) :
    mapGrassmannH (horiz p q) (x ⋈ₕ y) = mapGrassmannH p x ⋈ₕ mapGrassmannH q y :=
  post_nat (horiz_barPair p q) x y

lemma mapGrassmannH_externalTensor (p : DerivedHom P P₁) (q : DerivedHom P' P₁')
    (x : P.grassmannH i j) (y : P'.grassmannH i' j') :
    mapGrassmannH (externalTensor p q) (bimodulePair x y) = bimodulePair (mapGrassmannH p x)
      (mapGrassmannH q y) := by
  erw [GrassmannH.bimodulePair, GrassmannH.bimodulePair, ← post_product, ← post_product]
  exact post_nat (externalTensor_outer p q) x y

lemma mapGrassmannH_barAugmentation (d : Morita.BalancedPairing P Q U) (x : P.grassmannH i j)
    (y : Q.grassmannH j k) :
    mapGrassmannH d.derived (x ⋈ₕ y) = post (d.pairing i j k) x y :=
  post_change d.derived_barPairing x y

lemma mapGrassmannH_barAugmentation_externalTensor (d : Morita.BalancedPairing P Q U)
    (e : Morita.BalancedPairing P' Q' U')
    (x : P.grassmannH i j) (x' : P'.grassmannH i' j') (y : Q.grassmannH j k)
      (y' : Q'.grassmannH j' k') :
    mapGrassmannH (d.tensor e).derived (bimodulePair x x' ⋈ₕ bimodulePair y y') =
      bimodulePair (mapGrassmannH d.derived (x ⋈ₕ y)) (mapGrassmannH e.derived (x' ⋈ₕ y')) := by
  rw [mapGrassmannH_barAugmentation, mapGrassmannH_barAugmentation, mapGrassmannH_barAugmentation]
  exact post_tensor (d.pairing ..) (e.pairing ..) x x' y y'

lemma mapGrassmannH_collapse (x : P.grassmannH i j) (y : (B.diagonal ⊚ Q).grassmannH j k) :
    mapGrassmannH (DerivedBimodule.collapse P Q).derived (x ⋈ₕ y) = x ⋈ₕ mapGrassmannH
      (l Q).hom y := by
  rw [DerivedBimodule.collapse_derived, mapGrassmannH_prepend, l_hom]

lemma mapGrassmannH_shuffle (x : P.grassmannH i j) (x' : P'.grassmannH i' j')
    (y : Q.grassmannH j k) (y' : Q'.grassmannH j' k') :
    mapGrassmannH (shuffle P P' Q Q') (bimodulePair x x' ⋈ₕ bimodulePair y y') =
      bimodulePair (x ⋈ₕ y) (x' ⋈ₕ y') := by
  obtain ⟨z, rfl⟩ := (mapGrassmannH_bij (l Q).hom _ _).surjective y
  obtain ⟨z', rfl⟩ := (mapGrassmannH_bij (l Q').hom _ _).surjective y'
  have h := congrArg (fun m => mapGrassmannH m (bimodulePair x x' ⋈ₕ bimodulePair z z'))
    (lower_shuffle (P := P) (P' := P') (Q := Q) (Q' := Q'))
  rw [mapGrassmannH_comp, lowerQ, mapGrassmannH_horiz, mapGrassmannH_id,
      mapGrassmannH_externalTensor,
    mapGrassmannH_barAugmentation_externalTensor, mapGrassmannH_collapse, mapGrassmannH_collapse] at h
  exact h

end DG.DerivedHom

open MonoidalCategory
variable {S T : Type*} {X Y Z R R' R'' : DG.PointedDGCat S}

abbrev DG.PointedDGCat.tensor (X Y : DG.PointedDGCat S) : DG.PointedDGCat S :=
  ⟨(X.dg ⊠ Y.dg).toCategory, fun s => (X.mark s, Y.mark s)⟩

namespace DG.MarkedBimodule

def tensor (L : MarkedBimodule X Y) (M : MarkedBimodule R R') :
    MarkedBimodule (X.tensor R) (Y.tensor R') :=
  ofBimodule (fun s => (X.mark s, R.mark s)) (fun s => (Y.mark s, R'.mark s))
    (L.bimodule.tensor M.bimodule) (fun s => bimodulePair (L.mark s) (M.mark s))

scoped infixr:80 " ⊠ₛ " => MarkedBimodule.tensor

variable {L L' : MarkedBimodule X Y} {M M' : MarkedBimodule R R'}

lemma DerivedIso.tensor (h : L ≈ₛ L') (k : M ≈ₛ M') :
    L ⊠ₛ M ≈ₛ L' ⊠ₛ M' :=
  ofBimodule_iso (fun s => (X.mark s, R.mark s)) (fun s => (Y.mark s, R'.mark s))
    (asIso (DerivedHom.externalTensor h.iso.hom k.iso.hom))
    (fun s => bimodulePair (L.mark s) (M.mark s))
    (fun s => bimodulePair (L'.mark s) (M'.mark s))
    (fun s => (DerivedHom.mapGrassmannH_externalTensor ..).trans (by rw [h.iso_mark, k.iso_mark]))

lemma tensor_id (X Y : PointedDGCat S) :
    id X ⊠ₛ id Y ≈ₛ id (X.tensor Y) :=
  ofBimodule_eq (fun s => (X.mark s, Y.mark s)) (fun s => (X.mark s, Y.mark s))
    (X.dg.diagonal.tensor Y.dg.diagonal)
    (fun s => bimodulePair ((id X).mark s) ((id Y).mark s))
    (fun s => one (X.dg ⊠ Y.dg) (X.mark s, Y.mark s))
    (fun _ => pair_one ..)

lemma shuffle (L : MarkedBimodule X Y) (M : MarkedBimodule R R')
    (V : MarkedBimodule Y Z) (W : MarkedBimodule R' R'') :
    L ⊠ₛ M ◆ₛ V ⊠ₛ W ≈ₛ (L ◆ₛ V) ⊠ₛ (M ◆ₛ W) :=
  ofBimodule_iso (fun s => (X.mark s, R.mark s)) (fun s => (Z.mark s, R''.mark s))
    (asIso (DerivedHom.shuffle L.bimodule M.bimodule V.bimodule W.bimodule))
    (fun s => bimodulePair (L.mark s) (M.mark s) ⋈ₕ bimodulePair (V.mark s) (W.mark s))
    (fun s => bimodulePair (L.mark s ⋈ₕ V.mark s) (M.mark s ⋈ₕ W.mark s))
    (fun _ => DerivedHom.mapGrassmannH_shuffle ..)

lemma shuffle_to {V : MarkedBimodule Y Z} {W : MarkedBimodule R' R''}
    {LV : MarkedBimodule X Z} {MW : MarkedBimodule R R''}
    (h : L ◆ₛ V ≈ₛ LV) (k : M ◆ₛ W ≈ₛ MW) :
    L ⊠ₛ M ◆ₛ V ⊠ₛ W ≈ₛ LV ⊠ₛ MW :=
  (shuffle ..).trans (h.tensor k)

lemma PureMarks.tensor (h : PureMarks L) (k : PureMarks M) :
    PureMarks (L ⊠ₛ M) :=
  fun s => zero_add (0 : Degree) ▸ (h s).pair (k s)

end DG.MarkedBimodule

open DG.MarkedBimodule

lemma DG.GrassmannH.pair_pure {D E : Cochain} {x : Morita.Cohomology D} {y : Morita.Cohomology E}
    (hx : Morita.Homogeneous 0 x) (hy : Morita.Homogeneous 0 y) :
    pair (DG.GrassmannH.pure x) (DG.GrassmannH.pure y) = DG.GrassmannH.pure
      (Morita.crossProduct x y) := by
  erw [← post_product, post_monomial_empty _ (DG.Grassmann.paritySign_invariant hx)
      (DG.Grassmann.paritySign_invariant hy)]
  rfl

variable {f : I → J} {g : I' → J'} (F : Morita.QuasiFunctor A B f) (G : Morita.QuasiFunctor A' B' g)

lemma BigradedDG.Morita.QuasiFunctor.tensor_markedBimodule (a : S → I) (b : S → I') :
    (F.tensor G).markedBimodule (fun s => (a s, b s)) ≈ₛ F.markedBimodule a ⊠ₛ G.markedBimodule b :=
  ofBimodule_eq (fun s => (a s, b s)) (fun s => (f (a s), g (b s)))
    (F.bimodule.tensor G.bimodule)
    (fun s => (F.tensor G).grassmannMark (a s, b s))
    (fun s => bimodulePair (F.grassmannMark (a s)) (G.grassmannMark (b s)))
    (fun _ => (pair_pure (F.degree_mark _) (G.degree_mark _)).symm)

namespace DG.PointedDGCat

def Hom.tensor (a : X ⟶ Y) (b : R ⟶ R') : X.tensor R ⟶ Y.tensor R' :=
  ⟨a.map ⊗ₘ b.map, fun s => Prod.ext (a.map_mark s) (b.map_mark s)⟩

lemma ofQuasiFunctor_tensor {f : X.cat.Obj → J} {g : R.cat.Obj → J'}
    (F : Morita.QuasiFunctor X.dg B f) (G : Morita.QuasiFunctor R.dg B' g) :
    ofQuasiFunctor (X.tensor R) (F.tensor G) = (ofQuasiFunctor X F).tensor (ofQuasiFunctor R G) :=
  Hom.ext (MarkedDG.marked_box F G)

lemma markedGraph_tensor (a : X ⟶ Y) (b : R ⟶ R') :
    (a.tensor b).markedGraph ≈ₛ a.markedGraph ⊠ₛ b.markedGraph := by
  induction a using induction with | lift D F =>
  induction b using induction with | lift E G =>

  erw [← ofQuasiFunctor_tensor]
  exact (markedGraph_ofQuasiFunctor ..).trans ((F.tensor_markedBimodule G X.mark R.mark).trans
    ((markedGraph_ofQuasiFunctor X F).tensor (markedGraph_ofQuasiFunctor R G)).symm)

lemma strict_tensor (g : X.cat ⟶ Y.cat) (h : ∀ s, g.obj (X.mark s) = Y.mark s)
    (k : R.cat ⟶ R'.cat) (l : ∀ s, k.obj (R.mark s) = R'.mark s) :
    strict (X := X.tensor R) (Y := Y.tensor R') (g ⊗ₘ k) (fun s => Prod.ext (h s) (l s)) =
      (strict (X := X) (Y := Y) g h).tensor (strict (X := R) (Y := R') k l) :=
  Hom.ext (MarkedDG.strict_tensor g k)

end DG.PointedDGCat

end

end OAI.CategoryTheory

/-! Spans through a common `PointedDGCat`. Associated charts. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MarkedBimodule

variable {S T : Type*} {X Y Z U V : PointedDGCat S}

namespace MarkedBimodule

structure PureEquiv (X Y : PointedDGCat S) extends InversePair X Y where
  hom_pure : hom.PureMarks
  inv_pure : inv.PureMarks

def IsEquivalence.pureEquiv {P : MarkedBimodule X Y} (g : IsEquivalence P) : PureEquiv X Y :=
  ⟨g.inversePair, g.pureMarks, g.inv_pureMarks⟩

namespace PureEquiv

variable (r : PureEquiv X Y)

lemma isEquivalence : IsEquivalence r.hom := r.toInversePair.isEquivalence r.hom_pure r.inv_pure

def symm : PureEquiv Y X :=
  ⟨r.toInversePair.symm, r.inv_pure, r.hom_pure⟩

def trans (r' : PureEquiv Y Z) : PureEquiv X Z :=
  ⟨r.toInversePair.trans r'.toInversePair, r.hom_pure.comp r'.hom_pure, r'.inv_pure.comp r.inv_pure⟩

def reindex (f : T → S) : PureEquiv (X.reindex f) (Y.reindex f) :=
  ⟨r.toInversePair.reindex f, r.hom_pure.reindex f, r.inv_pure.reindex f⟩

def tensor (q : PureEquiv U V) : PureEquiv (X.tensor U) (Y.tensor V) where
  hom := r.hom ⊠ₛ q.hom
  inv := r.inv ⊠ₛ q.inv
  hom_inv := (shuffle_to r.hom_inv q.hom_inv).trans (tensor_id ..)
  inv_hom := (shuffle_to r.inv_hom q.inv_hom).trans (tensor_id ..)
  hom_pure := r.hom_pure.tensor q.hom_pure
  inv_pure := r.inv_pure.tensor q.inv_pure

def op : PureEquiv X.op Y.op where
  hom := r.inv.opBimodule
  inv := r.hom.opBimodule
  hom_inv := r.hom_inv.opBimodule_feed.trans (opBimodule_id _)
  inv_hom := r.inv_hom.opBimodule_feed.trans (opBimodule_id _)
  hom_pure := r.inv_pure.opBimodule
  inv_pure := r.hom_pure.opBimodule

end PureEquiv

lemma DerivedIso.slide {P : MarkedBimodule X Y} {Q : MarkedBimodule Y U} {R : MarkedBimodule X Z}
    {T : MarkedBimodule Z U}
    (h : P ◆ₛ Q ≈ₛ R ◆ₛ T)
    (L : MarkedBimodule U V) :
    P ◆ₛ Q ◆ₛ L ≈ₛ R ◆ₛ T ◆ₛ L :=
  (assoc ..).symm.trans ((h.comp_right _).trans (assoc ..))

lemma DerivedIso.prefix {P : MarkedBimodule X Y} {Q : MarkedBimodule Y Z} {R : MarkedBimodule X Z}
    (h : P ◆ₛ Q ≈ₛ R) (L : MarkedBimodule Z V) :
    P ◆ₛ Q ◆ₛ L ≈ₛ R ◆ₛ L :=
  (assoc ..).symm.trans (h.comp_right _)

lemma DerivedIso.extend {P : MarkedBimodule X Z} {Q : MarkedBimodule X Y} {R : MarkedBimodule Y Z}
    (h : P ≈ₛ Q ◆ₛ R) (L : MarkedBimodule Z V) :
    P ◆ₛ L ≈ₛ Q ◆ₛ R ◆ₛ L :=
  (h.comp_right _).trans (assoc ..)

end MarkedBimodule

namespace PointedDGCat

lemma Hom.reindex_markedGraph (a : X ⟶ Y) (r : T → S) :
    a.markedGraph.reindex r = (a.reindex r).markedGraph := rfl

lemma markedGraph_square (a : X ⟶ Y) (b : Y ⟶ U) (c : X ⟶ Z) (d : Z ⟶ U)
    (h : a.map ≫ b.map = c.map ≫ d.map) :
    a.markedGraph ◆ₛ b.markedGraph ≈ₛ c.markedGraph ◆ₛ d.markedGraph := by
  have e : a ≫ b = c ≫ d := Hom.ext h
  refine (markedGraph_comp a b).symm.trans ?_
  rw [e]
  exact markedGraph_comp c d

def Hom.opp (a : X ⟶ Y) : X.op ⟶ Y.op :=
  ⟨MarkedDG.opp.map a.map, a.map_mark⟩

lemma ofQuasiFunctor_op {J : Type} {B : BigradedDG.Morita.IndexedCategory J} {f}
    (F : BigradedDG.Morita.QuasiFunctor X.dg B f) (r : BigradedDG.Morita.RightAdjoint F) :
    (ofQuasiFunctor X F).opp = ofQuasiFunctor X.op r.opposite :=
  Hom.ext (MarkedDG.opp_marked r)

lemma opp_markedBimodule {I J : Type} {A : BigradedDG.Morita.IndexedCategory I}
    {B : BigradedDG.Morita.IndexedCategory J} {f : I → J}
    (F : BigradedDG.Morita.QuasiFunctor A B f) (r : BigradedDG.Morita.RightAdjoint F) (a : S → I) :
    r.opposite.markedBimodule a = (r.basedMap a).opBimodule := rfl

lemma opp_opBimodule (a : X ⟶ Y) (ff : MarkedDG.QuasiFullyFaithful a.map) :
    a.opp.markedGraph ◆ₛ a.markedGraph.opBimodule ≈ₛ id X.op := by
  induction a using induction with | lift D F =>
  erw [ofQuasiFunctor_op F F.rightAdjointData]
  calc
    _ ≈ₛ F.rightAdjointData.opposite.markedBimodule X.mark ◆ₛ (F.markedBimodule X.mark).opBimodule :=
      (markedGraph_ofQuasiFunctor X.op F.rightAdjointData.opposite).comp (markedGraph_ofQuasiFunctor X F).opBimodule
    _ ≈ₛ _ := by
      erw [opp_markedBimodule F F.rightAdjointData]
      exact (F.rightAdjointData.basedMap_first X.mark ff).opBimodule_feed.trans (opBimodule_id _)

end PointedDGCat

namespace MarkedBimodule

/-- Span through common marks. -/
structure DKSpan (X Y : PointedDGCat S) where
  apex : PointedDGCat S
  fst : apex ⟶ X
  snd : apex ⟶ Y
  fst_dk : MarkedDG.DKEquivalence fst.map
  snd_dk : MarkedDG.DKEquivalence snd.map

namespace DKSpan

def symm (a : DKSpan X Y) : DKSpan Y X :=
  ⟨a.apex, a.snd, a.fst, a.snd_dk, a.fst_dk⟩

def reindex (a : DKSpan X Y) (f : T → S) : DKSpan (X.reindex f) (Y.reindex f) :=
  ⟨a.apex.reindex f, a.fst.reindex f, a.snd.reindex f, a.fst_dk, a.snd_dk⟩

def tensor (a : DKSpan X Y) (b : DKSpan U V) : DKSpan (X.tensor U) (Y.tensor V) :=
  ⟨a.apex.tensor b.apex, a.fst.tensor b.fst, a.snd.tensor b.snd, a.fst_dk.tensor b.fst_dk,
      a.snd_dk.tensor b.snd_dk⟩

def op (a : DKSpan X Y) : DKSpan X.op Y.op :=
  ⟨a.apex.op, a.fst.opp, a.snd.opp, a.fst_dk.opp, a.snd_dk.opp⟩

lemma left_equiv (a : DKSpan X Y) : IsEquivalence a.fst.markedGraph := a.fst.isEquivalence a.fst_dk

lemma right_equiv (a : DKSpan X Y) : IsEquivalence a.snd.markedGraph := a.snd.isEquivalence a.snd_dk

def Realizes (a : DKSpan X Y) (e : PureEquiv X Y) : Prop :=
  a.fst.markedGraph ◆ₛ e.hom ≈ₛ a.snd.markedGraph

def pureEquiv (a : DKSpan X Y) : PureEquiv X Y :=
  a.left_equiv.pureEquiv.symm.trans a.right_equiv.pureEquiv

lemma realizes_pureEquiv (a : DKSpan X Y) : a.Realizes a.pureEquiv :=
  a.left_equiv.hom_inv.cancelLeft _

variable {a : DKSpan X Y} {e : PureEquiv X Y} {b : DKSpan U V} {d : PureEquiv U V}

lemma Realizes.commutesOver (h : a.Realizes e) :
    a.fst.markedGraph ◆ₛ e.hom ≈ₛ a.snd.markedGraph := h

lemma Realizes.symm (h : a.Realizes e) : a.symm.Realizes e.symm :=
  (h.commutesOver.symm.comp_right _).trans (e.hom_inv.cancelRight _)

lemma Realizes.reindex (h : a.Realizes e) (f : T → S) :
    (a.reindex f).Realizes (e.reindex f) := by
  change (a.fst.reindex f).markedGraph ◆ₛ e.hom.reindex f ≈ₛ (a.snd.reindex f).markedGraph
  simpa only [reindex_comp, PointedDGCat.Hom.reindex_markedGraph] using h.commutesOver.reindex f

lemma Realizes.tensor (h : a.Realizes e) (k : b.Realizes d) :
    (a.tensor b).Realizes (e.tensor d) :=
  ((PointedDGCat.markedGraph_tensor a.fst b.fst).comp_right (e.hom ⊠ₛ d.hom)).trans
    ((shuffle_to h.commutesOver k.commutesOver).trans (PointedDGCat.markedGraph_tensor a.snd
          b.snd).symm)

lemma Realizes.op (h : a.Realizes e) :
    a.op.Realizes e.op := by
  change a.fst.opp.markedGraph ◆ₛ e.inv.opBimodule ≈ₛ a.snd.opp.markedGraph
  apply a.right_equiv.opBimodule.cancel_right
  calc
    _ ≈ₛ a.fst.opp.markedGraph ◆ₛ a.fst.markedGraph.opBimodule :=
      (assoc ..).trans (h.symm.commutesOver.opBimodule_feed.comp_left _)
    _ ≈ₛ _ := (PointedDGCat.opp_opBimodule a.fst a.fst_dk.qff).trans (PointedDGCat.opp_opBimodule a.snd a.snd_dk.qff).symm

/-- Naturality along an arc-map. -/
lemma Realizes.commutes (h : a.Realizes e) (k : b.Realizes d)
    (p : a.apex ⟶ b.apex) (f : X ⟶ U) (g : Y ⟶ V)
    (l : a.fst.map ≫ f.map = p.map ≫ b.fst.map)
    (r : a.snd.map ≫ g.map = p.map ≫ b.snd.map) :
    f.markedGraph ◆ₛ d.hom ≈ₛ e.hom ◆ₛ g.markedGraph := by
  apply a.left_equiv.cancel_left
  calc
    _ ≈ₛ p.markedGraph ◆ₛ b.fst.markedGraph ◆ₛ d.hom := (PointedDGCat.markedGraph_square _ _ _ _ l).slide _
    _ ≈ₛ p.markedGraph ◆ₛ b.snd.markedGraph := k.commutesOver.comp_left _
    _ ≈ₛ a.snd.markedGraph ◆ₛ g.markedGraph := PointedDGCat.markedGraph_square _ _ _ _ r.symm
    _ ≈ₛ _ := (h.commutesOver.prefix _).symm

/-- Naturality along a span of arc-maps. -/
lemma Realizes.commutes_of_refinement (h : a.Realizes e) (k : b.Realizes d) {H : PointedDGCat S}
    (p : Z ⟶ a.apex) (q : Z ⟶ b.apex)
    (f : X ⟶ U)
    (s : H ⟶ Y) (g : H ⟶ V)
    (t : Z ⟶ H)
    (l : p.map ≫ a.fst.map ≫ f.map = q.map ≫ b.fst.map)
    (r : t.map ≫ s.map = p.map ≫ a.snd.map)
    (u : t.map ≫ g.map = q.map ≫ b.snd.map)
    (hp : MarkedDG.DKEquivalence p.map)
    (hs : MarkedDG.DKEquivalence s.map) :
    f.markedGraph ◆ₛ d.hom ≈ₛ e.hom ◆ₛ (s.isEquivalence hs).inv ◆ₛ g.markedGraph := by
  let L := p ≫ a.fst
  have eL : L.markedGraph ◆ₛ e.hom ≈ₛ t.markedGraph ◆ₛ s.markedGraph :=
    ((PointedDGCat.markedGraph_comp p a.fst).extend _).trans <|
      (h.commutesOver.comp_left _).trans (PointedDGCat.markedGraph_square _ _ _ _ r.symm)
  have bL : IsEquivalence L.markedGraph :=
    (PointedDGCat.markedGraph_comp p a.fst).symm.isEquivalence ((p.isEquivalence hp).comp a.left_equiv)

  have low : L.map ≫ f.map = q.map ≫ b.fst.map := (Category.assoc ..).trans l
  apply bL.cancel_left
  calc
    _ ≈ₛ q.markedGraph ◆ₛ b.fst.markedGraph ◆ₛ d.hom := (PointedDGCat.markedGraph_square _ _ _ _ low).slide _
    _ ≈ₛ q.markedGraph ◆ₛ b.snd.markedGraph := k.commutesOver.comp_left _
    _ ≈ₛ t.markedGraph ◆ₛ g.markedGraph := PointedDGCat.markedGraph_square _ _ _ _ u.symm
    _ ≈ₛ _ := by
      symm
      exact (eL.slide _).trans (((s.isEquivalence hs).hom_inv.cancelLeft _).comp_left _)

end DKSpan
end MarkedBimodule

end

end OAI.CategoryTheory.DG

/-! ## `PureMarks` points and induced `BigradedDG.Morita.CohomologyMap`s -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open GrassmannH _root_.CategoryTheory Function

variable {S T : Type*} {X Y Z : PointedDGCat S} {P P' : MarkedBimodule X Y} {Q : MarkedBimodule Y Z}
    {I : Type} {A : BigradedDG.Morita.IndexedCategory I} {s t u : S}

namespace MarkedBimodule.PureMarks

variable (p : P.PureMarks)

def classOfMark (_p : P.PureMarks) (s) : P.bimodule.cohomology (X.mark s) (Y.mark s) :=
  Grassmann.coeff ∅ (P.mark s)

lemma gr (s) : BigradedDG.Morita.Homogeneous 0 (p.classOfMark s) := (p s).1

lemma plain_classOfMark (s) : pure (p.classOfMark s) = P.mark s := (p s).rest

def insertMark (R : BigradedDG.Morita.Bimodule Y.dg A) (s : S) {i : I} :
    BigradedDG.Morita.CohomologyMap (R.c (Y.mark s) i) ((P.bimodule ⊚ R).c (X.mark s) i) :=
  .atLeft (P.bimodule.insertPair R ..) (p.gr s)

lemma grassmann_insertMark (R : BigradedDG.Morita.Bimodule Y.dg A) (s : S) {i : I}
    (z : R.grassmannH (Y.mark s) i) :
    GrassmannH.map (p.insertMark R s) z = P.mark s ⋈ₕ z := by
  rw [← p.plain_classOfMark s]
  exact (post_pure_left _ (p.gr s) _).symm

lemma insertMark_bij (g : P.UniversalLeft) (R : BigradedDG.Morita.Bimodule Y.dg A) (s : S) (i : I) :
    Bijective (p.insertMark R s (i := i)) := by
  rw [← GrassmannH.map_bij, funext (p.grassmann_insertMark R s)]
  exact g s R i

def column (t : S) (j) :
    BigradedDG.Morita.CohomologyMap (Y.dg.homComplex j (Y.mark t)) (P.bimodule.c (X.mark t) j) :=
  .atLeft (P.bimodule.pairRight ..) (p.gr t)

lemma grassmann_column (t : S) {j} (x : Y.dg.grassmannHom j (Y.mark t)) :
    GrassmannH.map (p.column t j) x = P.mark t ◁ₕ x := by
  rw [← p.plain_classOfMark t]
  exact (post_pure_left _ (p.gr t) _).symm

lemma column_bij (g : P.UniversalLeft) (t : S) (j) : Bijective (p.column t j) := by
  rw [← GrassmannH.map_bij, funext (p.grassmann_column t)]
  exact g.rep t j

private def leftAction (s t : S) :
    BigradedDG.Morita.CohomologyMap (X.dg.homComplex (X.mark s) (X.mark t))
    (P.bimodule.c (X.mark t) (Y.mark s)) :=
  .atRight (P.bimodule.pairLeft ..) (p.gr s)

def mapHomology (g : P.UniversalLeft) {s t : S} :
    BigradedDG.Morita.CohomologyMap (X.dg.homComplex (X.mark s) (X.mark t))
      (Y.dg.homComplex (Y.mark s) (Y.mark t)) :=
  ((p.column t _).inv (p.column_bij g t _)).comp (p.leftAction s t)

lemma mapHomology_eq (g : P.UniversalLeft) (x : X.dg.cohomHom (X.mark s) (X.mark t)) :
    p.classOfMark t ◁ p.mapHomology g x = x ▷ p.classOfMark s :=
  BigradedDG.Morita.CohomologyMap.apply_inv (p.column t _) (p.column_bij g t _) (p.leftAction s t x)

lemma grassmann_mapHomology (g : P.UniversalLeft) (x : X.grassmann s t) :
    GrassmannH.map (p.mapHomology g) x = g.mapFiber x := by
  symm
  apply g.mapFiber_eq
  rw [Intertwines, ← p.grassmann_column, ← p.plain_classOfMark s, GrassmannH.leftAct,
      post_pure_right _ _ (p.gr s)]
  exact Grassmann.ext fun _ => p.mapHomology_eq g _

lemma mapHomology_one (g : P.UniversalLeft) (s : S) :
    p.mapHomology g (X.dg.one (X.mark s)) = Y.dg.one (Y.mark s) := by
  apply (p.column_bij g s _).1
  erw [show p.column s _ (p.mapHomology g _) = _ from p.mapHomology_eq g (X.dg.one (X.mark s))]
  exact (BigradedDG.Morita.one_leftAction _).trans (BigradedDG.Morita.rightAction_one _).symm

lemma mapHomology_mul (g : P.UniversalLeft) (x : X.dg.cohomHom (X.mark t) (X.mark u))
    (y : X.dg.cohomHom (X.mark s) (X.mark t)) :
    p.mapHomology g (x ⋄ y) = p.mapHomology g x ⋄ p.mapHomology g y := by
  apply (p.column_bij g u _).1
  change p.classOfMark u ◁ _ = p.classOfMark u ◁ _
  rw [mapHomology_eq, ← BigradedDG.Morita.rightAction_assoc, mapHomology_eq,
      BigradedDG.Morita.actions_commute, mapHomology_eq, BigradedDG.Morita.leftAction_assoc]

end MarkedBimodule.PureMarks

namespace MarkedBimodule.PureEquiv

variable (r : PureEquiv X Y)

/-- Equivalence on cohomology of tagged morphism spaces. -/
def mapHomology {s t : S} :
    BigradedDG.Morita.CohomologyMap (X.dg.homComplex (X.mark s) (X.mark t))
      (Y.dg.homComplex (Y.mark s) (Y.mark t)) :=
  r.hom_pure.mapHomology r.isEquivalence.universalLeft

lemma grassmann_mapHomology (x : X.grassmann s t) :
    GrassmannH.map r.mapHomology x = r.toInversePair.mapFiber x :=
  r.hom_pure.grassmann_mapHomology _ _

lemma mapHomology_one (s : S) : r.mapHomology (X.dg.one (X.mark s)) = Y.dg.one (Y.mark s) :=
  r.hom_pure.mapHomology_one _ _

lemma mapHomology_mul (x : X.dg.cohomHom (X.mark t) (X.mark u))
    (y : X.dg.cohomHom (X.mark s) (X.mark t)) :
    r.mapHomology (x ⋄ y) = r.mapHomology x ⋄ r.mapHomology y :=
  r.hom_pure.mapHomology_mul _ _ _

lemma mapHomology_symm (x : X.dg.cohomHom (X.mark s) (X.mark t)) :
    r.symm.mapHomology (r.mapHomology x) = x := by
  have h : (r.symm.mapHomology (s := s) (t := t)).comp r.mapHomology = .id _ := by
    apply GrassmannH.map_faithful
    intros
    rw [map_comp, map_id, grassmann_mapHomology, grassmann_mapHomology]
    exact Equiv.symm_apply_apply r.toInversePair.mapFiber _
  exact DFunLike.congr_fun h x

lemma mapHomology_bij (s t : S) : Bijective (r.mapHomology (s := s) (t := t)) :=
  ⟨LeftInverse.injective r.mapHomology_symm, RightInverse.surjective r.symm.mapHomology_symm⟩

end MarkedBimodule.PureEquiv

def MarkedBimodule.RealizesMap (P : MarkedBimodule X Y)
    (f : BigradedDG.Morita.CohomologyMap (X.dg.homComplex (X.mark s) (X.mark t))
        (Y.dg.homComplex (Y.mark s) (Y.mark t))) : Prop :=
  ∀ x : X.grassmann s t, P.Intertwines x (GrassmannH.map f x)

variable {f f' : BigradedDG.Morita.CohomologyMap (X.dg.homComplex (X.mark s) (X.mark t))
    (Y.dg.homComplex (Y.mark s) (Y.mark t))}
   {g : BigradedDG.Morita.CohomologyMap (Y.dg.homComplex (Y.mark s) (Y.mark t))
       (Z.dg.homComplex (Z.mark s) (Z.mark t))}
open MarkedBimodule

lemma MarkedBimodule.RealizesMap.eq (a : RealizesMap P f) (b : RealizesMap P f')
    (h : P.UniversalLeft) :
    f = f' :=
  map_faithful fun _ => (h.mapFiber_eq (a _)).symm.trans (h.mapFiber_eq (b _))

lemma MarkedBimodule.DerivedIso.realizesMap (h : P ≈ₛ P') (a : RealizesMap P f) :
    RealizesMap P' f :=
  fun _ => h.intertwines (a _)

lemma MarkedBimodule.RealizesMap.comp (a : RealizesMap P f) (b : RealizesMap Q g) :
    RealizesMap (P ◆ₛ Q) (g.comp f) :=
  fun x => map_comp g f x ▸ (a x).comp (b _)

lemma MarkedBimodule.PureEquiv.realizesMap (r : PureEquiv X Y) :
    RealizesMap (s := s) (t := t) r.hom r.mapHomology :=
  fun x => r.grassmann_mapHomology x ▸ r.toInversePair.intertwines x

lemma PointedDGCat.Hom.realizesMap (a : X ⟶ Y) : RealizesMap a.markedGraph (a.mapHomology s t) :=
  fun _ => a.intertwines _

lemma MarkedBimodule.DKSpan.Realizes.mapHomology {a : DKSpan X Y} {r : PureEquiv X Y}
    (h : a.Realizes r)
    (x : a.apex.dg.cohomHom (a.apex.mark s) (a.apex.mark t)) :
    r.mapHomology (a.fst.mapHomology s t x) = a.snd.mapHomology s t x :=
  DFunLike.congr_fun ((h.commutesOver.realizesMap (a.fst.realizesMap.comp r.realizesMap)).eq
      a.snd.realizesMap a.snd.universalLeft) x

end

end OAI.CategoryTheory.DG

/-! Hypothesis transporting a strict `BeckChevalley` square across changes of model with tagged
transitions. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MarkedBimodule

universe u v

namespace MarkedBimodule.PureEquiv
variable {L : Type u} {A A' B B' : PointedDGCat L}
  (r : PureEquiv A A') (d : PureEquiv B B')
  {f : A.cat.Obj → B.cat.Obj}

/-- A comparison over one edge. -/
def HasCommutingLifts (F : BigradedDG.Morita.QuasiFunctor A.dg B.dg f) (f' : A'.cat ⟶ B'.cat) :
    Prop :=
  ∃ (a : A ⟶ B) (b : A' ⟶ B'), a.map = F.markedMap ∧ b.map = MarkedDG.strict f' ∧
    a.markedGraph ◆ₛ d.hom ≈ₛ r.hom ◆ₛ b.markedGraph

end MarkedBimodule.PureEquiv

class TransfersExactSquares : Prop where
  transfer {L : Type u} {W : Type v} (y z : L → W)
    {A B C A' B' C' : PointedDGCat L} {D D' : PointedDGCat W}
    (a : PureEquiv A A') (b : PureEquiv B B') (c : PureEquiv C C') (d : PureEquiv D D')
    {s : A.cat.Obj → B.cat.Obj} {t : A.cat.Obj → C.cat.Obj}
    {i : B.cat.Obj → D.cat.Obj} {j : C.cat.Obj → D.cat.Obj}
    {S : BigradedDG.Morita.QuasiFunctor A.dg B.dg s} {T : BigradedDG.Morita.QuasiFunctor A.dg C.dg t}
    {I : BigradedDG.Morita.QuasiFunctor B.dg D.dg i} {J : BigradedDG.Morita.QuasiFunctor C.dg D.dg j}
    {s' : A'.cat ⟶ B'.cat} {t' : A'.cat ⟶ C'.cat}
    {i' : B'.cat ⟶ D'.cat} {j' : C'.cat ⟶ D'.cat} :
    a.HasCommutingLifts b S s' → a.HasCommutingLifts c T t' →
    b.HasCommutingLifts (d.reindex y) I i' → c.HasCommutingLifts (d.reindex z) J j' →
    BeckChevalley s' t' i' j' →
    ∃ k : BigradedDG.Morita.QuasiFunctorSquare S T I J, k.Exact ∧
      ∀ (r : L) (e₁ : i (s (A.mark r)) = D.mark (y r))
        (e₂ : j (t (A.mark r)) = D.mark (z r))
        (e₃ : D'.mark (y r) = D'.mark (z r)),
        d.mapHomology (s := y r) (t := z r) (e₁ ▸ e₂ ▸ k.cell (A.mark r)) =
          GraphBaseChange.transportId D'.cat e₃

end

end OAI.CategoryTheory.DG
