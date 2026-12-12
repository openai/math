import OAI.CategoryTheory.BigradedDG.Morita.EnvelopingModules
import OAI.CategoryTheory.DG.MarkedBimodule.Spans

/-!
The diagonal gives an evaluation cap by splitting the two module actions. Enumerating marks in a
fiber tests universality.
-/

/-! Split between left modules for a pair, and kernels to the opposite. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory DG.GrassmannH

variable {I J : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {i i' : I} {j j' : J}
    {T U : BigradedDG.Morita.LeftModule (A ⊠ B)} {P Q : BigradedDG.Morita.Bimodule A B.op}

/-! ## Split actions -/

abbrev DG.GrassmannH.split (x : T.grassmannH (i, j) ()) : (T.split ()).grassmannH i j := x

abbrev DG.GrassmannH.unsplit (x : P.grassmannH i j) : P.unsplit.grassmannH (i, j) () := x

open BigradedDG in
lemma DG.GrassmannH.Represents.eq {V : Cochain} {x y : DG.Grassmann V} {a b : DG.GrassmannH V}
    (hx : Represents x a) (hy : Represents y b) (e : x = y) : a = b :=
  hx.unique (e.symm ▸ hy)

lemma DG.GrassmannH.unsplit_lr (a : A.grassmannHom i i') (b : B.grassmannHom j j')
    (x : P.grassmannH i j) :
    homPair a b ▷ₕ unsplit x = unsplit (a ▷ₕ x ◁ₕ opHom b) :=
  Represents.eq
    (((represents_rep a).pair (represents_rep b)).bi (represents_rep x)
        (P.unsplit.pairLeft (i, j) (i', j') ()))
    ((represents_rep a).bi
      ((represents_rep x).bi (represents_rep b) (P.pairRight i j j')) (P.pairLeft i i' j'))
    (P.leftAction_unsplit (rep a) (rep b) (rep x))

lemma BigradedDG.Morita.Zigzag.split_grassmannMap {e} (z : BigradedDG.Morita.Zigzag e T U)
    (x : T.grassmannH (i, j) ()) :
    (z.split ()).grassmannMap (DG.GrassmannH.split x) = DG.GrassmannH.split (z.grassmannMap x) :=
  DG.Grassmann.ext fun s => z.split_cohomMap () (DG.Grassmann.coeff s x)

lemma BigradedDG.Morita.Zigzag.unsplit_grassmannMap {e} (z : BigradedDG.Morita.Zigzag e P Q)
    (x : P.grassmannH i j) :
    z.unsplit.grassmannMap (DG.GrassmannH.unsplit x) = DG.GrassmannH.unsplit (z.grassmannMap x) :=
  DG.Grassmann.ext fun s => z.unsplit_cohomMap (DG.Grassmann.coeff s x)

variable {S S' : Type*} {X Y : DG.PointedDGCat S}

abbrev DG.PointedDGCat.unitCat : DG.PointedDGCat S := ⟨BigradedDG.Morita.scalarAlgebra.toCategory, fun _ => ()⟩

namespace DG.MarkedBimodule

def split (L : MarkedBimodule (X.tensor Y) .unitCat) : MarkedBimodule X Y.op :=
  ofBimodule X.mark Y.mark (BigradedDG.Morita.Bimodule.split (A := X.dg) (B := Y.dg) L.bimodule ())
    (fun s => GrassmannH.split (A := X.dg) (B := Y.dg) (T := L.bimodule) (L.mark s))

def unsplit (L : MarkedBimodule X Y.op) : MarkedBimodule (X.tensor Y) .unitCat :=
  ofBimodule (fun s => (X.mark s, Y.mark s)) (fun _ => ())
    (BigradedDG.Morita.Bimodule.unsplit (A := X.dg) (B := Y.dg) L.bimodule)
    (fun s => GrassmannH.unsplit (A := X.dg) (B := Y.dg) (P := L.bimodule) (L.mark s))

variable {L L' : MarkedBimodule (X.tensor Y) .unitCat} {M M' : MarkedBimodule X Y.op}

private lemma split_derivedIso
    (a : S → I) (b : S → J) (e : BigradedDG.Morita.DerivedEquivalence T U)
    (x : ∀ s, T.grassmannH (a s, b s) ()) (y : ∀ s, U.grassmannH (a s, b s) ())
    (h : ∀ s, e.grassmannMap (x s) = y s) :
    ofBimodule a b (T.split ()) (fun s => GrassmannH.split (x s)) ≈ₛ
      ofBimodule a b (U.split ()) (fun s => GrassmannH.split (y s)) :=
  ofBimodule_equiv a b (e.split ()) _ _ (fun s => (e.split_grassmannMap (x s)).trans (by rw [h]))

lemma DerivedIso.split (h : L ≈ₛ L') : L.split ≈ₛ L'.split :=
  split_derivedIso (A := X.dg) (B := Y.dg) X.mark Y.mark (T := L.bimodule) (U := L'.bimodule)
    h.derivedEquiv L.mark L'.mark h.derivedEquiv_mark

private lemma unsplit_derivedIso
    (a : S → I) (b : S → J) (e : BigradedDG.Morita.DerivedEquivalence P Q)
    (x : ∀ s, P.grassmannH (a s) (b s)) (y : ∀ s, Q.grassmannH (a s) (b s))
    (h : ∀ s, e.grassmannMap (x s) = y s) :
    ofBimodule (fun s => (a s, b s)) (fun _ => ()) P.unsplit (fun s => GrassmannH.unsplit (x s)) ≈ₛ
      ofBimodule _ _ Q.unsplit (fun s => GrassmannH.unsplit (y s)) :=
  ofBimodule_equiv _ _ e.unsplit _ _ (fun s => (e.unsplit_grassmannMap (x s)).trans (by rw [h]))

lemma DerivedIso.unsplit (h : M ≈ₛ M') : M.unsplit ≈ₛ M'.unsplit :=
  unsplit_derivedIso (A := X.dg) (B := Y.dg) X.mark Y.mark (P := M.bimodule) (Q := M'.bimodule)
    h.derivedEquiv M.mark M'.mark h.derivedEquiv_mark

private lemma unsplit_split_iso
    (a : S → I) (b : S → J)
    (x : ∀ s, T.grassmannH (a s, b s) ()) :
    ofBimodule (fun s => (a s, b s)) (fun _ => ()) T x ≈ₛ
      ofBimodule _ _ (T.split ()).unsplit (fun s => GrassmannH.unsplit
          (GrassmannH.split (x s))) := by
  have w : WeakEq T.unsplitSplitUnit := BigradedDG.Morita.BimoduleMap.quasiIso_id T
  refine ofBimodule_iso _ _ w.isoHo _ _ fun s => (DerivedHom.mapGrassmannH_ho ..).trans ?_
  exact GrassmannH.arrow_id (x s)

lemma split_unsplit (L : MarkedBimodule (X.tensor Y) .unitCat) :
    L.split.unsplit ≈ₛ L :=
  (unsplit_split_iso (A := X.dg) (B := Y.dg) X.mark Y.mark (T := L.bimodule) L.mark).symm

private lemma split_unsplit_iso
    (a : S → I) (b : S → J)
    (x : ∀ s, P.grassmannH (a s) (b s)) :
    ofBimodule a b P x ≈ₛ
      ofBimodule _ _ (P.unsplit.split ()) (fun s => GrassmannH.split
          (GrassmannH.unsplit (x s))) := by
  have w : WeakEq P.splitUnsplitUnit := BigradedDG.Morita.BimoduleMap.quasiIso_id P
  refine ofBimodule_iso _ _ w.isoHo _ _ fun s => (DerivedHom.mapGrassmannH_ho ..).trans ?_
  exact GrassmannH.arrow_id (x s)

lemma unsplit_split (M : MarkedBimodule X Y.op) :
    M.unsplit.split ≈ₛ M :=
  (split_unsplit_iso (A := X.dg) (B := Y.dg) X.mark Y.mark (P := M.bimodule) M.mark).symm

def cap (X : PointedDGCat S) : MarkedBimodule (X.op.tensor X) .unitCat :=
  (id X.op).unsplit

end DG.MarkedBimodule

abbrev DG.evaluationModule (A : BigradedDG.Morita.IndexedCategory I) : BigradedDG.Morita.LeftModule (A.op ⊠ A) :=
  A.op.diagonal.unsplit

namespace DG.GrassmannH
variable {k l : I}

abbrev cap (x : A.grassmannHom i k) : (evaluationModule A).grassmannH (i, k) () := x

lemma leftAct_cap (a : A.grassmannHom i' i) (b : A.grassmannHom k l) (x : A.grassmannHom i k) :
    homPair (opHom a) b ▷ₕ cap x = cap ((b ⋄ₕ x) ⋄ₕ a) := by
  refine (unsplit_lr (P := A.op.diagonal) (opHom a) b x).trans ?_
  change opHom a ⋄ₕ opHom x ⋄ₕ opHom b = opHom ((b ⋄ₕ x) ⋄ₕ a)
  rw [op_mul, op_mul]

end DG.GrassmannH

namespace DG.Grassmann
variable {k l : I}

abbrev cap (x : GrassmannHom A.toCategory i k) : BimoduleFiber (evaluationModule A) (i, k) () := x

abbrev opHom (x : GrassmannHom A.toCategory i i') : GrassmannHom A.op.toCategory i' i := x

abbrev homPair (a : GrassmannHom A.toCategory i i') (b : GrassmannHom B.toCategory j j') :
    GrassmannHom (A ⊠ B).toCategory (i, j) (i', j') := tensorHom a b

lemma opHom_mul (a : GrassmannHom A.toCategory i k) (b : GrassmannHom A.toCategory k l) :
    Grassmann.opHom a ⋄ₛ Grassmann.opHom b = Grassmann.opHom (b ⋄ₛ a) := (Grassmann.op_mul b a).symm

lemma leftAct_cap (a : GrassmannHom A.toCategory i' i) (b : GrassmannHom A.toCategory k l)
    (x : GrassmannHom A.toCategory i k) :
    Grassmann.leftAct (evaluationModule A) (Grassmann.homPair (Grassmann.opHom a) b)
      (Grassmann.cap x) = Grassmann.cap ((b ⋄ₛ x) ⋄ₛ a) := by
  refine (A.op.diagonal.leftAction_unsplit (Grassmann.opHom a) b x).trans ?_
  change Grassmann.opHom a ⋄ₛ Grassmann.opHom x ⋄ₛ Grassmann.opHom b = Grassmann.opHom
    ((b ⋄ₛ x) ⋄ₛ a)
  rw [opHom_mul, opHom_mul]

end DG.Grassmann

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory GrassmannH Function

variable {I J K : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {C : BigradedDG.Morita.IndexedCategory K}
    {i : I} {j : J} {k : K} {P : BigradedDG.Morita.Bimodule A B}

namespace GrassmannH

structure Corepresents (y : P.grassmannH i j) : Prop where
  pure : IsPure 0 y
  rep (a : I) : Bijective fun x : A.grassmannHom i a => x ▷ₕ y

lemma Corepresents.corep {y : P.grassmannH i j} (h : Corepresents y) :
    BigradedDG.Morita.Bimodule.RepresentsColumn (Grassmann.coeff ∅ y) := by
  refine ⟨h.pure.1, fun a => by
    have e := h.rep a
    rw [← h.pure.rest] at e
    simp_rw [leftAct, post_pure_right _ _ h.pure.1] at e
    exact (map_bij _).mp e⟩

lemma Corepresents.barPair {y : P.grassmannH i j} (h : Corepresents y)
    (M : BigradedDG.Morita.Bimodule C A) (k) :
    Bijective fun x : M.grassmannH k i => x ⋈ₕ y := by
  rw [← h.pure.rest]
  simp_rw [GrassmannH.barPair, post_pure_right _ _ h.pure.1]
  exact (map_bij _).mpr (h.corep.barPairing_bij M k)

open MonoidalCategory

lemma one_ground : one BigradedDG.Morita.scalarAlgebra () = unitVec :=
  (represents_one BigradedDG.Morita.scalarAlgebra ()).unique represents_unitVec

open BigradedDG

private lemma unitor {X Y : Cochain} (e : Y ≅ X) (f : GrassmannH X → GrassmannH Y)
    (h : ∀ x, arrow e.hom (f x) = x) :
    Bijective f := by
  have b : Bijective (arrow e.hom) :=
    ⟨LeftInverse.injective (arrow_hom_inv e), RightInverse.surjective (arrow_inv_hom e)⟩
  refine (b.of_comp_iff' f).mp ?_
  rw [show arrow e.hom ∘ f = id from funext h]
  exact bijective_id

lemma ground_pair_left (X : Cochain) :
    Bijective fun x : GrassmannH X => pair (one BigradedDG.Morita.scalarAlgebra ()) x := by
  erw [one_ground]
  exact unitor (λ_ X) _ arrow_leftUnitor

lemma ground_pair_right (X : Cochain) :
    Bijective fun x : GrassmannH X => pair x (one BigradedDG.Morita.scalarAlgebra ()) := by
  erw [one_ground]
  exact unitor (ρ_ X) _ arrow_rightUnitor

abbrev push (f : BigradedDG.Morita.DGFunctor A B) {i'} (x : A.grassmannHom i i') :
    B.grassmannHom (f.obj i) (f.obj i') :=
  via (S := A.toCategory) (T := B.toCategory) f x

lemma push_one (f : BigradedDG.Morita.DGFunctor A B) (i) :
    push f (one A i) = one B (f.obj i) :=
  via_ident (S := A.toCategory) (T := B.toCategory) f i

lemma push_id {i'} (x : A.grassmannHom i i') :
    push (A := A) (B := A) (.id _) x = x :=
  via_id (S := A.toCategory) x

lemma push_pair {L : Type} {D : BigradedDG.Morita.IndexedCategory L} (f : BigradedDG.Morita.DGFunctor A B)
    (g : BigradedDG.Morita.DGFunctor C D)
    {i' k'} (x : A.grassmannHom i i') (y : C.grassmannHom k k') :
    push (DerivedBimodule.tensorFunctor f g) (homPair x y) = homPair (push f x) (push g y) :=
  arrow_tensorHom (f.map i i') (g.map k k') x y

abbrev restrict (f : BigradedDG.Morita.DGFunctor C A) (x : P.grassmannH (f.obj k) j) :
    (P.resL f).grassmannH k j := x

lemma leftAct_restrict (f : BigradedDG.Morita.DGFunctor C A) {k'} (a : C.grassmannHom k k')
    (x : P.grassmannH (f.obj k) j) :
    a ▷ₕ restrict f x = restrict f (push f a ▷ₕ x) :=
  Represents.eq
    ((represents_rep a).bi (represents_rep x) ((P.resL f).pairLeft k k' j))
    (((represents_rep a).map (f.map k k')).bi (represents_rep x)
      (P.pairLeft (f.obj k) (f.obj k') j))
    (Grassmann.leftAct_restrict P f (.id _) (rep a) (rep x))

private abbrev rightRestriction (A : BigradedDG.Morita.IndexedCategory I) (i : I) :
    BigradedDG.Morita.DGFunctor (A.op ⊠ BigradedDG.Morita.scalarAlgebra) (A.op ⊠ A) :=
  DerivedBimodule.tensorFunctor (.id _) (A.scalar i)

private abbrev leftRestriction (A : BigradedDG.Morita.IndexedCategory I) (i : I) :
    BigradedDG.Morita.DGFunctor (BigradedDG.Morita.scalarAlgebra ⊠ A) (A.op ⊠ A) :=
  DerivedBimodule.tensorFunctor (A.op.scalar i) (.id _)

private abbrev rightUnit (A : BigradedDG.Morita.IndexedCategory I) (i : I) :
    ((evaluationModule A).resL (rightRestriction A i)).grassmannH (i, ()) () :=
  restrict _ (cap (one A i))

private abbrev leftUnit (A : BigradedDG.Morita.IndexedCategory I) (i : I) :
    ((evaluationModule A).resL (leftRestriction A i)).grassmannH ((), i) () :=
  restrict _ (cap (one A i))

private lemma rightUnit_pair {i'} (x : A.grassmannHom i' i) :
    homPair (opHom x) (one BigradedDG.Morita.scalarAlgebra ()) ▷ₕ rightUnit A i =
      restrict (P := evaluationModule A) (k := (i', ())) (rightRestriction A i) (cap x) := by
  unfold rightUnit rightRestriction
  erw [leftAct_restrict, push_pair, push_id, push_one]
  change homPair (opHom x) (one A i) ▷ₕ cap (one A i) = cap x
  rw [leftAct_cap, GrassmannH.one_mul, GrassmannH.one_mul]

private lemma leftUnit_pair {i'} (x : A.grassmannHom i i') :
    homPair (one BigradedDG.Morita.scalarAlgebra ()) x ▷ₕ leftUnit A i =
      restrict (P := evaluationModule A) (k := ((), i')) (leftRestriction A i) (cap x) := by
  unfold leftUnit leftRestriction
  erw [leftAct_restrict, push_pair, push_one, push_id x]
  change homPair (opHom (one A i)) x ▷ₕ cap (one A i) = cap x
  rw [leftAct_cap, GrassmannH.mul_one, GrassmannH.mul_one]

private lemma right_corepresents (A : BigradedDG.Morita.IndexedCategory I) (i : I) :
    Corepresents (rightUnit A i) := by
  refine ⟨one_pure (A := A) _, ?_⟩
  rintro ⟨i', _⟩
  have h :
      Bijective fun x : A.grassmannHom i' i => homPair (opHom x) (one BigradedDG.Morita.scalarAlgebra ()) :=
    ground_pair_right (A.homComplex i' i)
  refine (Bijective.of_comp_iff _ h).mp ?_
  rw [comp_def, funext rightUnit_pair]
  exact bijective_id

private lemma left_corepresents (A : BigradedDG.Morita.IndexedCategory I) (i : I) :
    Corepresents (leftUnit A i) := by
  refine ⟨one_pure (A := A) _, ?_⟩
  rintro ⟨_, i'⟩
  have h : Bijective fun x : A.grassmannHom i i' => homPair (one BigradedDG.Morita.scalarAlgebra ()) x :=
    ground_pair_left (A.homComplex i i')
  refine (Bijective.of_comp_iff _ h).mp ?_
  rw [comp_def, funext leftUnit_pair]
  exact bijective_id

end GrassmannH

variable {S : Type*} {W X Y Z : PointedDGCat Unit}

abbrev PointedDGCat.constMarks (X : PointedDGCat Unit) : PointedDGCat S := X.reindex fun _ => ()

namespace MarkedBimodule

abbrev constMarks (L : MarkedBimodule X Y) : MarkedBimodule (S := S) X.constMarks Y.constMarks :=
  L.reindex fun _ => ()

def EnumeratesFiber (X Y : PointedDGCat Unit) (L : MarkedBimodule (S := S) X.constMarks
      Y.constMarks) :
    Prop :=
  Bijective (β := L.bimodule.grassmannH (X.mark ()) (Y.mark ())) (fun s => L.mark s)

variable {L L' : MarkedBimodule (S := S) X.constMarks Y.constMarks}

lemma DerivedIso.enumeratesFiber (h : L ≈ₛ L') (f : EnumeratesFiber X Y L) :
    EnumeratesFiber X Y L' := by
  unfold EnumeratesFiber
  simp_rw [← h.iso_mark]
  exact (DerivedHom.mapGrassmannH_bij h.iso.hom _ _).comp f

lemma UniversalLeft.enumeratesFiber {A : MarkedBimodule W X} (g : A.UniversalLeft) :
    EnumeratesFiber W Y (A.constMarks ◆ₛ L) ↔ EnumeratesFiber X Y L :=
  (show Bijective (fun x => A.mark () ⋈ₕ x) from
    g () L.bimodule (Y.mark ())).of_comp_iff' _

def UniversalRight (A : MarkedBimodule Y Z) : Prop :=
  ∀ {I} {B : BigradedDG.Morita.IndexedCategory I} (M : BigradedDG.Morita.Bimodule B Y.dg) (i : I),
    Bijective fun x : M.grassmannH i (Y.mark ()) => x ⋈ₕ A.mark ()

lemma UniversalRight.enumeratesFiber {A : MarkedBimodule Y Z} (g : UniversalRight A) :
    EnumeratesFiber X Z (L ◆ₛ A.constMarks) ↔ EnumeratesFiber X Y L :=
  (g L.bimodule (X.mark ())).of_comp_iff' _

lemma DerivedIso.universalRight {A A' : MarkedBimodule Y Z} (h : A ≈ₛ A') (g : UniversalRight A) :
    UniversalRight A' := by
  intro I B M i
  simp_rw [← h.iso_mark, ← DerivedHom.mapGrassmannH_prepend]
  exact (DerivedHom.mapGrassmannH_bij (DerivedHom.prepend M h.iso.hom) ..).comp (g M i)

lemma EnumeratesFiber.tensor_right (f : EnumeratesFiber X Y L) :
    EnumeratesFiber (S := S) (X.tensor .unitCat) (Y.tensor .unitCat) (L ⊠ₛ id .unitCat) :=
  (ground_pair_right (L.bimodule.c ..)).comp f

lemma EnumeratesFiber.tensor_left (f : EnumeratesFiber X Y L) :
    EnumeratesFiber (S := S) (PointedDGCat.unitCat.tensor X) (PointedDGCat.unitCat.tensor Y)
      (id .unitCat ⊠ₛ L) :=
  (ground_pair_left (L.bimodule.c ..)).comp f

lemma enumeratesFiber_square {V : MarkedBimodule Z X} {U : MarkedBimodule W Y}
    {R : MarkedBimodule (S := S) Z.constMarks W.constMarks}
    (h : V.constMarks ◆ₛ L ≈ₛ R ◆ₛ U.constMarks)
    (v : V.UniversalLeft) (u : UniversalRight U)
    (r : EnumeratesFiber Z W R) :
    EnumeratesFiber X Y L :=
  v.enumeratesFiber.mp (h.symm.enumeratesFiber (u.enumeratesFiber.mpr r))

private def pick (X : PointedDGCat Unit) : PointedDGCat.unitCat ⟶ X :=
  PointedDGCat.strict (X.dg.scalar (X.mark ())) (fun _ => rfl)

private lemma id_pick (X Y : PointedDGCat Unit) :
    id X ⊠ₛ (pick Y).markedGraph ≈ₛ ((𝟙 X : X ⟶ X).tensor (pick Y)).markedGraph :=
  ((PointedDGCat.markedGraph_id X).symm.tensor (DerivedIso.refl _)).trans
    (PointedDGCat.markedGraph_tensor ..).symm

private lemma pick_id (X Y : PointedDGCat Unit) :
    (pick X).markedGraph ⊠ₛ id Y ≈ₛ ((pick X).tensor (𝟙 Y)).markedGraph :=
  ((DerivedIso.refl _).tensor (PointedDGCat.markedGraph_id Y).symm).trans
    (PointedDGCat.markedGraph_tensor ..).symm

private lemma strict_id (X : PointedDGCat Unit) :
    PointedDGCat.strict (X := X) (Y := X) (𝟙 _) (fun _ => rfl) = 𝟙 X :=
  PointedDGCat.Hom.ext (MarkedDG.strict_id _)

private lemma right_strict (X : PointedDGCat Unit) :
    PointedDGCat.strict (X := X.op.tensor .unitCat) (Y := X.op.tensor X)
        (rightRestriction X.dg (X.mark ())) (fun _ => rfl) =
      (𝟙 X.op : X.op ⟶ X.op).tensor (pick X) := by
  rw [← strict_id]
  exact PointedDGCat.strict_tensor ..

private lemma left_strict (X : PointedDGCat Unit) :
    PointedDGCat.strict (X := PointedDGCat.unitCat.tensor X) (Y := X.op.tensor X)
        (leftRestriction X.dg (X.mark ())) (fun _ => rfl) =
      (pick X.op).tensor (𝟙 X) := by
  rw [← strict_id]
  exact PointedDGCat.strict_tensor ..

private lemma of_column (U : MarkedBimodule X Y) (h : Corepresents (U.mark ())) :
    UniversalRight U :=
  fun M i => h.barPair M i

private lemma rightCap_universal (X : PointedDGCat Unit) :
    UniversalRight (id X.op ⊠ₛ (pick X).markedGraph ◆ₛ MarkedBimodule.cap X) := by
  refine ((id_pick ..).symm.comp_right _).universalRight ?_
  rw [← right_strict]
  refine (resL_eq ..).universalRight (of_column _ ?_)
  exact right_corepresents X.dg _

private lemma leftCap_universal (X : PointedDGCat Unit) :
    UniversalRight ((pick X.op).markedGraph ⊠ₛ id X ◆ₛ MarkedBimodule.cap X) := by
  refine ((pick_id ..).symm.comp_right _).universalRight ?_
  rw [← left_strict]
  refine (resL_eq ..).universalRight (of_column _ ?_)
  exact left_corepresents X.dg _

section
variable {A B C D V : PointedDGCat S}

lemma commute (U : MarkedBimodule A B) (R : MarkedBimodule C D) :
    id A ⊠ₛ R ◆ₛ U ⊠ₛ id D ≈ₛ U ⊠ₛ id C ◆ₛ id B ⊠ₛ R :=
  (shuffle_to (id_comp U) (comp_id R)).trans
    (shuffle_to (comp_id U) (id_comp R)).symm

lemma commute_more (U : MarkedBimodule A B) (R : MarkedBimodule C D)
    (T : MarkedBimodule (B.tensor D) V) :
    id A ⊠ₛ R ◆ₛ U ⊠ₛ id D ◆ₛ T ≈ₛ U ⊠ₛ id C ◆ₛ id B ⊠ₛ R ◆ₛ T :=
  (assoc ..).symm.trans (((commute U R).comp_right T).trans (assoc ..))

end

private lemma constMarks_tensor (L : MarkedBimodule X Y) (M : MarkedBimodule W Z) :
    (L ⊠ₛ M).constMarks (S := S) = L.constMarks ⊠ₛ M.constMarks := rfl

private lemma constMarks_comp (L : MarkedBimodule X Y) (M : MarkedBimodule Y Z) :
    (L ◆ₛ M).constMarks (S := S) = L.constMarks ◆ₛ M.constMarks := reindex_comp ..

private lemma constMarks_id (X : PointedDGCat Unit) :
    (id X).constMarks (S := S) = id X.constMarks := rfl

private lemma constMarks_cap (X : PointedDGCat Unit) :
    (MarkedBimodule.cap X).constMarks (S := S) = MarkedBimodule.cap X.constMarks := rfl

lemma EnumeratesFiber.contraction_left {L : MarkedBimodule (S := S) X.constMarks Y.op.constMarks} (f : EnumeratesFiber X Y.op L) :
    EnumeratesFiber (S := S) (X.tensor Y) .unitCat (L ⊠ₛ id Y.constMarks ◆ₛ MarkedBimodule.cap
        Y.constMarks) := by
  have v := (id_pick X Y).symm.universalLeft (PointedDGCat.Hom.universalLeft _)
  refine enumeratesFiber_square ?_ v (rightCap_universal Y) f.tensor_right
  simp only [constMarks_comp, constMarks_tensor, constMarks_id, constMarks_cap]
  exact commute_more L _ _

lemma EnumeratesFiber.contraction_right (f : EnumeratesFiber X Y L) :
    EnumeratesFiber (S := S) (Y.op.tensor X) .unitCat (id Y.op.constMarks ⊠ₛ L ◆ₛ MarkedBimodule.cap
        Y.constMarks) := by
  have v := (pick_id Y.op X).symm.universalLeft (PointedDGCat.Hom.universalLeft _)
  refine enumeratesFiber_square ?_ v (leftCap_universal Y) f.tensor_left
  simp only [constMarks_comp, constMarks_tensor, constMarks_id, constMarks_cap]
  exact (commute_more _ L _).symm

end MarkedBimodule

abbrev GrassmannH.diagUnit (A : BigradedDG.Morita.IndexedCategory I) (i) :
    A.diagonal.grassmannH i i := one A i

open MarkedBimodule

private abbrev pointedAt (A : BigradedDG.Morita.IndexedCategory I) (i : I) : PointedDGCat Unit :=
  ⟨A.toCategory, fun _ => i⟩

private abbrev universalMarking (P : BigradedDG.Morita.Bimodule A B) (i j) :
    MarkedBimodule (S := P.grassmannH i j) (pointedAt A i).constMarks (pointedAt B j).constMarks :=
  ofBimodule (fun _ => i) (fun _ => j) P (fun x => x)

private lemma universalMarking_bijective (P : BigradedDG.Morita.Bimodule A B) (i j) :
    EnumeratesFiber (pointedAt A i) (pointedAt B j) (universalMarking P i j) :=
  bijective_id

lemma MarkedBimodule.ofBimodule_comp (a : S → I) (b : S → J) (c : S → K)
    (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C) (x : ∀ s,
        P.grassmannH (a s) (b s)) (y : ∀ s, Q.grassmannH (b s) (c s)) :
    ofBimodule a b P x ◆ₛ ofBimodule b c Q y =
      ofBimodule a c (P ⊚ Q) (fun s => x s ⋈ₕ y s) := rfl

private lemma marking_bijective_iff (P : BigradedDG.Morita.Bimodule A B) (i j)
    (x : S → P.grassmannH i j) :
    EnumeratesFiber (pointedAt A i) (pointedAt B j) (ofBimodule (fun _ => i) (fun _ => j) P x) =
      Bijective x := rfl

lemma MarkedBimodule.ofBimodule_tensor {L : Type} {D : BigradedDG.Morita.IndexedCategory L}
    (a : S → I) (b : S → J) (c : S → K) (d : S → L)
    (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule C D)
    (x : ∀ s, P.grassmannH (a s) (b s)) (y : ∀ s, Q.grassmannH (c s) (d s)) :
    ofBimodule a b P x ⊠ₛ ofBimodule c d Q y =
      ofBimodule (fun s => (a s, c s)) (fun s => (b s, d s)) (P.tensor Q)
        (fun s => bimodulePair (x s) (y s)) := rfl

lemma MarkedBimodule.ofBimodule_id (A : BigradedDG.Morita.IndexedCategory I) (a : S → I) :
    MarkedBimodule.id ⟨A.toCategory, a⟩ = ofBimodule a a A.diagonal (fun s => diagUnit A (a s)) :=
      rfl

lemma MarkedBimodule.ofBimodule_cap (A : BigradedDG.Morita.IndexedCategory I) (a : S → I) :
    MarkedBimodule.cap ⟨A.toCategory, a⟩ = ofBimodule (fun s => (a s, a s)) (fun _ => ())
      (evaluationModule A) (fun s => GrassmannH.cap (one A (a s))) := rfl

lemma contractLeft_bijective (P : BigradedDG.Morita.Bimodule A B.op) (i : I) (j : J) :
    Bijective fun x : P.grassmannH i j =>
      bimodulePair x (diagUnit B j) ⋈ₕ GrassmannH.cap (one B j) := by
  have h := EnumeratesFiber.contraction_left (Y := pointedAt B j) (universalMarking_bijective P i j)
  unfold universalMarking at h
  erw [ofBimodule_id B (fun _ : P.grassmannH i j => j), MarkedBimodule.ofBimodule_cap B
      (fun _ : P.grassmannH i j => j),
    ofBimodule_tensor, ofBimodule_comp, marking_bijective_iff] at h
  exact h

lemma contractRight_bijective (P : BigradedDG.Morita.Bimodule A B) (i : I) (j : J) :
    Bijective fun x : P.grassmannH i j =>
      bimodulePair (diagUnit B.op j) x ⋈ₕ GrassmannH.cap (one B j) := by
  have h := EnumeratesFiber.contraction_right (universalMarking_bijective P i j)
  unfold universalMarking at h
  erw [ofBimodule_id B.op (fun _ : P.grassmannH i j => j), MarkedBimodule.ofBimodule_cap B
      (fun _ : P.grassmannH i j => j),
    ofBimodule_tensor, ofBimodule_comp, marking_bijective_iff] at h
  exact h

end

end OAI.CategoryTheory.DG
