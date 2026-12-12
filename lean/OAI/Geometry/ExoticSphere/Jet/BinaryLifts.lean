import OAI.CategoryTheory.DG.IsoPath
import OAI.Geometry.ExoticSphere.Jet.MarkedRecovery
import OAI.Geometry.ExoticSphere.JetRealization.PhasedAction
import OAI.RepresentationTheory.CurrentAlgebra.Characterization

/-!
An entrywise calculation for the Chevalley–Eilenberg matrix gives a lift across a binary cut.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open MonoidalCategory OAI.CategoryTheory.DG

attribute [local instance] DGCat.relativeDK

open OAI.RepresentationTheory.Graded Skein.EnhancedSewing AnnularWords
  OAI.CategoryTheory.GroupoidCoefficients OAI.RepresentationTheory.Algebraic

variable {J : Type} [SmallCategory J] [HasProjections J]
local notation "Pal" => JetRealization.diskMatrixLabels J
local notation "Loc" => SlotSystem.slots J

variable (P : JetRealization.DiskOperations J)

section

lemma markedComparison_column {a b : J} {f : a ⟶ b}
    {s : (Pal).Label a} {t : (Pal).Label b}
    (r : LabelledWord.Subword s ((Loc).loc f) t) (i : (Pal).idx s) :
    (Pal).transportIndex (r.tag_eq (Loc)) ((Pal).col f i) = r.col i := by
  apply (Pal).index_injective
  rw [MatrixLabels.index_cast, r.col_eq (Loc), MatrixLabels.index_cast]

variable (x y : JetRealization.PhasedWord)

lemma column_product (i : (Pal).idx (P.double x y)) :
    (Pal).transportIndex (P.stack_key x y) ((Pal).col P.m i) = i :=
  have := P.slot
  have e : ∀ i, (Loc).loc P.m i = some P.slot.default :=
    fun i => ((Loc).loc_active P.stack i).trans
      (congrArg some (Subsingleton.elim (α := Slot P.one) _ _))
  markedComparison_column (LabelledWord.Subword.total (P.double x y) _ (fun _ => P.slot.default) e)
    i

lemma tag_p : (Pal).tag P.p (P.double x y) = P.single x :=
  (LabelledWord.assembleL ..).tag_eq _

lemma column_p (i : x.cols) (j : y.cols) :
    (Pal).transportIndex (tag_p P x y) ((Pal).col P.p (appendEquiv x y (i, j))) = i :=
  (markedComparison_column (LabelledWord.assembleL ..) _).trans (LabelledWord.assembleL_col
      (Loc) P.cut (P.single x) (P.single y) i j)

lemma tag_q : (Pal).tag P.q (P.double x y) = P.single y :=
  (LabelledWord.assembleR ..).tag_eq _

lemma column_q (i : x.cols) (j : y.cols) :
    (Pal).transportIndex (tag_q P x y) ((Pal).col P.q (appendEquiv x y (i, j))) = j :=
  (markedComparison_column (LabelledWord.assembleR ..) _).trans (LabelledWord.assembleR_col
      (Loc) P.cut (P.single x) (P.single y) i j)

lemma tag_pair : ((Pal).tag P.p (P.double x y), (Pal).tag P.q (P.double x y)) =
    (P.single x, P.single y) :=
  Prod.ext (tag_p ..) (tag_q ..)

end

variable {D : CommutativeCoefficients J} (r : D.Action (SlotSystem.slots J)
    (wordCoordinates .lifted))

local notation "X" => r.matrixDiagram Pal

abbrev matrixEntry {z : J} {s t : (Pal).Label z} (w : ((X).obj z).homComplex s t) :
    Matrix ((Pal).idx t) ((Pal).idx s) (D.A z) :=
  r.tensorCoefficients.val (Pal) (s := s) (t := t) w

local notation "ent" => matrixEntry r

section

variable {s t : (JetRealization.diskMatrixLabels J).Label P.two}

lemma entry_product {a b} (hs : (Pal).tag P.m s = a) (ht : (Pal).tag P.m t = b)
    (w : ((X).obj P.two).homComplex s t) (i : (Pal).idx s) (j : (Pal).idx t) :
    ent (chainMap (DGCat.on ((X).map P.stack) (a := s) (b := t) hs ht) w)
        ((Pal).transportIndex ht ((Pal).col P.m j)) ((Pal).transportIndex hs ((Pal).col P.m i)) =
      D.map P.stack (ent w j i) := by
  cases hs; cases ht
  exact r.tensorCoefficients.map_entry (Pal) P.stack (s := s) (t := t) w i j

lemma entry_split {a b c d}
    (ha : (Pal).tag P.p s = a) (hb : (Pal).tag P.p t = b)
    (hc : (Pal).tag P.q s = c) (hd : (Pal).tag P.q t = d)
    (w : ((X).obj P.two).homComplex s t)
    (u : ((X).obj P.one).homComplex a b) (v : ((X).obj P.one).homComplex c d)
    (h : chainMap (DGCat.on ((X).split P.cut) (a := s) (b := t) (x := (a, c)) (y := (b, d))
        (Prod.ext ha hc) (Prod.ext hb hd)) w =
      (product (((X).obj P.one).homComplex a b) (((X).obj P.one).homComplex c d)).e u v)
    (i : (Pal).idx s) (j : (Pal).idx t) :
    ent w j i =
      D.inj P.cut.fst (ent u ((Pal).transportIndex hb ((Pal).col P.p j))
          ((Pal).transportIndex ha ((Pal).col P.p i))) *
      D.inj P.cut.snd (ent v ((Pal).transportIndex hd ((Pal).col P.q j))
          ((Pal).transportIndex hc ((Pal).col P.q i))) := by
  cases ha; cases hb; cases hc; cases hd
  have g : chainMap (r.tensorCoefficients.matrixSplit (Pal) ((Pal).col P.p i) ((Pal).col P.p j) ⊗ₘ
        r.tensorCoefficients.matrixSplit (Pal) ((Pal).col P.q i) ((Pal).col P.q j))
      (chainMap (DGCat.on ((X).split P.cut) rfl rfl) w) = D.splitIso P.cut (ent w j i) :=
    r.tensorCoefficients.split_entry (Pal) P.cut (s := s) (t := t) w i j
  erw [h] at g
  exact ((D.splitIso P.cut).symm_apply_apply _).symm.trans
    (congrArg (D.splitIso P.cut).symm g.symm)

end

abbrev UnaryHom (x y : JetRealization.PhasedWord) :=
  ((X).obj P.one).homComplex (P.single x) (P.single y)

def Fold (D : CommutativeCoefficients J) : Prop :=
  ∀ {p : P.two ⟶ P.one} (hp : Projects p) (x), D.map P.stack (D.inj hp x) = x

lemma entry_double (fd : Fold P D)
    {x y x' y' : JetRealization.PhasedWord}
    (w : ((X).obj P.two).homComplex (P.double x y) (P.double x' y'))
    (u : UnaryHom P r x x') (v : UnaryHom P r y y')
    (h : chainMap (DGCat.on ((X).split P.cut) (a := P.double x y) (b := P.double x' y')
        (tag_pair P x y) (tag_pair P x' y')) w =
      (product (UnaryHom P r x x') (UnaryHom P r y y')).e u v)
    (i : x.cols × y.cols) (j : x'.cols × y'.cols) :
    ent (chainMap (DGCat.on ((X).map P.stack) (a := P.double x y) (b := P.double x' y')
        (P.stack_key x y) (P.stack_key x' y')) w)
        (appendEquiv x' y' j) (appendEquiv x y i) =
      ent u j.1 i.1 * ent v j.2 i.2 := by
  obtain ⟨i, l⟩ := i
  obtain ⟨j, k⟩ := j
  have e := entry_product P r (P.stack_key x y) (P.stack_key x' y') w
    (appendEquiv x y (i, l)) (appendEquiv x' y' (j, k))
  rw [column_product, column_product,
    entry_split P r (tag_p ..) (tag_p ..) (tag_q ..) (tag_q ..) w u v h,
    column_p, column_p, column_q, column_q, map_mul, fd, fd] at e
  exact e

private theorem tensor_ext (A B : Cochain) {C : Cochain} {f g : A ⊗ B ⟶ C}
    (h : ∀ x y, chainMap f ((product A B).e x y) = chainMap g ((product A B).e x y)) : f = g := by
  refine CochainMap.eq_of_apply_eq ?_
  intro x
  induction x using Tensor.ind with
  | ha _ _ h k => rw [CochainMap.map_add,CochainMap.map_add,h,k]
  | hp => exact h ..

lemma binaryLift (fd : Fold P D) {A : DGCat} (w : A.Obj → JetRealization.PhasedWord)
    (f : A ⟶ (X).obj P.one) (hf : ∀ x, f.obj x = P.single (w x))
    (g : A ⊗ A ⟶ (X).obj P.one)
    (hg : ∀ x y, g.obj (x, y) = P.single ((w x).append (w y)))
    (mul : ∀ x y x' y' u v i j,
      ent (chainMap (DGCat.on g (hg x y) (hg x' y'))
        ((product (A.homComplex x x') (A.homComplex y y')).e u v))
          (appendEquiv (w x') (w y') j) (appendEquiv (w x) (w y) i) =
        ent (chainMap (DGCat.on f (hf x) (hf x')) u) j.1 i.1 *
        ent (chainMap (DGCat.on f (hf y) (hf y')) v) j.2 i.2) :
    ∃ l : A ⊗ A ⟶ (X).obj P.two, (∀ x y, l.obj (x, y) = P.double (w x) (w y)) ∧
      l ≫ (X).split P.cut = f ⊗ₘ f ∧ l ≫ (X).map P.stack = g := by
  obtain ⟨l, e, c⟩ := Truncation.IsoPath.lower (r.split_full (Pal) P.cut) (f ⊗ₘ f)
    (fun z => P.double (w z.1) (w z.2))
    (fun (x, y) => (tag_pair ..).trans (congrArg₂ Prod.mk (hf x).symm (hf y).symm))
  have e' (x y) : l.obj (x, y) = P.double (w x) (w y) := congrFun e _
  refine ⟨l, e', c, DGCat.hom_ext' (x := fun a => P.single ((w a.1).append (w a.2))) (fun (x, y) =>
    (congrArg ((X).map P.stack).obj (e' x y)).trans (P.stack_key ..)) (fun (x, y) => hg x y) ?_⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩
  rw [← DGCat.on_comp l ((X).map P.stack) (e' x y) (e' x' y') (P.stack_key ..) (P.stack_key ..)]
  refine tensor_ext (A.homComplex x x') (A.homComplex y y') ?_
  intro u v
  have eq := DGCat.on_comp l ((X).split P.cut) (e' x y) (e' x' y')
    (tag_pair ..) (tag_pair ..)
  have hr (a b) : (f ⊗ₘ f).obj (a, b) = (P.single (w a), P.single (w b)) :=
    Prod.ext (hf _) (hf _)
  rw [DGCat.on_congr c _ _ (hr x y) (hr x' y'),
      DGCat.on_tensor f f (hf x) (hf x') (hf y) (hf y')] at eq
  apply Subtype.ext; apply Matrix.ext
  intro j i
  obtain ⟨i, rfl⟩ := (appendEquiv (w x) (w y)).surjective i
  obtain ⟨j, rfl⟩ := (appendEquiv (w x') (w y')).surjective j
  refine Eq.trans ?_ (mul x y x' y' u v i j).symm
  exact entry_double P r fd
    (chainMap (DGCat.on l (e' x y) (e' x' y')) ((product (A.homComplex x x') (A.homComplex y y')).e u v))
    (chainMap (DGCat.on f (hf x) (hf x')) u) (chainMap (DGCat.on f (hf y) (hf y')) v)
    (congrArg (fun a => chainMap a ((product (A.homComplex x x') (A.homComplex y y')).e u v)) eq) i j

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open MonoidalCategory OAI.CategoryTheory.DG

attribute [local instance] DGCat.relativeDK

open OAI.RepresentationTheory.Graded Skein.EnhancedSewing AnnularWords
  OAI.CategoryTheory.GroupoidCoefficients OAI.RepresentationTheory.Algebraic

variable {J : Type} [SmallCategory J] [HasProjections J]
local notation "Pal" => JetRealization.diskMatrixLabels J
local notation "Loc" => SlotSystem.slots J

open OAI.CategoryTheory.DG.MarkedDG OAI.RepresentationTheory.Algebraic.GL2
attribute [local irreducible] Cochain.coh

section

open OAI.CategoryTheory.DG.Truncation.ZeroCohomology

lemma unit_code {C : DGCat} (p : Truncation.SupportCone.zeroCone.Supported C) :
    (strict (inclusion (lexNonnegative_of_concentrated p))).monoidMap.comp (arrowMonoidMap C) =
      .id _ := by
  apply ArrowMonoid.hom_ext
  intro i j x
  change (strict _).monoidMap (arrowMonoidMap C (arrow C x)) = arrow C x
  rw [arrowMonoidMap_arrow, strict_arrow, inclusion_onClasses]
  obtain ⟨w, k, rfl⟩ := (C.homComplex i j).surj x
  exact (C.homComplex i j).cl_G k (p.zeroCone w)

lemma mappedCodes_retract {X : SplitDiagram J DGCat} (g : ScalarComparison X) {z : J}
    (f : X.obj z ⟶ (Pal).scalarCategory z) (r : g.scalarInclusion.app z ≫ f = 𝟙 _) :
    g.mappedCodes z = (strict f).monoidMap := by
  have p := (Pal).concentrated z
  have i : g.component z ≫ g.scalarInclusion.app z = inclusion (g.dry z) :=
    congrArg (fun a => a.app z) g.spec
  have w :
      g.component z = Truncation.zeroCohomology.map f ≫ inclusion
        (lexNonnegative_of_concentrated p) := by
    rw [← inclusion_natural f (g.dry z) (lexNonnegative_of_concentrated p), ← i, assoc, r, comp_id]
  rw [DiskComparison.mappedCodes, w, strict_comp]
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.comp_apply, comp_monoidMap,
    ← MonoidHom.comp_apply (strict (Truncation.zeroCohomology.map f)).monoidMap _ x, ← code_map]
  exact DFunLike.congr_fun (unit_code p) _

end

variable (P : JetRealization.DiskOperations J)
variable {N : Type} [Group N] {R : DilationGroup N}
    (K : ReductiveAction R (GL2.coord True)) (t : DilationCharacter J)

section

variable (R)

abbrev slotMap (R : DilationGroup N) (z : J) (i : Slot z) :
    DilationHom ((Loc).dilationGroup R z) R :=
  SlotSystem.vertexDilationHom R (some i)

lemma well_bij {z : J} (U : Unique (Slot z)) :
    Bijective ((slotMap R z U.default).forms True) := by
  let f := slotMap R z U.default
  let g : DilationHom R ((Loc).dilationGroup R z) :=
    ⟨_, .pi fun _ => .id _⟩
  have l : f.comp g = .id _ := DilationHom.ext fun _ => rfl
  have r : g.comp f = .id _ :=
    DilationHom.ext fun n => funext fun i => congrArg n (U.uniq i).symm
  exact ⟨Function.LeftInverse.injective (g := g.forms True) fun v =>
      (g.forms_comp _ f v).symm.trans (by rw [l, DilationHom.forms_id]),
    fun v => ⟨_,(f.forms_comp _ g v).symm.trans (by rw [r,DilationHom.forms_id])⟩⟩

lemma fold_ceModel (h : t.val P.m = 1) : Fold P ((Loc).formsCommutativeCoefficients R t) := by
  intro p hp x
  have e : ((Loc).restrictSlots R hp).comp ((Loc).transition R t P.m) = .id _ := by
    refine DilationHom.ext fun n => funext fun i => ?_
    change ((Loc).transition R t P.m).groupHom n ((Loc).sourceSlot hp i) = n i
    rw [SlotSystem.transition_some _ _ _ ((Loc).loc_active P.stack _), h, R.dilate_one]
    have := P.slot
    exact congrArg n (Subsingleton.elim (α := Slot P.one) ..)
  exact (((Loc).transition ..).forms_comp _ ((Loc).restrictSlots R hp) x).symm.trans
    (by rw [e, DilationHom.forms_id])

lemma aug_well (z : J) (i : Slot z) (u : R.Form True) :
    ((Loc).dilationGroup R z).aug True ((slotMap R z i).forms True u) = R.aug True u :=
  have e : (((Loc).dilationGroup R z).aug True).comp ((slotMap R z i).forms True)
      = R.aug True :=
    (R.tau_gen True).ext
      (fun
        _ => by rw [AlgHom.comp_apply, DilationHom.tau, DilationGroup.aug_tau, DilationGroup.aug_tau])
  DFunLike.congr_fun e u

end

namespace CanonicalDiagram

abbrev ev : (Slot P.one → G) →* G :=
  Pi.evalMonoidHom _ P.slot.default

def align (x : JetRealization.PhasedWord) :
    IdentifiesRep (CanonicalDiagram.ev P) (wordRep x) ((Pal).matrixModule (P.single x)) where
  idx := Equiv.refl _
  m g i j := congrArg (fun a => a i j) (LabelledWord.gaugeMatrix_point x P.slot.default g)

abbrev unarySlotMap (R : DilationGroup N) := slotMap R P.one P.slot.default

abbrev unary := (filteredComparison (JetRealization.phasedAction K) t).markedDiagram P

abbrev coefficientModel :=
  (Loc).formsCommutativeCoefficientsAction (JetRealization.phasedAction K) t

theorem equivariant_slotMap :
    IntertwinesAlong (CanonicalDiagram.ev P) (K.forms True) ((coefficientModel K t).act P.one)
      ((unarySlotMap P R).forms True).toLinearMap :=
  have j :
      ((Loc).reductiveAction (JetRealization.phasedAction K) P.one).Maps K
        (unarySlotMap P R).groupHom (CanonicalDiagram.ev P) :=
    ReductiveAction.Maps.comp (JetRealization.phasedAction_of K)
      (.eval (fun _ => JetRealization.phasedAction K) P.slot.default)
  fun g x =>
    j.formMap (p := True) (q := True) (fun h => h) g x

abbrev canonicalCategory := (K.wordCategory True).toCategory

local notation "Y" => (unary P K t)
local notation "X" => MarkedDiagram.X (unary P K t)
local notation "ent" => matrixEntry (coefficientModel K t)

def read : canonicalCategory K ⟶ (X).obj P.one :=
  (K.equivariantDGA True).mapHomCategory ((coefficientModel K t).equivariantDGA P.one)
    (L' := (Pal).matrixModules _) P.single (align P)
    ((unarySlotMap P R).dforms True) (equivariant_slotMap P K t)

lemma full : FullyFaithfulOnChains (read P K t) :=
  fun x y => (align P x).map_bijective (align P y) (equivariant_slotMap P K t)
    (fun g => ⟨fun _ => g, rfl⟩) (well_bij R P.slot)

abbrev matrix (x y : JetRealization.PhasedWord) (u : (canonicalCategory K).homComplex x y) :
    Matrix y.cols x.cols (R.Form True) :=
  (show (wordRep x).hom (wordRep y) (K.forms True) from u).val

lemma entry {x y : JetRealization.PhasedWord} (u : (canonicalCategory K).homComplex x y)
    (i : x.cols) (j : y.cols) :
    ent (chainMap ((read P K t).map x y) u) j i =
      (unarySlotMap P R).forms True (matrix K x y u j i) := rfl

abbrev product : canonicalCategory K ⊗ canonicalCategory K ⟶ canonicalCategory K := K.wordProduct

lemma product_entry (x y x' y' : JetRealization.PhasedWord)
    (u : (canonicalCategory K).homComplex x x') (v : (canonicalCategory K).homComplex y y') (i j) :
    matrix K (x.append y) (x'.append y')
      (chainMap ((CanonicalDiagram.product K).map (x, y) (x', y'))
        ((CategoryTheory.BigradedDG.product ((canonicalCategory K).homComplex x x') ((canonicalCategory K).homComplex y y')).e u v))
          (appendEquiv x' y' j) (appendEquiv x y i) =
      matrix K x x' u j.1 i.1 * matrix K y y' v j.2 i.2 :=
  (K.equivariantDGA True).meet_entry (R.form_super _ trivial)
    (L := wordRep) (M := wordRep) (N := wordRep)
    (fun q => q.1.append q.2) (fun q => wordRepAppend q.1 q.2)
    (p := (x, y)) (q := (x', y')) u v j i

lemma binary (h : t.val P.m = 1) :
    ∃ l : (canonicalCategory K) ⊗ (canonicalCategory K) ⟶ (X).obj P.two,
      (∀ x y, l.obj (x, y) = P.double x y) ∧
      l ≫ (X).split P.cut = (read P K t ⊗ₘ read P K t) ∧
      l ≫ (X).map P.stack = CanonicalDiagram.product K ≫ read P K t :=
  binaryLift P (coefficientModel K t) (fold_ceModel P R t h)
    id (read P K t) (fun _ => rfl)
    (CanonicalDiagram.product K ≫ read P K t) (fun _ _ => rfl)
    (fun x y x' y' u v i j =>
      (entry P K t (chainMap ((CanonicalDiagram.product K).map (x, y) (x', y'))
          ((CategoryTheory.BigradedDG.product ((canonicalCategory K).homComplex x x') ((canonicalCategory K).homComplex y y')).e u v)) (appendEquiv x y i) (appendEquiv x' y' j)).trans
        (by rw [product_entry,map_mul]; rfl))

abbrev unaryModel := (Loc).reductiveAction (JetRealization.phasedAction K) P.one

def projectionBack : (X).obj P.one ⟶ (Pal).scalarCategory P.one :=
  ((unaryModel P K).equivariantDGA True).coeff (EquivariantDGA.trivial _ scalarDG)
    ((Pal).matrixModules _) ((unaryModel P K).gradedAugmentation True).dmap
      ((unaryModel P K).gradedAugmentation True).maps

lemma projection_entry {s t' : (Pal).Label P.one} (u : ((X).obj P.one).homComplex s t') (j i) :
    (Pal).matrix (chainMap ((projectionBack P K t).map s t') u) j i =
      ((Loc).dilationGroup R P.one).aug True (ent u j i) := rfl

lemma projection_scalarInclusion :
    (filteredComparison (JetRealization.phasedAction K) t).scalarInclusion.app P.one ≫
      projectionBack P K t = 𝟙 _ := by
  refine DGCat.hom_ext (fun _ => rfl) fun s t' => CochainMap.eq_of_apply_eq fun u =>
    (Pal).matrix_inj (Matrix.ext fun j i => ?_)
  let f := (filteredComparison (JetRealization.phasedAction K) t).scalarInclusion.app P.one
  have h : ent (chainMap (f.map s t') u) j i =
      algebraMap ℂ _ ((Pal).matrix u j i) :=
    (Pal).includeScalars_entry (coefficientModel K t).tensorCoefficients u i j
  exact (projection_entry P K t (chainMap (f.map s t') u) j i).trans
    (by rw [h]; exact (((Loc).dilationGroup R P.one).aug True).commutes _)

def bind : K.jetModel.dg.indexed ⟶ (Y).unary :=
  strict (read P K t)

lemma evaluates {x y : JetRealization.PhasedWord} (u : Morita.Cohomology
      ((canonicalCategory K).homComplex x y)) :
    RepresentsMatrix (P.single x) (P.single y)
      ((Y).data.mappedCodes P.one ((bind P K t).monoidMap (ArrowMonoid.tag u)))
        (K.forgetCoefficients True u) := by
  have b : (Y).data.mappedCodes P.one = (strict (projectionBack P K t)).monoidMap :=
    mappedCodes_retract _ _ (projection_scalarInclusion P K t)
  obtain ⟨u, k, rfl⟩ := ((canonicalCategory K).homComplex x y).surj u
  rw [b, bind]
  rw [← comp_monoidMap, ← strict_comp]
  refine ⟨chainMap ((projectionBack P K t).map (P.single x) (P.single y))
    (chainMap ((read P K t).map x y) u), ?_, ?_⟩
  · exact (Truncation.ZeroCohomology.strict_arrow (read P K t ≫ projectionBack P K t)
        (((canonicalCategory K).homComplex x y).cl u k)).symm
  · rw [ReductiveAction.forgetCoefficients_val]
    have h := (wordRep x).applyAugmentation_classOf (wordRep y) (K.gradedAugmentation True) u k
    refine Eq.trans ?_ (congrArg Subtype.val h.symm)
    apply Matrix.ext
    intro j i
    erw [projection_entry, entry]
    exact aug_well R P.one P.slot.default (matrix K x y u j i)

lemma ff : QuasiFullyFaithful (bind P K t) :=
  (((dk_strict (read P K t)).mpr ⟨(full P K t).ff, ess_obj (fun i =>
    have := P.slot
    ⟨i.w, LabelledWord.point_w ..⟩)⟩)).qff

lemma realization (h : t.val P.m = 1) : Realization (Y) K.jetModel (bind P K t) where
  single x := rfl
  evaluates u := evaluates P K t u
  gap x y := Morita.ConeBound.of_bij (ff P K t _ _)
  pair := by
    obtain ⟨l, o, e, s⟩ := CanonicalDiagram.binary P K t h
    refine ⟨strict l, o, ?_, ?_⟩
    · exact (strict_comp l ((X).split P.cut)).symm.trans
        ((congrArg strict e).trans (strict_tensor ..))
    · have a : strict l ≫ (Y).stackMap = canonicalProduct K.jetModel ≫ bind P K t :=
        (strict_comp l ((X).map P.stack)).symm.trans
          ((congrArg strict s).trans (strict_comp ..))
      rw [a]
      exact ⟨_, Comparison.refl _, fun _ => map_one _⟩

end CanonicalDiagram
end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

/-! Tracks onto canonical panels at the loop model law. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open MonoidalCategory OAI.CategoryTheory.DG

attribute [local instance] DGCat.relativeDK

open OAI.RepresentationTheory.Graded Skein.EnhancedSewing AnnularWords
  OAI.CategoryTheory.GroupoidCoefficients OAI.RepresentationTheory.Algebraic

variable {J : Type} [SmallCategory J] [HasProjections J]
local notation "Pal" => JetRealization.diskMatrixLabels J
local notation "Loc" => SlotSystem.slots J

namespace LoopCompatibility

variable {M N : Type} [Group M] [Group N]
variable {R : DilationGroup M} {S : DilationGroup N} (P : JetRealization.DiskOperations J)
    {K : ReductiveAction R (wordCoordinates .lifted)} {L : ReductiveAction S
        (wordCoordinates .lifted)}

lemma bijective_forms (r : DilationHom S R) (b : Bijective (r.forms True))
    (x : J) (s : Unique (Slot x)) :
    Bijective ((SystemMap.viaLoc (Loc).id r x).forms True) := by
  have e : (slotMap R x s.default).comp (SystemMap.viaLoc (Loc).id r x) =
      r.comp (slotMap S x s.default) := DilationHom.ext fun _ => rfl
  let f := SystemMap.viaLoc (Loc).id r x
  have i := (well_bij S s).comp b
  have k : (f.forms True) ∘ (slotMap R x s.default).forms True =
      (slotMap S x s.default).forms True ∘ (r.forms True) :=
    funext fun v => (f.forms_comp True (slotMap R x s.default) v).symm.trans
      (by unfold f; rw [e]; exact DilationHom.forms_comp ..)
  rw [← k] at i
  constructor
  · intro u v
    obtain ⟨u, rfl⟩ := (well_bij R s).2 u
    obtain ⟨v, rfl⟩ := (well_bij R s).2 v
    exact fun h => congrArg _ (i.1 h)
  · exact i.2.of_comp

def RelatedByMap (A B : MarkedDiagram P) : Prop :=
  ∃ m : A.X ⟶ B.X, Aligns A B m ∧ WeakEq m

lemma relatedByMap (t : DilationCharacter J) (r : DilationHom S R)
    (ad : ∀ g n, r.groupHom (L.ad g n) = K.ad g (r.groupHom n))
    (b : Bijective (r.forms True)) :
    RelatedByMap P ((filteredComparison K t).markedDiagram P)
      ((filteredComparison L t).markedDiagram P) := by
  let f := (SystemMap.intertwinesAlong t (Loc).id r).commutativeCoefficients.tensorCoefficients
  have g :
      f.Equivariant (Loc).id ((Loc).formsCommutativeCoefficientsAction K t).tensorCoefficients
        ((Loc).formsCommutativeCoefficientsAction L t).tensorCoefficients :=
    (SystemMap.compatible_intertwinesAlong t (Loc).id r ad).commutativeCoefficients
  have e := MatrixLabels.includeScalars_seq (P := Pal) f g
  refine ⟨_, (filteredComparison K t).aligns (filteredComparison L t) e,
    JetRealization.TransportEquivalence.we_via_one (filteredDiagram_segal K t) (filteredDiagram_segal L t) _ (fun x U => ?_)⟩
  have h := f.matrixDiagram_full (x := x) (Pal).id g Function.injective_id (bijective_forms r b x U)
  exact ⟨h.ff, ess_obj Function.surjective_id⟩

open Holonomy JetBounds

lemma compatible_loop (w : ReflectionSign) :
    RelatedByMap reflectedDisk (initialDiagram w)
      (CanonicalDiagram.unary reflectedDisk
          (RepresentationTheory.CurrentAlgebra.equivariantCoordinates_model currentRelations).joint
          (reflectionTwist diskReflections w)) :=
  relatedByMap _ (K := jetGroupSplitting.reductiveAction) (L := JetRealization.phasedAction
      (RepresentationTheory.CurrentAlgebra.equivariantCoordinates_model currentRelations).joint)
    (reflectionTwist diskReflections w) ⟨_,
        RepresentationTheory.CurrentAlgebra.loop_joint.dilationGroup⟩
    (fun g n => RepresentationTheory.CurrentAlgebra.loop_joint.ad g n)
      RepresentationTheory.CurrentAlgebra.loop_ce_bij

end LoopCompatibility

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere
