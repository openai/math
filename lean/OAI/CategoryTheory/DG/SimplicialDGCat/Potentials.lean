import OAI.CategoryTheory.BigradedDG.ReversalOfTwists
import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.SimplicialDGCat.Realization
import OAI.CategoryTheory.DG.SimplicialTotal.Decalage

/-!
We lift realization to DG categories with potentials and compare it with opposites and rescaling.
-/

/-! Weak equivalences on homs for the simplicial totalization. In particular test a cone at the
vertex. -/

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

open _root_.OAI.CategoryTheory.DG.DGCat Limits
open Functor.LaxMonoidal (μ ε)

lemma includeConstant_natural {A B : Cochain} (f : A ⟶ B) :
    f ≫ (includeConstantIso B).hom = (includeConstantIso A).hom ≫ realize.map
      (constDiagram.map f) :=
  (SimplicialTotal.constAug.naturality_inv f).symm

lemma includeConstant_iff {A B : Cochain} (f : A ⟶ B)
    {V : SimplexOp ⥤ Cochain} (g : constDiagram.obj B ⟶ V) :
    WeakEq (f ≫ (includeConstantIso B).hom ≫ realize.map g) ↔
      WeakEq (realize.map (constDiagram.map f ≫ g)) := by
  rw [realize.map_comp, ← assoc, includeConstant_natural, assoc]
  exact WeakEq.right (WeakEq.iso _)

lemma ff_test {A : DG.DGCat} {X : SimplexOp ⥤ DG.DGCat}
    (f : (Functor.const SimplexOp).obj A ⟶ X) :
    QuasiFullyFaithful (f.app root ≫ entry.app X) ↔
      ∀ a b, WeakEq (realize.map (diagonalCone ⟨A, f⟩ a b).π) := by
  have h : (Functor.const SimplexOp).map (f.app root) ≫ vertexCone X = f :=
    NatTrans.ext (funext fun i => (Cone.mk A f).w (path i))
  refine forall_congr' (fun a => forall_congr' fun b => ?_)
  conv_rhs => rw [← h]
  exact includeConstant_iff (viaHom (f.app root) a b) (inclConstant X _ _)

lemma entry_const_isIso (A : DG.DGCat) :
    IsIso (entry.app ((Functor.const SimplexOp).obj A)) := by
  refine Grassmann.isIso_of Function.bijective_id ?_
  intro a b
  have : IsIso (inclConstant ((Functor.const SimplexOp).obj A) a b) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun _ =>
      inferInstanceAs (IsIso (𝟙 (A.homComplex a b)))
  change IsIso (entryHom ((Functor.const SimplexOp).obj A) a b)
  unfold entryHom
  infer_instance

instance : IsIso (ε total) :=
  entry_const_isIso (𝟙_ DG.DGCat)

private lemma dk_make {A B : DG.DGCat} (f : A ⟶ B)
    (s : Function.Surjective f.obj)
    (h : ∀ p q, WeakEq (viaHom f p q)) : DKEquivalence f := by
  refine ⟨h, ?_⟩
  intro p
  obtain ⟨q, rfl⟩ := s p
  exact ⟨q, ⟨HCategory.toIso (Iso.refl (⟨f.obj q⟩ : HCategory true B))⟩⟩

lemma dk_tensorComparison (X Y : SimplexOp ⥤ DG.DGCat) : DKEquivalence (tensorComparison X Y) :=
  dk_make _ Function.surjective_id (fun p q =>
    WeakEq.comp (SimplicialTotal.weakEq_μ (SimplicialDGCat.homDiagram X p.1 q.1)
        (SimplicialDGCat.homDiagram Y p.2 q.2))
      (WeakEq.iso (realize.map (pairIso X Y p q).hom)))

lemma dk_μ (X Y : SimplexOp ⥤ DG.DGCat) : DKEquivalence (μ total X Y) :=
  dk_tensorComparison X Y

end

end OAI.CategoryTheory.DG.SimplicialDGCat

/-! Compatibility with taking opposite dg category. -/

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

open _root_.OAI.CategoryTheory.DG.DGCat
open Functor.LaxMonoidal (μ ε)

abbrev post {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :=
  (Functor.whiskeringRight SimplexOp C D).obj F

abbrev opDiagram (X : SimplexOp ⥤ DG.DGCat) := (post opp).obj X

variable {X Y : SimplexOp ⥤ DG.DGCat} {S : WeightedDomain} {a b c : VertexObj (opDiagram X)}

lemma on_opp {A B : DG.DGCat} {a b : A.Obj}
    (f : A ⟶ B) {a' b'} (ha : f.obj a = a') (hb : f.obj b = b') :
    on (opp.map f) (a := a) (b := b) ha hb = on f hb ha := by
  subst ha hb; rfl

def reverseIso (X : SimplexOp ⥤ DG.DGCat) (a b : VertexObj (opDiagram X)) :
    homDiagram (opDiagram X) a b ≅ homDiagram X b a :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    dsimp only [Iso.refl]
    erw [comp_id, id_comp]
    exact on_opp (X.map f) ((vertexSection X a).map f) ((vertexSection X b).map f)

def opComparisonNatHom (X : SimplexOp ⥤ DG.DGCat) (a b : VertexObj (opDiagram X)) :
    hom (opDiagram X) a b ⟶ hom X b a :=
  realize.map (reverseIso X a b).hom

def opGen (x : Arr (opDiagram X) a b) : Arr X b a :=
  map (opComparisonNatHom X a b) x

@[fun_prop] lemma evenLinear_opGen :
    EvenLinear (fun x : Arr (opDiagram X) a b => opGen x) :=
  evenLinear_map _

lemma Represents.opGen {x : Arr (opDiagram X) a b} {g : FieldAt S (opDiagram X) a b}
    (hx : Represents S x g) :
    Represents S (SimplicialDGCat.opGen x) (fun i p => Grassmann.unop (A := X.obj i) (g i p)) :=
  (hx.post (reverseIso X a b).hom).congr (fun _ _ => Grassmann.map_id _)

lemma opGen_one : opGen (one (opDiagram X) a) = one X a :=
  (represents_one (opDiagram X) a).opGen.eq (represents_one X a) (fun _ _ => rfl)

lemma opGen_compGen (y : Arr (opDiagram X) b c) (x : Arr (opDiagram X) a b) :
    opGen (compGen y x) = compGen (opGen x) (opGen y) := by
  revert y
  refine represents_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ _ hy
  revert x
  refine represents_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ _ hx
  exact (hy.compGen hx).opGen.eq ((hx.opGen.compGen hy.opGen).pre .swap)
    (fun i _ => Grassmann.unop_mul (A := X.obj i) _ _)

def toOpp {A B : DG.DGCat} (p : A.Obj → B.Obj)
    (f : ∀ a b, A.homComplex a b ⟶ B.homComplex (p b) (p a))
    (i : ∀ a, map (f a a) (ident A a) = ident B (p a))
    (m : ∀ {a b c} (y : GrassmannHom A b c) (x : GrassmannHom A a b),
      map (f a c) (y ⋄ₛ x) = map (f a b) x ⋄ₛ map (f b c) y) :
    A ⟶ opp.obj B :=
  byHom p f i (fun y x => (m y x).trans (op_mul ..))

def toOppConstruction {I J : Type}
    {H : I → I → Cochain} {K : J → J → Cochain}
    (A : DGComposition H) (B : DGComposition K) (p : I → J)
    (f : ∀ a b, H a b ⟶ K (p b) (p a))
    (i : ∀ a, map (f a a) (A.one a) = B.one (p a))
    (m : ∀ {a b c} (y : Grassmann (H b c)) (x : Grassmann (H a b)),
      map (f a c) (A.comp y x) = B.comp (map (f a b) x) (map (f b c) y)) :
    A.dgCat ⟶ opp.obj B.dgCat :=
  toOpp p f
    (fun a => by rewrite [A.ident_dgCat, B.ident_dgCat]; exact i a)
    (fun y x => by rewrite [A.mul_dgCat, B.mul_dgCat]; exact m y x)

def opComparison (X : SimplexOp ⥤ DG.DGCat) :
    realization (opDiagram X) ⟶ opp.obj (realization X) :=
  toOppConstruction (structureOf (opDiagram X)) (structureOf X)
    (fun a => a) (opComparisonNatHom X) (fun _ => opGen_one) opGen_compGen

instance (X : SimplexOp ⥤ DG.DGCat) : IsIso (opComparison X) :=
  Grassmann.isIso_of Function.bijective_id
    (fun _ _ => inferInstanceAs (IsIso (realize.map (reverseIso X _ _).hom)))

lemma grassmannArrow_toOpp {A B : DG.DGCat} (p : A.Obj → B.Obj)
    (f : ∀ a b, A.homComplex a b ⟶ B.homComplex (p b) (p a))
    (i m) (x : GrassmannArrow A) :
    (GrassmannArrow.map (toOpp p f i m) x).unop =
      ⟨_, _, map (f _ _) x.val⟩ := rfl

lemma grassmannArrow_opComparison (x : GrassmannArrow (realization (opDiagram X))) :
    (GrassmannArrow.map (opComparison X) x).unop = ⟨x.tgt, x.src, opGen x.val⟩ := by
  unfold opComparison toOppConstruction
  rewrite [grassmannArrow_toOpp]; rfl

lemma RepresentsArrow.opDiagram {x : GrassmannArrow (realization (SimplicialDGCat.opDiagram X))}
    {φ : ArrowLabels S (SimplicialDGCat.opDiagram X)}
    (hx : RepresentsArrow S x φ) :
    RepresentsArrow S ((GrassmannArrow.map (opComparison X) x).unop)
      (fun i p => GrassmannArrow.unop (A := X.obj i) (φ i p)) := by
  rewrite [grassmannArrow_opComparison]
  obtain ⟨_, gx, hg⟩ := hx
  exact ⟨_, gx.opGen, fun i p => congrArg (GrassmannArrow.unop (A := X.obj i)) (hg i p)⟩

lemma grassmannArrow_unop_injective (A : DG.DGCat) :
    Function.Injective (GrassmannArrow.unop (A := A)) :=
  fun _ _ h => congrArg GrassmannArrow.op h

lemma opComparison_natural (f : X ⟶ Y) :
    realizationMap ((post opp).map f) ≫ opComparison Y =
      opComparison X ≫ opp.map (realizationMap f) := by
  refine SimplicialDGCat.ext ?_
  intro _ _ _ hx
  apply grassmannArrow_unop_injective
  rw [GrassmannArrow.map_comp, GrassmannArrow.map_comp, GrassmannArrow.unop_map_opp]
  exact (hx.via ((post opp).map f)).opDiagram.eq (hx.opDiagram.via f)
    (fun i _ => GrassmannArrow.unop_map_opp (f.app i) _)

lemma grassmannArrow_unop_tensor {A B : DG.DGCat}
    (x : GrassmannArrow (opp.obj A)) (y : GrassmannArrow (opp.obj B)) :
    (GrassmannArrow.map (μ opp A B) (GrassmannArrow.tensor x y)).unop =
      GrassmannArrow.tensor x.unop y.unop :=
  congrArg GrassmannArrow.unop (GrassmannArrow.map_oppTensor x y)

lemma opComparison_tensor (X Y : SimplexOp ⥤ DG.DGCat) :
    (tensorComparison (opDiagram X) (opDiagram Y) ≫ realizationMap (μ (post opp) X Y)) ≫
      opComparison (X ⊗ Y) =
      (opComparison X ⊗ₘ opComparison Y) ≫
        (μ opp (realization X) (realization Y) ≫ opp.map (tensorComparison X Y)) := by
  refine tensor_ext ?_
  intro _ _ _ _ _ _ hx hy
  apply grassmannArrow_unop_injective
  simp only [GrassmannArrow.map_comp, GrassmannArrow.map_tensorHom, GrassmannArrow.unop_map_opp,
      grassmannArrow_unop_tensor]
  exact ((hx.both hy).via (μ (post opp) X Y)).opDiagram.eq (hx.opDiagram.both hy.opDiagram)
    (fun i p => grassmannArrow_unop_tensor (A := X.obj i) (B := Y.obj i) _ _)

def opComparisonNat : post opp ⋙ total ⟶ total ⋙ opp where
  app := opComparison
  naturality _ _ f := opComparison_natural f

instance : opComparisonNat.IsMonoidal where
  unit := DGCat.unit_ext rfl
  tensor X Y := by
    simp only [Functor.LaxMonoidal.comp_μ, total_μ, opComparisonNat]
    exact opComparison_tensor X Y

instance : IsIso opComparisonNat :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun X =>
    inferInstanceAs (IsIso (opComparison X))

lemma entry_opComparison (X : SimplexOp ⥤ DG.DGCat) :
    entryRealization (opDiagram X) ≫ opComparison X = opp.map (entryRealization X) := by
  apply GrassmannArrow.hom_ext
  intro x
  apply grassmannArrow_unop_injective
  rewrite [GrassmannArrow.map_comp, GrassmannArrow.unop_map_opp]
  exact (representsArrow_entry (opDiagram X) x).opDiagram.eq (representsArrow_entry X x.unop)
    (fun i _ => GrassmannArrow.unop_map_opp (X.map (path i)) x)

lemma entry_opComparisonNat (X : SimplexOp ⥤ DG.DGCat) :
    entry.app ((post opp).obj X) ≫ opComparisonNat.app X =
      opp.map (entry.app X) :=
  entry_opComparison X

end

end OAI.CategoryTheory.DG.SimplicialDGCat

/-! A simplicial potential induces one after totalization. -/

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

open OAI.Algebra.BigradedComplex BigradedDG.Curved

open scoped symmDiff in
lemma testDots {A : DG.DGCat} {a b : A.Obj} {p : A.homComplex a a} {q : A.homComplex b b}
    (hp : p ∈ (A.homComplex a a).G (0, 2)) (hq : q ∈ (A.homComplex b b).G (0, 2)) :
    (∀ x : A.homComplex a b, q ⊚₀ x = x ⊚₀ p) ↔
      ∀ x : GrassmannHom A a b,
        (show GrassmannHom A b b from monomial ∅ q) ⋄ₛ x =
          x ⋄ₛ (show GrassmannHom A a a from monomial ∅ p) := by
  unfold mul
  have ho : sign ℂ (0, 2) = Grassmann.paritySign ∅ := by
    simp [sign]
  have l {s} {x} (hx : (A.homComplex a b).parity x = Grassmann.paritySign s • x) :
      bi (A.comp a b b) (monomial ∅ q) (monomial s x) = monomial s (q ⊚₀ x) := by
    rw [bi_monomial _ (matchesParity hq ho) hx, wedgeSign_empty, one_smul,
      show ∅ ∆ s = s from bot_symmDiff _]
  have r {s} {x} (hx : (A.homComplex a b).parity x = Grassmann.paritySign s • x) :
      bi (A.comp a a b) (monomial s x) (monomial ∅ p) = monomial s (x ⊚₀ p) := by
    rw [bi_monomial _ hx (matchesParity hp ho), wedgeSign_empty_right, one_smul,
      show s ∆ ∅ = s from symmDiff_bot _]
  constructor
  · intro h x
    induction x using Grassmann.induction with
    | gen _ _ hx => rw [l hx,r hx,h]
    | add _ _ i j => rw [(evenLinear_bi_right ..).add,(evenLinear_bi_left ..).add,i,j]
  · intro h x
    induction x using (A.homComplex a b).cx.toGrading.induction with
    | H i x hx =>
      obtain ⟨s, hs⟩ := exists_support i
      have e : sign ℂ ((0, 2)+i) = Grassmann.paritySign s := by
        simp [hs, sign]
      have lq := coeff_same (matchesParity ((A.comp a b b).deg hq hx) e)
      have rp := coeff_same (matchesParity ((A.comp a a b).deg hx hp)
        (by rw [add_comm]; exact e))
      rw [← lq, ← rp, ← l (matchesParity hx hs.symm), h, r (matchesParity hx hs.symm)]
    | A => simp [*]

def potentialGen (P : WithPotential) (a : P.cat.Obj) : GrassmannHom P.cat a a :=
  monomial ∅ (P.P.val a)

lemma potentialGen_via {P Q : WithPotential} (f : P ⟶ Q) (a) :
    via f.hom (potentialGen P a) = potentialGen Q (f.hom.obj a) := by
  rw [potentialGen, via_monomial, f.sends]
  rfl

lemma potentialGen_comm (P : WithPotential) {a b : P.cat.Obj} (x : GrassmannHom P.cat a b) :
    potentialGen P b ⋄ₛ x = x ⋄ₛ potentialGen P a :=
  (testDots (P.P.deg _) (P.P.deg _)).mp P.P.comm x

abbrev underlyingDiagram (P : SimplexOp ⥤ WithPotential) := (post WithPotential.forget).obj P

variable (P : SimplexOp ⥤ WithPotential)

def includedPotential (a : VertexObj (underlyingDiagram P)) : Arr (underlyingDiagram P) a a :=
  entryArr (underlyingDiagram P) (potentialGen (P.obj root) a)

lemma represents_includedPotential (a : VertexObj (underlyingDiagram P)) :
    Represents .unitDomain (includedPotential P a)
      (fun i _ => potentialGen (P.obj i) ((vertexSection (underlyingDiagram P) a).obj i)) :=
  (represents_entry (underlyingDiagram P) (potentialGen (P.obj root) a)).congr
    (fun i _ => potentialGen_via (P.map (path i)) a)

lemma includedPotential_comm {a b} (x : Arr (underlyingDiagram P) a b) :
    compGen (includedPotential P b) x = compGen x (includedPotential P a) := by
  revert x
  refine represents_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ _ hx
  exact (((represents_includedPotential P b).compGen hx).pre .unitIncl).eq
    ((hx.compGen (represents_includedPotential P a)).pre .rightUnitIncl) (fun i _ => potentialGen_comm (P.obj i) _)

def value (a : VertexObj (underlyingDiagram P)) : hom (underlyingDiagram P) a a :=
  (entryRealization (underlyingDiagram P)).map a a ((P.obj root).P.val a)

lemma value_deg (a : VertexObj (underlyingDiagram P)) :
    value P a ∈ (hom (underlyingDiagram P) a a).G (0, 2) :=
  ((entryRealization (underlyingDiagram P)).map a a).preservesDegree ((P.obj root).P.deg a)

lemma value_closed (a : VertexObj (underlyingDiagram P)) :
    (hom (underlyingDiagram P) a a).d (value P a) = 0 := by
  have h := ((entryRealization (underlyingDiagram P)).map a a).comm ((P.obj root).P.val a)
  erw [(P.obj root).P.closed a, CochainMap.map_zero] at h
  exact h.symm

lemma dot_value (a : VertexObj (underlyingDiagram P)) :
    monomial ∅ (value P a) = includedPotential P a :=
  (via_monomial (entryRealization (underlyingDiagram P)) ∅ ((P.obj root).P.val a)).symm

def realizationWithPotential : WithPotential where
  cat := realization (underlyingDiagram P)
  P := {
    val := value P
    deg := value_deg P
    closed := value_closed P
    comm := by
      intro a b
      refine (testDots (A := realization (underlyingDiagram P)) (value_deg P a) (value_deg P b)).mpr
        ?_
      intro x
      rewrite [mul_realization, mul_realization]
      erw [dot_value P a, dot_value P b]
      exact includedPotential_comm P x
  }

def vertexInclWithPotential : P.obj root ⟶ realizationWithPotential P :=
  ⟨entryRealization (underlyingDiagram P), fun _ => rfl⟩

end

end OAI.CategoryTheory.DG.SimplicialDGCat

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

open BigradedDG.Curved

def cancelThrough {A B C : WithPotential}
    (f : A ⟶ B) (hf : Function.Surjective f.hom.obj)
    (g : A ⟶ C) (h : B.cat ⟶ C.cat)
    (e : f.hom ≫ h = g.hom) :
    B ⟶ C :=
  ⟨h, by
    have sends : PreservesPotential A.P C.P (f.hom ≫ h) := e.symm ▸ g.sends
    intro b
    obtain ⟨a, rfl⟩ := hf b
    rw [← f.sends]
    exact sends a⟩

open Functor.LaxMonoidal (μ ε)
section
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

scoped instance postLaxBraided (F : C ⥤ D) [F.LaxBraided] :
    (post F).LaxBraided where
  braided X Y := NatTrans.ext (funext fun i =>
    Functor.LaxBraided.braided (F := F) (X.obj i) (Y.obj i))

@[implicit_reducible] def adjust (F : C ⥤ D) [F.LaxBraided]
    (zero : 𝟙_ D ⟶ F.obj (𝟙_ C))
    (pair : ∀ x y, F.obj x ⊗ F.obj y ⟶ F.obj (x ⊗ y))
    (z : ε F = zero) (p : ∀ x y, μ F x y = pair x y) : F.LaxBraided where
  ε := zero
  μ := pair
  μ_natural_left f y := by
    simp only [← p]; exact Functor.LaxMonoidal.μ_natural_left F f y
  μ_natural_right x g := by
    simp only [← p]; exact Functor.LaxMonoidal.μ_natural_right F x g
  associativity x y t := by
    simp only [← p]; exact Functor.LaxMonoidal.associativity F x y t
  left_unitality x := by
    simp only [← z, ← p]; exact Functor.LaxMonoidal.left_unitality F x
  right_unitality x := by
    simp only [← z, ← p]; exact Functor.LaxMonoidal.right_unitality F x
  braided x y := by
    simp only [← p]; exact Functor.LaxBraided.braided ..

end

private lemma same_id {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) (s t : F.LaxMonoidal)
    (z : s.ε = t.ε)
    (p : ∀ x y, s.μ x y = t.μ x y) :
    @NatTrans.IsMonoidal _ _ _ _ _ _ F F (𝟙 _) s t := by
  refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ F F _ s t ((comp_id _).trans z) ?_
  intro x y
  dsimp only [NatTrans.id_app]
  rw [p, id_tensorHom_id, comp_id, id_comp]

namespace PotentialLift
variable (F : (SimplexOp ⥤ DG.DGCat) ⥤ DG.DGCat) [F.LaxBraided]

def underlying : (SimplexOp ⥤ WithPotential) ⥤ DGCat :=
  post WithPotential.forget ⋙ F

lemma ε_plain : ε (post WithPotential.forget ⋙ F) = ε F := by
  change ε F ≫ F.map (𝟙 _) = ε F
  rw [F.map_id, comp_id]

lemma μ_plain (P Q : SimplexOp ⥤ WithPotential) :
    μ (post WithPotential.forget ⋙ F) P Q = μ F (underlyingDiagram P) (underlyingDiagram Q) := by
  change μ F (underlyingDiagram P) (underlyingDiagram Q) ≫ F.map (𝟙 _) =
    μ F (underlyingDiagram P) (underlyingDiagram Q)
  rw [F.map_id, comp_id]

instance : (underlying F).LaxBraided :=
  adjust (post WithPotential.forget ⋙ F) (ε F)
    (fun P Q => μ F (underlyingDiagram P) (underlyingDiagram Q)) (ε_plain F) (μ_plain F)

structure PotentialData (α : vertex DG.DGCat ⟶ F) where
  k (P : SimplexOp ⥤ WithPotential) : Potential (F.obj (underlyingDiagram P))
  sends (P : SimplexOp ⥤ WithPotential) : PreservesPotential (P.obj root).P (k P) (α.app (underlyingDiagram P))
  surjective (P : SimplexOp ⥤ WithPotential) : Function.Surjective (α.app (underlyingDiagram P)).obj

variable {F} {α : vertex DG.DGCat ⟶ F} (w : PotentialData F α)
variable {P Q : SimplexOp ⥤ WithPotential}

abbrev obj (P : SimplexOp ⥤ WithPotential) : WithPotential := ⟨_, w.k P⟩

abbrev entry (P : SimplexOp ⥤ WithPotential) : P.obj root ⟶ obj w P :=
  ⟨_, w.sends P⟩

def arrow (f : P ⟶ Q) : obj w P ⟶ obj w Q :=
  cancelThrough (PotentialLift.entry w P) (w.surjective P)
    (f.app root ≫ PotentialLift.entry w Q) (F.map ((post WithPotential.forget).map f))
    (α.naturality ((post WithPotential.forget).map f)).symm

variable [α.IsMonoidal]

lemma entry_unit :
    α.app (𝟙_ _) = ε F := NatTrans.IsMonoidal.unit (τ := α)

lemma entry_tensor (X Y : SimplexOp ⥤ DG.DGCat) :
    α.app (X ⊗ Y) = (α.app X ⊗ₘ α.app Y) ≫ μ F X Y :=
  NatTrans.IsMonoidal.tensor (τ := α) _ _

def tensorMap (P Q : SimplexOp ⥤ WithPotential) :
    obj w P ⊗ obj w Q ⟶ obj w (P ⊗ Q) :=
  cancelThrough (PotentialLift.entry w P ⊗ₘ PotentialLift.entry w Q)
    ((w.surjective P).prodMap (w.surjective Q)) (PotentialLift.entry w (P ⊗ Q))
    (μ F (underlyingDiagram P) (underlyingDiagram Q))
    (entry_tensor (α := α) (underlyingDiagram P) (underlyingDiagram Q)).symm

def potentialFamily : WithPotential.MonoidalPotential (underlying F) where
  P := w.k
  map f := (arrow w f).sends
  unit := by
    change PreservesPotential (.zero _) (w.k (𝟙_ _)) (ε F)
    rewrite [← entry_unit (α := α)]
    exact w.sends (𝟙_ _)
  tensor P Q := (tensorMap w P Q).sends

abbrev liftedFunctor := (potentialFamily w).lift

abbrev vertexMap : vertex WithPotential ⟶ liftedFunctor w where
  app := PotentialLift.entry w
  naturality _ _ f := WithPotential.Hom.ext
    (α.naturality ((post WithPotential.forget).map f))

instance : (vertexMap w).IsMonoidal where
  unit := WithPotential.Hom.ext (entry_unit (α := α))
  tensor P Q := WithPotential.Hom.ext (entry_tensor (α := α) (underlyingDiagram P) (underlyingDiagram Q))

abbrev forgetLift : liftedFunctor w ⋙ WithPotential.forget ⟶ post WithPotential.forget ⋙ F :=
  𝟙 _

lemma forgetLift_mon : (forgetLift w).IsMonoidal :=
  same_id (liftedFunctor w ⋙ WithPotential.forget)
    (Functor.LaxMonoidal.comp (liftedFunctor w) WithPotential.forget)
    (Functor.LaxMonoidal.comp (post WithPotential.forget) F)
    (ε_plain F).symm (fun P Q => (μ_plain F P Q).symm)

variable (R : DG.DGCat ⥤ DG.DGCat) [R.LaxBraided]

def underlyingAction (R : DG.DGCat ⥤ DG.DGCat) :=
  WithPotential.forget ⋙ R

instance : (underlyingAction R).LaxBraided :=
  adjust (WithPotential.forget ⋙ R) (ε R) (fun A B => μ R A.cat B.cat)
    (by
      change ε R ≫ R.map (𝟙 _) = _
      rw [R.map_id, comp_id])
    (by
      intro A B
      change μ R A.cat B.cat ≫ R.map (𝟙 _) = μ R A.cat B.cat
      rw [R.map_id, comp_id])

variable (g : WithPotential.MonoidalPotential (underlyingAction R))
variable (γ : post R ⋙ F ⟶ F ⋙ R)
variable (h : ∀ X, α.app ((post R).obj X) ≫ γ.app X =
                  R.map (α.app X))

include h in
def comparisonApp (P : SimplexOp ⥤ WithPotential) :
    (liftedFunctor w).obj ((post g.lift).obj P) ⟶ g.lift.obj ((liftedFunctor w).obj P) :=
  cancelThrough (PotentialLift.entry w ((post g.lift).obj P)) (w.surjective _)
    (g.lift.map (PotentialLift.entry w P))
    (γ.app (underlyingDiagram P)) (h (underlyingDiagram P))

include h in
def comparison :
    post g.lift ⋙ liftedFunctor w ⟶ liftedFunctor w ⋙ g.lift where
  app := comparisonApp w R g γ h
  naturality _ _ f := WithPotential.Hom.ext
    (γ.naturality ((post WithPotential.forget).map f))

lemma entry_comparison (P : SimplexOp ⥤ WithPotential) :
    (vertexMap w).app ((post g.lift).obj P) ≫ (comparison w R g γ h).app P =
      g.lift.map ((vertexMap w).app P) :=
  WithPotential.Hom.ext (h (underlyingDiagram P))

lemma isMonoidal_comparison [γ.IsMonoidal] :
    (comparison w R g γ h).IsMonoidal where
  unit := WithPotential.Hom.ext (NatTrans.IsMonoidal.unit (τ := γ))
  tensor P Q := WithPotential.Hom.ext
    (NatTrans.IsMonoidal.tensor (τ := γ) (underlyingDiagram P) (underlyingDiagram Q))

lemma invert [IsIso γ] :
    IsIso (comparison w R g γ h) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun P => by
    have : IsIso (WithPotential.forget.map ((comparison w R g γ h).app P)) :=
      inferInstanceAs (IsIso (γ.app (underlyingDiagram P)))
    exact isIso_of_reflects_iso _ WithPotential.forget

abbrev identityComparison (F : (SimplexOp ⥤ DG.DGCat) ⥤ DG.DGCat) :
    post (𝟭 DG.DGCat) ⋙ F ⟶ F ⋙ 𝟭 DGCat :=
  𝟙 _

lemma identityComparison_mon :
    (identityComparison F).IsMonoidal where
  unit := by
    change (ε F ≫ F.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε F
    rw [F.map_id]
    simp
  tensor X Y := by
    change (μ F X Y ≫ F.map (𝟙 _)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ F X Y
    rw [F.map_id, id_tensorHom_id]
    simp

variable (v : WithPotential.MonoidalPotential (underlyingAction (𝟭 DG.DGCat)))

omit [F.LaxBraided] [NatTrans.IsMonoidal α] in
lemma identityComparison_entry (X : SimplexOp ⥤ DG.DGCat) :
    α.app _ ≫ (identityComparison F).app X = (𝟭 DG.DGCat).map (α.app X) := rfl

abbrev comparisonId : post v.lift ⋙ liftedFunctor w ⟶ liftedFunctor w ⋙ v.lift :=
  comparison w (𝟭 DG.DGCat) v (identityComparison F) identityComparison_entry

def comparisonIsoApp (P : SimplexOp ⥤ WithPotential) :
    (liftedFunctor w).obj ((post v.lift).obj P) ≅ v.lift.obj ((liftedFunctor w).obj P) :=
  WithPotential.iso (Iso.refl _) ((comparisonId w v).app P).sends

def comparisonIso : post v.lift ⋙ liftedFunctor w ≅ liftedFunctor w ⋙ v.lift :=
  NatIso.ofComponents (comparisonIsoApp w v) (fun f => (comparisonId w v).naturality f)

instance : (comparisonIso w v).hom.IsMonoidal := by
  have : (identityComparison F).IsMonoidal := identityComparison_mon
  exact isMonoidal_comparison w (𝟭 DG.DGCat) v (identityComparison F) identityComparison_entry

lemma comparisonIso_vertexMap (P : SimplexOp ⥤ WithPotential) :
    v.lift.map ((vertexMap w).app P) ≫ (comparisonIso w v).inv.app P =
      (vertexMap w).app ((post v.lift).obj P) :=
  WithPotential.Hom.ext rfl

end PotentialLift

end

end OAI.CategoryTheory.DG.SimplicialDGCat

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

open BigradedDG.Curved

open Functor.LaxMonoidal (μ ε)

def potentialData : PotentialLift.PotentialData total entry where
  k P := (realizationWithPotential P).P
  sends P := (vertexInclWithPotential P).sends
  surjective _ := Function.surjective_id

/-- Totalization of simplicial potentials. -/
def realizePotential : (SimplexOp ⥤ WithPotential) ⥤ WithPotential :=
  PotentialLift.liftedFunctor potentialData

instance : realizePotential.LaxBraided :=
  inferInstanceAs (PotentialLift.liftedFunctor potentialData).LaxBraided

def vertexMap : vertex WithPotential ⟶ realizePotential := PotentialLift.vertexMap potentialData

instance : vertexMap.IsMonoidal :=
  inferInstanceAs (PotentialLift.vertexMap potentialData).IsMonoidal

lemma realizePotential_dk_μ (P Q : SimplexOp ⥤ WithPotential) :
    DGCat.DKEquivalence (μ realizePotential P Q).hom :=
  dk_μ (underlyingDiagram P) (underlyingDiagram Q)

instance : IsIso (ε realizePotential) := by
  have : IsIso (WithPotential.forget.map (ε realizePotential)) :=
    inferInstanceAs (IsIso (ε total))
  exact isIso_of_reflects_iso (ε realizePotential) WithPotential.forget

def ambient : realizePotential ⋙ WithPotential.forget ⟶ post WithPotential.forget ⋙ total :=
  PotentialLift.forgetLift potentialData

instance : IsIso ambient := inferInstanceAs (IsIso (𝟙 _))

instance : ambient.IsMonoidal := PotentialLift.forgetLift_mon potentialData

end

end OAI.CategoryTheory.DG.SimplicialDGCat

namespace OAI.CategoryTheory.DG.SimplicialDGCat

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Simplicial
open BigradedDG
open SimplicialTotal Grassmann

open BigradedDG.Curved _root_.OAI.CategoryTheory.DG.DGCat

private def opLift : WithPotential.MonoidalPotential (PotentialLift.underlyingAction opp) :=
  WithPotential.oppositeMonoidalPotential

def opComparisonLift :
    post WithPotential.opposite ⋙ realizePotential ⟶ realizePotential ⋙ WithPotential.opposite :=
  PotentialLift.comparison potentialData opp opLift opComparisonNat entry_opComparisonNat

instance : opComparisonLift.IsMonoidal :=
  PotentialLift.isMonoidal_comparison potentialData opp opLift opComparisonNat entry_opComparisonNat

instance : IsIso opComparisonLift :=
  PotentialLift.invert potentialData opp opLift opComparisonNat entry_opComparisonNat

lemma opComparisonLift_vertexMap (P : SimplexOp ⥤ WithPotential) :
    vertexMap.app ((post WithPotential.opposite).obj P) ≫ opComparisonLift.app P =
      WithPotential.opposite.map (vertexMap.app P) :=
  PotentialLift.entry_comparison potentialData opp opLift opComparisonNat entry_opComparisonNat P

variable (k : ℂˣ)

private def scaleLift :
    WithPotential.MonoidalPotential (PotentialLift.underlyingAction (𝟭 DG.DGCat)) :=
  WithPotential.scaleMonoidalPotential k

def scaleIso :
    post (WithPotential.scale k) ⋙ realizePotential ≅ realizePotential ⋙ WithPotential.scale k :=
  PotentialLift.comparisonIso potentialData (scaleLift k)

instance : (scaleIso k).hom.IsMonoidal :=
  inferInstanceAs (PotentialLift.comparisonIso potentialData (scaleLift k)).hom.IsMonoidal

def scale :
    realizePotential ⋙ WithPotential.scale k ⟶ post (WithPotential.scale k) ⋙ realizePotential :=
  (scaleIso k).inv

instance : (SimplicialDGCat.scale k).IsMonoidal :=
  inferInstanceAs (scaleIso k).inv.IsMonoidal

instance : IsIso (SimplicialDGCat.scale k) :=
  inferInstanceAs (IsIso (scaleIso k).inv)

lemma scale_vertexMap (P : SimplexOp ⥤ WithPotential) :
    (WithPotential.scale k).map (vertexMap.app P) ≫ (SimplicialDGCat.scale k).app P =
      vertexMap.app ((post (WithPotential.scale k)).obj P) :=
  PotentialLift.comparisonIso_vertexMap potentialData (scaleLift k) P

end

end OAI.CategoryTheory.DG.SimplicialDGCat
