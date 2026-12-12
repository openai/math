import OAI.CategoryTheory.DG.CoherentScalar
import OAI.Geometry.Skein.SignedDisk.Generators
import OAI.Geometry.Skein.SignedDisk.Generators.Nakayama
import OAI.Geometry.Skein.SignedDisk.Motion.Stacking
import OAI.Geometry.Skein.SignedDisk.WebSector.Generators

/-!
Rigidity on the generating tangles extends the isotopy of a closed factor past a boundary point to
the formal sector.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG SignedDisk OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.MarkedDG

theorem Concentrated.bareWeb {X : Cochain} (h : Concentrated X) :
    CoherentScalar.PureDegreeZero X := by
  intro _ _ hx nz
  by_contra e
  exact nz (h.vanishes hx e)

variable [CoherentScalar.Rules] {S T : Morita.BundledCategory}

theorem ScalarCenter.scalar_endomorphisms {F : S ⥤₀ T} (h : ScalarCenter F) :
    CoherentScalar (strict (X := S.dgCategory) (Y := T.dgCategory) F) := by
  obtain ⟨I, g, gen, src, dst, hm⟩ := h
  refine CoherentScalar.of_simple gen (fun i j => (src i j).bareWeb)
    (fun i j => (dst i j).bareWeb) ?_
  intro u hu hn
  refine hm u hu (fun i j x => ?_)
  have e := hn i j x
  rw [strict_map] at e
  exact e

theorem DotRigid.scalar_endomorphisms {a b : BoundaryDegree} {r : Base}
    {F : S ⥤₀ WebComplexes a b r} (h : DotRigid F) :
    CoherentScalar (strict (X := S.dgCategory) (Y := (WebComplexes a b r).dgCategory) F) :=
  h.scalarCenter.scalar_endomorphisms

end

end OAI.Geometry.Skein.SignedDisk.WebSector

namespace OAI.Geometry.Skein.SignedDisk.Motion

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff
open Projection
open Lee.Diagram (OrientedBoundary Word)

open MovieMap SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ResolutionCube
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D E F L R : OrientedBoundary}
variable {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

open OAI.CategoryTheory.BigradedDG.Morita.StrictTensor

variable {a b c d : WebSector.BoundaryDegree} {t : WebSector.Base}

section

open OAI.CategoryTheory.DG
open _root_.CategoryTheory MonoidalCategory

attribute [local instance] MarkedDG.CoherentScalar.rules

variable {S T U : Morita.BundledCategory}

private lemma then_addR_aux {X Y Z : DGCat} (f : X ⟶ Y) (g : 𝟙_ DGCat ⟶ Z) :
    f ≫ (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ g) = (ρ_ X).inv ≫ (f ⊗ₘ g) := by
  rw [rightUnitor_inv_naturality_assoc, ←tensorHom_id, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp]

lemma then_addR (F : S ⥤₀ T) (u : U) :
    F ≫₀ tensorRight u = rightUnitorInv ≫₀ CategoryTheory.TwistedComplex.tensorFunctor F
      (selectObj u) :=
  then_addR_aux (X := S.dgCategory) (Y := T.dgCategory) (Z := U.dgCategory) F (selectObj u)

lemma dotRigid_beside {m n : WebSector.BoundaryDegree} {F : S ⥤₀ WebComplexes t a b}
    (l : m = a+d) (r : n = b+d) (h : WebSector.DotRigid F) :
    WebSector.DotRigid (F ≫₀ tensorRight (unitComplex t d) ≫₀ sideFunctor l r t) := by
  change WebSector.DotRigid ((F ≫₀ tensorRight (unitComplex t d)) ≫₀ sideFunctor l r t)
  rw [then_addR]
  exact (h.beside l r (WebSector.DotRigid.throughFunctor d t)).pre_iso rightUnitorInv
    (ρ_ S.dgCategory).hom
    (ρ_ S.dgCategory).inv_hom_id (ρ_ S.dgCategory).hom_inv_id

lemma dotRigid_stack : WebSector.DotRigid (stackFunctor (a := a) (b := b) (c := c) t) :=
  WebSector.dotRigid_print _ (WebSector.restrictionsX a b c) t

lemma enhancement_ratio {F G : S ⥤₀ T} (h : MarkedDG.CoherentScalar F.toMarked)
    {p q : ∀ x, T.Iso (F.obj x) (G.obj x)}
    (hp : HasEnhancedIso F G p) (hq : HasEnhancedIso F G q) :
    ∃ z : ℂ, ∀ x, (p x).val = z • (q x).val := by
  obtain ⟨z, hz⟩ := h.proportional hp.via hq.via
  exact ⟨z, fun x => ArrowMonoid.tag_inj (hz x _ rfl)⟩

namespace MovingBoundary

lemma scalarEndos_pre {p q : Boundary} {s : Ends A} (b : MovingBoundary s p)
    (c : MovingBoundary s q)
    {F : S ⥤₀ SectorAt p q} (h : WebSector.DotRigid F) :
    MarkedDG.CoherentScalar (F ≫₀ b.whiskeredFn c false).toMarked := by
  have k : MarkedDG.CoherentScalar (F ≫₀ b.endpointsFn c false).toMarked :=
    (dotRigid_beside b.lo c.lo h).scalar_endomorphisms
  exact k.comparison (((b.removeInitialConnectors_via c).pre F).symm.via)

end MovingBoundary

end

section

open Generators

private lemma outer_live {U V : Cochain} {u : Morita.Cohomology U} {v : Morita.Cohomology V} :
    Morita.crossProduct u v ≠ 0 ↔ u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · intro h
    constructor <;> rintro rfl <;> simp at h
  · rintro ⟨h, k⟩ e
    have z : TensorProduct.tmul ℂ u v = 0 :=
      Morita.Kunneth.tensorComparison_bijective.injective (e.trans (by simp))
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ h
    let g : Morita.Cohomology U →ₗ[ℂ] Morita.Cohomology V →ₗ[ℂ] Morita.Cohomology V :=
      f.smulRight LinearMap.id
    have a := congrArg (TensorProduct.lift g) z
    rw [TensorProduct.lift.tmul, map_zero] at a
    change f u • v = 0 at a
    rw [hf, one_smul] at a
    exact k a

variable {S T : Morita.BundledCategory}

lemma nonnegHom_box {x x' : S} {y y' : T} (h : NonnegHom x x') (k : NonnegHom y y') :
    NonnegHom (S := S.tensorProduct T) (x, y) (x', y') := by
  intro d z hz
  refine Morita.Kunneth.fixedDegree_induction (X := S.homComplex x x') (Y := T.homComplex y y')
    (fun z => z ≠ 0 → d.1 = 0 ∧ 0 ≤ d.2) (fun n => (n rfl).elim) ?_ ?_ z hz
  · intro a b _ _ ha hb ne
    by_cases h : a = 0
    · rw [h, zero_add] at ne
      exact hb ne
    · exact ha h
  · rintro p q a b ha hb rfl ne
    obtain ⟨na, nb⟩ := outer_live.mp ne
    obtain ⟨pa, qa⟩ := h p a ha na
    obtain ⟨pb, qb⟩ := k q b hb nb
    exact ⟨by rw [Prod.fst_add, pa, pb, zero_add], add_nonneg qa qb⟩

lemma gradedBrick_box {x : S} {y : T} (h : GradedBrick x) (k : GradedBrick y) :
    GradedBrick (S := S.tensorProduct T) (x, y) := by
  refine ⟨outer_live.mpr ⟨h.1, k.1⟩, nonnegHom_box h.2.1 k.2.1, ?_⟩
  intro z hz
  refine Morita.Kunneth.fixedDegree_induction
    (fun z => ∃ c : ℂ, z = c • Morita.crossProduct (S.one x) (T.one y))
    ⟨0, (zero_smul ..).symm⟩ ?_ ?_ z hz
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a+b, (add_smul ..).symm⟩
  · intro p q a b ha hb e
    by_cases n : Morita.crossProduct a b = 0
    · exact ⟨0, n.trans (zero_smul ..).symm⟩
    obtain ⟨na, nb⟩ := outer_live.mp n
    obtain ⟨pa, qa⟩ := h.2.1 p a ha na
    obtain ⟨pb, qb⟩ := k.2.1 q b hb nb
    have pe : 0 = p.2 + q.2 := congrArg Prod.snd e
    obtain rfl : p = 0 := Prod.ext pa (show p.2 = 0 by omega)
    rw [zero_add] at e
    subst q
    obtain ⟨c, rfl⟩ := h.2.2 a ha
    obtain ⟨r, rfl⟩ := k.2.2 b hb
    exact ⟨r*c, by rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]⟩

lemma gradedBrick_I : GradedBrick (unitComplex t a) :=
  StackInvertible.gradedBrick ⟨unitComplex t a, ⟨stackLeftUnitIso _⟩, ⟨stackLeftUnitIso _⟩⟩

variable {m n : WebSector.BoundaryDegree}

lemma nonnegHom_Y (l : m = a+c) (r : n = b+d)
    {x x' : WebComplexes .special a b} {y y' : WebComplexes .special c d}
    (h : NonnegHom x x') (k : NonnegHom y y') :
    NonnegHom (juxtapose l r x y) (juxtapose l r x' y') :=
  (nonnegHom_box h k).image (sideFunctor l r .special).mapCohomology
    ((WebSector.Full.together l r).classes _ _)

lemma gradedBrick_Y (l : m = a+c) (r : n = b+d)
    {x : WebComplexes .special a b} {y : WebComplexes .special c d}
    (h : GradedBrick x) (k : GradedBrick y) :
    GradedBrick (juxtapose l r x y) :=
  (gradedBrick_box h k).image (sideFunctor l r .special).mapCohomology
    ((WebSector.Full.together l r).classes _ _) (mapFunctor_one ..)

namespace MovingBoundary

variable {p q : Boundary} {s : Ends A} (u : MovingBoundary s p) (v : MovingBoundary s q)

def reductionIso (x : SectorAt p q) :
    HomologyIso (juxtapose u.lo v.lo (reduce x) (unitComplex _ _))
      (reduce (u.whiskered v false x)) :=
  ((sideIsos _ _ (identityIso _) (reduceUnitIso _)).trans (reduceSideIso u.lo v.lo x
        (unitComplex _ _))).trans
    (reduceIso (removeInitialConnectors u.connectors v.connectors (u.endpoints v x false)).symm)

lemma nonnegHom_whiskered {x x' : SectorAt p q} (h : NonnegHom (reduce x) (reduce x')) :
    NonnegHom (u.whiskered v false x) (u.whiskered v false x') :=
  ((nonnegHom_Y u.lo v.lo h gradedBrick_I.2.1).turn (u.reductionIso v x) (u.reductionIso v x')).lift

lemma gradedBrick_whiskered {x : SectorAt p q} (h : GradedBrick (reduce x)) :
    GradedBrick (u.whiskered v false x) :=
  ((gradedBrick_Y u.lo v.lo h gradedBrick_I).turn (u.reductionIso v x)).lift

end MovingBoundary

end

section

open Generators

section

variable {S T : Morita.BundledCategory}

private lemma line_bound {x y : S} (h : NonnegHom x y) :
    CategoryTheory.DG.Height.cohomological.Concentrated (S.homComplex x y) :=
  fun d f g ne => by
    by_contra n
    exact ne (h d f g n).1

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.ArrowUnit

lemma enhancement_pure {J : Type} (F G : S ⥤₀ T) {s : J → S}
    (gen : S.Generates s) (small : ∀ i j, NonnegHom (s i) (s j))
    (big : ∀ i j, NonnegHom (F.obj (s i)) (F.obj (s j)))
    (p : ∀ i, T.Iso (F.obj (s i)) (G.obj (s i)))
    (h : ∀ i j (f : S.cohomology (s i) (s j)), Square (p i) (p j) (F.mapCohomology f)
        (G.mapCohomology f)) :
    ∃! q, HasEnhancedIso F G q ∧ ∀ i, q (s i) = p i := by
  obtain ⟨t, ⟨v, g⟩, uniq⟩ := MarkedDG.comparison_pure .cohomological F.toMarked G.toMarked gen
    (fun i j => (line_bound (small i j)).below)
    (fun i j => (line_bound ((big i j).turn (.refl ..) (p j))).above) p
    (fun i j f => by rw [HasEnhancedIso.named_map, HasEnhancedIso.named_map]; exact Eq.symm (h i j f))
  choose q hq using v.representsIso
  refine ⟨q, ⟨v.congr (fun i => (hq i).symm),
    fun i => ofIso_inj ((hq (s i)).trans (g i))⟩, ?_⟩
  rintro q' ⟨v', e⟩
  have k := uniq (fun x => ofIso (q' x)) ⟨v', fun i => congrArg ofIso (e i)⟩
  exact funext fun x => ofIso_inj ((congrFun k x).trans (hq x).symm)

end

abbrev generators (p q : Boundary) := generatorData.array p q

namespace MovingBoundary

variable {p q : Boundary} {s : Ends A}
variable (L' : MovingBoundary s p) (R' : MovingBoundary s q)

abbrev EndpointTransport (x : SectorAt p q) :=
  HomologyIso (L'.whiskered R' false x) (L'.whiskered R' true x)

lemma star_natural (o : GeneratingFamily p q) (i j : o.Index)
    (f : HomologyMap (tangleComplex (o.tangle i)) (tangleComplex (o.tangle j))) :
    Square (L'.transport R' (o.tangle i)) (L'.transport R' (o.tangle j))
      ((L'.whiskeredFn R' false).mapCohomology f)
      ((L'.whiskeredFn R' true).mapCohomology f) := by
  have hf : f ∈ Submodule.span ℂ
      (Set.range (fun m : BasedMovie (o.tangle i) (o.tangle j) => m.formalMap)) := by
    rw [o.span]; trivial
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m, rfl⟩ := h
    rw [h_whiskeredFn, h_whiskeredFn]
    exact L'.transport_square R' m
  | zero => simp [Square]
  | add _ _ _ _ h k =>
    unfold Square at *
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, h, k]
  | smul _ _ _ h =>
    unfold Square at *
    rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, h]

lemma exists_solution (o : GeneratingFamily p q) :
    ∃! k, CategoryTheory.DG.HasEnhancedIso (L'.whiskeredFn R' false) (L'.whiskeredFn R' true) k ∧
      ∀ i : o.Index, k (tangleComplex (o.tangle i)) = L'.transport R' (o.tangle i) :=
  enhancement_pure (L'.whiskeredFn R' false) (L'.whiskeredFn R' true)
    (s := fun i => tangleComplex (o.tangle i))
    (GeneratedByCones.generates o.gen) o.formal (fun i j => L'.nonnegHom_whiskered R'
        (o.special i j))
    (fun i => L'.transport R' (o.tangle i)) (L'.star_natural R' o)

def normalizedTransport : ∀ x, L'.EndpointTransport R' x :=
  (L'.exists_solution R' (Motion.generators p q)).exists.choose

lemma normalizedTransport_via :
    CategoryTheory.DG.HasEnhancedIso (L'.whiskeredFn R' false) (L'.whiskeredFn R' true)
      (L'.normalizedTransport R') :=
  (L'.exists_solution R' (Motion.generators p q)).exists.choose_spec.1

lemma normalizedTransport_star (i : (Motion.generators p q).Index) :
    L'.normalizedTransport R' (tangleComplex ((Motion.generators p q).tangle i)) =
      L'.transport R' ((Motion.generators p q).tangle i) :=
  (L'.exists_solution R' (Motion.generators p q)).exists.choose_spec.2 i

lemma normalizedTransport_natural {x y : SectorAt p q} (f : HomologyMap x y) :
    Square (L'.normalizedTransport R' x) (L'.normalizedTransport R' y)
      (L'.whiskeredMap R' false f) (L'.whiskeredMap R' true f) := by
  rw [← h_whiskeredFn, ← h_whiskeredFn]
  exact L'.normalizedTransport_via R' |>.natural f

end MovingBoundary

end

section

open Generators

section

variable {S : Morita.BundledCategory} {x y x' y' : S}

/-- Scalar test. -/
def Proportional (p q : S.Iso x y) : Prop :=
  ∃ z : ℂ, p.val = z • q.val

variable {p q : S.Iso x y} {p' q' : S.Iso x' y'}

lemma Proportional.transfer {u : S.Iso x x'} {v : S.Iso y y'}
    (h : Commutes u v p p') (k : Commutes u v q q') (m : Proportional p q) :
    Proportional p' q' := by
  obtain ⟨z, hz⟩ := m
  refine ⟨z, ?_⟩
  rw [← h.square.transportHom, hz, map_smul, k.square.transportHom]

lemma proportional_gradedBrick (h : GradedBrick x) (p q : S.Iso x y) :
    Proportional p q := by
  obtain ⟨z, hz⟩ := h.2.2 _ (p.trans q.symm).degree
  change q.inv ⋄ p.val = z • S.underlying.one x at hz
  exact ⟨z, by rw [← q.val_inv_mul p.val, hz, map_smul, Morita.cohomComp_id]⟩

lemma proportional_after_hit {f : S.cohomology x x'} {g : S.cohomology y y'}
    (h : p.Square p' f g) (k : q.Square q' f g)
    (e : p = q) (n : f ≠ 0) (m : Proportional p' q') :
    p' = q' := by
  subst p
  obtain ⟨z, m⟩ := m
  have nz : q'.val ⋄ f ≠ 0 := fun hz =>
    n ((q'.cancel_val_left ..).mp (hz.trans (map_zero _).symm))
  have v := h.eqn.trans k.eqn.symm
  rw [m, map_smul, LinearMap.smul_apply] at v
  have z1 : z = 1 := smul_left_injective ℂ nz (v.trans (one_smul ..).symm)
  exact val_inj.mp (m.trans (by rw [z1, one_smul]))

end

lemma eq_if_empty {S T : Morita.BundledCategory} {J : Type} {s : J → S} (gen : S.Generates s)
    (h : ¬Nonempty J) (F : S ⥤₀ T) (x : S) (y : T) (p q : T.Iso (F.obj x) y) :
    p = q := by
  have hx : Subsingleton (S.cohomology x x) :=
    gen (S.yoneda x) (fun i => (h ⟨i⟩).elim) x
  have n : T.underlying.one (F.obj x) = 0 :=
    (mapFunctor_one F x).symm.trans
      ((congrArg F.mapCohomology (hx.allEq _ 0)).trans (map_zero _))
  apply val_inj.mp
  rw [← Morita.cohomComp_id p.val, ← Morita.cohomComp_id q.val, n, map_zero, map_zero]

namespace MovingBoundary

variable {p q : Boundary} {s : Ends A}
variable (u : MovingBoundary s p) (v : MovingBoundary s q)

lemma normalizedTransport_mask_any {x y : SectorAt p q} (f : HomologyIso x y) :
    Commutes (u.normalizedTransport v x) (u.normalizedTransport v y) (u.whiskeredIso v false f)
      (u.whiskeredIso v true f) := by
  apply Commutes.via
  rw [← i_whiskeredFn, ← i_whiskeredFn, mapFunctor_val, mapFunctor_val]
  exact (u.normalizedTransport_via v).natural _

def AgreesOnRod (x : MovieMap.BasedTangle p q) : Prop :=
  u.normalizedTransport v (tangleComplex x) = u.transport v x

lemma follows_iso {x y : MovieMap.BasedTangle p q} (f : HomologyIso (tangleComplex x)
      (tangleComplex y))
    (h : Commutes (u.transport v x) (u.transport v y) (u.whiskeredIso v false f)
        (u.whiskeredIso v true f))
    (k : u.AgreesOnRod v y) : u.AgreesOnRod v x := by
  have g := (u.normalizedTransport_mask_any v f).flip
  unfold AgreesOnRod at k
  rw [k] at g
  exact g.unique h.flip

lemma boundaryDetermined_whiskered {x y : MovieMap.BasedTangle p q} (m : BasedMovie x y)
    (h : m.BoundaryDetermined) :
    u.whiskeredMap v false (m.mapAtBase .formal) ≠ 0 := by
  have n := (u.removeInitialConnectors_via v).natural (m.mapAtBase .formal)
  rw [h_whiskeredFn, h_endpointsFn] at n
  exact n.zero_iff.not.mpr (u.boundaryDetermined v m h false)

lemma proportional_test (x : MovieMap.BasedTangle p q)
    (h : Proportional (u.normalizedTransport v (tangleComplex x)) (u.transport v x)) :
    u.AgreesOnRod v x := by
  let o := Motion.generators p q
  by_cases ne : Nonempty o.Index
  case neg =>
    exact eq_if_empty (S := SectorAt p q) (s := fun i => tangleComplex (o.tangle i))
      (GeneratedByCones.generates o.gen) ne (u.whiskeredFn v false) _ _ _ _
  obtain ⟨i⟩ := ne
  obtain ⟨y, x', m, ay, ax, n⟩ := generatorData.connect (o.tangle i) x
  have hy : u.AgreesOnRod v y :=
    u.follows_iso v _ (u.transport_frameChange v ay.mask.symm) (u.normalizedTransport_star v i)
  apply u.follows_iso v _ (u.transport_frameChange v ax.mask)
  apply proportional_after_hit (u.normalizedTransport_natural v _) (u.transport_square v m) hy
    (u.boundaryDetermined_whiskered v m n)
  exact h.transfer (u.normalizedTransport_mask_any v _).flip
    (u.transport_frameChange v ax.mask).flip

lemma match_gradedBrick (x : MovieMap.BasedTangle p q) (h : BrickAtBothBases x) :
    u.AgreesOnRod v x :=
  u.proportional_test v x (proportional_gradedBrick (u.gradedBrick_whiskered v h.2) ..)

end MovingBoundary

end

section

private lemma cancel_square {S : Morita.BundledCategory} {x y z x' y' z' : S}
    {a : S.Iso x y} {b : S.Iso y z}
    {a' : S.Iso x' y'} {b' : S.Iso y' z'}
    {p : S.Iso x x'} {q : S.Iso y y'} {r : S.Iso z z'}
    (h : Commutes a a' p q) (k : Commutes (a.trans b) (a'.trans b') p r) :
    Commutes b b' q r := by
  have e := h.reverse.trans k
  rwa [symm_trans_trans, symm_trans_trans] at e

namespace MovingBoundary

variable {p q r : Boundary} {s : Ends A}
variable (u : MovingBoundary s p) (v : MovingBoundary s q) (w : MovingBoundary s r)

lemma whiskeredIso_val (i : Bool) {x y : SectorAt p q} (f : HomologyIso x y) :
    (u.whiskeredIso v i f).val = u.whiskeredMap v i f.val := by
  cases i <;> rfl

lemma match_link {x y : BasedTangle p q} (h : Isotopic x y) (k : u.AgreesOnRod v y) :
    u.AgreesOnRod v x := by
  obtain ⟨m⟩ := h
  refine u.follows_iso v (m.isotopy.transportAtBase .formal) ?_ k
  apply Commutes.via
  rw [whiskeredIso_val, whiskeredIso_val, Isotopy.transportAtBase_val]
  exact u.transport_square v m.toBasedMovie

def comparisonCross (x : SectorAt p q) (y : SectorAt q r) :
    u.EndpointTransport w (stack x y) :=
  (u.whiskeredStackIso v w false x y).symm.trans
    ((stackIsos (u.normalizedTransport v x) (v.normalizedTransport w y)).trans
        (u.whiskeredStackIso v w true x y))

lemma comparison_via :
    CategoryTheory.DG.HasEnhancedIso
      (stackFunctor _ ≫₀ u.whiskeredFn w false)
      (stackFunctor _ ≫₀ u.whiskeredFn w true)
      (fun x => u.comparisonCross v w x.1 x.2) := by
  have h := ((u.normalizedTransport_via v).box (v.normalizedTransport_via w)).post (stackFunctor _)
  exact (u.whiskeredStackIso_via v w false).symm.trans (h.trans (u.whiskeredStackIso_via v w true))

lemma comparison_proportional (x : SectorAt p q) (y : SectorAt q r) :
    Proportional (u.normalizedTransport w (stack x y)) (u.comparisonCross v w x y) := by
  obtain ⟨z, hz⟩ := enhancement_ratio (u.scalarEndos_pre w dotRigid_stack)
    ((u.normalizedTransport_via w).pre (stackFunctor _))
    (u.comparison_via v w)
  exact ⟨z, hz (x, y)⟩

lemma comparison_match {x : BasedTangle p q} {y : BasedTangle q r}
    (h : u.AgreesOnRod v x) (k : v.AgreesOnRod w y) :
    Commutes
      (u.whiskeredIso w false (spliceRod x y))
      (u.whiskeredIso w true (spliceRod x y))
      (u.comparisonCross v w (tangleComplex x) (tangleComplex y))
      (u.transport w (x.stack y .mid)) := by
  have hs := u.transport_stack v w x y
  unfold tangleStackIso at hs
  refine cancel_square ?_ hs
  unfold AgreesOnRod at h k
  unfold Commutes comparisonCross
  rw [trans_symm_trans, h, k]

lemma match_stack {x : BasedTangle p q} {y : BasedTangle q r}
    (h : u.AgreesOnRod v x) (k : v.AgreesOnRod w y) :
    u.AgreesOnRod w (x.stack y .mid) :=
  u.proportional_test w _
    ((u.comparison_proportional v w (tangleComplex x) (tangleComplex y)).transfer
      (u.normalizedTransport_mask_any w (spliceRod x y)).flip (u.comparison_match v w h k))

private lemma agreesOnRod_all (s : Ends A) :
    ∀ {p q : Boundary} (x : BasedTangle p q) (u : MovingBoundary s p) (v : MovingBoundary s q),
      u.AgreesOnRod v x := by
  apply Generators.generatorData.all
  · intro p q x y h k u v
    exact u.match_link v h (k u v)
  · intro p q r x y z e h k u w
    obtain rfl : z = x.stack y AdjacentIntervals.mid := BasedTangle.ext (congrArg Tangle.field e)
    exact u.match_stack (normal s q) w (h _ _) (k _ _)
  · intro p q x h u v
    exact u.match_gradedBrick v x h

theorem normalizedTransport_eq (x : BasedTangle p q) :
    u.normalizedTransport v (tangleComplex x) = u.transport v x :=
  agreesOnRod_all s x u v

end MovingBoundary

end

section

private lemma null_line (ha : a = 0) (u : WebSector.Matching a a) :
    u.web = WebSector.through a := by
  subst a
  obtain ⟨e, ok, pl⟩ := u
  obtain rfl : e = Equiv.refl _ := by
    apply Equiv.ext
    rintro (⟨j,_⟩|⟨j,_⟩)
    · exact Fin.elim0 j
    · exact Fin.elim0 j
  rfl

private lemma boundaryDegree_empty : boundaryDegree SignedDisk.emptyBoundary = 0 := by
  simpa using (gl 0).symm

lemma loop_gen (t : WebSector.Base) :
    (ClosedComplexes t).Generates (fun _ : Unit => unitComplex t
        (boundaryDegree SignedDisk.emptyBoundary)) := by
  intro M h
  apply WebSector.matching_generates (boundaryDegree SignedDisk.emptyBoundary)
    (boundaryDegree SignedDisk.emptyBoundary) t M
  intro i
  change Subsingleton (Morita.Bimodule.cohomology M () (WebSector.webObject i.web t))
  rw [null_line boundaryDegree_empty i]
  exact h ()

private lemma outer_scalar {W : Cochain} {x y z : Morita.Cohomology W} (hx : x ≠ 0)
    (h : Morita.crossProduct y x = Morita.crossProduct x z) :
    ∃ c : ℂ, y = c • x := by
  have t : TensorProduct.tmul ℂ y x = TensorProduct.tmul ℂ x z :=
    Morita.Kunneth.tensorComparison_bijective.injective h
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let r : Morita.Cohomology W →ₗ[ℂ] Morita.Cohomology W →ₗ[ℂ] Morita.Cohomology W :=
    f.smulRight LinearMap.id
  have p := congrArg (TensorProduct.lift r.flip) t
  rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul] at p
  change f x • y = f z • x at p
  rw [hf, one_smul] at p
  exact ⟨_, p⟩

private lemma scalar_for {S : Morita.BundledCategory} (u : S) (n : S.one u ≠ 0)
    (F : S.tensorProduct S ⥤₀ S) (inj : Injective (F.mapCohomology (x := (u, u)) (y := (u, u))))
    {p} (h : CategoryTheory.DG.HasEnhancedIso (tensorLeft u ≫₀ F) (idFunctor S) p)
    (f : S.cohomology u u) :
    ∃ c : ℂ, f = c • S.one u := by
  let v : S.Iso (F.obj (u, u)) u := p u
  let g := v.transportHom v (F.mapCohomology₂ f (S.one u))
  apply outer_scalar (z := g) n
  apply inj
  have hh := h.natural g
  rw [h_fixL, cohomology_idFunctor] at hh
  exact (v.transportHom_bijective v).injective hh.transportHom.symm

lemma loop_scalar (f : HomologyMap (unitComplex .special (boundaryDegree SignedDisk.emptyBoundary))
      (unitComplex .special (boundaryDegree SignedDisk.emptyBoundary))) :
    ∃ c : ℂ, f = c • identityMap (unitComplex .special
        (boundaryDegree SignedDisk.emptyBoundary)) := by
  revert f
  rw [boundaryDegree_empty]
  exact scalar_for (unitComplex .special 0) gradedBrick_I.1
    (sideFunctor (zero_add 0).symm (zero_add 0).symm _)
    (((WebSector.Full.together (zero_add 0).symm (zero_add 0).symm).classes ..).injective)
    CategoryTheory.DG.HasEnhancedIso.verticalLeft

end

section

abbrev startPath (a : WebSector.BoundaryDegree) (t : WebSector.Base) :
    ClosedComplexes t ⥤₀ WebComplexes t a a :=
  tensorRight (unitComplex t a) ≫₀ sideFunctor (gl a) (gl a) t

abbrev fall (a : WebSector.BoundaryDegree) (t : WebSector.Base) :
    ClosedComplexes t ⥤₀ WebComplexes t a a :=
  tensorLeft (unitComplex t a) ≫₀ sideFunctor (gr a) (gr a) t

private lemma scalar_nat {S T : Morita.BundledCategory} {x : S}
    (F G : S ⥤₀ T) (u : T.Iso (F.obj x) (G.obj x))
    (f : S.cohomology x x) (h : ∃ c : ℂ, f = c • S.one x) :
    Square u u (F.mapCohomology f) (G.mapCohomology f) := by
  obtain ⟨c, rfl⟩ := h
  rw [map_smul, map_smul, mapFunctor_one, mapFunctor_one]
  change u.val ⋄ (c • T.underlying.one _) = (c • T.underlying.one _) ⋄ u.val
  rw [map_smul, map_smul, LinearMap.smul_apply, Morita.cohomComp_id, Morita.id_cohomComp]

lemma exists_normalizedSlide (a : WebSector.BoundaryDegree) :
    ∃! k, CategoryTheory.DG.HasEnhancedIso (startPath a .special) (fall a .special) k ∧
      ∀ _i : Unit, k (unitComplex _ _) = emptySlide .special a :=
  enhancement_pure (startPath a .special) (fall a .special) (loop_gen .special)
    (fun _ _ => gradedBrick_I.2.1)
    (fun _ _ => nonnegHom_Y _ _ gradedBrick_I.2.1 gradedBrick_I.2.1)
    (fun _ => emptySlide .special a)
    (fun _ _ f => scalar_nat (startPath a .special) (fall a .special)
      (emptySlide .special a) f (loop_scalar f))

/-- Enhanced choice normalized on the one generator. -/
def normalizedSlide (a : WebSector.BoundaryDegree) : NaturalUnitSlide .special a where
  turn := (exists_normalizedSlide a).exists.choose
  square f := by
    have h := (exists_normalizedSlide a).exists.choose_spec.1.natural f
    erw [h_fixR, h_fixL] at h
    exact h

lemma normalizedSlide_via (a : WebSector.BoundaryDegree) :
    CategoryTheory.DG.HasEnhancedIso (startPath a .special) (fall a .special)
      (normalizedSlide a).turn :=
  (exists_normalizedSlide a).exists.choose_spec.1

lemma normalizedSlide_unit (a : WebSector.BoundaryDegree) :
    (normalizedSlide a).turn (unitComplex _ _) = emptySlide .special a :=
  (exists_normalizedSlide a).exists.choose_spec.2 ()

lemma normalizedSlide_frame {x y : ClosedComplexes .special} (f : HomologyIso x y) :
    Commutes
      (sideIsos (gl a) (gl a) f (identityIso (unitComplex _ a)))
      (sideIsos (gr a) (gr a) (identityIso (unitComplex _ a)) f)
      ((normalizedSlide a).turn x)
      ((normalizedSlide a).turn y) :=
  (Commutes.via ((normalizedSlide a).square f.val)).flip

lemma normalizedSlide_emptyLoop (u : Ends A) :
    (normalizedSlide (boundaryDegree A)).turn (emptyLoop.value .special) =
      slidePastUnit .special emptyLoop u := by
  have h := normalizedSlide_frame (a := boundaryDegree A) (BaseChange.strand .special Ends.empty)
  erw [normalizedSlide_unit] at h
  exact h.reverse.unique (slidePastUnit_emptyLoop .special u).reverse

end

lemma reduceAbove_via (a : WebSector.BoundaryDegree) :
    CategoryTheory.DG.HasEnhancedIso (reductionFunctor ≫₀ fall a .special)
      (fall a .formal ≫₀ reductionFunctor) (reduceAbove a) := by
  refine .of_representatives (fun x =>
    (sideLifts (gr a) (gr a) (.ofStrictIso (reduceUnit a)) (.refl (x := reduce x))).trans
      (.ofStrictIso (reduceSide _ _ (unitComplex _ _) x))) ?_
  intro x y f
  have h :=
    (IsoRepresentative.Square.fixed (.ofStrictIso (reduceUnit a))).map₂
      (sideFunctor (gr a) (gr a) .special)
    (IsoRepresentative.Square.refl (CategoryTheory.TwistedComplex.map reductionFunctor f))
  unfold fall
  rw [map_comp, map_fixL, map_comp, map_fixL]
  refine h.trans ?_
  have k := reduceSide_nat (gr a) (gr a) (CategoryTheory.TwistedComplex.unit _ (unitComplex _ a)) f
  rw [CategoryTheory.TwistedComplex.map_unit] at k
  exact k

lemma reduceBelow_via (a : WebSector.BoundaryDegree) :
    CategoryTheory.DG.HasEnhancedIso (reductionFunctor ≫₀ startPath a .special)
      (startPath a .formal ≫₀ reductionFunctor) (reduceBelow a) := by
  refine .of_representatives (fun x =>
    (sideLifts (gl a) (gl a) (.refl (x := reduce x)) (.ofStrictIso (reduceUnit a))).trans
      (.ofStrictIso (reduceSide _ _ x (unitComplex _ _)))) ?_
  intro x y f
  have h :=
    (IsoRepresentative.Square.refl (CategoryTheory.TwistedComplex.map reductionFunctor f)).map₂
      (sideFunctor (gl a) (gl a) .special)
    (IsoRepresentative.Square.fixed (.ofStrictIso (reduceUnit a)))
  unfold startPath
  rw [map_comp, map_fixR, map_comp, map_fixR]
  refine h.trans ?_
  have k := reduceSide_nat (gl a) (gl a) f (CategoryTheory.TwistedComplex.unit _ (unitComplex _ a))
  rw [CategoryTheory.TwistedComplex.map_unit] at k
  exact k

private lemma corner {S : Morita.BundledCategory} {x y z w : S} {a : S.Iso x z} {b : S.Iso y w}
    {c : S.Iso x y} {d : S.Iso z w}
    (h : Commutes a b c d) :
    a.symm.trans (c.trans b) = d := by rw [h.eqn,symm_trans_trans]

open MovingBoundary

def formalUnitSlide (u : Ends A) (x : ClosedComplexes .formal) : UnitSlide (boundaryDegree A) x :=
  (removeEmptyConnectors u x false).symm.trans
    (((zero u).normalizedTransport (zero u) x).trans (removeEmptyConnectors u x true))

lemma formalUnitSlide_via (u : Ends A) :
    CategoryTheory.DG.HasEnhancedIso (startPath (boundaryDegree A) .formal)
      (fall (boundaryDegree A) .formal) (formalUnitSlide u) :=
  (removeEmptyConnectors_via false u).symm.trans
    (((zero u).normalizedTransport_via (zero u)).trans (removeEmptyConnectors_via true u))

lemma formalUnitSlide_agrees (u : Ends A) (x : BasedTangle Boundary.empty Boundary.empty) :
    formalUnitSlide u (tangleComplex x) = slidePastUnit .formal x.toTangle u := by
  unfold formalUnitSlide
  erw [normalizedTransport_eq]
  exact corner (transport_slidePastUnit u x)

def reduceSlide (u : Ends A) (x : ClosedComplexes .formal) :
    UnitSlide (boundaryDegree A) (reduce x) :=
  (reduceBelow _ x).trans ((reduceIso (formalUnitSlide u x)).trans (reduceAbove _ x).symm)

lemma reduceSlide_via (u : Ends A) :
    CategoryTheory.DG.HasEnhancedIso
      (reductionFunctor ≫₀ startPath (boundaryDegree A) .special)
      (reductionFunctor ≫₀ fall (boundaryDegree A) .special)
      (reduceSlide u) :=
  (reduceBelow_via _).trans (((formalUnitSlide_via u).post reductionFunctor).trans
      (reduceAbove_via _).symm)

lemma reduceSlide_slidePastUnit (u : Ends A) (x : BasedTangle Boundary.empty Boundary.empty) :
    reduceSlide u (tangleComplex x) = slidePastUnit .special x.toTangle u := by
  unfold reduceSlide
  rw [formalUnitSlide_agrees]
  exact corner (reduce_slidePastUnit x.toTangle u).reverse

private lemma on_like {S T : Morita.BundledCategory} {F G : S ⥤₀ T} {m n}
    (h : CategoryTheory.DG.HasEnhancedIso F G m) (k : CategoryTheory.DG.HasEnhancedIso F G n)
    {x y : S} (e : S.Iso x y) (he : m y = n y) : m x = n x := by
  have f : Commutes (e.mapFunctor F) (e.mapFunctor G) (m x) (m y) :=
    (Commutes.via (h.natural e.val)).flip
  rw [he] at f
  exact f.unique (Commutes.via (k.natural e.val)).flip

open Generators

private lemma loop_detect {S : Morita.BundledCategory} {F G : ClosedComplexes .formal ⥤₀ S} {m n}
    (h : CategoryTheory.DG.HasEnhancedIso F G m) (k : CategoryTheory.DG.HasEnhancedIso F G n)
    (big : GradedBrick (F.obj (unitComplex _ _)))
    (e : m (emptyLoop.value .formal) = n (emptyLoop.value .formal)) :
    m = n :=
  let u := enhancement_pure F G (loop_gen .formal)
    (fun _ _ => gradedBrick_I.2.1) (fun _ _ => big.2.1)
    (fun _ => n _) (fun _ _ f => k.natural f)
  u.unique ⟨h, fun _ => on_like h k (BaseChange.strand .formal Ends.empty) e⟩
    ⟨k, fun _ => rfl⟩

lemma normalizedSlide_reduceSlide (u : Ends A) (x : ClosedComplexes .formal) :
    (normalizedSlide (boundaryDegree A)).turn (reduce x) = reduceSlide u x := by
  refine congrFun (loop_detect ((normalizedSlide_via (boundaryDegree A)).pre reductionFunctor)
      (reduceSlide_via u) ?_ ?_) x
  · exact gradedBrick_Y (gl _) (gl _) (gradedBrick_I.turn (reduceUnitIso _)) gradedBrick_I
  · exact (normalizedSlide_emptyLoop u).trans (reduceSlide_slidePastUnit u
        Boundary.empty.strand).symm

theorem normalizedSlide_agreesOnTangles (u : Ends A) :
    (normalizedSlide (boundaryDegree A)).AgreesOnTangles u :=
  fun x => ((normalizedSlide_reduceSlide u (tangleComplex x)).trans
      (reduceSlide_slidePastUnit u x)).symm

def closedSlideMaps : ClosedSlide :=
  NaturalUnitSlide.closedSlide normalizedSlide normalizedSlide_agreesOnTangles

end

end OAI.Geometry.Skein.SignedDisk.Motion
