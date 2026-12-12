import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.BigradedDG.Morita.GradedLines
import OAI.CategoryTheory.BigradedDG.Morita.ThickGeneration
import OAI.CategoryTheory.DGCat.BarComparison

/-!
The perfect hull identifies generation with membership in the thick closure and transports
constructions from generators.
-/

/-! ## Thick closure via module detection -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function
open DGCat

section collapse
variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {i : I} {k : K}

open DGCat.GradedTriangles.BarComparison

lemma exists_barPairing (p : GradedTriangles.HasTriangles B.toCategory)
    (u : (P ⊚ Q).cohomology i k) :
    ∃ j, ∃ x : P.cohomology i j, ∃ y : Q.cohomology j k, Homogeneous 0 x ∧ x ⋈ y = u := by
  obtain ⟨a, h⟩ :=
    BarHomology.surjective_comparison p (P.underlying.right i) (Q.underlying.left k) (P.unital.a i)
      (Q.unital.b k) u
  obtain ⟨j, x, y, gx, rfl⟩ := Bigraded.TriangleCategory.Coend.exists_pair_degree_zero _ _ a
  exact ⟨j, x, y, (Bigraded.hasDegree_iff_mem ..).mp gx,
      (comparison_pair p _ _ _ _ _ _ _).symm.trans h⟩

lemma Homogeneous.exists_barPairing (p : GradedTriangles.HasTriangles B.toCategory) {d}
    {u : (P ⊚ Q).cohomology i k} (g : Homogeneous d u) :
    ∃ j, ∃ x : P.cohomology i j, ∃ y : Q.cohomology j k, Homogeneous 0 x ∧ Homogeneous d y ∧ x ⋈ y =
      u := by
  obtain ⟨j, x, y, gx, h⟩ := Morita.exists_barPairing p u
  obtain ⟨z, gz, k⟩ := Homogeneous.exists_lift (r := 0) (d := d) (Morita.barPairing x)
    (fun {d _} e => add_comm 0 d ▸ gx.barPairing e)
    (by rwa [add_zero])
    ⟨y, h⟩
  exact ⟨j, x, z, gx, gz, k⟩

end collapse

namespace BundledCategory

attribute [local irreducible] perf inject perfMap

variable {S T : BundledCategory} {P : S → Prop} {x : S}

lemma BuiltFrom.strictFunctor (F : S ⥤₀ T) {Q : T → Prop}
    (h : S.BuiltFrom P x) (atom : ∀ i, P i → T.BuiltFrom Q (F.obj i)) :
    T.BuiltFrom Q (F.obj x) :=
  fun M g => h (M.resR F) (fun i p => atom i p M g)

lemma BuiltFrom.retract_of_pretri (F : T ⥤₀ S) (ff : (toQuasiFunctor F).FullyFaithful)
    (p : GradedTriangles.HasTriangles T.dgCategory)
    (h : S.BuiltFrom (Set.range F.obj) x) :
    ∃ i, Nonempty (S.Retract x (F.obj i)) := by
  let e := S.underlying.diagonal.returnMap F
  have b : Bijective (e.mapCohomology (i := x) (j := x)) := h.test e x (by
    rintro _ ⟨i, rfl⟩
    exact mapH_bijective _ (S.underlying.diagonal.returnMap_quasi F ff x i))
  obtain ⟨i, a, k, ga, gk, eq⟩ :=
    ((e.mapCohomology.inv b).map_degree (S.underlying.one_degree x)).exists_barPairing p
  have v : e.mapCohomology (a ⋈ k) = S.underlying.one x := by erw [eq,CohomologyMap.apply_inv]
  exact ⟨i, ⟨⟨k, a, gk, ga, ((S.underlying.diagonal.returnBalancedPairing F).barPairing a
          k).symm.trans v⟩⟩⟩

lemma BuiltFrom.image_perf (F : T ⥤₀ S) (ff : (toQuasiFunctor F).FullyFaithful)
    {Q : S.perf → Prop}
    (h : S.BuiltFrom (Set.range F.obj) x)
    (atom : ∀ i, Q (S.inject.obj (F.obj i))) :
    S.perf.Thick Q (S.inject.obj x) := by
  have v (i : T) : S.inject.obj (F.obj i) = (perfMap F).obj (T.inject.obj i) :=
    congrArg (fun G : T ⥤₀ S.perf => G.obj i) (inject_natural F)
  have g : S.perf.BuiltFrom (Set.range (perfMap F).obj) (S.inject.obj x) :=
    h.strictFunctor S.inject (by
      rintro _ ⟨i, rfl⟩
      rw [v]; exact .of ⟨_, rfl⟩)
  obtain ⟨j, ⟨p⟩⟩ := g.retract_of_pretri _ (perfMap_fullyFaithful F ff) T.perfPretri
  refine .retract p ((strictFunctor_exact (perfMap F)).thick (T.perfThick j) ?_)
  rintro _ ⟨i, rfl⟩
  exact .of ((congrArg Q (v i)).mp (atom i))

lemma pick_fullyFaithful {I : Type} (S : BundledCategory) (f : I → S) :
    (toQuasiFunctor (S.underlying.inclusionFunctor f)).FullyFaithful :=
  (toQuasiFunctor_fullyFaithful_iff _).mpr fun _ _ => CochainMap.quasiIso_id _

lemma BuiltFrom.perfThick (h : S.BuiltFrom P x) :
    S.perf.Thick (fun y => ∃ i, P i ∧ S.inject.obj i = y) (S.inject.obj x) := by
  let f : Subtype P → S := Subtype.val
  let F : (S.underlying.restrict f).bundled ⥤₀ S := S.underlying.inclusionFunctor f
  refine BuiltFrom.image_perf F (S.pick_fullyFaithful f) ?_ (fun i => ⟨i.val, i.property, rfl⟩)
  exact h.mono fun i p => ⟨⟨i, p⟩, rfl⟩

lemma BuiltFrom.thick (h : S.BuiltFrom P x) (d : S.IsComplete) : S.Thick P x := by
  obtain ⟨y, u, v⟩ :=
    (strictFunctor_exact S.inject).liftThick (P := P) d S.inject_fullyFaithful h.perfThick (by
    rintro _ ⟨i, p, rfl⟩; exact ⟨i, .of p, .refl ..⟩)
  exact u.isomorphic (Isomorphic.lift (F := S.embed) S.inject_fullyFaithful v.symm)

lemma builtFrom_iff (d : S.IsComplete) : S.BuiltFrom P x ↔ S.Thick P x :=
  ⟨fun h => h.thick d, Thick.builtFrom⟩

lemma generates_iff_thick {I : Type*} (d : S.IsComplete) (f : I → S) :
    S.Generates f ↔ ∀ x, S.Thick (Set.range f) x :=
  generates_iff.trans (forall_congr' fun _ => builtFrom_iff d)

lemma Generates.thick {I : Type*} {f : I → S} (g : S.Generates f) (d : S.IsComplete) :
    ∀ x, S.Thick (Set.range f) x :=
  (generates_iff_thick d f).mp g

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita

/-!
## Build and thick closure

Arbitrary-degree transport of `FormsTriangle`, `GeneratedInDegrees`.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T : BundledCategory} {x y z x' y' z' : S} {d : Degree}

lemma FormsTriangle.isomorphic (t : S.FormsTriangle x y z) (a : S.Isomorphic x x')
    (b : S.Isomorphic y y') (c : S.Isomorphic z z') :
    S.FormsTriangle x' y' z' := by
  obtain ⟨_, _, _, u⟩ := t.perfectTriangle
  exact (u.conjugate a.some b.some c.some).formsTriangle

lemma FormsTriangle.strictFunctor_iff (F : S ⥤₀ T) (ff : (toQuasiFunctor F).FullyFaithful) :
    T.FormsTriangle (F.obj x) (F.obj y) (F.obj z) ↔ S.FormsTriangle x y z := by
  refine ⟨fun t => ?_, (strictFunctor_exact F).formsTriangle⟩
  obtain ⟨f, _, _, u⟩ := t.perfectTriangle
  obtain ⟨f, rfl⟩ := (ff x y).2 f
  exact ((Cofiber.strictFunctor_iff F ff).mp u.cofiber).formsTriangle

open ShiftedRepresentable

private def includeDegree (S : BundledCategory) (d : Degree) :
    S ⥤₀ lineCategory.bundled.tensorProduct S :=
  lineCategory.rightFactor S.underlying d

private lemma includeDegree_fullyFaithful (S : BundledCategory) :
    (toQuasiFunctor (includeDegree S 0)).FullyFaithful :=
  (toQuasiFunctor_fullyFaithful_iff _).mpr fun i j =>
    (DGCat.TensorUnit.leftUnitorIso (S.homComplex i j)).symm.quasiIso

private def shiftIso (d : Degree) : lineCategory.bundled.ShiftedIso 0 d d where
  val := shiftClass 0 d
  inv := shiftClass d 0
  gr := ShiftedRepresentable.homogeneous_lineGenerator d
  grInv := by
    have e : Homogeneous (0-d) (shiftClass d 0) :=
      (lineCategory.homComplex d 0).cl_G _ (homogeneous_line _ _)
    rwa [zero_sub] at e
  cancel := ⟨shiftClass_comp_reverse .., shiftClass_comp_reverse ..⟩

private lemma diagonalRetract_includeDegree (p : S.ShiftedIso x x' d) :
    (lineCategory.bundled.tensorProduct S).Isomorphic ((includeDegree S d).obj x)
      ((includeDegree S 0).obj x') := by
  let F : lineCategory.bundled ⥤₀ lineCategory.bundled.tensorProduct S :=
    lineCategory.leftFactor S.underlying x
  exact ⟨((shiftIso d).map F.toQuasiFunctor).compare (p.map (includeDegree S 0).toQuasiFunctor)⟩

lemma FormsTriangle.shift (t : S.FormsTriangle x y z)
    (a : S.ShiftedIso x x' d) (b : S.ShiftedIso y y' d) (c : S.ShiftedIso z z' d) :
    S.FormsTriangle x' y' z' :=
  (FormsTriangle.strictFunctor_iff _ (includeDegree_fullyFaithful S)).mp
    (((strictFunctor_exact (includeDegree S d)).formsTriangle t).isomorphic
    (diagonalRetract_includeDegree a) (diagonalRetract_includeDegree b) (diagonalRetract_includeDegree c))

lemma ShiftedIso.zero (p : S.ShiftedIso x y d) (h : S.one x = 0) : S.one y = 0 := by
  unfold one at *
  rw [← p.cancel.1, ← id_cohomComp p.inv, h, map_zero, LinearMap.zero_apply, map_zero]

def Retract.shift (p : S.Retract x y) (a : S.ShiftedIso x x' d) (b : S.ShiftedIso y y' d) :
    S.Retract x' y' where
  inl := b.val ⋄ p.inl ⋄ a.inv
  out := a.val ⋄ p.out ⋄ b.inv
  deg_inl := by simpa using b.gr.mul (p.deg_inl.mul a.grInv)
  deg_out := by simpa using a.gr.mul (p.deg_out.mul b.grInv)
  id := by
    rw [cohomComp_assoc, cohomComp_assoc, ← cohomComp_assoc b.inv, b.cancel.2, id_cohomComp,
        ← cohomComp_assoc p.out, p.id, id_cohomComp, a.cancel.1]

variable {I : Type*} {f : I → S} {ok : I → Degree → Prop}
namespace GeneratedInDegrees

lemma shift (s : S.Shift) (b : S.GeneratedInDegrees f ok x) {ok' : I → Degree → Prop}
    (h : ∀ i e, ok i e → ok' i (d+e))
    (p : S.ShiftedIso x x' d) : S.GeneratedInDegrees f ok' x' := by
  induction b generalizing x' with
  | cell i e a _ c => exact .cell i _ (h i e a) _ (c.trans p)
  | zero _ hx => exact .zero _ (p.zero hx)
  | retract r _ ih => exact .retract (r.shift p (s.iso d _)) (ih (s.iso d _))
  | ext t _ _ i j =>
    exact .ext (t.shift (s.iso d _) p (s.iso d _)) (i (s.iso d _)) (j (s.iso d _))

lemma thick (s : S.Shift) (b : S.GeneratedInDegrees f ok x) : S.Thick (Set.range f) x := by
  induction b with
  | cell i _ _ _ c => exact .shift c (.of ⟨i,rfl⟩)
  | zero _ h => exact .zero h
  | retract r _ ih => exact .retract r ih
  | ext t _ _ i j => exact .extension s t i j

end GeneratedInDegrees

lemma Thick.build (s : S.Shift) (h : S.Thick (Set.range f) x) :
    S.GeneratedInDegrees f (fun _ _ => True) x := by
  induction h with
  | of p =>
    obtain ⟨i, rfl⟩ := p
    exact .cell i 0 trivial _ (.refl ..)
  | zero e => exact .zero _ e
  | shift c _ i => exact i.shift s (fun _ _ => id) c
  | retract r _ i => exact .retract r i
  | @cone x _ _ t _ _ i j =>
    obtain ⟨_, _, _, p⟩ := t.perfectTriangle
    exact .ext (p.rotate (s.up x)).formsTriangle j (i.shift s (fun _ _ => id) (s.up x))

lemma Generates.build (g : S.Generates f) (d : S.IsComplete) (x) :
    S.GeneratedInDegrees f (fun _ _ => True) x :=
  (g.thick d x).build d.shift.some

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
