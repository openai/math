import OAI.CategoryTheory.BigradedDG.Morita.MultivariableFunctors
import OAI.CategoryTheory.BigradedDG.Morita.RowRealization
import OAI.CategoryTheory.BigradedDG.Morita.SmoothingTriangles
import OAI.CategoryTheory.BigradedDG.Morita.ThickClosure

/-!
Extension of quasi-functors to perfect hulls and transport of full faithfulness, density and
crossings along the Yoneda embedding.
-/

/-! ## General arrows preserve triangles -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {S T : BundledCategory} {x x' y y' z : S}

namespace CohomologyIso

lemma inv_square (p : S.Iso x x') (q : S.Iso y y')
    {f : S.cohomology x y} {g : S.cohomology x' y'} (h : q.val ⋄ f = g ⋄ p.val) :
    q.inv ⋄ g = f ⋄ p.inv := by
  have e : g = q.val ⋄ f ⋄ p.inv := by rw [←cohomComp_assoc,h,cohomComp_assoc,p.inverse_laws.1,cohomComp_id]
  rw [e, ←cohomComp_assoc, q.inverse_laws.2, id_cohomComp]

lemma pre_bijective (p : S.Iso x y) (z : S) :
    Bijective (fun a : S.cohomology y z => a ⋄ p.val) :=
  bijective_iff_has_inverse.mpr
    ⟨fun a => a ⋄ p.inv, fun _ => by dsimp only; rw [cohomComp_assoc,p.inverse_laws.1,cohomComp_id],
      fun _ => by dsimp only; rw [cohomComp_assoc,p.inverse_laws.2,cohomComp_id]⟩

lemma square_bijective (p : S.Iso x x') (q : S.Iso y y')
    {W : Sort*} {f : W → S.cohomology x y} {g : W → S.cohomology x' y'}
    (h : ∀ w, q.val ⋄ f w = g w ⋄ p.val) :
    Bijective f ↔ Bijective g := by
  rw [← Bijective.of_comp_iff' (q.post_bijective x)]
  unfold BundledCategory.postH
  rw [comp_def, funext h]
  exact Bijective.of_comp_iff' (p.pre_bijective y') _

end CohomologyIso

attribute [local irreducible] Bimodule.realize

variable {f : S.cohomology x y} {g : S.cohomology y z} {h : S.cohomology z x}

namespace Bimodule.Realization

variable {a : S → T} {F : QuasiFunctor S.underlying T.underlying a} (r : F.bimodule.Realization)

lemma bij_iff (x y : S) :
    Bijective (F.mapCohomology (i := x) (i' := y)) ↔ Bijective
      ((toQuasiFunctor r.sourceInclusion).mapCohomology (i := x) (i' := y)) := by
  rw [← Bijective.of_comp_iff' (r.fullyFaithful (a x) (a y))]
  exact (r.iso x).square_bijective (r.iso y) r.square

lemma u_ff (ff : F.FullyFaithful) : (toQuasiFunctor r.sourceInclusion).FullyFaithful :=
  fun x y => (r.bij_iff x y).mp (ff x y)

lemma triad_iff :
    T.PerfectTriangle (F.mapCohomology f) (F.mapCohomology g) (F.mapCohomology h) ↔
    r.target.PerfectTriangle ((toQuasiFunctor r.sourceInclusion).mapCohomology f)
      ((toQuasiFunctor r.sourceInclusion).mapCohomology g)
      ((toQuasiFunctor r.sourceInclusion).mapCohomology h) := by
  rw [← BundledCategory.PerfectTriangle.strictFunctor_iff r.targetInclusion r.fullyFaithful]
  exact ⟨fun t => t.iso (r.iso x) (r.iso y) (r.iso z) (r.square f) (r.square g) (r.square h),
    fun t => t.iso (r.iso x).symm (r.iso y).symm (r.iso z).symm
      ((r.iso x).inv_square _ (r.square f))
      ((r.iso y).inv_square _ (r.square g))
      ((r.iso z).inv_square _ (r.square h))⟩

end Bimodule.Realization

namespace BundledCategory

lemma QuasiFunctor.exact (F : S ⥤ₕ T) : F.Exact :=
  let r := F.underlying.bimodule.realize
  fun _ _ _ _ _ _ t => r.triad_iff.mpr (t.strictFunctor r.sourceInclusion)

lemma PerfectTriangle.map (F : S ⥤ₕ T) (t : S.PerfectTriangle f g h) :
    T.PerfectTriangle (F.mapCohomology f) (F.mapCohomology g) (F.mapCohomology h) := F.exact t

lemma PerfectTriangle.map_iff (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) :
    T.PerfectTriangle (F.mapCohomology f) (F.mapCohomology g) (F.mapCohomology h) ↔
      S.PerfectTriangle f g h :=
  let r := F.underlying.bimodule.realize
  r.triad_iff.trans (PerfectTriangle.strictFunctor_iff r.sourceInclusion (r.u_ff ff))

lemma FormsTriangle.map (F : S ⥤ₕ T) (t : S.FormsTriangle x y z) :
    T.FormsTriangle (F.obj x) (F.obj y) (F.obj z) :=
  F.exact.formsTriangle t

lemma FormsTriangle.map_iff (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) :
    T.FormsTriangle (F.obj x) (F.obj y) (F.obj z) ↔ S.FormsTriangle x y z := by
  refine ⟨fun t => ?_, fun t => t.map F⟩
  obtain ⟨f, g, h, u⟩ := t.perfectTriangle
  obtain ⟨f', rfl⟩ := (ff x y).2 f
  obtain ⟨g', rfl⟩ := (ff y z).2 g
  obtain ⟨h', rfl⟩ := (ff z x).2 h
  exact ((PerfectTriangle.map_iff F ff).mp u).formsTriangle

end BundledCategory
end

/-! ## Further generator tests -/

noncomputable section

section

open OAI.Algebra.BigradedComplex BigradedDG Function

attribute [local irreducible] Bimodule.realize QuasiFunctor.rightAdjointData BundledCategory.perf
  BundledCategory.inject

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

lemma subsingleton_iff_of_bijective {X Y : Sort*} {f : X → Y} (h : Bijective f) :
    Subsingleton X ↔ Subsingleton Y := by
  constructor
  · intro s
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := h.2 x
    obtain ⟨b, rfl⟩ := h.2 y
    rw [s.allEq a b]
  · exact fun s => ⟨fun _ _ => h.1 (s.elim ..)⟩

lemma Zigzag.projectiveCone_bound {M N : Morita.Bimodule A B} {e : Bool} (g : Zigzag e M N) (i j) :
    Subsingleton (g.projectiveLift.cone.cohomology i j) ↔ Bijective
      (g.cohomMap (i := i) (j := j)) := by
  have eq :
      Subsingleton (g.projectiveLift.cone.cohomology i j) ↔ Bijective
        (g.projectiveLift.mapCohomology (i := i) (j := j)) :=
    ((acyclic_iff_subsingleton _).symm.trans
      (CochainMap.quasiIso_iff_acyclic_cone (g.projectiveLift.app i j)).symm).trans (quasi_iff_total _)
  rw [eq, funext (g.projectiveLift_cohomMap (i := i) (j := j))]
  exact Bijective.of_comp_iff _ (M.resolutionMaps.bij M.resolution_quasi i j)

lemma RightAdjoint.unit_bij_iff {f} {F : QuasiFunctor A B f} (r : RightAdjoint F) (i i') :
    Bijective (r.unit.cohomMap (i := i) (j := i')) ↔ Bijective (F.mapCohomology (i := i')
        (i' := i)) := by

  have e (x : A.cohomHom i' i) :
      r.unit.cohomMap x = F.mark i ⋈ F.mapCohomology x ▷ r.generator i' := by
    have h : (show A.diagonal.cohomology i i' from x) = x ▷ A.diagonalUnit i' :=
      (cohomComp_id x).symm
    calc
      _ = r.unit.cohomMap (x ▷ A.diagonalUnit i') := congrArg r.unit.cohomMap h
      _ = _ := by rw [Zigzag.leftAction,r.unit_point,barPairing_leftAction,←F.lift_mark x,barPairing_balance]
  erw [funext e]
  exact Bijective.of_comp_iff'
    ((F.barPairing_bij ..).comp ((r.generator_corepresentable i').bij _)) F.mapCohomology

attribute [local irreducible] Bimodule.resolution Zigzag.projectiveLift RightAdjoint.unit

namespace BundledCategory

variable {S T : BundledCategory} {P Q : S → Prop} {x y : S}

private lemma vanishes_on_retract (M : Morita.Bimodule S.underlying B) (j : J)
    (i : S.cohomology x y) (p : S.cohomology y x) (e : p ⋄ i = S.underlying.one x)
    (s : Subsingleton (M.cohomology y j)) : Subsingleton (M.cohomology x j) := by
  refine ⟨fun a b => ?_⟩
  rw [← one_leftAction a, ← one_leftAction b, ← e, leftAction_assoc, leftAction_assoc,
      s.elim (i ▷ a) (i ▷ b)]

lemma Thick.left (p : S.Thick P x) (M : Morita.Bimodule S.underlying B) (j : J)
    (h : ∀ i, P i → Subsingleton (M.cohomology i j)) :
    Subsingleton (M.cohomology x j) := by
  induction p with
  | of p => exact h _ p
  | zero p =>
    refine ⟨fun a b => ?_⟩
    unfold one at p
    rw [← one_leftAction a, ← one_leftAction b, p, map_zero]
    rfl
  | shift c _ s => exact vanishes_on_retract M j _ _ c.cancel.1 s
  | retract r _ s => exact vanishes_on_retract M j _ _ r.id s
  | cone u _ _ a b =>
    obtain ⟨_, _, _, t⟩ := u.perfectTriangle
    exact (t.left M j).gh.subsingleton b a

namespace BuiltFrom

lemma left (e : S.BuiltFrom P x) (M : Morita.Bimodule S.underlying B) (j : J)
    (h : ∀ i, P i → Subsingleton (M.cohomology i j)) :
    Subsingleton (M.cohomology x j) := by
  let r := (toQuasiFunctor S.inject).rightAdjointData
  have b (i : S) := subsingleton_iff_of_bijective (r.enter_bij_left S.inject_fullyFaithful M i j)
  apply (b x).mpr
  refine e.perfThick.left (r.bimodule ⊚ M) j ?_
  rintro _ ⟨i, p, rfl⟩
  exact (b i).mp (h i p)

lemma right (e : S.BuiltFrom P x) (M : Morita.Bimodule A S.underlying) (i : I)
    (h : ∀ j, P j → Subsingleton (M.cohomology i j)) :
    Subsingleton (M.cohomology i x) :=
  e (M.resL (A.scalar i)) h

lemma testLeft {M N : Morita.Bimodule S.underlying B} {b : Bool} (e : S.BuiltFrom P x)
    (g : Zigzag b M N) (j)
    (q : ∀ z, P z → Bijective (g.cohomMap (i := z) (j := j))) :
    Bijective (g.cohomMap (i := x) (j := j)) :=
  (g.projectiveCone_bound x j).mp (e.left _ j (fun z p => (g.projectiveCone_bound z j).mpr (q z p)))

lemma testRight {M N : Morita.Bimodule A S.underlying} {b : Bool} (e : S.BuiltFrom P x)
    (g : Zigzag b M N) (i)
    (q : ∀ z, P z → Bijective (g.cohomMap (i := i) (j := z))) :
    Bijective (g.cohomMap (i := i) (j := x)) :=
  (g.projectiveCone_bound i x).mp (e.right _ i (fun z p => (g.projectiveCone_bound i z).mpr
        (q z p)))

lemma fullyFaithful {f} (ex : S.BuiltFrom P x) (ey : S.BuiltFrom Q y)
    (F : Morita.QuasiFunctor S.underlying B f) (b : ∀ i, P i → ∀ j, Q j →
        Bijective (F.mapCohomology (i := i) (i' := j))) :
    Bijective (F.mapCohomology (i := x) (i' := y)) :=
  (F.rightAdjointData.unit_bij_iff y x).mp <| ex.testRight _ y fun i p =>
    ey.testLeft F.rightAdjointData.unit i fun j q => (F.rightAdjointData.unit_bij_iff j i).mpr
      (b i p j q)

lemma map (F : S ⥤ₕ T) {Q : T → Prop}
    (e : S.BuiltFrom P x) (atom : ∀ i, P i → T.BuiltFrom Q (F.obj i)) :
    T.BuiltFrom Q (F.obj x) := by
  intro M h
  have b (i : S) := subsingleton_iff_of_bijective (F.underlying.rightAdjointData.enter_bij M () i)
  exact (b x).mpr (e _ fun i p => (b i).mp (atom i p M h))

lemma map_iff (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) :
    T.BuiltFrom (fun y => ∃ i, P i ∧ F.obj i = y) (F.obj x) ↔ S.BuiltFrom P x := by
  refine ⟨?_, fun e => e.map F fun i p => .of ⟨i, p, rfl⟩⟩
  intro e M h
  have b (i : S) := subsingleton_iff_of_bijective ((ff.corep i).barPairing_bij M ())
  exact (b x).mpr (e _ (by rintro _ ⟨i, p, rfl⟩; exact (b i).mp (h i p)))

end BuiltFrom

namespace Generates

variable {K : Type*} {a : K → S} (gen : S.Generates a)
include gen

lemma fullyFaithful {f} (F : Morita.QuasiFunctor S.underlying B f)
    (b : ∀ i j, Bijective (F.mapCohomology (i := a i) (i' := a j))) : F.FullyFaithful :=
  fun x y => (gen.builtFrom x).fullyFaithful (gen.builtFrom y) F (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact b i j)

lemma transOp (F : S ⥤ₕ T) (genF : T.Generates F.obj) :
    T.Generates (fun i => F.obj (a i)) :=
  generates_iff.mpr fun y => (genF.builtFrom y).bind (by
    rintro _ ⟨x, rfl⟩
    exact (gen.builtFrom x).map F (by rintro _ ⟨i,rfl⟩; exact .of ⟨i,rfl⟩))

end Generates

end BundledCategory
end

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

attribute [local irreducible] Bimodule.realize QuasiFunctor.rightAdjointData BundledCategory.perf
  BundledCategory.inject

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

lemma QuasiFunctor.FullyFaithful.compose {f g} {F : QuasiFunctor A B f} {G : QuasiFunctor B C g}
    (p : F.FullyFaithful) (q : G.FullyFaithful) : (F.compose G).FullyFaithful := by
  intro i j
  rw [funext (F.compose_h G)]
  exact (q _ _).comp (p _ _)

/-- Matrix is quasi-representable in row i. -/
def Bimodule.Represented (P : Morita.Bimodule A B) (i : I) : Prop :=
  ∃ j, ∃ t : P.cohomology i j, RepresentsRow t

variable {S T U : BundledCategory}

namespace BundledCategory

def QuasiFunctor.comp (F : S ⥤ₕ T) (G : T ⥤ₕ U) : S ⥤ₕ U :=
  ⟨_, F.underlying.compose G.underlying⟩

lemma IsComplete.essential (d : S.IsComplete) {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful) {y}
    (p : T.BuiltFrom (Set.range F.obj) y) :
    ∃ x, T.Isomorphic y (F.obj x) := by

  let G := F.comp T.embed
  have b : T.perf.BuiltFrom (Set.range G.obj) (T.embed.obj y) :=
    p.map T.embed (by rintro _ ⟨x, rfl⟩; exact .of ⟨x, rfl⟩)
  obtain ⟨x, e⟩ :=
    G.exact.essential d (ff.compose T.inject_fullyFaithful) (b.thick T.perfIsComplete)
  exact ⟨x, Isomorphic.lift (F := T.embed) T.inject_fullyFaithful e⟩

lemma BuiltFrom.represented {p : S → Prop} {x}
    (b : S.BuiltFrom p x) (M : Morita.Bimodule S.underlying T.underlying) (d : T.IsComplete)
    (h : ∀ i, p i → M.Represented i) :
    M.Represented x := by
  let r := M.realize
  let F : T ⥤ₕ r.target := StrictFunctor.toQuasiFunctor r.targetInclusion
  have c : r.target.BuiltFrom (Set.range F.obj) (r.sourceInclusion.obj x) :=
    b.strictFunctor r.sourceInclusion fun i a => by
      obtain ⟨y, k⟩ := h i a
      exact (of (P := Set.range F.obj) ⟨y, rfl⟩).isomorphic ((r.repr_iff i y).mp k)
  obtain ⟨y, e⟩ := d.essential (F := F) r.fullyFaithful c
  exact ⟨y, (r.repr_iff x y).mpr e.symm⟩

end BundledCategory

def Bimodule.toOp (M : Morita.Bimodule S.underlying T.underlying) (h : ∀ i, M.Represented i) :
    S ⥤ₕ T where
  obj i := (h i).choose
  underlying := {
    bimodule := M
    mark i := (h i).choose_spec.choose
    degree_mark i := (h i).choose_spec.choose_spec.gr
    universal i := (h i).choose_spec.choose_spec.bij }

lemma Bimodule.RepresentsRow.adjoint {P : Morita.Bimodule A B} {i j} {t : P.cohomology i j}
    (h : RepresentsRow t)
    {f} {F : QuasiFunctor A C f} (r : RightAdjoint F) (ff : F.FullyFaithful) :
    RepresentsRow (r.generator i ⋈ t) := by
  refine ⟨(r.generator_gr i).barPairing_zero h.gr, fun k => ?_⟩
  simp only [barPairing_rightAction]
  exact (r.enter_bij_left ff P i k).comp (h.bij k)

def RightAdjoint.extend {i : S ⥤ₕ T} (r : RightAdjoint i.underlying) (F : S ⥤ₕ U)
    (ff : i.underlying.FullyFaithful) (gen : T.Generates i.obj) (d : U.IsComplete) :
    BundledCategory.Extension i F :=
  let M := r.bimodule ⊚ F.underlying.bimodule
  { lift := M.toOp fun x => (gen.builtFrom x).represented M d (by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, _, (F.underlying.mark_rep a).adjoint r ff⟩)
    comparison := F.underlying.bimodule.leftUnit.symm.trans
      (((r.unit.upgrade (r.unit_bij ff)).append _).trans (barAssociator ..).symm) }

end

end

end

end OAI.CategoryTheory.BigradedDG.Morita

/-!
## Ordinary central inversion test

Invertibility of any family of `OreSystem` denominators at generators, after any functor,
suffices everywhere.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxHeartbeats 40000

open Function OAI.Algebra.BigradedComplex BigradedDG

variable {I J : Type} {A B : IndexedCategory I} {C : IndexedCategory J} {S : Set (EndFamily A)}

lemma FractionCriterion.bijective_iff_units {D X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {T : Set D} {a : D → X → X} {b : D → Y → Y} {f : X → Y}
    (h : FractionCriterion T a b f)
    (sub : ∀ x y, f (x-y) = f x - f y)
    (zero : ∀ d, a d 0 = 0)
    (comm : ∀ d ∈ T, ∀ x, f (a d x) = b d (f x)) :
    Bijective f ↔ ∀ d ∈ T, Bijective (a d) := by
  constructor
  · intro e d hd
    rw [← Bijective.of_comp_iff' e, comp_def, funext (comm d hd)]
    exact (h.action_bijective d hd).comp e
  · intro e
    constructor
    · intro x y p
      obtain ⟨d, hd, k⟩ := h.kernel_torsion (x-y) (by rw [sub, p, sub_self])
      exact sub_eq_zero.mp ((e d hd).1 (k.trans (zero d).symm))
    · intro y
      obtain ⟨d, hd, x, k⟩ := h.clearsDenominators y
      obtain ⟨x', rfl⟩ := (e d hd).2 x
      exact ⟨x', (h.action_bijective d hd).1 ((comm d hd x').symm.trans k.symm)⟩

lemma BimoduleFractions.leftUnit_bijective_iff {F : QuasiFunctor A B id} (c : BimoduleFractions S F)
    (P : Morita.Bimodule A C) (r : RightAdjoint F) (i j) :
    Bijective ((r.insertUnitLeft P).cohomMap (i := i) (j := j)) ↔
      ∀ s ∈ S, Bijective (fun x : P.cohomology i j => (s i).val ▷ x) := by
  rw [funext r.insertUnitLeft_h]
  refine (Bijective.of_comp_iff' (F.barPairing_bij (r.bimodule ⊚ P) i j) _).trans ?_
  exact (c.left P r i j).bijective_iff_units (fun _ _ => map_sub _ _ _) (fun _ => map_zero _)
    (fun _ _ _ => by rw [barPairing_leftAction, r.generator_turn, barPairing_balance])

attribute [local irreducible] QuasiFunctor.rightAdjointData

lemma BundledCategory.BuiltFrom.invertLeft (b : FractionCalculus)
    {Q : I → Prop} {i} (g : A.bundled.BuiltFrom Q i) (ore : OreSystem S)
    (P : Morita.Bimodule A C) (j)
    (step : ∀ k, Q k → ∀ s ∈ S, Bijective (fun x : P.cohomology k j => (s k).val ▷ x)) :
    ∀ s ∈ S, Bijective (fun x : P.cohomology i j => (s i).val ▷ x) := by
  let l := b.localize S ore
  have eqv := (b.bimoduleFractions l.isLocalization).leftUnit_bijective_iff P l.map.rightAdjointData
  exact (eqv i j).mp <| g.testLeft _ j fun k h => (eqv k j).mpr (step k h)

lemma invertible_iff_bijective (i) (a : A.cohomHom i i) :
    IsInvertible a ↔ ∀ j, Bijective (fun b : A.cohomHom j i => a ⋄ b) := by
  constructor
  · rintro ⟨b, h, k⟩ j
    exact bijective_iff_has_inverse.mpr ⟨fun c => b ⋄ c,
      fun _ => by dsimp only; rw [← cohomComp_assoc,k,id_cohomComp],
      fun _ => by dsimp only; rw [← cohomComp_assoc,h,id_cohomComp]⟩
  · intro e
    obtain ⟨b, p⟩ := (e i).2 (A.one i)
    dsimp only at p
    exact ⟨b, p, (e i).1 (by dsimp only; rw [← cohomComp_assoc, p, cohomComp_id, id_cohomComp])⟩

lemma QuasiFunctor.inverts_iff_leftAction {f : I → J} (F : QuasiFunctor A C f) (i)
    (a : A.cohomHom i i) :
    IsInvertible (F.mapCohomology a) ↔ ∀ j, Bijective (fun x :
        F.bimodule.cohomology i j => a ▷ x) := by
  rw [invertible_iff_bijective]
  refine forall_congr' fun j => ?_
  rw [← Bijective.of_comp_iff' (F.universal i j)]
  simp_rw [comp_def, ← rightAction_assoc, F.lift_mark, actions_commute]
  exact Bijective.of_comp_iff _ (F.universal i j)

lemma BundledCategory.BuiltFrom.invert (b : FractionCalculus)
    {Q : I → Prop} {i} (g : A.bundled.BuiltFrom Q i) (ore : OreSystem S)
    {f : I → J} (F : Morita.QuasiFunctor A C f)
    (step : ∀ k, Q k → ∀ s ∈ S, IsInvertible (F.mapCohomology (s k).val)) :
    ∀ s ∈ S, IsInvertible (F.mapCohomology (s i).val) := by
  simp_rw [F.inverts_iff_leftAction] at step ⊢
  intro s hs j
  exact g.invertLeft b ore F.bimodule j (fun _ h _ e => step _ h _ e j) s hs

namespace BundledCategory.Center

def family (X : BundledCategory) : X.Center →ₐ[ℂ] EndFamily X.underlying :=
  AlgHom.pi fun i => (degreeZeroSubalgebra X.underlying i).val.comp (proj X i)

lemma family_cls {X : BundledCategory} (z : X.Center) (i) :
    (family X z i).val = z.cls i := rfl

lemma ore {X : BundledCategory} (P : Submonoid X.Center) :
    OreSystem (family X '' (P : Set X.Center)) := by
  constructor
  · exact ⟨1, P.one_mem, map_one _⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a*b, P.mul_mem p q, map_mul _ _ _⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  · rintro _ ⟨a, p, rfl⟩
    exact ⟨0, a.gr⟩
  · rintro _ ⟨a, p, rfl⟩ i j x
    exact ⟨1, sub_eq_zero.mpr (a.nat x)⟩

end BundledCategory.Center

lemma BundledCategory.BuiltFrom.invert_center (b : FractionCalculus)
    {Q : I → Prop} {i} (g : A.bundled.BuiltFrom Q i) (z : A.bundled.Center)
    {f : I → J} (F : Morita.QuasiFunctor A C f)
    (step : ∀ k, Q k → IsInvertible (F.mapCohomology (z.cls k))) :
    IsInvertible (F.mapCohomology (z.cls i)) := by
  rw [← BundledCategory.Center.family_cls]
  exact g.invert b (BundledCategory.Center.ore (.powers z)) F (by
    rintro k h _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [invertible_iff_isUnit]
    change IsUnit (F.onEnd k (BundledCategory.Center.family _ (z^n) k))
    rw [map_pow, Pi.pow_apply, map_pow]
    apply IsUnit.pow
    have e := step k h
    rw [← BundledCategory.Center.family_cls, invertible_iff_isUnit] at e
    exact e) (BundledCategory.Center.family _ z) ⟨z, ⟨1, pow_one _⟩, rfl⟩

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Density by retracts -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000
set_option genInjectivity false

open OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.mapCohomology perf inject
variable {S T : BundledCategory}

section
variable {x y z x' y' z' : S}
variable {f : S.cohomology x y} {g : S.cohomology y z} {h : S.cohomology z x}
variable {f' : S.cohomology x' y'} {g' : S.cohomology y' z'} {h' : S.cohomology z' x'}

private lemma right_inverse (t : S.PerfectTriangle f g h) {m : S.cohomology z z}
    (hm : Homogeneous 0 m)
    (r : m ⋄ g = g) (p : h ⋄ m = h) :
    ∃ c, Homogeneous 0 c ∧ m ⋄ c = S.one z := by
  obtain ⟨a, eq⟩ := (t.post z).gh.lift (y := m - S.one z)
    (by rw [map_sub, p, cohomComp_id, sub_self])
  have e : m ⋄ (m - S.one z) = m - S.one z := by rw [← eq, ← cohomComp_assoc, r]
  exact ⟨_, (S.underlying.one_degree z).sub (hm.sub (S.underlying.one_degree z)),
    by rw [map_sub, cohomComp_id, e, sub_sub_cancel]⟩

/-- Retract of arrows gives retract of cones. -/
lemma PerfectTriangle.retract (t : S.PerfectTriangle f g h) (v : S.PerfectTriangle f' g' h')
    (a : S.Retract x x') (b : S.Retract y y')
    (i : b.inl ⋄ f = f' ⋄ a.inl)
    (o : b.out ⋄ f' = f ⋄ a.out) :
    Nonempty (S.Retract z z') := by
  obtain ⟨s, gs, ig, ih⟩ := t.completeMorphism v _ _ a.deg_inl b.deg_inl i
  obtain ⟨r, gr, og, oh⟩ := v.completeMorphism t _ _ a.deg_out b.deg_out o
  obtain ⟨c, gc, hc⟩ := right_inverse t (by simpa using gr.mul gs : Homogeneous 0 (r ⋄ s))
    (by rw [cohomComp_assoc, ig, ← cohomComp_assoc, og, cohomComp_assoc, b.id, cohomComp_id])
    (by rw [← cohomComp_assoc, ← oh, cohomComp_assoc, ← ih, ← cohomComp_assoc, a.id, id_cohomComp])
  exact ⟨s ⋄ c, r, by simpa using gs.mul gc, gr, by rw [← cohomComp_assoc, hc]⟩

end

namespace QuasiFunctor
variable {F : S ⥤ₕ T}

/-- Surjectivity up to automorphisms. -/
def FullUpToIso (F : S ⥤ₕ T) : Prop :=
  ∀ {a b} (w : T.cohomology (F.obj a) (F.obj b)), ∃ (i : T.Iso (F.obj b) (F.obj b)), ∃ x,
    F.mapCohomology x = i.val ⋄ w

namespace FullUpToIso

lemma graded (h : F.FullUpToIso) {a b} {e} {w : T.cohomology (F.obj a) (F.obj b)}
    (hw : Homogeneous e w) :
    ∃ (i : T.Iso (F.obj b) (F.obj b)), ∃ x, Homogeneous e x ∧ F.mapCohomology x = i.val ⋄ w := by
  obtain ⟨i, x, p⟩ := h w
  exact ⟨i, Homogeneous.exists_lift (r := 0) F.underlying.mapCohomology.toLinearMap
    (fun ht => by rw [add_zero]; exact F.underlying.mapCohomology.map_degree ht)
    (by simpa using i.degree.mul hw) ⟨x,p⟩⟩

lemma cone (h : F.FullUpToIso) (d : S.IsComplete) {x y z} (p : T.FormsTriangle x y z)
    {a b} (r : T.Retract x (F.obj a)) (s : T.Retract y (F.obj b)) :
    ∃ c, S.FormsTriangle a b c ∧ Nonempty (T.Retract z (F.obj c)) := by
  obtain ⟨f, g, k, t⟩ := p.perfectTriangle
  obtain ⟨i, u, gu, eq⟩ := h.graded (by
    simpa using s.deg_inl.mul (t.gr₁.mul r.deg_out) : Homogeneous 0 (s.inl ⋄ f ⋄ r.out))
  obtain ⟨c, v, w, m⟩ := d.perfectTriangle gu
  let s' := s.trans i.retract
  have h' : F.mapCohomology u = s'.inl ⋄ f ⋄ r.out := eq.trans (cohomComp_assoc _ _ _).symm
  exact ⟨c, m.formsTriangle, t.retract (m.map F) r s'
    (by rw [h', cohomComp_assoc _ _ r.inl, cohomComp_assoc f, r.id, cohomComp_id])
    (by rw [h', ← cohomComp_assoc, s'.id, id_cohomComp])⟩

lemma thick (h : F.FullUpToIso) (d : S.IsComplete) {z} (v : T.Thick (Set.range F.obj) z) :
    ∃ c, Nonempty (T.Retract z (F.obj c)) := by
  induction v with
  | of p =>
    obtain ⟨a, rfl⟩ := p
    exact ⟨a, ⟨.refl ..⟩⟩
  | zero p =>
    obtain ⟨a, e⟩ := d.zero
    exact ⟨a, ⟨(zeroIso p (F.zero e)).retract⟩⟩
  | @shift _ _ e w _ ih =>
    obtain ⟨a, ⟨r⟩⟩ := ih
    exact ⟨_, ⟨r.shift w ((d.shift.some.iso e a).map F)⟩⟩
  | retract r _ ih =>
    obtain ⟨a, ⟨s⟩⟩ := ih
    exact ⟨a, ⟨r.trans s⟩⟩
  | cone p _ _ i j =>
    obtain ⟨a, ⟨r⟩⟩ := i
    obtain ⟨b, ⟨s⟩⟩ := j
    obtain ⟨c, _, hc⟩ := h.cone d p r s
    exact ⟨c, hc⟩

lemma dense (h : F.FullUpToIso) (d : S.IsComplete) (d' : T.IsComplete) (g : T.Generates F.obj) (z) :
    ∃ c, Nonempty (T.Retract z (F.obj c)) :=
  h.thick d (g.thick d' z)

end FullUpToIso
end QuasiFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f : I → J}
  {F : QuasiFunctor A B f}

lemma RightAdjoint.generator_rep (r : RightAdjoint F) (ff : F.FullyFaithful) (i) :
    Bimodule.RepresentsRow (r.generator i) := by
  refine ⟨r.generator_gr i, fun k => ?_⟩
  rw [← funext (@RightAdjoint.generator_turn _ _ _ _ _ _ r k i)]
  exact ((r.generator_corepresentable k).bij (f i)).comp (ff k i)

namespace Bimodule.Realization
variable {r : RightAdjoint F} (s : r.bimodule.Realization)

def rightIso (ff : F.FullyFaithful) (i) :
    s.target.Iso (s.targetInclusion.obj i) (s.sourceInclusion.obj (f i)) :=
  ((s.representsRow_iff _).mp (r.generator_rep ff i)).choose

lemma rightIso_val (ff : F.FullyFaithful) (i) :
    (s.rightIso ff i).val = s.mapCohomology (r.generator i) :=
  ((s.representsRow_iff _).mp (r.generator_rep ff i)).choose_spec

lemma rightSquare (ff : F.FullyFaithful) {i j} (a : A.cohomHom i j) :
    (s.rightIso ff j).val ⋄ (toQuasiFunctor s.targetInclusion).mapCohomology a =
      (toQuasiFunctor s.sourceInclusion).mapCohomology (F.mapCohomology a) ⋄
        (s.rightIso ff i).val := by
  rw [rightIso_val, rightIso_val, ←Realization.rightAction, ←r.generator_turn,
      Realization.leftAction]

lemma fullyFaithful_iff (ff : F.FullyFaithful) (gen : B.bundled.Generates f) :
    (toQuasiFunctor s.sourceInclusion).FullyFaithful := by
  apply gen.fullyFaithful
  intro i j
  rw [← Bijective.of_comp_iff _ (ff i j)]
  exact ((s.rightIso ff i).square_bijective (s.rightIso ff j) (s.rightSquare ff)).mp
    (s.fullyFaithful i j)

end Bimodule.Realization

lemma RightAdjoint.rowAction_quasiIso (r : RightAdjoint F) (ff : F.FullyFaithful)
    (gen : B.bundled.Generates f)
    {M : Morita.Bimodule B A} (hp : M.RowsHProjective) (e : DerivedEquivalence r.bimodule M) (j k) :
    (M.rowAct j k).QuasiIso :=
  (toQuasiFunctor_fullyFaithful_iff _).mp (((M.realizeHProjective hp).transfer e).fullyFaithful_iff
      ff gen) j k

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Fully faithful transfer of crossing data -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T : BundledCategory}

namespace Crossing
variable {A B I J : S} {k : S.cohomology J A} {a : S.cohomology A I} {s : S.cohomology I J}
  {i : S.cohomology I B} {j : S.cohomology B J} {t : S.cohomology J I}
variable (F : S ⥤ₕ T)

lemma NegativeTriangle.map (u : NegativeTriangle k a s) :
    NegativeTriangle (F.underlying.mapCohomology k) (F.underlying.mapCohomology a)
      (F.underlying.mapCohomology s) := by
  obtain ⟨m, p, u⟩ := u
  refine ⟨_, p.map F, ?_⟩
  have h := u.map F
  unfold BundledCategory.QuasiFunctor.mapCohomology at h
  rwa [QuasiFunctor.mapCohomology_mul, QuasiFunctor.mapCohomology_mul] at h

lemma PositiveTriangle.map (u : PositiveTriangle i j t) :
    PositiveTriangle (F.underlying.mapCohomology i) (F.underlying.mapCohomology j)
      (F.underlying.mapCohomology t) := by
  obtain ⟨m, p, u⟩ := u
  refine ⟨_, p.map F, ?_⟩
  have h := u.map F
  unfold BundledCategory.QuasiFunctor.mapCohomology at h
  rwa [QuasiFunctor.mapCohomology_mul, QuasiFunctor.mapCohomology_mul] at h

variable (ff : F.underlying.FullyFaithful)

private lemma ne_iff (ff : F.underlying.FullyFaithful) {x y : S} {b : S.cohomology x y} :
    F.underlying.mapCohomology b ≠ 0 ↔ b ≠ 0 :=
  not_congr ((by rw [map_zero] : _ ↔ F.underlying.mapCohomology b = F.underlying.mapCohomology 0).trans (ff x y).1.eq_iff)

def map (u : S.Crossing A B I J) :
    T.Crossing (F.obj A) (F.obj B) (F.obj I) (F.obj J) where
  k := F.underlying.mapCohomology u.k
  a := F.underlying.mapCohomology u.a
  s := F.underlying.mapCohomology u.s
  i := F.underlying.mapCohomology u.i
  j := F.underlying.mapCohomology u.j
  t := F.underlying.mapCohomology u.t
  minus := u.minus.map F
  plus := u.plus.map F
  pureA := (SimpleDegreeZeroEnd.map_iff F (ff A A)).mpr u.pureA
  pureB := (SimpleDegreeZeroEnd.map_iff F (ff B B)).mpr u.pureB
  pureI := (SimpleDegreeZeroEnd.map_iff F (ff I I)).mpr u.pureI
  pureJ := (SimpleDegreeZeroEnd.map_iff F (ff J J)).mpr u.pureJ
  leadingHom_s := (LeadingHom.map_iff (ff I J)).mpr u.leadingHom_s
  leadingHom_t := (LeadingHom.map_iff (ff J I)).mpr u.leadingHom_t
  st_ne := by rw [← QuasiFunctor.mapCohomology_mul, ne_iff F ff]; exact u.st_ne
  ts_ne := by rw [← QuasiFunctor.mapCohomology_mul, ne_iff F ff]; exact u.ts_ne

end Crossing

/-- Crossing pair with through, not specifying the second smoothing. -/
def AdmitsCrossing (S : BundledCategory) (A B I : S) : Prop := ∃ J, Nonempty (S.Crossing A B I J)

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
