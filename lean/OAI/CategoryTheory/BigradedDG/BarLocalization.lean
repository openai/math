import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.BigradedDG.Morita.ConeEmbedding
import OAI.CategoryTheory.BigradedDG.Morita.Saturation

/-!
A bar model for derived localization realizes fractions on cohomology and extends local modules and
morphisms.
-/

namespace OAI.CategoryTheory.BigradedDG.BarLocalization

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Morita.Saturation Function

variable {I : Type} {A B : Morita.IndexedCategory I} {S : Set (Morita.EndFamily A)}

lemma denominator_even (h : Morita.OreSystem S) (i) (s : S) : EvenHomogeneous (den A i s) := by
  obtain ⟨n, m⟩ := h.degree s.2
  refine ⟨_, m i, ?_⟩
  rw [show ((2*n,-(2*n)) : Degree) = (n,-n) + (n,-n) by ext <;> simp [two_mul],
      sign_add, sign_sq]

lemma action_replicate {X D : Type} [AddCommGroup X] [Module ℂ X]
    (p : D → X →ₗ[ℂ] X) (s) (n : ℕ) (x) :
    wordAction p (List.replicate n s) x = (p s)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, iterate_succ_apply']
    exact congrArg (p s) ih

lemma saturated_precomp {F : Morita.QuasiFunctor A B id} (h : Morita.IsLocalization S F) (i j) :
    Saturated (fun s : S => A.mul.flip (den A i s)) (fun s => B.mul.flip (across F i s))
      (fun x : A.cohomHom i j => F.mapCohomology x) where
  step s x := F.mapCohomology_mul x (den A i s)
  ker x e := by
    obtain ⟨s, m, z⟩ := (h.post i j).kernel_torsion x e
    obtain ⟨n, u⟩ := (actions_nilpotentDifference (h.ore.locallyNilpotent m i j)).symm.ker x z

    refine ⟨List.replicate n ⟨s, m⟩, ?_⟩
    rw [action_replicate]
    exact u
  sur y := by
    obtain ⟨s, m, x, e⟩ := (h.post i j).clearsDenominators y
    obtain ⟨n, a, d⟩ := (actions_nilpotentDifference (h.ore.locallyNilpotent m i j)).symm.sur x
    refine ⟨List.replicate n ⟨s, m⟩, a, ?_⟩
    rw [action_replicate]
    apply ((h.post i j).action_bijective s m).injective
    have comm : Function.Commute (B.mul (i := i) (across F j s)) (B.mul.flip (across F i s)) :=
      fun z => (Morita.cohomComp_assoc (across F j s) z (across F i s)).symm
    have sq : Semiconj (F.mapCohomology (i := i) (i' := j))
        (A.mul.flip (den A i s)) (B.mul.flip (across F i s)) :=
      fun z => F.mapCohomology_mul z _
    exact (comm.iterate_right n y).trans
      ((congrArg _ e).trans ((sq.iterate_right n x).symm.trans
        ((congrArg F.mapCohomology d).trans (F.mapCohomology_mul _ a))))

lemma fractions_precomp {F : Morita.QuasiFunctor A B id} (h : Morita.IsLocalization S F) (i j) :
    Morita.FractionCriterion S
      (fun s x => x ⋄ (s i).val)
      (fun s x => x ⋄ F.mapCohomology (s i).val)
      (fun x : A.cohomHom i j => F.mapCohomology x) :=
  localIso_of_saturated (rightClosedUnderWords A.diagonal j i h.ore)
    (rightClosedUnderWords' F B.diagonal (id j) i h.ore)
    (saturated_precomp h i j)
    (fun s m => turnR B.diagonal (id j) _ (h.inverts s m i))

end

end OAI.CategoryTheory.BigradedDG.BarLocalization

namespace OAI.CategoryTheory.BigradedDG.BarLocalization

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Morita.Saturation Function

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  {S : Set (Morita.EndFamily A)}

lemma exists_pow_kills_cone {i j : I} {f : A.cohomHom i i} {g : A.cohomHom j j}
    (h : A.LocallyNilpotentCommutator f g) (t : ConeTriangle f)
    (a : A.cohomHom t.cone j) : ∃ n, (A.mul g)^[n] a = 0 := by
  obtain ⟨n, m⟩ := (actions_nilpotentDifference h).ker (a ⋄ t.inCone)
    ((Morita.cohomComp_assoc a t.inCone f).trans (by rw [t.inCone_comp, map_zero]))
  have pre : ∀ {k l} (d : A.cohomHom k l), Semiconj (A.mul.flip d) (A.mul g) (A.mul g) :=
    fun d x => Morita.cohomComp_assoc g x d
  obtain ⟨b, e⟩ := t.ker ((A.mul g)^[n] a)
    (((pre t.inCone).iterate_right n a).trans m)
  obtain ⟨r, c, d⟩ := (actions_nilpotentDifference h).sur b

  refine ⟨r+n, ?_⟩
  rw [iterate_add_apply, e]
  exact ((pre t.connecting).iterate_right r b).symm.trans (by
    rw [d]
    exact (Morita.cohomComp_assoc c f t.connecting).trans (by rw [t.comp_connecting,map_zero]))

/-- Same-object strict DG functor (in order to hand on this extra structure). -/
structure FixedObjectFunctor (A D : Morita.IndexedCategory I) where
  map : ∀ i j, Hom (A.homComplex i j) (D.homComplex i j)
  comp : ∀ {i j k} x y, map i k ((A.compPair i j k).e x y)
    = (D.compPair i j k).e (map j k x) (map i j y)
  unit : ∀ i, map i i (A.id i) = D.id i

def FixedObjectFunctor.functor {D : Morita.IndexedCategory I} (f : FixedObjectFunctor A D) :
    Morita.DGFunctor A D :=
  ⟨id, f.map, f.comp, f.unit⟩

def FixedObjectFunctor.arrow {D : Morita.IndexedCategory I} (f : FixedObjectFunctor A D) :
    Morita.QuasiFunctor A D id :=
  Morita.toQuasiFunctor f.functor

structure StrictLocalization (S : Set (Morita.EndFamily A)) where
  target : Morita.IndexedCategory I
  map : FixedObjectFunctor A target
  loc : Morita.IsLocalization S map.arrow

def StrictLocalization.toLocalization (r : StrictLocalization S) : Morita.Localization S :=
  ⟨r.target, r.map.arrow, r.loc⟩

section
variable (f : Morita.DGFunctor A B) (g : Morita.DGFunctor B C)

def restrictComposite : FixedObjectFunctor A (C.restrict (fun i => g.obj (f.obj i))) :=
  ⟨(g.comp f).map, (g.comp f).map_comp, (g.comp f).map_unit⟩

lemma restrictComposite_h {i j} (x : A.cohomHom i j) :
    (restrictComposite f g).arrow.mapCohomology x = (Morita.toQuasiFunctor g).mapCohomology
      ((Morita.toQuasiFunctor f).mapCohomology x) := by
  rw [Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology]
  exact (Morita.toQuasiFunctor_cohomology (restrictComposite f g).functor i j x).trans
    (DFunLike.congr_fun (mapH_comp (g.map _ _) (f.map i j)) x)

private lemma localization_of_saturated_comp
    (h : Morita.OreSystem S) (ff : (Morita.toQuasiFunctor f).FullyFaithful)
    (inv : ∀ i (s : S), Morita.IsInvertible ((Morita.toQuasiFunctor g).mapCohomology
          (across (Morita.toQuasiFunctor f) i s)))
    (sat : ∀ i j,
      Saturated (fun s : S => B.mul (across (Morita.toQuasiFunctor f) j s))
        (fun s => C.mul ((Morita.toQuasiFunctor g).mapCohomology
              (across (Morita.toQuasiFunctor f) j s)))
        (fun y : B.cohomHom (f.obj i) (f.obj j) => (Morita.toQuasiFunctor g).mapCohomology y))
    : Morita.IsLocalization S (restrictComposite f g).arrow := by
  have u : Morita.InvertsAll S (restrictComposite f g).arrow := by
    intro s m i
    apply (Morita.invertible_iff_isUnit ((restrictComposite f g).arrow.mapCohomology
          (den A i s))).mp
    rw [restrictComposite_h]
    exact inv i ⟨s, m⟩
  refine ⟨h, u, ?_⟩
  intro i j
  refine localIso_of_saturated (leftClosedUnderWords A.diagonal j i h)
    (leftClosedUnderWords' (restrictComposite f g).arrow (C.restrict (fun i => g.obj (f.obj i))).diagonal j (id i) h) ?_
    (fun s m => turnL (C.restrict (fun i => g.obj (f.obj i))).diagonal (id i) _ (u s m j))

  change Saturated (fun s : S => A.mul (den A j s))
    (fun s => C.mul ((restrictComposite f g).arrow.mapCohomology (den A j s)))
    (fun x : A.cohomHom i j => (restrictComposite f g).arrow.mapCohomology x)
  simp only [restrictComposite_h]
  exact (sat i j).comp (f := (Morita.toQuasiFunctor f).mapCohomology)
    (.ofBij (ff i j) (map_zero (Morita.toQuasiFunctor f).mapCohomology)
      (fun s x => (Morita.toQuasiFunctor f).mapCohomology_mul (den A j s) x))

end

lemma localization_of_quotient
    (h : Morita.OreSystem S) (f : Morita.DGFunctor A B) (ff :
        (Morita.toQuasiFunctor f).FullyFaithful)
    (t : ∀ i (s : S), ConeTriangle (across (Morita.toQuasiFunctor f) i s))
    (q : QuotientData B (fun p : I × S => (t p.1 p.2).cone)) :
    Morita.IsLocalization S (restrictComposite f q.F).arrow := by
  refine localization_of_saturated_comp f q.F h ff
    (fun i s => (t i s).inverts q.F (q.kills (i, s))) ?_
  intro i j
  refine q.saturated _ _ (fun s : S => across (Morita.toQuasiFunctor f) j s) ?_ ?_
  · intro s
    obtain ⟨d, m, e⟩ := denominator_even h j s
    exact ⟨d, (Morita.toQuasiFunctor f).mapCohomology.map_degree m, e⟩
  · rintro ⟨k, s⟩ a
    obtain ⟨n, m⟩ := exists_pow_kills_cone
      (map_nilpotentDifference (Morita.toQuasiFunctor f) (ff k j).surjective (h.locallyNilpotent s.2 k j))
      (t k s) a
    exact ⟨List.replicate n s, (action_replicate ..).trans m⟩

def ofCones (h : Morita.OreSystem S) (f : Morita.DGFunctor A B)
    (ff : (Morita.toQuasiFunctor f).FullyFaithful)
    (t : ∀ i (s : S), ConeTriangle (across (Morita.toQuasiFunctor f) i s)) :
    StrictLocalization S :=
  let q := dgQuotient B (fun p : I × S => (t p.1 p.2).cone)
  ⟨_, restrictComposite f q.F, localization_of_quotient h f ff t q⟩

def ofConeCompletion (h : Morita.OreSystem S) (u : ConeEmbedding A) : StrictLocalization S :=
  ofCones h u.F u.ff (fun i s => u.cone ((Morita.toQuasiFunctor u.F).mapCohomology.map_degree
        (denominator_even h i s).choose_spec.1))

def localization (h : Morita.OreSystem S) : StrictLocalization S :=
  ofConeCompletion h (coneEmbedding A)

end

end OAI.CategoryTheory.BigradedDG.BarLocalization

/-! Saturation extension lemma for a derived map from a diagonal. Use a projective roof and the
bar saturation theorem. -/

namespace OAI.CategoryTheory.BigradedDG.BarLocalization

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Morita.Saturation

lemma saturated_comp {S X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℂ X] [Module ℂ Y] [Module ℂ Z]
    {a : S → X →ₗ[ℂ] X} {b : S → Y →ₗ[ℂ] Y} {c : S → Z →ₗ[ℂ] Z}
    {f : X → Y} {g : Y → Z} {k : X → Z}
    (p : Saturated a b f) (q : Saturated b c g) (h : ∀ x, g (f x) = k x) : Saturated a c k :=
  (funext h : (fun x => g (f x)) = k) ▸ q.comp p

variable {I J D : Type} {A : Morita.IndexedCategory I} {C : Morita.IndexedCategory J}
  {Q : Morita.Bimodule A A}

lemma saturated_left_equiv {P R : Morita.Bimodule A C} {i} (e : D → A.cohomHom i i) (j)
    (z : Morita.DerivedEquivalence P R) :
    Saturated (leftAction P i j e) (leftAction R i j e) z.cohomMap :=
  .ofBij (z.bijective ..) (map_zero _) (fun s x => z.leftAction (e s) x)

lemma saturated_right_equiv {P R : Morita.Bimodule C A} {i} (e : D → A.cohomHom i i) (j)
    (z : Morita.DerivedEquivalence P R) :
    Saturated (rightAction P j i e) (rightAction R j i e) z.cohomMap :=
  .ofBij (z.bijective ..) (map_zero _) (fun s x => z.rightAction x (e s))

lemma saturated_tensor_left (z : Morita.DerivedMap A.diagonal Q) (P : Morita.Bimodule A C)
    (i j) (e : D → A.cohomHom i i) (he : ∀ s, EvenHomogeneous (e s))
    (h : ∀ k, Saturated (leftAction A.diagonal i k e) (leftAction Q i k e) z.cohomMap) :
    Saturated (leftAction P i j e) (leftAction (Q ⊚ P) i j e)
      (fun x => z.cohomMap (A.diagonalUnit i) ⋈ x) := by
  suffices ∀ (R : Morita.Bimodule A A) (p : Morita.DerivedEquivalence R A.diagonal)
      (f : Morita.BimoduleMap R Q),
      (∀ k (x : R.cohomology i k), f.mapCohomology x = z.cohomMap (p.cohomMap x)) → _ from
    this _ (A.diagonal.resolutionMaps.toDerivedIso A.diagonal.resolution_quasi) z.projectiveLift
      (fun _ x => by rw [Morita.Zigzag.projectiveLift_cohomMap, Morita.BimoduleMap.toDerivedIso_h])
  intro R p f hf
  refine saturated_comp
    (saturated_left_equiv e j (P.leftUnit.symm.trans (p.symm.append P)))
    (saturated_append f P i j e he
      (fun k => saturated_comp (saturated_left_equiv e k p) (h k) (fun x => (hf k x).symm))) ?_
  intro x
  rw [Morita.Zigzag.trans_cohomMap, P.leftUnit_symm, Morita.Zigzag.append_barPairing,
      Morita.BimoduleMap.barMap_barPairing, Morita.BimoduleMap.id_h,
      hf, Morita.Zigzag.apply_symm]

lemma saturated_tensor_right (z : Morita.DerivedMap A.diagonal Q) (P : Morita.Bimodule C A)
    (i j) (e : D → A.cohomHom i i) (he : ∀ s, EvenHomogeneous (e s))
    (h : ∀ k, Saturated (rightAction A.diagonal k i e) (rightAction Q k i e) z.cohomMap) :
    Saturated (rightAction P j i e) (rightAction (P ⊚ Q) j i e)
      (fun x => x ⋈ z.cohomMap (A.diagonalUnit i)) := by
  suffices ∀ (R : Morita.Bimodule A A) (p : Morita.DerivedEquivalence R A.diagonal)
      (f : Morita.BimoduleMap R Q),
      (∀ k (x : R.cohomology k i), f.mapCohomology x = z.cohomMap (p.cohomMap x)) → _ from
    this _ (A.diagonal.resolutionMaps.toDerivedIso A.diagonal.resolution_quasi) z.projectiveLift
      (fun _ x => by rw [Morita.Zigzag.projectiveLift_cohomMap, Morita.BimoduleMap.toDerivedIso_h])
  intro R p f hf
  refine saturated_comp
    (saturated_right_equiv e j (P.rightUnit.symm.trans (p.symm.prepend P)))
    (saturated_prepend f P j i e he
      (fun k => saturated_comp (saturated_right_equiv e k p) (h k) (fun x => (hf k x).symm))) ?_
  intro x
  rw [Morita.Zigzag.trans_cohomMap, P.rightUnit_symm, Morita.Zigzag.prepend_barPairing,
      Morita.BimoduleMap.barMap_barPairing, Morita.BimoduleMap.id_h,
      hf, Morita.Zigzag.apply_symm]

end

end OAI.CategoryTheory.BigradedDG.BarLocalization

namespace OAI.CategoryTheory.BigradedDG.BarLocalization

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Morita.Saturation Function

private lemma saturated_of_comp_injective {S X Y Z : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z]
    [Module ℂ X] [Module ℂ Y] [Module ℂ Z]
    {a : S → X →ₗ[ℂ] X} {b : S → Y →ₗ[ℂ] Y} {c : S → Z →ₗ[ℂ] Z}
    {f : X → Y} {g : Y → Z}
    (p : Saturated a c (fun x => g (f x))) (gi : Injective g) (gz : g 0 = 0)
    (gs : ∀ s y, g (b s y) = c s (g y)) :
    Saturated a b f where
  step s x := gi ((p.step s x).trans (gs _ _).symm)
  ker x e := p.ker x (by rw [e, gz])
  sur y := by
    obtain ⟨w, x, d⟩ := p.sur (g y)
    exact ⟨w, x, gi ((mapWordAction gs w y).trans d)⟩

variable {I J : Type} {A B : Morita.IndexedCategory I} {C : Morita.IndexedCategory J}
  {F : Morita.QuasiFunctor A B id}
  {S : Set (Morita.EndFamily A)}

abbrev operator (S : Set (Morita.EndFamily A)) (i : I) := fun s : S => den A i s

section Mark
variable (r : Morita.RightAdjoint F)

-- Coordinates on the restriction bimodule.
private def coord {i j} (x : B.cohomHom (id i) (id j)) : (F.bimodule ⊚ r.bimodule).cohomology j i :=
  F.mark j ⋈ (x ▷ r.generator i)

private lemma coord_zero (i j) : coord r (i := i) (j := j) 0 = 0 := by
  rw [coord, map_zero, LinearMap.zero_apply, map_zero]

private lemma coord_iso (i j) : Bijective (coord r (i := i) (j := j)) :=
  (F.barPairing_bij r.bimodule j i).comp ((r.generator_corepresentable i).bij (id j))

private lemma coord_map_eq_unit {i j} (x : A.diagonal.cohomology j i) :
    coord r (F.mapCohomology x) = r.unit.cohomMap x := by
  have e : (show A.cohomHom i j from x) ▷ A.diagonalUnit i = x :=
    Morita.cohomComp_id (show A.cohomHom i j from x)
  nth_rw 2 [← e]
  rw [Morita.Zigzag.leftAction, r.unit_point, Morita.barPairing_leftAction, ← F.lift_mark,
      Morita.barPairing_balance, coord]

set_option backward.isDefEq.respectTransparency false in
lemma saturated_unit_left (h : Morita.IsLocalization S F) (i j) :
    Saturated (leftAction A.diagonal j i (operator S j)) (leftAction (F.bimodule ⊚ r.bimodule) j i
        (operator S j)) r.unit.cohomMap := by
  have w : Saturated (leftAction A.diagonal j i (operator S j))
      (leftAction B.diagonal (id j) (id i) (fun s => across F j s)) (fun x => F.mapCohomology x) :=
    saturated_of_localIso (a := leftAction A.diagonal j i (den A j))
      (b := leftAction B.diagonal (id j) (id i) (across F j)) (h.post i j)
      (fun s _ x => F.mapCohomology_mul (den A j s) x)
  refine saturated_comp w (.ofBij (coord_iso r i j) (coord_zero r i j) ?_) (coord_map_eq_unit r)
  intro s x
  change coord r (F.mapCohomology (den A j s) ⋄ x) = den A j s ▷ coord r x
  rw [coord, coord, Morita.leftAction_assoc, Morita.barPairing_leftAction, ← F.lift_mark,
      Morita.barPairing_balance]

lemma saturated_unit_right (h : Morita.IsLocalization S F) (i j) :
    Saturated (rightAction A.diagonal j i (operator S i)) (rightAction (F.bimodule ⊚ r.bimodule) j i
        (operator S i)) r.unit.cohomMap := by
  refine saturated_comp (saturated_precomp h i j) (.ofBij (coord_iso r i j) (coord_zero r i j) ?_)
    (coord_map_eq_unit r)
  intro s x
  change coord r (x ⋄ F.mapCohomology (den A i s)) = coord r x ◁ den A i s
  rw [coord, coord, Morita.leftAction_assoc, Morita.barPairing_rightAction, r.generator_turn,
      Morita.actions_commute]

lemma saturated_extend_left (h : Morita.IsLocalization S F) (P : Morita.Bimodule A C) (i j) :
    Saturated (leftAction P i j (operator S i))
      (leftAction (r.bimodule ⊚ P) (id i) j (fun s => across F i s))
      (fun x => r.generator i ⋈ x) := by
  have t : Saturated (leftAction P i j (operator S i))
      (leftAction (F.bimodule ⊚ r.bimodule ⊚ P) i j (operator S i))
      (fun x => F.mark i ⋈ r.generator i ⋈ x) := by
    refine saturated_comp
      (saturated_tensor_left r.unit P i j _ (denominator_even h.ore i) (fun k => saturated_unit_left r h k i))
      (saturated_left_equiv _ j (Morita.barAssociator F.bimodule r.bimodule P).symm) ?_
    intro x
    rw [r.unit_point, Morita.barAssociator_symm_pair]
  refine saturated_of_comp_injective (g := fun y => F.mark i ⋈ y) t
    (F.barPairing_bij (r.bimodule ⊚ P) i j).injective (map_zero _) ?_
  intro s y
  change F.mark i ⋈ (F.mapCohomology (den A i s) ▷ y) = den A i s ▷ F.mark i ⋈ y
  rw [Morita.barPairing_leftAction, ← F.lift_mark, Morita.barPairing_balance]

include r in
lemma saturated_extend_right (h : Morita.IsLocalization S F) (P : Morita.Bimodule C A) (j i) :
    Saturated (rightAction P j i (operator S i))
      (rightAction (P ⊚ F.bimodule) j (id i) (fun s => across F i s))
      (fun x => x ⋈ F.mark i) := by
  have t : Saturated (rightAction P j i (operator S i))
      (rightAction ((P ⊚ F.bimodule) ⊚ r.bimodule) j i (operator S i))
      (fun x => (x ⋈ F.mark i) ⋈ r.generator i) := by
    refine saturated_comp
      (saturated_tensor_right r.unit P i j _ (denominator_even h.ore i) (fun k => saturated_unit_right r h i k))
      (saturated_right_equiv _ j (Morita.barAssociator P F.bimodule r.bimodule)) ?_
    intro x
    rw [r.unit_point, Morita.barAssociator_pair]
  refine saturated_of_comp_injective (g := fun y => y ⋈ r.generator i) t
    (r.enter_bij (P ⊚ F.bimodule) j i).injective (by rw [map_zero, LinearMap.zero_apply]) ?_
  intro s y
  change (y ◁ F.mapCohomology (den A i s)) ⋈ r.generator i = (y ⋈ r.generator i) ◁ den A i s
  rw [Morita.barPairing_balance, r.generator_turn, Morita.barPairing_rightAction]

end Mark

lemma module_fractions (h : Morita.IsLocalization S F) : Morita.BimoduleFractions S F where
  pre := fractions_precomp h
  left P r i j :=
    localIso_of_saturated (leftClosedUnderWords P i j h.ore) (leftClosedUnderWords' F (r.bimodule ⊚ P) i j h.ore)
      (saturated_extend_left r h P i j)
      (fun s m => turnL _ j _ (h.inverts s m i))
  right P j i :=
    localIso_of_saturated (rightClosedUnderWords P j i h.ore) (rightClosedUnderWords' F (P ⊚ F.bimodule) j i h.ore)
      (saturated_extend_right F.rightAdjointData h P j i)
      (fun s m => turnR _ j _ (h.inverts s m i))

end

end OAI.CategoryTheory.BigradedDG.BarLocalization

/-! Local modules and extension of enhanced arrows. -/

namespace OAI.CategoryTheory.BigradedDG.BarLocalization

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Morita.Saturation Function

variable {I J : Type} {A B : Morita.IndexedCategory I} {C : Morita.IndexedCategory J}
  {F : Morita.QuasiFunctor A B id}
  {S : Set (Morita.EndFamily A)}

def IsLocalLeft (S : Set (Morita.EndFamily A)) (P : Morita.Bimodule A C) : Prop :=
  ∀ s ∈ S, ∀ i j, Bijective (fun x : P.cohomology i j => den A i s ▷ x)

private lemma bijective_of_semiconj {X Y : Type} {p : X → X} {q : Y → Y}
    {e : X → Y} (iso : Bijective e) (h : Semiconj e p q) (ok : Bijective p) :
    Bijective q :=
  (Bijective.of_comp_iff _ iso).mp
    ((funext h : e ∘ p = q ∘ e) ▸ iso.comp ok)

lemma bijective_extend_left (h : Morita.IsLocalization S F) (r : Morita.RightAdjoint F)
    (P : Morita.Bimodule A C)
    (ok : IsLocalLeft S P) (i j) :
    Bijective (fun x : P.cohomology i j => r.generator i ⋈ x) :=
  bijective_of_localIso ((module_fractions h).left P r i j) (map_sub _) (fun s _ x => by
    rw [Morita.barPairing_leftAction, r.generator_turn, Morita.barPairing_balance])
    (fun _ _ => map_zero _) (fun s m => ok s m i j)

lemma bijective_unit_left (h : Morita.IsLocalization S F) (r : Morita.RightAdjoint F)
    (P : Morita.Bimodule A C)
    (ok : IsLocalLeft S P) (i j) :
    Bijective ((r.insertUnitLeft P).cohomMap (i := i) (j := j)) := by
  rw [funext (r.insertUnitLeft_h (P := P) (i := i) (k := j))]
  exact (F.barPairing_bij _ i j).comp (bijective_extend_left h r P ok i j)

variable {g : I → J}

lemma isLocal_of_inverts (G : Morita.QuasiFunctor A C g) (inv : Morita.InvertsAll S G) :
    IsLocalLeft S G.bimodule := by
  intro s m i j
  refine bijective_of_semiconj (G.universal i j) ?_ (turnL C.diagonal j _ (inv s m i))
  intro x
  change G.mark i ◁ (G.mapCohomology (den A i s) ⋄ x) = _
  rw [← Morita.rightAction_assoc, G.lift_mark, Morita.actions_commute]

private def extensionOfPoint (G : Morita.QuasiFunctor A C g) (P : Morita.Bimodule B C)
    (t : ∀ i, P.cohomology (id i) (g i))
    (gr : ∀ i, Morita.Homogeneous 0 (t i))
    (rep : ∀ i j, Bijective (fun x : C.cohomHom j (g i) => t i ◁ x))
    (z : Morita.DerivedEquivalence G.bimodule (F.bimodule ⊚ P))
    (mark : ∀ i, z.cohomMap (G.mark i) = F.mark i ⋈ t i) :
    Morita.LocalizationLift F G where
  lift := ⟨P, t, gr, rep⟩
  commutes := Morita.QuasiFunctor.MarkedIso.symm ⟨z, mark⟩

def extension (h : Morita.IsLocalization S F) (r : Morita.RightAdjoint F)
    (G : Morita.QuasiFunctor A C g)
    (inv : Morita.InvertsAll S G) : Morita.LocalizationLift F G :=
  let ok := isLocal_of_inverts G inv
  extensionOfPoint G (r.bimodule ⊚ G.bimodule)
    (fun i => r.generator i ⋈ G.mark i)
    (fun i => (r.generator_gr i).barPairing_zero (G.degree_mark i))
    (fun i j => by
      simp only [Morita.barPairing_rightAction]
      exact (bijective_extend_left h r G.bimodule ok i j).comp (G.universal i j))
    ((r.insertUnitLeft G.bimodule).upgrade (bijective_unit_left h r G.bimodule ok))
    (fun i => by rw [Morita.Zigzag.upgrade_cohomMap, r.insertUnitLeft_h])

end

end OAI.CategoryTheory.BigradedDG.BarLocalization

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open BarLocalization

def moduleLocalization : Morita.FractionCalculus where
  localize _ h := (localization h).toLocalization
  bimoduleFractions := module_fractions
  extendAlong {_ _ _ _ _ _ _ F} h G inv := extension h F.rightAdjointData G inv

end

end OAI.CategoryTheory.BigradedDG
