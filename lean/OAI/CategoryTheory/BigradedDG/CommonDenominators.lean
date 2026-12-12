import OAI.CategoryTheory.BigradedDG.BarLocalization
import OAI.CategoryTheory.BigradedDG.Morita.PolynomialLocalization

/-!
A common set of denominators makes the base change comparison for localized kernels invertible.
-/

/-! Change of scalars through common denominators. -/

namespace OAI.CategoryTheory.BigradedDG.CommonDenominators

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Morita.Saturation Function

/-- Left localized extension map followed by `k` agrees via charts with right localized
extension. Thus k bijective provided each right denominator is reachable from left. -/
lemma pentagon {P Q X Y Z W V : Type}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup W] [AddCommGroup V]
    {S : Set P} {R : Set Q}
    {f : Y → W} {g : X → Z} (α : X → Y) (β : Z → V)
    {ys : P → Y → Y} {ws : P → W → W} {xr : Q → X → X} {zr : Q → Z → Z}
    (wf : Morita.FractionCriterion S ys ws f) (wg : Morita.FractionCriterion R xr zr g)
    (vs : P → V → V) (unit : ∀ s ∈ S, Bijective (vs s))
    (ai : Surjective α) (bi : Bijective β) (az : α 0 = 0) (bz : β 0 = 0)
    (lift : ∀ t ∈ R, ∃ s ∈ S,
      (∀ x, α (xr t x) = ys s (α x)) ∧ (∀ z, β (zr t z) = vs s (β z)))
    {k : W → V} (sq : ∀ x, k (f (α x)) = β (g x))
    (sub : ∀ w u, k (w-u) = k w - k u)

    (step : ∀ s ∈ S, ∀ w, k (ws s w) = vs s (k w))
    (fz : f 0 = 0) (fs : ∀ s ∈ S, ∀ y, f (ys s y) = ws s (f y))
    (wz : ∀ s ∈ S, ws s 0 = 0) (vz : ∀ s ∈ S, vs s 0 = 0) :
    Bijective k := by
  suffices h : Morita.FractionCriterion S ys vs (fun y => k (f y)) from
    localIso_of_triangle wf h fz fs wz vz sub step (fun _ => rfl)
  refine ⟨unit, ?_, ?_⟩
  · intro y e
    obtain ⟨x, rfl⟩ := ai y
    obtain ⟨t, m, d⟩ := wg.kernel_torsion x (bi.injective (by rw [bz, ← sq, e]))
    obtain ⟨s, n, a, -⟩ := lift t m
    exact ⟨s, n, by rw [← a, d, az]⟩
  · intro v
    obtain ⟨z, rfl⟩ := bi.surjective v
    obtain ⟨t, m, x, d⟩ := wg.clearsDenominators z
    obtain ⟨s, n, -, b⟩ := lift t m
    exact ⟨s, n, α x, by rw [sq, ← b, d]⟩

variable {I J : Type} {A C : Morita.IndexedCategory I} {B D : Morita.IndexedCategory J}
  {f : I → J} {S : Set (Morita.EndFamily A)} {R : Set (Morita.EndFamily B)}
  {F : Morita.QuasiFunctor A B f} {T : Morita.QuasiFunctor A C (fun i => i)}
  {U : Morita.QuasiFunctor B D (fun i => i)} {G : Morita.QuasiFunctor C D f}

/-- Square path. -/
abbrev SquarePath (F : Morita.QuasiFunctor A B f) (T : Morita.QuasiFunctor A C (fun i => i))
    (U : Morita.QuasiFunctor B D (fun i => i)) (G : Morita.QuasiFunctor C D f) :=
  (F.compose U).MarkedIso (T.compose G)

structure LocalizationSquare (S : Set (Morita.EndFamily A)) (R : Set (Morita.EndFamily B))
    (F : Morita.QuasiFunctor A B f) (T : Morita.QuasiFunctor A C (fun i => i))
    (U : Morita.QuasiFunctor B D (fun i => i)) (G : Morita.QuasiFunctor C D f) : Prop where
  left : Morita.IsLocalization S T
  right : Morita.IsLocalization R U
  lift_denominator (i : I) : ∀ t ∈ R, ∃ s ∈ S, F.mapCohomology (den A i s) = den B (f i) t
  commutes {i k} (a : A.cohomHom i k) : U.mapCohomology (F.mapCohomology a) = G.mapCohomology (T.mapCohomology a)

lemma path_commutes (p : SquarePath F T U G) {i k} (a : A.cohomHom i k) :
    U.mapCohomology (F.mapCohomology a) = G.mapCohomology (T.mapCohomology a) :=
  (F.compose_h U a).symm.trans ((p.map a).trans (T.compose_h G a))

lemma fractions_left (h : Morita.IsLocalization S T) (P : Morita.Bimodule A B)
    (r : Morita.RightAdjoint T) (i j) :
    Morita.FractionCriterion S
      (fun s x => den A i s ▷ x)
      (fun s x => across T i s ▷ x)
      (fun x : P.cohomology i j => r.generator i ⋈ x) := by
  have w := (moduleLocalization.bimoduleFractions h).left P r i j
  dsimp only [id] at w
  exact w

lemma fractions_right (h : Morita.IsLocalization S T) (P : Morita.Bimodule B A) (j i) :
    Morita.FractionCriterion S
      (fun s x => x ◁ den A i s)
      (fun s x => x ◁ across T i s)
      (fun x : P.cohomology j i => x ⋈ T.mark i) := by
  have w := (moduleLocalization.bimoduleFractions h).right P j i
  dsimp only [id] at w
  exact w

lemma fractions_postcomp (h : Morita.IsLocalization S T) (i k) :
    Morita.FractionCriterion S
      (fun s x => den A k s ⋄ x)
      (fun s x => across T k s ⋄ x)
      (fun x : A.cohomHom i k => T.mapCohomology x) :=
  h.post i k

lemma fractions_precomp (h : Morita.IsLocalization S T) (i k) :
    Morita.FractionCriterion S
      (fun s x => x ⋄ den A i s)
      (fun s x => x ⋄ across T i s)
      (fun x : A.cohomHom i k => T.mapCohomology x) :=
  (moduleLocalization.bimoduleFractions h).pre i k

lemma isUnit_image (h : Morita.IsLocalization S T) (i) :
    ∀ s ∈ S, IsUnit (Morita.toEnd (across T i s)) :=
  fun s m => h.inverts s m i

lemma bijective_vertical (h : LocalizationSquare S R F T U G) (r : Morita.RightAdjoint T)
    (s : Morita.RightAdjoint U)
    {e} (z : Morita.Zigzag e (r.bimodule ⊚ F.bimodule) (G.bimodule ⊚ s.bimodule))
    (i) (mark : z.cohomMap (r.generator i ⋈ F.mark i) = G.mark i ⋈ s.generator (f i)) (j) :
    Bijective (z.cohomMap (i := i) (j := j)) := by
  refine pentagon (fun x => F.mark i ◁ x) (tensorGenerator G s)
    (fractions_left h.left F.bimodule r i j) (fractions_postcomp h.right j (f i))
    (fun a v => across T i a ▷ v)
    (fun a m => turnL (G.bimodule ⊚ s.bimodule) j _ (isUnit_image h.left i a m))
    (F.universal i j).surjective (tensorGenerator_bij G s j i) (map_zero _)
    (tensorGenerator_zero G s j i) ?_ ?_ (map_sub z.cohomMap)
    (fun a _ w => z.leftAction (across T i a) w)
    (map_zero _) ?_ (fun _ _ => map_zero _) (fun _ _ => map_zero _)

  · intro t m
    obtain ⟨a, n, d⟩ := h.lift_denominator i t m
    refine ⟨a, n, ?_, ?_⟩
    · intro x
      rw [← d, ← Morita.rightAction_assoc, F.lift_mark, Morita.actions_commute]
    · intro y
      rw [across, ← d, h.commutes, tensorGenerator_left]
  · intro x
    rw [← Morita.barPairing_rightAction, Morita.Zigzag.rightAction, mark,
        Morita.barPairing_rightAction, tensorGenerator, s.generator_turn]
  · intro a _ y
    rw [Morita.barPairing_leftAction, across, r.generator_turn, Morita.barPairing_balance]

lemma bijective_horizontal (h : LocalizationSquare S R F T U G) (r : Morita.RightAdjoint F)
    (s : Morita.RightAdjoint G)
    {e} (z : Morita.Zigzag e (r.bimodule ⊚ T.bimodule) (U.bimodule ⊚ s.bimodule))
    (i) (mark : z.cohomMap (r.generator i ⋈ T.mark i) = U.mark (f i) ⋈ s.generator i) (j) :
    Bijective (z.cohomMap (i := j) (j := i)) := by
  refine pentagon (fun x => x ▷ r.generator i) (tensorGenerator U s)
    (fractions_right h.left r.bimodule j i) (fractions_precomp h.right (f i) j)
    (fun a v => v ◁ across T i a)
    (fun a m => turnR (U.bimodule ⊚ s.bimodule) j _ (isUnit_image h.left i a m))
    ((r.generator_corepresentable i).bij j).surjective (tensorGenerator_bij U s i j)
    (by rw [map_zero, LinearMap.zero_apply])
    (tensorGenerator_zero U s i j) ?_ ?_ (map_sub z.cohomMap)
    (fun a _ w => z.rightAction w (across T i a))
    (by rw [map_zero, LinearMap.zero_apply]) ?_
    (fun _ _ => by rw [map_zero, LinearMap.zero_apply])
    (fun _ _ => by rw [map_zero, LinearMap.zero_apply])

  · intro t m
    obtain ⟨a, n, d⟩ := h.lift_denominator i t m
    refine ⟨a, n, ?_, ?_⟩
    · intro x
      rw [← d, Morita.leftAction_assoc, r.generator_turn, Morita.actions_commute]
    · intro y
      rw [across, ← d, h.commutes, tensorGenerator_right]
  · intro x
    rw [← Morita.barPairing_leftAction, Morita.Zigzag.leftAction, mark,
        Morita.barPairing_leftAction, ← U.lift_mark, Morita.barPairing_balance, tensorGenerator]
  · intro a _ y
    rw [Morita.barPairing_balance, Morita.barPairing_rightAction, across, T.lift_mark]

lemma vertical_mate_point (p : SquarePath F T U G) (r : Morita.RightAdjoint T)
    (s : Morita.RightAdjoint U) (i) :
    (mate r s p.eqv.toDerivedMap).cohomMap (r.generator i ⋈ F.mark i) = G.mark i ⋈ s.generator
      (f i) :=
  mate_enter r s p.eqv.toDerivedMap _ _
    ((p.eqv.toDerivedMap_cohomMap _).trans (p.mark i))

lemma horizontal_mate_point (p : SquarePath F T U G) (r : Morita.RightAdjoint F)
    (s : Morita.RightAdjoint G) (i) :
    (mate r s p.symm.eqv.toDerivedMap).cohomMap (r.generator i ⋈ T.mark i) =
      U.mark (f i) ⋈ s.generator i :=
  mate_enter r s p.symm.eqv.toDerivedMap _ _
    ((p.symm.eqv.toDerivedMap_cohomMap _).trans (p.symm.mark i))

def verticalEquiv (h : LocalizationSquare S R F T U G) (p : SquarePath F T U G)
    (r : Morita.RightAdjoint T) (s : Morita.RightAdjoint U) :
    Morita.DerivedEquivalence (r.bimodule ⊚ F.bimodule) (G.bimodule ⊚ s.bimodule) :=
  (mate r s p.eqv.toDerivedMap).upgrade
    (fun i j => bijective_vertical h r s _ i (vertical_mate_point p r s i) j)

def horizontalEquiv (h : LocalizationSquare S R F T U G) (p : SquarePath F T U G)
    (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G) :
    Morita.DerivedEquivalence (r.bimodule ⊚ T.bimodule) (U.bimodule ⊚ s.bimodule) :=
  (mate r s p.symm.eqv.toDerivedMap).upgrade
    (fun j i => bijective_horizontal h r s _ i (horizontal_mate_point p r s i) j)

lemma verticalEquiv_point (h : LocalizationSquare S R F T U G) (p : SquarePath F T U G)
    (r : Morita.RightAdjoint T) (s : Morita.RightAdjoint U) (i) :
    (verticalEquiv h p r s).cohomMap (r.generator i ⋈ F.mark i) = G.mark i ⋈ s.generator (f i) := by
  rw [verticalEquiv, Morita.Zigzag.upgrade_cohomMap]
  exact vertical_mate_point p r s i

lemma horizontalEquiv_point (h : LocalizationSquare S R F T U G) (p : SquarePath F T U G)
    (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G) (i) :
    (horizontalEquiv h p r s).cohomMap (r.generator i ⋈ T.mark i) =
      U.mark (f i) ⋈ s.generator i := by
  rw [horizontalEquiv, Morita.Zigzag.upgrade_cohomMap]
  exact horizontal_mate_point p r s i

end

end OAI.CategoryTheory.BigradedDG.CommonDenominators

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace CommonDenominators

variable {A B C D : Morita.DGAlgebra}
  {F : Morita.AlgebraMorphism A B} {T : Morita.AlgebraMorphism A C} {U : Morita.AlgebraMorphism B D}
    {G : Morita.AlgebraMorphism C D}
  {S : Set (Morita.EndFamily A)} {R : Set (Morita.EndFamily B)}

def verticalPointedEquiv (h : LocalizationSquare S R F T U G) (p : SquarePath F T U G)
    (r : Morita.RightAdjoint T) (s : Morita.RightAdjoint U) :
    Morita.PointedEquivalence (r.pointedBimodule.comp F.pointedBimodule)
      (G.pointedBimodule.comp s.pointedBimodule) := by
  dsimp only [Morita.QuasiFunctor.pointedBimodule, Morita.RightAdjoint.pointedBimodule, id,
      Morita.AlgebraMorphism] at *
  exact ⟨verticalEquiv (f := fun i => i) h p r s, verticalEquiv_point (f := fun i => i) h p r s ()⟩

def horizontalPointedEquiv (h : LocalizationSquare S R F T U G) (p : SquarePath F T U G)
    (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G) :
    Morita.PointedEquivalence (r.pointedBimodule.comp T.pointedBimodule)
      (U.pointedBimodule.comp s.pointedBimodule) := by
  dsimp only [Morita.QuasiFunctor.pointedBimodule, Morita.RightAdjoint.pointedBimodule, id,
      Morita.AlgebraMorphism] at *
  exact ⟨horizontalEquiv (f := fun i => i) h p r s, horizontalEquiv_point (f := fun i => i) h p r s
      ()⟩

lemma adjoint_pullback (r : Morita.RightAdjoint F) : Morita.UniversalPairingIso r.pointedBimodule :=
  fun M => r.enter_bij M () ()

lemma beck_chevalley (h : LocalizationSquare S R F T U G) (p : SquarePath F T U G) :
    Morita.BaseChangeSquare F T U G where
  commutes := ⟨p⟩
  horizontal := ⟨T.rightAdjointData, U.rightAdjointData, adjoint_pullback _, adjoint_pullback _, ⟨verticalPointedEquiv h p _ _⟩⟩
  vertical := ⟨F.rightAdjointData, G.rightAdjointData, adjoint_pullback _, adjoint_pullback _, ⟨horizontalPointedEquiv h p _ _⟩⟩

lemma lift_closure {X Y : Type} [Monoid X] [Monoid Y]
    (f : X →* Y) (s : Set X) (y : Y) (h : y ∈ Submonoid.closure (f '' s)) :
    ∃ x ∈ Submonoid.closure s, f x = y := by
  induction h using Submonoid.closure_induction with
  | mem _ m =>
    obtain ⟨x, n, rfl⟩ := m
    exact ⟨x, Submonoid.subset_closure n, rfl⟩
  | one => exact ⟨1,one_mem _,map_one f⟩
  | mul _ _ _ _ i j =>
    obtain ⟨x, m, rfl⟩ := i
    obtain ⟨y, n, rfl⟩ := j
    exact ⟨x*y, mul_mem m n, map_mul f x y⟩

lemma common_of_image (W : Set (Morita.AlgebraCohomology A)) (p : SquarePath F T U G)
    (l : Morita.IsLocalization (Morita.generatedFamilies W) T) (r : Morita.IsLocalization
        (Morita.generatedFamilies (F.ring '' W)) U) :
    LocalizationSquare (Morita.generatedFamilies W) (Morita.generatedFamilies (F.ring '' W)) F T U
      G where
  left := l
  right := r
  lift_denominator := by
    rintro ⟨⟩ s m
    obtain ⟨x, n, d⟩ := lift_closure F.ring.toMonoidHom W (s ()) m
    exact ⟨fun | () => x, n, d⟩
  commutes := path_commutes p

end CommonDenominators

theorem base_change_of_common_denominators : Morita.LocalizationBaseChange := by
  rintro _ _ _ _ F W T U G l r ⟨p⟩
  exact CommonDenominators.beck_chevalley (CommonDenominators.common_of_image W p l r) p

end

end OAI.CategoryTheory.BigradedDG
