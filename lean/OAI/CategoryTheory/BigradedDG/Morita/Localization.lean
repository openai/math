import OAI.CategoryTheory.BigradedDG.Morita.BimoduleFractions

/-!
Pointed kernels that invert a specified family of endomorphisms. Restriction preserves the
localization criterion.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function
open Pointed

lemma PointedBimodule.kernelClass_left {A B : Morita.DGAlgebra} (p : PointedBimodule A B () ()) :
    p.left.kernelClass = p.kernelClass ≫ᶜ (alg B).basepointEvaluation :=
  (PointedFunctor.rightAdjoint_restrict (B.scalar ()) () p).symm

lemma QuasiFunctor.kernelClass_left {A B : Morita.DGAlgebra} (F : AlgebraMorphism A B) :
    F.pointedBimodule.left.kernelClass = (F.pointed ()).kernel ≫ᶜ (alg B).basepointEvaluation :=
  F.pointedBimodule.kernelClass_left

lemma QuasiFunctor.matchesDenominators_of_image {A B : Morita.DGAlgebra} {F : AlgebraMorphism A B}
    {S : Set (AlgebraCohomology A)} {T : Set (AlgebraCohomology B)}
    (h : F.ring '' S = T) : F.MatchesDenominators (constantFamilies S) (constantFamilies T) := by
  subst T
  intro i
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨fun _ => F.ring (s ()), ⟨_, hs, rfl⟩, rfl⟩
  · rintro _ ⟨t, ⟨x, hx, e⟩, rfl⟩
    exact ⟨fun _ => x, hx, e⟩

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {S : Set (EndFamily A)} {T : Set (EndFamily B)}
  {f : I → J} {g : J → K} {F : QuasiFunctor A B f}

lemma QuasiFunctor.MatchesDenominators.inverts {G : QuasiFunctor B C g}
    (h : F.MatchesDenominators S T) (a : InvertsAll T G) :
    InvertsAll S (F.compose G) := by
  intro s hs i
  obtain ⟨t, ht, e⟩ := h.back i s hs
  have p : ((F.compose G).onEnd i (s i)).val = (G.onEnd (f i) (t (f i))).val :=
    (F.compose_h G (s i).val).trans (congrArg G.mapCohomology e)
  change (F.compose G).onEnd i (s i) = G.onEnd (f i) (t (f i)) at p
  rw [p]
  exact a t ht (f i)

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function Pointed
open scoped AlgebraMorphismClass

attribute [local irreducible] Cochain.coh QuasiFunctor.rightAdjointData

namespace FractionCriterion
variable {X Y X' Y' D : Type} [Zero X] [Zero Y] [Zero X'] [Zero Y']
  {S : Set D} {a : D → X → X} {b : D → Y → Y} {f : X → Y}

lemma pullback (h : FractionCriterion S a b f)
    {a' : D → X' → X'} {b' : D → Y' → Y'} {f' : X' → Y'}
    {l : X' → X} {r : Y' → Y}
    (hl : Bijective l) (hr : Bijective r)
    (zl : l 0 = 0) (zr : r 0 = 0) (eq : ∀ x, r (f' x) = f (l x))
    (ax : ∀ s x, l (a' s x) = a s (l x))
    (by' : ∀ s y, r (b' s y) = b s (r y)) :
    FractionCriterion S a' b' f' where
  action_bijective s ms := by
    apply (Bijective.of_comp_iff' hr _).mp
    rw [show r ∘ b' s = b s ∘ r from funext (by' s)]
    exact (h.action_bijective s ms).comp hr
  kernel_torsion x hx := by
    obtain ⟨s, m, k⟩ := h.kernel_torsion (l x) (by rw [← eq, hx, zr])
    exact ⟨s, m, hl.1 (by rw [ax, zl, k])⟩
  clearsDenominators y := by
    obtain ⟨s, m, x, e⟩ := h.clearsDenominators (r y)
    obtain ⟨x, rfl⟩ := hl.2 x
    exact ⟨s, m, x, hr.1 (by rw [by', eq, e])⟩

end FractionCriterion

variable {A B C : Morita.DGAlgebra} {I D : Type} {M : IndexedCategory I}

namespace Pointed

def LocalizationCriterion (S : Set D) (a : D → AlgebraCohomology A) (b : D → AlgebraCohomology B)
    {P : Morita.Bimodule A B} (t : P.cohomology () ()) : Prop :=
  ∀ {I : Type} {M : IndexedCategory I} (Q : Morita.Bimodule M A) (i),
    FractionCriterion S (fun d x => x ◁ (a d).val) (fun d y => y ◁ (b d).val)
      (fun x : Q.cohomology i () => x ⋈ t)

def KernelClass.Localizes (S : Set D) (a : D → AlgebraCohomology A) (b : D → AlgebraCohomology B)
    (c : KernelClass (alg A) (alg B)) : Prop :=
  ∃ p : PointedBimodule A B () (), p.kernelClass = c ∧ LocalizationCriterion S a b p.point

variable {S : Set D}

lemma KernelClass.localizes_iff {a : D → AlgebraCohomology A} {b : D → AlgebraCohomology B}
    {p : PointedBimodule A B () ()} :
    KernelClass.Localizes S a b p.kernelClass ↔ LocalizationCriterion S a b p.point := by
  refine ⟨?_, fun h => ⟨_, rfl, h⟩⟩
  rintro ⟨p', e, h⟩ _ _ Q i
  obtain ⟨d⟩ := eq_iff.mp e
  refine (h Q i).postcompose ((d.map.prepend Q).bijective ..) (map_zero _) ?_
    (fun _ _ => Zigzag.rightAction ..)
  intro x; rw [Zigzag.prepend_barPairing, d.map_point]

private lemma pair {a : D → AlgebraCohomology A} {c : D → AlgebraCohomology C}
    {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} (s : P.cohomology () ())
      (t : Q.cohomology () ()) :
    LocalizationCriterion S a c (s ⋈ t) ↔
      ∀ {I : Type} {M : IndexedCategory I} (R : Morita.Bimodule M A) (i),
        FractionCriterion S (fun d x => x ◁ (a d).val) (fun d y => y ◁ (c d).val)
          (fun x : R.cohomology i () => (x ⋈ s) ⋈ t) := by
  constructor
  · intro h I M R i
    exact (h R i).postcompose ((barAssociator R P Q).bijective ..) (map_zero _)
      (fun x => (barAssociator_pair _ _ _).symm)
      (fun _ _ => Zigzag.rightAction ..)
  · intro h I M R i
    exact (h R i).postcompose ((barAssociator R P Q).symm.bijective ..) (map_zero _)
      (fun x => (barAssociator_symm_pair _ _ _).symm)
      (fun _ _ => Zigzag.rightAction ..)

variable {a : D → AlgebraCohomology A} {b : D → AlgebraCohomology B} {c : D → AlgebraCohomology C}

private lemma prepend_raw {F : AlgebraMorphism A B} (r : RightAdjoint F)
    {Q : Morita.Bimodule A C} {t : Q.cohomology () ()}
    (h : LocalizationCriterion S a c t) :
    LocalizationCriterion S (F.ring ∘ a) c (r.generator () ⋈ t) := by
  apply (pair _ _).mpr
  intro I M R i
  exact (h (R ⊚ r.bimodule) i).pullback (r.enter_bij R i ()) bijective_id
    (barPairing_zero_left _) rfl (fun _ => rfl)
    (fun d x => r.ract_enter (a d).val x) (fun _ _ => rfl)

private lemma of_append_raw {F : AlgebraMorphism C B} (r : RightAdjoint F)
    {P : Morita.Bimodule A B} {s : P.cohomology () ()}
    (h : LocalizationCriterion S a c (s ⋈ r.generator ())) :
    LocalizationCriterion S a (F.ring ∘ c) s := by
  intro I M R i
  exact ((pair _ _).mp h R i).pullback bijective_id (r.enter_bij (R ⊚ P) i ())
    rfl (barPairing_zero_left _) (fun _ => rfl)
    (fun _ _ => rfl) (fun d y => r.ract_enter (c d).val y)

lemma KernelClass.Localizes.prepend (f : AlgebraMorphismClass A B) {q : KernelClass (alg A) (alg C)}
    (h : KernelClass.Localizes S a c q) :
    KernelClass.Localizes S (f.algebraMap ∘ a) c (f.asPointedFunctor.rightAdjoint ≫ᶜ q) := by
  induction f using AlgebraMorphismClass.ind with | ofAlgebraClass F =>
  induction q using KernelClass.ind with | _ p =>
  rw [AlgebraMorphismClass.asPointedFunctor_ofMorphism, PointedFunctor.rightAdjoint_pointedFunctor
      F.rightAdjointData,
    ← KernelClass.comp_mk (F.rightAdjointData.generator_gr ()) p.point_degree, KernelClass.localizes_iff]
  exact prepend_raw F.rightAdjointData (KernelClass.localizes_iff.mp h)

lemma KernelClass.Localizes.of_append {f : AlgebraMorphismClass C B}
    {q : KernelClass (alg A) (alg B)}
    (h : KernelClass.Localizes S a c (q ≫ᶜ f.asPointedFunctor.rightAdjoint)) :
    KernelClass.Localizes S a (f.algebraMap ∘ c) q := by
  induction f using AlgebraMorphismClass.ind with | ofAlgebraClass F =>
  induction q using KernelClass.ind with | _ p =>
  rw [AlgebraMorphismClass.asPointedFunctor_ofMorphism, PointedFunctor.rightAdjoint_pointedFunctor
      F.rightAdjointData,
    ← KernelClass.comp_mk p.point_degree (F.rightAdjointData.generator_gr ()), KernelClass.localizes_iff] at h
  exact KernelClass.localizes_iff.mpr (of_append_raw F.rightAdjointData h)

lemma KernelClass.localizes_image {D' : Type} {a : D' → AlgebraCohomology A}
    {b : D' → AlgebraCohomology B} (g : D → D')
    {q : KernelClass (alg A) (alg B)}
    (h : KernelClass.Localizes S (a ∘ g) (b ∘ g) q) :
    KernelClass.Localizes (g '' S) a b q := by
  obtain ⟨p, e, h⟩ := h
  refine ⟨p, e, fun R i => (h R i).transportAlong bijective_id bijective_id
    rfl rfl (fun _ => rfl) (fun d d' => g d = d') ?_ ?_ ?_ ?_⟩
  · exact fun d m => ⟨_, ⟨d, m, rfl⟩, rfl⟩
  · rintro _ ⟨d, m, rfl⟩; exact ⟨_, m, rfl⟩
  · rintro d _ rfl x; rfl
  · rintro d _ rfl x; rfl

end Pointed

lemma FractionCriterion.constantFamilies_iff {X Y : Type} [Zero X] [Zero Y]
    {S : Set (AlgebraCohomology A)}
    (a : AlgebraCohomology A → X → X) (b : AlgebraCohomology A → Y → Y) (f : X → Y) :
    FractionCriterion S a b f ↔
      FractionCriterion (constantFamilies S) (fun d => a (d ())) (fun d => b (d ())) f := by
  let rel (d : AlgebraCohomology A) (d' : EndFamily A) := d = d' ()
  have forth (d) (m : d ∈ S) : ∃ d' ∈ constantFamilies S, rel d d' := ⟨fun _ => d, m, rfl⟩
  have back (d') (m : d' ∈ constantFamilies S) : ∃ d ∈ S, rel d d' := ⟨_, m, rfl⟩
  constructor
  · intro h
    exact h.transportAlong bijective_id bijective_id rfl rfl (fun _ => rfl) rel forth back
      (by rintro _ _ rfl x; rfl) (by rintro _ _ rfl x; rfl)
  · intro h
    exact h.transportAlong bijective_id bijective_id rfl rfl (fun _ => rfl)
      (fun d' d => rel d d') back forth
      (by rintro _ _ rfl x; rfl) (by rintro _ _ rfl x; rfl)

section

def AlgebraMorphismClass.Localizes (S : Set (AlgebraCohomology A)) (f : AlgebraMorphismClass A B) :=
  KernelClass.Localizes S _root_.id f.algebraMap f.asPointedFunctor.kernel

variable {S : Set (AlgebraCohomology A)}

lemma AlgebraMorphismClass.localizes_ofMorphism {F : AlgebraMorphism A B} :
    Localizes S F.algebraClass ↔ RightFractions (constantFamilies S) F := by
  rw [Localizes, asPointedFunctor_ofMorphism, PointedFunctor.kernel_pointedFunctor,
      KernelClass.localizes_iff]
  constructor
  · intro h
    exact ⟨fun P i _ => (FractionCriterion.constantFamilies_iff ..).mp (h P i)⟩
  · intro h _ _ Q j
    exact (FractionCriterion.constantFamilies_iff ..).mpr (h.right Q j ())

lemma BimoduleFractions.localizesAlgebraClass {F : AlgebraMorphism A B}
    (h : BimoduleFractions (constantFamilies S) F) : AlgebraMorphismClass.Localizes S F.algebraClass :=
  AlgebraMorphismClass.localizes_ofMorphism.mpr h.rightFractions

namespace AlgebraMorphismClass.Localizes

lemma localizesR_iff {f : AlgebraMorphismClass A B} (h : Localizes S f)
    {Y : PointedCategory} {c : KernelClass Y (alg A)} {d : KernelClass Y (alg B)} :
    KernelClass.LocalizesRight (constantFamilies S) c (d ≫ᶜ f.asPointedFunctor.rightAdjoint) ↔
      c ≫ᶜ f.asPointedFunctor.kernel = d := by
  induction f using AlgebraMorphismClass.ind with | ofAlgebraClass F =>
  rw [asPointedFunctor_ofMorphism]
  exact (localizes_ofMorphism.mp h).localizationR_iff

lemma promote {E : Morita.DGAlgebra} {u : AlgebraMorphismClass A B} {v : AlgebraMorphismClass C E}
    {i : AlgebraMorphismClass A C} {k : AlgebraMorphismClass B E}
    (h : Localizes S u)
    (sq : u ≫ₜ k = i ≫ₜ v)
    (bc : i.asPointedFunctor.rightAdjoint ≫ᶜ u.asPointedFunctor.kernel =
      v.asPointedFunctor.kernel ≫ᶜ k.asPointedFunctor.rightAdjoint) :
    Localizes (i.algebraMap '' S) v := by
  unfold Localizes at *
  have e := h.prepend i
  rw [bc] at e
  apply KernelClass.localizes_image
  rw [show v.algebraMap ∘ i.algebraMap = k.algebraMap ∘ u.algebraMap by
    simp only [Function.comp_def]
    rw [← funext (comp_algebraMap i v), ← funext (comp_algebraMap u k), sq]]
  exact e.of_append

end AlgebraMorphismClass.Localizes
end

namespace Pointed.KernelClass
variable {Y : PointedCategory}

/-- Right action of one element is bijective everywhere. -/
def InvertsR (q : KernelClass Y (alg A)) (a : AlgebraCohomology A) :=
  ∃ p : PointedBimodule Y.A A Y.basepoint (), p.kernelClass = q ∧
    ∀ j, Bijective (fun x : p.bimodule.cohomology j () => x ◁ a.val)

lemma invertsR_iff {i : I} {p : PointedBimodule M A i ()} {a : AlgebraCohomology A} :
    InvertsR p.kernelClass a ↔ ∀ j, Bijective (fun x : p.bimodule.cohomology j
        () => x ◁ a.val) := by
  refine ⟨?_, fun h => ⟨p, rfl, h⟩⟩
  rintro ⟨q, e, h⟩ j
  obtain ⟨d⟩ := eq_iff.mp e
  exact bijective_of_conjugate (h j) (d.map.bijective ..) (fun _ => Zigzag.rightAction ..)

lemma LocalizesRight.eq {S : Set (AlgebraCohomology A)} {p q : KernelClass Y (alg A)}
    (r : LocalizesRight (constantFamilies S) p q)
    (h : ∀ s ∈ S, InvertsR p s) : p = q := by
  obtain ⟨P, Q, rfl, rfl, d, w⟩ := r
  exact eq_of_DerivedHom d.map (fun i _ =>
    Saturation.bijective_of_localIso (w i ()) (map_sub _) (fun _ _ _ => Zigzag.rightAction ..)
      (fun _ _ => rightAction_zero_left _) (fun _ m => invertsR_iff.mp (h _ m) i)) d.map_point

end Pointed.KernelClass

lemma AlgebraMorphismClass.IsIso.fullyFaithful_realize {f : AlgebraMorphismClass A B}
    (h : f.IsIso) :
    f.asPointedFunctor.FullyFaithful := by
  induction f using ind with | ofAlgebraClass F =>
  rw [asPointedFunctor_ofMorphism, PointedFunctor.fullyFaithful_pointedFunctor]
  exact (ofMorphism_isIso F).mp h

lemma AlgebraMorphismClass.IsIso.realize_inverse {f : AlgebraMorphismClass A B} (h : f.IsIso) :
    f.asPointedFunctor.rightAdjoint ≫ᶜ f.asPointedFunctor.kernel = KernelClass.unit (alg B) := by
  have e := congrArg (fun t => t.asPointedFunctor.kernel) h.right
  rw [asPointedFunctor_comp, asPointedFunctor_id, PointedFunctor.kernel_compose,
      PointedFunctor.kernel_unit] at e
  have a := congrArg (· ≫ᶜ f.asPointedFunctor.rightAdjoint) e
  rw [KernelClass.assoc, h.fullyFaithful_realize.kernel_rightAdjoint, KernelClass.compose_unit,
      KernelClass.unit_compose] at a
  rwa [← a]

variable {E : Morita.DGAlgebra}

def AlgebraMorphismClass.BaseChange (i : AlgebraMorphismClass A B) (u : AlgebraMorphismClass A C)
    (v : AlgebraMorphismClass B E) (k : AlgebraMorphismClass C E) :=
  i.asPointedFunctor.rightAdjoint ≫ᶜ u.asPointedFunctor.kernel =
    v.asPointedFunctor.kernel ≫ᶜ k.asPointedFunctor.rightAdjoint

namespace AlgebraMorphismClass.BaseChange
variable {i : AlgebraMorphismClass A B} {u : AlgebraMorphismClass A C}
  {v : AlgebraMorphismClass B E} {k : AlgebraMorphismClass C E}

lemma pre {A' : Morita.DGAlgebra} {f : AlgebraMorphismClass A' A} (h : BaseChange i u v k)
    (a : f.IsIso) :
    BaseChange (f ≫ₜ i) (f ≫ₜ u) v k := by
  rw [BaseChange, asPointedFunctor_comp, asPointedFunctor_comp, PointedFunctor.rightAdjoint_compose,
      PointedFunctor.kernel_compose,
    KernelClass.assoc, ← KernelClass.assoc f.asPointedFunctor.rightAdjoint, a.realize_inverse, KernelClass.unit_compose]
  exact h

lemma post {E' : Morita.DGAlgebra} {g : AlgebraMorphismClass E E'} (h : BaseChange i u v k)
    (a : g.IsIso) :
    BaseChange i u (v ≫ₜ g) (k ≫ₜ g) := by
  rw [BaseChange, asPointedFunctor_comp, asPointedFunctor_comp, PointedFunctor.kernel_compose,
      PointedFunctor.rightAdjoint_compose,
    KernelClass.assoc, ← KernelClass.assoc g.asPointedFunctor.kernel, a.fullyFaithful_realize.kernel_rightAdjoint, KernelClass.unit_compose]
  exact h

end AlgebraMorphismClass.BaseChange

lemma Pointed.KernelClass.LocalizesRight.restrict
    {S : Set (AlgebraCohomology A)} (f : AlgebraMorphismClass A B)
    {Y : PointedCategory} {p q : KernelClass Y (alg B)}
    (r : KernelClass.LocalizesRight (constantFamilies (f.algebraMap '' S)) p q) :
    KernelClass.LocalizesRight (constantFamilies S) (p ≫ᶜ f.asPointedFunctor.rightAdjoint)
      (q ≫ᶜ f.asPointedFunctor.rightAdjoint) := by
  induction f using AlgebraMorphismClass.ind with | ofAlgebraClass F =>
  rw [AlgebraMorphismClass.asPointedFunctor_ofMorphism]
  exact r.append (QuasiFunctor.matchesDenominators_of_image rfl)

end

end OAI.CategoryTheory.BigradedDG.Morita
