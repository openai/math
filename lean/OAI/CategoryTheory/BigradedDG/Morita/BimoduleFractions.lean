import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting
import OAI.CategoryTheory.BigradedDG.Morita.Saturation

/-!
The fraction criterion for left and right modules identifies which base-change maps are
equivalences.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

attribute [local irreducible] Cochain.coh QuasiFunctor.rightAdjointData

lemma bijective_of_conjugate {X Y : Type} {f : X → X} {g : Y → Y} {e : X → Y}
    (hf : Bijective f) (he : Bijective e) (eq : ∀ x, e (f x) = g (e x)) :
    Bijective g := by
  apply (Bijective.of_comp_iff _ he).mp
  rw [← show e ∘ f = g ∘ e from funext eq]
  exact he.comp hf

namespace FractionCriterion

variable {X X' Y Y' D D' : Type}
  [Zero X] [Zero X'] [Zero Y] [Zero Y']
  {S : Set D} {T : Set D'}
  {a : D → X → X} {b : D → Y → Y} {f : X → Y}

lemma transportAlong (h : FractionCriterion S a b f)
    {a' : D' → X' → X'} {b' : D' → Y' → Y'} {f' : X' → Y'}
    {l : X → X'} {r : Y → Y'}
    (hl : Bijective l) (hr : Bijective r)
    (zl : l 0 = 0) (zr : r 0 = 0) (eq : ∀ x, f' (l x) = r (f x))
    (rel : D → D' → Prop)
    (forth : ∀ s ∈ S, ∃ t ∈ T, rel s t)
    (back : ∀ t ∈ T, ∃ s ∈ S, rel s t)
    (ax : ∀ s t, rel s t → ∀ x, l (a s x) = a' t (l x))
    (by' : ∀ s t, rel s t → ∀ y, r (b s y) = b' t (r y)) :
    FractionCriterion T a' b' f' where
  action_bijective t mt := by
    obtain ⟨s, m, e⟩ := back t mt
    exact bijective_of_conjugate (h.action_bijective s m) hr (by' s t e)
  kernel_torsion x hx := by
    obtain ⟨x, rfl⟩ := hl.2 x
    obtain ⟨s, m, k⟩ := h.kernel_torsion x (hr.1 (by rw [← eq, hx, zr]))
    obtain ⟨t, n, e⟩ := forth s m
    exact ⟨t, n, by rw [← ax s t e, k, zl]⟩
  clearsDenominators y := by
    obtain ⟨y, rfl⟩ := hr.2 y
    obtain ⟨s, m, x, k⟩ := h.clearsDenominators y
    obtain ⟨t, n, e⟩ := forth s m
    exact ⟨t, n, l x, by rw [eq, ← k, by' s t e]⟩

lemma transport (h : FractionCriterion S a b f)
    {a' : D → X' → X'} {b' : D → Y' → Y'} {f' : X' → Y'}
    {l : X → X'} {r : Y → Y'}
    (hl : Bijective l) (hr : Bijective r)
    (zl : l 0 = 0) (zr : r 0 = 0) (eq : ∀ x, f' (l x) = r (f x))
    (ax : ∀ s x, l (a s x) = a' s (l x))
    (by' : ∀ s y, r (b s y) = b' s (r y)) :
    FractionCriterion S a' b' f' :=
  h.transportAlong hl hr zl zr eq Eq (fun s m => ⟨s, m, rfl⟩) (fun s m => ⟨s, m, rfl⟩)
    (by rintro s _ rfl; exact ax s)
    (by rintro s _ rfl; exact by' s)

lemma postcompose (h : FractionCriterion S a b f)
    {b' : D → Y' → Y'} {f' : X → Y'}
    {r : Y → Y'}
    (hr : Bijective r) (zr : r 0 = 0)
    (eq : ∀ x, f' x = r (f x))
    (by' : ∀ s y, r (b s y) = b' s (r y)) :
    FractionCriterion S a b' f' :=
  h.transport bijective_id hr rfl zr eq (fun _ _ => rfl) by'

lemma of_identity (s : S.Nonempty)
    (act : ∀ s ∈ S, Bijective (a s))
    (zero : ∀ s, a s 0 = 0)
    {f : X → X} (eq : ∀ x, f x = x) :
    FractionCriterion S a a f where
  action_bijective := act
  kernel_torsion x hx := by
    obtain ⟨s, m⟩ := s
    rw [eq] at hx
    exact ⟨s, m, by rw [hx, zero]⟩
  clearsDenominators x := by
    obtain ⟨s, m⟩ := s
    exact ⟨s, m, _, (eq _).symm⟩

end FractionCriterion

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {i : I} {j : J} {k : K} {P Q : Morita.Bimodule A B}

def Zigzag.LocalizesLeft (d : DerivedMap P Q) (S : Set (EndFamily A)) : Prop :=
  ∀ i j, FractionCriterion S (fun s x => (s i).val ▷ x) (fun s y => (s i).val ▷ y)
    (d.cohomMap (i := i) (j := j))

def Zigzag.LocalizesRight (d : DerivedMap P Q) (T : Set (EndFamily B)) : Prop :=
  ∀ i j, FractionCriterion T (fun s x => x ◁ (s j).val) (fun s y => y ◁ (s j).val)
    (d.cohomMap (i := i) (j := j))

namespace Pointed.KernelClass

variable {X Y : PointedCategory}

def LocalizesLeft (S : Set (EndFamily X.A)) (c d : KernelClass X Y) : Prop :=
  ∃ (P Q : PointedBimodule X.A Y.A X.basepoint Y.basepoint), P.kernelClass = c ∧ Q.kernelClass = d ∧
    ∃ p : PointedMap P Q, p.map.LocalizesLeft S

lemma localizesLeft_iff {U V : PointedBimodule A B i j} {S : Set (EndFamily A)} :
    LocalizesLeft S U.kernelClass V.kernelClass ↔ ∃ p : PointedMap U V, p.map.LocalizesLeft S := by
  refine ⟨?_, fun hp => ⟨_, _, rfl, rfl, hp⟩⟩
  rintro ⟨P, Q, e, f, d, h⟩
  obtain ⟨p⟩ := eq_iff.mp e
  obtain ⟨q⟩ := eq_iff.mp f
  refine ⟨p.symm.toPointedMap.trans (d.trans q.toPointedMap), fun i j =>
    (h i j).transport (p.map.bijective ..) (q.map.bijective ..) (map_zero _) (map_zero _)
      ?_ (fun _ _ => p.map.leftAction ..) (fun _ _ => q.map.leftAction ..)⟩
  intro x
  simp only [PointedZigzag.trans, PointedZigzag.toPointedMap, PointedZigzag.symm,
      Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, Zigzag.symm_apply]

def LocalizesRight (S : Set (EndFamily Y.A)) (c d : KernelClass X Y) : Prop :=
  ∃ (P Q : PointedBimodule X.A Y.A X.basepoint Y.basepoint), P.kernelClass = c ∧ Q.kernelClass = d ∧
    ∃ p : PointedMap P Q, p.map.LocalizesRight S

lemma localizesRight_iff {U V : PointedBimodule A B i j} {S : Set (EndFamily B)} :
    LocalizesRight S U.kernelClass V.kernelClass ↔ ∃ p : PointedMap U V,
      p.map.LocalizesRight S := by
  refine ⟨?_, fun hp => ⟨_, _, rfl, rfl, hp⟩⟩
  rintro ⟨P, Q, e, f, d, h⟩
  obtain ⟨p⟩ := eq_iff.mp e
  obtain ⟨q⟩ := eq_iff.mp f
  refine ⟨p.symm.toPointedMap.trans (d.trans q.toPointedMap), fun i j =>
    (h i j).transport (p.map.bijective ..) (q.map.bijective ..) (map_zero _) (map_zero _)
      ?_ (fun _ _ => p.map.rightAction ..) (fun _ _ => q.map.rightAction ..)⟩
  intro x
  simp only [PointedZigzag.trans, PointedZigzag.toPointedMap, PointedZigzag.symm,
      Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, Zigzag.symm_apply]

end Pointed.KernelClass

open Pointed

lemma QuasiFunctor.leftAction_barPairing {f : I → J} (F : QuasiFunctor A B f)
    {Q : Morita.Bimodule B C}
    (a : A.cohomHom i i) (x : Q.cohomology (f i) k) :
    F.mark i ⋈ (F.mapCohomology a ▷ x) = a ▷ (F.mark i ⋈ x) := by
  rw [← barPairing_balance, F.lift_mark, barPairing_leftAction]

lemma RightAdjoint.ract_enter {f : I → J} {F : QuasiFunctor A B f} (r : RightAdjoint F)
    {Q : Morita.Bimodule C B}
    (a : A.cohomHom i i) (x : Q.cohomology k (f i)) :
    (x ◁ F.mapCohomology a) ⋈ r.generator i = (x ⋈ r.generator i) ◁ a := by
  rw [barPairing_balance, barPairing_rightAction, r.generator_turn]

lemma barPairing_sub_left {Q : Morita.Bimodule B C} (x y : P.cohomology i j)
    (z : Q.cohomology j k) :
    (x - y) ⋈ z = (x ⋈ z) - (y ⋈ z) := by
  rw [map_sub, LinearMap.sub_apply]

lemma barPairing_zero_left {Q : Morita.Bimodule B C} (x : Q.cohomology j k) :
    (0 : P.cohomology i j) ⋈ x = 0 := by rw [map_zero, LinearMap.zero_apply]

lemma rightAction_zero_left (a : B.cohomHom j j) :
    (0 : P.cohomology i j) ◁ a = 0 := by rw [map_zero, LinearMap.zero_apply]

open Saturation

lemma Pointed.KernelClass.of_localizesLeft {S : Set (EndFamily A)}
    {x : P.cohomology i j} {y : Q.cohomology i j} (gx : Homogeneous 0 x) (gy : Homogeneous 0 y)
    (d : DerivedMap P Q) (e : d.cohomMap x = y) (h : d.LocalizesLeft S) :
    LocalizesLeft S (PointedBimodule.mk _ _ gx).kernelClass
      (PointedBimodule.mk _ _ gy).kernelClass :=
  localizesLeft_iff.mpr ⟨⟨d, e⟩, h⟩

lemma Pointed.KernelClass.of_localizesRight {S : Set (EndFamily B)}
    {x : P.cohomology i j} {y : Q.cohomology i j} (gx : Homogeneous 0 x) (gy : Homogeneous 0 y)
    (d : DerivedMap P Q) (e : d.cohomMap x = y) (h : d.LocalizesRight S) :
    LocalizesRight S (PointedBimodule.mk _ _ gx).kernelClass
      (PointedBimodule.mk _ _ gy).kernelClass :=
  localizesRight_iff.mpr ⟨⟨d, e⟩, h⟩

namespace BimoduleFractions

variable {D : IndexedCategory I} {F : QuasiFunctor A D id} {S : Set (EndFamily A)}

private lemma ext_left
    (h : BimoduleFractions S F) (r : RightAdjoint F)
    {N : Morita.Bimodule D B} (p : DerivedMap P (F.bimodule ⊚ N)) (hp : p.LocalizesLeft S) (i j) :
    Bijective (((p.prepend r.bimodule).trans (r.applyCounitLeft N)).cohomMap (i := id i)
        (j := j)) := by
  have b := F.barPairing_bij N i j
  apply (Bijective.of_comp_iff' b _).mp
  rw [Function.comp_def]
  apply localIso_of_triangle (h.left P r i j) (hp i j) (map_zero _)
    _ (fun _ _ => map_zero _) (fun _ _ => map_zero _)
  · intro y z; rw [map_sub, map_sub]
  · intro s _ y; rw [Zigzag.leftAction, F.leftAction_barPairing]
  · intro x
    obtain ⟨y, e⟩ := (F.barPairing_bij N i j).surjective (p.cohomMap x)
    change F.mark i ⋈ y = _ at e
    simp only [Zigzag.trans_cohomMap, Zigzag.prepend_barPairing, ← e, r.applyCounitLeft_h]
  · intro s _ x; rw [barPairing_leftAction, r.generator_turn, barPairing_balance]

private lemma all_id {p : I → Prop} (h : ∀ i, p (id i)) : ∀ i, p i := h

private lemma entry_left
    (h : BimoduleFractions S F) (r : RightAdjoint F) (U : PointedBimodule A B i j)
      (V : PointedBimodule D B (id i) j)
    (hr : KernelClass.LocalizesLeft S U.kernelClass ((F.pointedAt i).kernelClass ≫ᶜ
          V.kernelClass)) :
    (r.atPt i).kernelClass ≫ᶜ U.kernelClass = V.kernelClass := by
  rw [← KernelClass.comp_eq] at hr
  obtain ⟨⟨p, e⟩, hp⟩ := KernelClass.localizesLeft_iff.mp hr
  change DerivedMap U.bimodule (F.bimodule ⊚ V.bimodule) at p
  change p.cohomMap U.point = F.mark i ⋈ V.point at e
  refine (KernelClass.comp_mk (r.generator_gr i) U.point_degree).symm.trans ?_
  exact KernelClass.eq_of_DerivedHom_raw _ V.point_degree _
    (all_id (h.ext_left r p hp)) (by rw [Zigzag.trans_cohomMap, Zigzag.prepend_barPairing, e, r.applyCounitLeft_h])

lemma extend_left (h : BimoduleFractions S F)
    {Y : Pointed.PointedCategory} {c : KernelClass (atObject A i) Y}
      {d : KernelClass (atObject D i) Y}
    (hr : KernelClass.LocalizesLeft S c ((F.pointed i).kernel ≫ᶜ d)) :
    (F.pointed i).rightAdjoint ≫ᶜ c = d := by
  induction c using KernelClass.ind
  induction d using KernelClass.ind
  rw [PointedFunctor.rightAdjoint_pointedFunctor F.rightAdjointData]
  exact h.entry_left F.rightAdjointData _ _ hr

private lemma start_left (h : BimoduleFractions S F) (r : RightAdjoint F)
    (P : Morita.Bimodule A B) :
    (r.insertUnitLeft P).LocalizesLeft S := by
  intro i j
  exact (h.left P r i j).postcompose (F.barPairing_bij ..) (map_zero _)
    (r.insertUnitLeft_h) (fun _ _ => F.leftAction_barPairing ..)

private lemma start_left_kernelClass (h : BimoduleFractions S F) (r : RightAdjoint F)
    (U : PointedBimodule A B i j) :
    KernelClass.LocalizesLeft S U.kernelClass ((F.pointedAt i).kernelClass ≫ᶜ
        (r.atPt i).kernelClass ≫ᶜ U.kernelClass) := by
  rw [← KernelClass.comp_mk (r.generator_gr i) U.point_degree, ← KernelClass.comp_mk
      (F.degree_mark i) ((r.generator_gr i).barPairing_zero U.point_degree)]
  exact KernelClass.of_localizesLeft U.point_degree _ _ (r.insertUnitLeft_h U.point)
    (h.start_left r U.bimodule)

lemma localizationL_iff (h : BimoduleFractions S F)
    {Y : PointedCategory} {c : KernelClass (atObject A i) Y} {d : KernelClass (atObject D i) Y} :
    KernelClass.LocalizesLeft S c ((F.pointed i).kernel ≫ᶜ d) ↔
      (F.pointed i).rightAdjoint ≫ᶜ c = d := by
  refine ⟨h.extend_left, ?_⟩
  rintro rfl
  induction c using KernelClass.ind
  rw [PointedFunctor.rightAdjoint_pointedFunctor F.rightAdjointData]
  exact h.start_left_kernelClass ..

end BimoduleFractions

section

structure RightFractions {D : IndexedCategory I} (S : Set (EndFamily A)) (F : QuasiFunctor A D id) :
    Prop where
  right : ∀ {K : Type} {G : IndexedCategory K} (P : Morita.Bimodule G A) (j : K) (i : I),
    FractionCriterion S (fun s x => x ◁ (s i).val) (fun s x => x ◁ F.mapCohomology (s i).val)
      (fun x : P.cohomology j i => x ⋈ F.mark i)

variable {D : IndexedCategory I} {F : QuasiFunctor A D id} {S : Set (EndFamily A)}

namespace RightFractions

variable {P' : Morita.Bimodule B A}

private lemma ext_right
    (h : RightFractions S F) (r : RightAdjoint F)
    {N : Morita.Bimodule B D} (p : DerivedMap P' (N ⊚ r.bimodule)) (hp : p.LocalizesRight S) (j i) :
    Bijective (((p.append F.bimodule).trans (r.applyCounitRight N)).cohomMap (i := j)
        (j := id i)) := by
  apply (Bijective.of_comp_iff' (r.enter_bij N j i) _).mp
  rw [Function.comp_def]
  apply localIso_of_triangle (h.right P' j i) (hp j i) (barPairing_zero_left _)
    _ (fun _ _ => rightAction_zero_left _) (fun _ _ => rightAction_zero_left _)
  · intro y z; rw [map_sub, barPairing_sub_left]
  · intro s _ y; rw [Zigzag.rightAction, r.ract_enter]
  · intro x
    obtain ⟨y, e⟩ := (r.enter_bij N j i).surjective (p.cohomMap x)
    change y ⋈ r.generator i = _ at e
    simp only [Zigzag.trans_cohomMap, Zigzag.append_barPairing, ← e, r.applyCounitRight_h]
  · intro s _ x; rw [barPairing_balance, barPairing_rightAction, F.lift_mark]

private lemma entry_right
    (h : RightFractions S F) (r : RightAdjoint F) (U : PointedBimodule B A j i)
      (V : PointedBimodule B D j (id i))
    (hr : KernelClass.LocalizesRight S U.kernelClass (V.kernelClass ≫ᶜ (r.atPt i).kernelClass)) :
    U.kernelClass ≫ᶜ (F.pointedAt i).kernelClass = V.kernelClass := by
  rw [← KernelClass.comp_eq] at hr
  obtain ⟨⟨p, e⟩, hp⟩ := KernelClass.localizesRight_iff.mp hr
  change DerivedMap U.bimodule (V.bimodule ⊚ r.bimodule) at p
  change p.cohomMap U.point = V.point ⋈ r.generator i at e
  refine (KernelClass.comp_mk U.point_degree (F.degree_mark i)).symm.trans ?_
  exact KernelClass.eq_of_DerivedHom_raw _ V.point_degree _
    (fun _ => BimoduleFractions.all_id (h.ext_right r p hp _))
    (by rw [Zigzag.trans_cohomMap, Zigzag.append_barPairing, e, r.applyCounitRight_h])

private lemma start_right (h : RightFractions S F) (r : RightAdjoint F) (P : Morita.Bimodule B A) :
    (r.insertUnitRight P).LocalizesRight S := by
  intro j i
  exact (h.right P j i).postcompose (r.enter_bij ..) (barPairing_zero_left _)
    (r.insertUnitRight_h) (fun _ _ => r.ract_enter ..)

private lemma start_right_kernelClass (h : RightFractions S F) (r : RightAdjoint F)
    (U : PointedBimodule B A j i) :
    KernelClass.LocalizesRight S U.kernelClass ((U.kernelClass ≫ᶜ (F.pointedAt i).kernelClass) ≫ᶜ
        (r.atPt i).kernelClass) := by
  rw [← KernelClass.comp_mk U.point_degree (F.degree_mark i), ← KernelClass.comp_mk
      (U.point_degree.barPairing_zero (F.degree_mark i)) (r.generator_gr i)]
  exact KernelClass.of_localizesRight U.point_degree _ _ (r.insertUnitRight_h U.point)
    (h.start_right r U.bimodule)

lemma localizationR_iff (h : RightFractions S F)
    {Y : PointedCategory} {c : KernelClass Y (atObject A i)} {d : KernelClass Y (atObject D i)} :
    KernelClass.LocalizesRight S c (d ≫ᶜ (F.pointed i).rightAdjoint) ↔
      c ≫ᶜ (F.pointed i).kernel = d := by
  induction c using KernelClass.ind
  rw [PointedFunctor.rightAdjoint_pointedFunctor F.rightAdjointData]
  constructor
  · induction d using KernelClass.ind
    exact h.entry_right F.rightAdjointData _ _
  · rintro rfl
    exact h.start_right_kernelClass ..

end RightFractions

namespace BimoduleFractions

lemma rightFractions (h : BimoduleFractions S F) : RightFractions S F := ⟨@h.right⟩

lemma localizationR_iff (h : BimoduleFractions S F)
    {Y : PointedCategory} {c : KernelClass Y (atObject A i)} {d : KernelClass Y (atObject D i)} :
    KernelClass.LocalizesRight S c (d ≫ᶜ (F.pointed i).rightAdjoint) ↔
      c ≫ᶜ (F.pointed i).kernel = d :=
  h.rightFractions.localizationR_iff

end BimoduleFractions
end

variable {f : I → J} {S : Set (EndFamily A)} {T : Set (EndFamily B)}

/-- Componentwise equality of denominator sets after mapping. -/
def QuasiFunctor.MatchesDenominators (F : QuasiFunctor A B f) (S : Set (EndFamily A))
    (T : Set (EndFamily B)) :=
  ∀ i, (fun s => F.onEnd i (s i)) '' S = (fun t => t (f i)) '' T

lemma QuasiFunctor.MatchesDenominators.forth {F : QuasiFunctor A B f}
    (h : F.MatchesDenominators S T)
    (i) (t) (m : t ∈ T) :
    ∃ s ∈ S, F.mapCohomology (s i).val = (t (f i)).val := by
  have : t (f i) ∈ (fun s => F.onEnd i (s i)) '' S := by rw [h i]; exact ⟨_,m,rfl⟩
  exact this

lemma QuasiFunctor.MatchesDenominators.back {F : QuasiFunctor A B f} (h : F.MatchesDenominators S T)
    (i) (s) (m : s ∈ S) :
    ∃ t ∈ T, F.mapCohomology (s i).val = (t (f i)).val := by
  have : F.onEnd i (s i) ∈ (fun t => t (f i)) '' T := by rw [← h i]; exact ⟨_,m,rfl⟩
  obtain ⟨t, n, e⟩ := this
  exact ⟨t, n, e.symm⟩

lemma Zigzag.LocalizesLeft.prepend_arrow {P Q : Morita.Bimodule B C} {p : DerivedMap P Q}
    {F : QuasiFunctor A B f} (h : p.LocalizesLeft T) (w : F.MatchesDenominators S T) :
    (p.prepend F.bimodule).LocalizesLeft S := by
  intro i k
  exact (h (f i) k).transportAlong (F.barPairing_bij ..) (F.barPairing_bij ..)
    (map_zero _) (map_zero _) (fun _ => p.prepend_barPairing ..)
    (fun t s => F.mapCohomology (s i).val = (t (f i)).val)
    (w.forth i) (w.back i)
    (fun _ _ e _ => by rw [← e]; exact F.leftAction_barPairing ..)
    (fun _ _ e _ => by rw [← e]; exact F.leftAction_barPairing ..)

lemma Zigzag.LocalizesRight.append_right {P Q : Morita.Bimodule C B} {p : DerivedMap P Q}
    {F : QuasiFunctor A B f} (r : RightAdjoint F) (h : p.LocalizesRight T)
      (w : F.MatchesDenominators S T) :
    (p.append r.bimodule).LocalizesRight S := by
  intro k i
  exact (h k (f i)).transportAlong (r.enter_bij ..) (r.enter_bij ..)
    (barPairing_zero_left _) (barPairing_zero_left _) (fun _ => p.append_barPairing ..)
    (fun t s => F.mapCohomology (s i).val = (t (f i)).val)
    (w.forth i) (w.back i)
    (fun _ _ e _ => by rw [← e]; exact r.ract_enter ..)
    (fun _ _ e _ => by rw [← e]; exact r.ract_enter ..)

namespace Pointed.KernelClass

lemma LocalizesLeft.prepend {F : QuasiFunctor A B f} {Y : PointedCategory}
    {c d : KernelClass (atObject B (f i)) Y}
    (h : LocalizesLeft T c d) (w : F.MatchesDenominators S T) :
    LocalizesLeft S ((F.pointed i).kernel ≫ᶜ c) ((F.pointed i).kernel ≫ᶜ d) := by
  obtain ⟨_, _, rfl, rfl, p, h⟩ := h
  rw [PointedFunctor.kernel_pointedFunctor, ← comp_eq, ← comp_eq]
  exact localizesLeft_iff.mpr ⟨p.prepend _, h.prepend_arrow w⟩

lemma LocalizesRight.append {F : QuasiFunctor A B f} {Y : PointedCategory}
    {c d : KernelClass Y (atObject B (f i))}
    (h : LocalizesRight T c d) (w : F.MatchesDenominators S T) :
    LocalizesRight S (c ≫ᶜ (F.pointed i).rightAdjoint) (d ≫ᶜ (F.pointed i).rightAdjoint) := by
  obtain ⟨_, _, rfl, rfl, p, h⟩ := h
  rw [PointedFunctor.rightAdjoint_pointedFunctor F.rightAdjointData, ← comp_eq, ← comp_eq]
  exact localizesRight_iff.mpr ⟨p.append _, h.append_right _ w⟩

end Pointed.KernelClass

variable {A' : IndexedCategory I} {B' : IndexedCategory J}
  {u : QuasiFunctor A A' id} {v : QuasiFunctor B B' id}

namespace BimoduleFractions

variable {F : QuasiFunctor A B f} {g : PointedFunctor (atObject A' i) (atObject B' (f i))}

lemma baseChangeL (a : BimoduleFractions S u) (b : BimoduleFractions T v)
    (w : F.MatchesDenominators S T)
    (sq : F.pointed i ≫ᵥ v.pointed (f i) = u.pointed i ≫ᵥ g) :
    (u.pointed i).rightAdjoint ≫ᶜ (F.pointed i).kernel =
      g.kernel ≫ᶜ (v.pointed (f i)).rightAdjoint := by
  have h := (b.localizationL_iff.mpr
    (KernelClass.compose_unit (v.pointed (f i)).rightAdjoint)).prepend w
  rw [KernelClass.compose_unit, ← KernelClass.assoc, ← PointedFunctor.kernel_compose, sq,
    PointedFunctor.kernel_compose, KernelClass.assoc] at h
  exact a.localizationL_iff.mp h

lemma baseChangeR (a : BimoduleFractions S u) (b : BimoduleFractions T v)
    (w : F.MatchesDenominators S T)
    (sq : F.pointed i ≫ᵥ v.pointed (f i) = u.pointed i ≫ᵥ g) :
    (F.pointed i).rightAdjoint ≫ᶜ (u.pointed i).kernel =
      (v.pointed (f i)).kernel ≫ᶜ g.rightAdjoint := by
  have h := (b.localizationR_iff.mpr
    (KernelClass.unit_compose (v.pointed (f i)).kernel)).append w
  rw [KernelClass.unit_compose, KernelClass.assoc, ← PointedFunctor.rightAdjoint_compose, sq,
    PointedFunctor.rightAdjoint_compose, ← KernelClass.assoc] at h
  exact a.localizationR_iff.mp h

end BimoduleFractions

namespace IsLocalization

private lemma leftAction_bijective (a : IsLocalization S u) (s) (m : s ∈ S) (i j) :
    Bijective (fun x : u.bimodule.cohomology i j => (s i).val ▷ x) := by
  apply bijective_of_conjugate (turnL A'.diagonal j _ (a.inverts s m i)) (u.universal i j)
  intro x
  change u.mark i ◁ (u.mapCohomology (s i).val ⋄ x) = (s i).val ▷ (u.mark i ◁ x)
  rw [← rightAction_assoc, u.lift_mark, actions_commute]

lemma counit_eq_id (a : IsLocalization S u) (b : FractionCalculus) (i) :
    (u.pointed i).rightAdjoint ≫ᶜ (u.pointed i).kernel = KernelClass.unit (atObject A' (id i)) := by
  apply (b.bimoduleFractions a).localizationL_iff.mp
  rw [KernelClass.compose_unit, PointedFunctor.kernel_pointedFunctor]
  refine KernelClass.of_localizesLeft (u.degree_mark i) (u.degree_mark i) (Zigzag.refl u.bimodule)
    (Zigzag.refl_cohomMap _) ?_
  intro i j
  exact FractionCriterion.of_identity ⟨1, a.ore.one_mem⟩
    (fun s m => leftAction_bijective a s m i j)
    (fun _ => map_zero _) (fun _ => Zigzag.refl_cohomMap _)

lemma cancel_pointedFunctor (a : IsLocalization S u) (b : FractionCalculus)
    {Y : PointedCategory} {g h : PointedFunctor (atObject A' i) Y}
    (e : u.pointed i ≫ᵥ g = u.pointed i ≫ᵥ h) : g = h := by
  apply PointedFunctor.ext
  simpa only [PointedFunctor.kernel_compose, ← KernelClass.assoc, a.counit_eq_id b,
      KernelClass.unit_compose]
    using congrArg (fun x => (u.pointed i).rightAdjoint ≫ᶜ x.kernel) e

open scoped AlgebraMorphismClass

lemma cancel_algebraClass {A B C : Morita.DGAlgebra} {S : Set (EndFamily A)}
    {u : AlgebraMorphism A B}
    (a : IsLocalization S u) (b : FractionCalculus)
    {g h : AlgebraMorphismClass B C} (e : u.algebraClass ≫ₜ g = u.algebraClass ≫ₜ h) : g = h := by
  apply AlgebraMorphismClass.asPointedFunctor_bijective.injective
  apply a.cancel_pointedFunctor b
  simpa only [AlgebraMorphismClass.asPointedFunctor_comp,
      AlgebraMorphismClass.asPointedFunctor_ofMorphism] using congrArg
    AlgebraMorphismClass.asPointedFunctor e

end IsLocalization

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function
open Pointed

lemma FractionCriterion.stage {D X Y Z : Type} [Zero X] [Zero Y] [Zero Z] {S T : Set D}
    {a : D → X → X} {b : D → Y → Y} {c : D → Z → Z}
    {f : X → Y} {g : Y → Z} {h : X → Z}
    (i : FractionCriterion S a b f) (j : FractionCriterion T b c g)
    (ef : ∀ t ∈ T, ∀ x, f (a t x) = b t (f x))
    (eg : ∀ s ∈ S, ∀ y, g (b s y) = c s (g y))
    (eq : ∀ x, h x = g (f x))
    (mul : ∀ s ∈ S, ∀ t ∈ T, ∃ u ∈ T,
      (∀ x, a u x = a s (a t x)) ∧ (∀ z, c u z = c s (c t z))) :
    FractionCriterion T a c h where
  action_bijective := j.action_bijective
  kernel_torsion x e := by
    obtain ⟨t, ht, v⟩ := j.kernel_torsion (f x) ((eq x).symm.trans e)
    obtain ⟨s, hs, w⟩ := i.kernel_torsion _ ((ef t ht x).trans v)
    obtain ⟨u, hu, p, -⟩ := mul s hs t ht
    exact ⟨u, hu, (p x).trans w⟩
  clearsDenominators z := by
    obtain ⟨t, ht, y, e⟩ := j.clearsDenominators z
    obtain ⟨s, hs, x, v⟩ := i.clearsDenominators y
    obtain ⟨u, hu, -, q⟩ := mul s hs t ht
    exact ⟨u, hu, x, by rw [q, e, eq, ← v, eg _ hs]⟩

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i : I}
  {A' : IndexedCategory I} {F : QuasiFunctor A A' id} {S T : Set (EndFamily A)}
  {Y : PointedCategory}

lemma Zigzag.LocalizesLeft.trans {P Q R : Morita.Bimodule A B} {p : DerivedMap P Q}
    {q : DerivedMap Q R}
    (h : p.LocalizesLeft S) (k : q.LocalizesLeft T) (sub : S ⊆ T) (ore : OreSystem T) :
    (p.trans q).LocalizesLeft T :=
  fun i j => (h i j).stage (k i j)
    (fun _ _ _ => p.leftAction ..) (fun _ _ _ => q.leftAction ..) (Zigzag.trans_cohomMap p q)
    (fun _ hs _ ht => ⟨_, ore.mul_mem (sub hs) ht, fun _ => leftAction_assoc ..,
          fun _ => leftAction_assoc ..⟩)

variable {a c d : KernelClass (atObject A i) Y}

namespace Pointed.KernelClass.LocalizesLeft

lemma trans (h : KernelClass.LocalizesLeft S a c) (k : KernelClass.LocalizesLeft T c d)
    (sub : S ⊆ T) (ore : OreSystem T) : KernelClass.LocalizesLeft T a d := by
  induction a using KernelClass.ind
  induction c using KernelClass.ind
  induction d using KernelClass.ind
  obtain ⟨p, h⟩ := KernelClass.localizesLeft_iff.mp h
  obtain ⟨q, k⟩ := KernelClass.localizesLeft_iff.mp k
  exact KernelClass.localizesLeft_iff.mpr ⟨p.trans q, h.trans k sub ore⟩

lemma again (h : KernelClass.LocalizesLeft S a c) (k : KernelClass.LocalizesLeft S c d) :
    c = d := by
  induction a using KernelClass.ind
  induction c using KernelClass.ind
  induction d using KernelClass.ind
  obtain ⟨p, h⟩ := KernelClass.localizesLeft_iff.mp h
  obtain ⟨q, k⟩ := KernelClass.localizesLeft_iff.mp k
  refine KernelClass.eq_of_DerivedHom q.map ?_ q.map_point
  intro i j
  exact Saturation.bijective_of_localIso (k i j) (map_sub _)
    (fun _ _ _ => q.map.leftAction ..) (fun _ _ => map_zero _) (h i j).action_bijective

end Pointed.KernelClass.LocalizesLeft

namespace IsLocalization

lemma localizationL (l : IsLocalization S F) (b : FractionCalculus)
    (a : KernelClass (atObject A i) Y) :
    KernelClass.LocalizesLeft S a ((F.pointed i).kernel ≫ᶜ (F.pointed i).rightAdjoint ≫ᶜ a) :=
  (b.bimoduleFractions l).localizationL_iff.mpr rfl

lemma localizationL_stage (l : IsLocalization T F) (b : FractionCalculus)
    (sub : S ⊆ T) (h : KernelClass.LocalizesLeft S a c) :
    (F.pointed i).rightAdjoint ≫ᶜ a = (F.pointed i).rightAdjoint ≫ᶜ c :=
  (b.bimoduleFractions l).localizationL_iff.mp (h.trans (l.localizationL b c) sub l.ore)

lemma localizationL_iff (l : IsLocalization S F) (b : FractionCalculus) :
    KernelClass.LocalizesLeft S a c ↔
      (F.pointed i).kernel ≫ᶜ (F.pointed i).rightAdjoint ≫ᶜ a = c := by
  constructor
  · intro h
    rw [l.localizationL_stage b Set.Subset.rfl h]
    exact (h.again (l.localizationL b c)).symm
  · rintro rfl
    exact l.localizationL b a

lemma localizationL_shift (l : IsLocalization T F) (b : FractionCalculus)
    (sub : S ⊆ T) (h : KernelClass.LocalizesLeft S a c) (k : KernelClass.LocalizesLeft T a d) :
    KernelClass.LocalizesLeft T c d := by
  rw [l.localizationL_iff b] at k ⊢
  rwa [← l.localizationL_stage b sub h]

end IsLocalization

end

end OAI.CategoryTheory.BigradedDG.Morita
