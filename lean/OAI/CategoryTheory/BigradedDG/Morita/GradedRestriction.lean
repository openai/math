import OAI.CategoryTheory.BigradedDG.Morita.ThickGeneration
import OAI.CategoryTheory.Graded.GradedGeneration
import OAI.Geometry.ExoticSphere.Charge.CollarAction

/-!
A restriction of the graded Hom spaces and a retraction criterion for lying in the additive closure
of shifted objects.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Graded.ScalarExtension

/-- Graded linear categories. -/
abbrev gradedHomCategory (S : BundledCategory) : GradedCategory where
  Obj := S
  h := S.cohomology
  homogeneousPart x y := (S.homComplex x y).coh.G
  span {x y} p band add a := by
    induction a using (S.homComplex x y).coh.cx.toGrading.induction with
    | H d a g => exact band _ _ g
    | A a b p q => exact add _ _ p q
  mul := S.underlying.mul
  one := S.one
  assoc := cohomComp_assoc
  mul_one := cohomComp_id
  one_mul := id_cohomComp
  one_mem := S.underlying.one_degree
  mul_mem := Homogeneous.mul

variable (S : BundledCategory)

def DiagonalGenerated (x : S) (p : S → Prop) : Prop :=
  S.RetractOfShifts x (fun z g => p z ∧ g.1 + g.2 = 0)

def MutuallyGenerate (x y : S) (d : Degree) : Prop :=
  S.RetractOfCopies x y d ∧ S.RetractOfCopies y x (-d)

def SupportsHom (x y : S) (d : Degree) : Prop :=
  ∃ a : S.cohomology x y, Homogeneous d a ∧ a ≠ 0

variable {S} {T : BundledCategory} {x y z w : S} {d e : Degree}
variable {P Q : S → Degree → Prop} {p q : S → Prop}

abbrev QuasiFunctor.mapGraded (F : S ⥤ₕ T) :
    S.gradedHomCategory.GradedFunctor T.gradedHomCategory where
  obj := F.obj
  h := F.mapCohomology.toLinearMap
  grade := fun g => F.mapCohomology.map_degree g
  comp := F.underlying.mapCohomology_mul
  iden := F.underlying.mapCohomology_one

lemma subsingleton_iff_not_supportsHom :
    Subsingleton (S.cohomology x y) ↔ ∀ d, ¬S.SupportsHom x y d :=
  GradedCategory.subsingleton_iff (S := S.gradedHomCategory)

namespace RetractOfShifts

lemma of_zero (h : S.one x = 0) : S.RetractOfShifts x P :=
  GradedCategory.GeneratedBy.of_zero (S := S.gradedHomCategory) h

lemma of (m : P x 0) : S.RetractOfShifts x P :=
  GradedCategory.GeneratedBy.of (S := S.gradedHomCategory) m

lemma mono (h : S.RetractOfShifts x P) (f : ∀ x d, P x d → Q x d) : S.RetractOfShifts x Q :=
  GradedCategory.GeneratedBy.mono (S := S.gradedHomCategory) h f

lemma test (h : S.RetractOfShifts x P) (R : S.cohomology x x → Prop) (zero : R 0)
    (add : ∀ a b, R a → R b → R (a+b))
    (factor : ∀ y d (i : S.cohomology x y) (p : S.cohomology y x),
      P y d → Homogeneous (-d) i → Homogeneous d p → R (p ⋄ i)) :
    R (S.one x) :=
  GradedCategory.GeneratedBy.test (S := S.gradedHomCategory) h R zero add factor

lemma trans (h : S.RetractOfShifts x P)
    (k : ∀ y d, P y d → S.RetractOfShifts y (fun z e => Q z (d+e))) :
    S.RetractOfShifts x Q :=
  GradedCategory.GeneratedBy.trans (S := S.gradedHomCategory) h k

lemma map_to (h : S.RetractOfShifts x P) (F : S ⥤ₕ T) {R : T → Degree → Prop}
    (f : ∀ y d, P y d → R (F.obj y) d) : T.RetractOfShifts (F.obj x) R :=
  GradedCategory.GeneratedBy.map_to (S := S.gradedHomCategory) h F.mapGraded f

lemma map (h : S.RetractOfShifts x P) (F : S ⥤ₕ T) :
    T.RetractOfShifts (F.obj x) (fun z d => ∃ y, P y d ∧ z = F.obj y) :=
  GradedCategory.GeneratedBy.map (S := S.gradedHomCategory) h F.mapGraded

lemma detects_out (h : S.RetractOfShifts x P) {a b : S.cohomology x z}
    (f : ∀ y d (p : S.cohomology y x), P y d → Homogeneous d p → a ⋄ p = b ⋄ p) :
    a = b :=
  GradedCategory.GeneratedBy.detects_out (S := S.gradedHomCategory) h f

lemma supportsHom_out (h : S.RetractOfShifts x P) (s : S.SupportsHom x z e) :
    ∃ y d, P y d ∧ S.SupportsHom y z (e+d) :=
  GradedCategory.GeneratedBy.hasDegree_out (S := S.gradedHomCategory) h s

lemma supportsHom_in (h : S.RetractOfShifts x P) (s : S.SupportsHom z x e) :
    ∃ y d, P y d ∧ S.SupportsHom z y (e-d) :=
  GradedCategory.GeneratedBy.hasDegree_in (S := S.gradedHomCategory) h s

end RetractOfShifts

lemma Orthogonal.symm (h : S.Orthogonal x y) : S.Orthogonal y x :=
  GradedCategory.Orthogonal.symm (S := S.gradedHomCategory) h

namespace RetractOfCopies

lemma retractOfShifts (h : S.RetractOfCopies x y d) :
    S.RetractOfShifts x (fun z g => z = y ∧ g = d) :=
  GradedCategory.GeneratedByOne.map_generation (S := S.gradedHomCategory) h

lemma refl (x : S) : S.RetractOfCopies x x 0 :=
  GradedCategory.GeneratedByOne.refl (S := S.gradedHomCategory) x

lemma use (h : S.RetractOfCopies x y d) (m : P y d) : S.RetractOfShifts x P :=
  GradedCategory.GeneratedByOne.use (S := S.gradedHomCategory) h m

lemma retractOfShifts_zero (h : S.RetractOfCopies x y 0) (k : S.RetractOfShifts y Q) :
    S.RetractOfShifts x Q :=
  GradedCategory.GeneratedByOne.mapGeneration_zero (S := S.gradedHomCategory) h k

lemma trans (h : S.RetractOfCopies x y d) (k : S.RetractOfCopies y z e) :
    S.RetractOfCopies x z (d+e) :=
  GradedCategory.GeneratedByOne.trans (S := S.gradedHomCategory) h k

lemma transL (h : S.RetractOfCopies x y 0) (k : S.RetractOfCopies y z d) :
    S.RetractOfCopies x z d :=
  GradedCategory.GeneratedByOne.transL (S := S.gradedHomCategory) h k

lemma transR (h : S.RetractOfCopies x y d) (k : S.RetractOfCopies y z 0) :
    S.RetractOfCopies x z d :=
  GradedCategory.GeneratedByOne.transR (S := S.gradedHomCategory) h k

lemma map (h : S.RetractOfCopies x y d) (F : S ⥤ₕ T) :
    T.RetractOfCopies (F.obj x) (F.obj y) d :=
  GradedCategory.GeneratedByOne.map (S := S.gradedHomCategory) h F.mapGraded

lemma single {i : S.cohomology x y} {p : S.cohomology y x}
    (gi : Homogeneous (-d) i) (gp : Homogeneous d p) (h : p ⋄ i = S.one x) :
    S.RetractOfCopies x y d :=
  GradedCategory.GeneratedByOne.single (S := S.gradedHomCategory) gi gp h

lemma diagonalRetract (h : S.RetractOfCopies x y d) (hd : d.1 + d.2 = 0) : S.DiagonalRetract x y :=
  GradedCategory.GeneratedByOne.totalZeroSpan (S := S.gradedHomCategory) h hd

lemma diagonalRetract_zero (h : S.RetractOfCopies x y 0) : S.DiagonalRetract x y :=
  GradedCategory.GeneratedByOne.totalZeroSpan_zero (S := S.gradedHomCategory) h

lemma supportsHom (h : S.RetractOfCopies x z d) (k : S.RetractOfCopies y w e) {g}
    (s : S.SupportsHom x y g) :
    S.SupportsHom z w (g+d-e) :=
  GradedCategory.GeneratedByOne.hasDegree (S := S.gradedHomCategory) h k s

end RetractOfCopies

namespace DiagonalGenerated

lemma retractOfShifts (h : S.DiagonalGenerated x p) :
    S.RetractOfShifts x (fun y d => p y ∧ d.1 + d.2 = 0) :=
  GradedCategory.GeneratedInTotalZero.map_generation (S := S.gradedHomCategory) h

lemma of (m : p x) : S.DiagonalGenerated x p :=
  GradedCategory.GeneratedInTotalZero.of (S := S.gradedHomCategory) m

lemma use (h : S.DiagonalGenerated x p) (f : ∀ y d, p y → d.1 + d.2 = 0 → P y d) :
    S.RetractOfShifts x P :=
  GradedCategory.GeneratedInTotalZero.use (S := S.gradedHomCategory) h f

lemma mono (h : S.DiagonalGenerated x p) (f : ∀ y, p y → q y) : S.DiagonalGenerated x q :=
  GradedCategory.GeneratedInTotalZero.mono (S := S.gradedHomCategory) h f

lemma trans (h : S.DiagonalGenerated x p) (k : ∀ y, p y → S.DiagonalGenerated y q) :
    S.DiagonalGenerated x q :=
  GradedCategory.GeneratedInTotalZero.trans (S := S.gradedHomCategory) h k

lemma map_to (h : S.DiagonalGenerated x p) (F : S ⥤ₕ T) {r} (f : ∀ y, p y → r (F.obj y)) :
    T.DiagonalGenerated (F.obj x) r :=
  GradedCategory.GeneratedInTotalZero.map_to (S := S.gradedHomCategory) h F.mapGraded f

lemma map (h : S.DiagonalGenerated x p) (F : S ⥤ₕ T) :
    T.DiagonalGenerated (F.obj x) (fun z => ∃ y, p y ∧ z = F.obj y) :=
  GradedCategory.GeneratedInTotalZero.map (S := S.gradedHomCategory) h F.mapGraded

lemma orthogonal (h : S.DiagonalGenerated x p) (f : ∀ y, p y → S.Orthogonal y z) :
    S.Orthogonal x z :=
  GradedCategory.GeneratedInTotalZero.orthogonal (S := S.gradedHomCategory) h f

lemma diagonalRetract (h : S.DiagonalGenerated x p) (k : ∀ y, p y → S.DiagonalRetract y z) :
    S.DiagonalRetract x z :=
  GradedCategory.GeneratedInTotalZero.totalZeroSpan (S := S.gradedHomCategory) h k

end DiagonalGenerated

namespace DiagonalRetract

lemma retractOfShifts (h : S.DiagonalRetract x y) :
    S.RetractOfShifts x (fun z d => z = y ∧ d.1 + d.2 = 0) :=
  GradedCategory.TotalZeroSpan.map_generation (S := S.gradedHomCategory) h

lemma diagonalGenerated (h : S.DiagonalRetract x y) : S.DiagonalGenerated x (fun z => z = y) :=
  GradedCategory.TotalZeroSpan.generatedTotalZero (S := S.gradedHomCategory) h

lemma use (h : S.DiagonalRetract x y) (m : p y) : S.DiagonalGenerated x p :=
  GradedCategory.TotalZeroSpan.use (S := S.gradedHomCategory) h m

lemma retractOfShifts_next (h : S.DiagonalRetract x y) (k : S.DiagonalGenerated y p) :
    S.DiagonalGenerated x p :=
  GradedCategory.TotalZeroSpan.mapGeneration_next (S := S.gradedHomCategory) h k

lemma trans (h : S.DiagonalRetract x y) (k : S.DiagonalRetract y z) : S.DiagonalRetract x z :=
  GradedCategory.TotalZeroSpan.trans (S := S.gradedHomCategory) h k

lemma map (h : S.DiagonalRetract x y) (F : S ⥤ₕ T) : T.DiagonalRetract (F.obj x) (F.obj y) :=
  GradedCategory.TotalZeroSpan.map (S := S.gradedHomCategory) h F.mapGraded

lemma orthogonal (h : S.DiagonalRetract x y) (k : S.Orthogonal y z) : S.Orthogonal x z :=
  GradedCategory.TotalZeroSpan.orthogonal (S := S.gradedHomCategory) h k

end DiagonalRetract

namespace MutuallyGenerate

lemma of_iso {i : S.cohomology x y} {p : S.cohomology y x} (gi : Homogeneous (-d) i)
    (gp : Homogeneous d p)
    (h : p ⋄ i = S.one x) (k : i ⋄ p = S.one y) : S.MutuallyGenerate x y d :=
  GradedCategory.EquivalentShift.of_iso (S := S.gradedHomCategory) gi gp h k

end MutuallyGenerate

lemma Retract.retractOfCopies (r : S.Retract x y) : S.RetractOfCopies x y 0 :=
  .single (by simpa using r.deg_inl) r.deg_out r.id

lemma ShiftedIso.mutuallyGenerate (f : S.ShiftedIso x y d) : S.MutuallyGenerate x y (-d) :=
  .of_iso (by simpa using f.gr) f.grInv f.cancel.2 f.cancel.1

lemma ShiftedIso.diagonalRetract (f : S.ShiftedIso x y d) (hd : d.1 + d.2 = 0) :
    S.DiagonalRetract x y :=
  f.mutuallyGenerate.1.diagonalRetract (by simp only [Prod.fst_neg, Prod.snd_neg]; omega)

lemma Isomorphic.mutuallyGenerate (l : S.Isomorphic x y) : S.MutuallyGenerate x y 0 := by
  simpa using l.some.change.mutuallyGenerate

lemma Isomorphic.retractOfCopies (l : S.Isomorphic x y) : S.RetractOfCopies x y 0 :=
  l.mutuallyGenerate.1

lemma Isomorphic.diagonalRetract (l : S.Isomorphic x y) : S.DiagonalRetract x y :=
  l.retractOfCopies.diagonalRetract_zero

lemma RetractOfShifts.map_iff (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) :
    T.RetractOfShifts (F.obj x) (fun z d => ∃ y, P y d ∧ z = F.obj y) ↔ S.RetractOfShifts x P := by
  refine ⟨GradedCategory.GeneratedBy.pull F.mapGraded ?_ (ff x x).injective, fun h => h.map F⟩
  intro x y d a ga
  obtain ⟨b, rfl⟩ := (ff x y).surjective a
  exact ⟨b, F.mapCohomology.reflects_degree (ff x y).injective ga, rfl⟩

lemma DiagonalGenerated.map_iff (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) :
    T.DiagonalGenerated (F.obj x) (fun z => ∃ y, p y ∧ z = F.obj y) ↔ S.DiagonalGenerated x p := by
  refine ⟨?_, fun h => h.map F⟩
  intro h
  unfold DiagonalGenerated
  apply (RetractOfShifts.map_iff F ff).mp
  refine h.use ?_
  rintro _ _ ⟨y, m, rfl⟩ n
  exact ⟨y, ⟨m, n⟩, rfl⟩

lemma DiagonalRetract.map_iff (F : S ⥤ₕ T) (ff : F.underlying.FullyFaithful) :
    T.DiagonalRetract (F.obj x) (F.obj y) ↔ S.DiagonalRetract x y :=
  ⟨fun h => (DiagonalGenerated.map_iff (p := fun z => z = y) F ff).mp (h.use ⟨y, rfl, rfl⟩),
    fun h => h.map F⟩

lemma RetractOfShifts.builtFrom (h : S.RetractOfShifts x P) (f : ∀ y d, P y d → S.BuiltFrom p y) :
    S.BuiltFrom p x := by
  refine fun M k => ⟨fun a b => ?_⟩
  rw [← rightAction_one a, ← rightAction_one b]
  refine h.test (fun c => a ◁ c = b ◁ c) ?_ ?_ ?_

  · simp
  · intro _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro y d i p r _ _
    rw [← rightAction_assoc, ← rightAction_assoc, (f _ _ r M k).elim (a ◁ p) (b ◁ p)]

lemma DiagonalGenerated.builtFrom (h : S.DiagonalGenerated x p) : S.BuiltFrom p x :=
  h.retractOfShifts.builtFrom (fun _ _ m => .of m.1)

lemma RetractOfShifts.sum {ι : Type*} [Fintype ι] {y : ι → S}
    (u : ∀ i, S.cohomology x (y i)) (v : ∀ i, S.cohomology (y i) x)
    (terms : ∀ i, ∃ d, P (y i) d ∧ Homogeneous (-d) (u i) ∧ Homogeneous d (v i))
    (total : ∑ i, v i ⋄ u i = S.one _) :
    S.RetractOfShifts x P := by
  apply GradedCategory.GeneratedByList.map_generation (S := S.gradedHomCategory)
  change S.gradedHomCategory.GeneratedByList P (S.one x)
  rw [← total]
  refine .sum (fun i _ => ?_)
  obtain ⟨_, m, g, k⟩ := terms i
  exact .factor m g k

namespace Biproduct
variable {ι : Type} [Fintype ι] {ys : ι → S}

lemma retractOfShifts (b : S.Biproduct ys x) :
    S.RetractOfShifts x (fun y d => y ∈ Set.range ys ∧ d = 0) :=
  RetractOfShifts.sum (fun i => (b.pieces i).out) (fun i => (b.pieces i).inl)
    (fun i => ⟨0, ⟨⟨i, rfl⟩, rfl⟩, by simpa using (b.pieces i).deg_out, (b.pieces i).deg_inl⟩)
    b.total

lemma retractOfShifts_children (b : S.Biproduct ys x) (k : ∀ i, S.RetractOfShifts (ys i) P) :
    S.RetractOfShifts x P :=
  b.retractOfShifts.trans (by rintro _ _ ⟨⟨i, rfl⟩, rfl⟩; simpa using k i)

end Biproduct

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T : BundledCategory}

structure HomRetraction (F : S ⥤ₕ T) where
  retractMap {x y} : T.cohomology (F.obj x) (F.obj y) →ₗ[ℂ] S.cohomology x y
  retractMap_comp {x y z} (a : T.cohomology (F.obj y) (F.obj z)) (b : T.cohomology (F.obj x) (F.obj y)) :
    retractMap (a ⋄ b) = retractMap a ⋄ retractMap b
  retractMap_h {x y} (a : S.cohomology x y) : retractMap (F.mapCohomology a) = a
  retractMap_gr {x y d} {a : T.cohomology (F.obj x) (F.obj y)} : Homogeneous d a → Homogeneous d (retractMap a)
  supportsHom_back {x y d} : T.SupportsHom (F.obj x) (F.obj y) d → S.SupportsHom x y d
  retractMap_proj {x} (a : T.cohomology (F.obj x) (F.obj x)) (gr : Homogeneous 0 a) (idempotent : a ⋄ a = a)
    (center : ∀ b, Homogeneous 0 b → a ⋄ b = b ⋄ a) : F.mapCohomology (retractMap a) = a

namespace HomRetraction
variable {F : S ⥤ₕ T} (r : HomRetraction F)
variable {x y : S} {d : Degree}
include r

lemma retractMap_one (x : S) : r.retractMap (T.one (F.obj x)) = S.one x := by
  rw [BundledCategory.one, ← F.underlying.mapCohomology_one, r.retractMap_h]

lemma injective {x y} : Function.Injective (F.mapCohomology (x := x) (y := y)) :=
  Function.LeftInverse.injective r.retractMap_h

lemma inj {a b : S.cohomology x y} : F.mapCohomology a = F.mapCohomology b ↔ a = b :=
  r.injective.eq_iff

lemma zero : T.one (F.obj x) = 0 ↔ S.one x = 0 := by
  rw [← r.inj, map_zero, F.underlying.mapCohomology_one]

lemma supportsHom : T.SupportsHom (F.obj x) (F.obj y) d ↔ S.SupportsHom x y d := by
  refine ⟨r.supportsHom_back, ?_⟩
  rintro ⟨a, g, n⟩
  exact ⟨F.mapCohomology a, F.mapCohomology.map_degree
      g, by rwa [← map_zero F.mapCohomology, Ne, r.inj]⟩

lemma subsingleton :
    Subsingleton (T.cohomology (F.obj x) (F.obj y)) ↔ Subsingleton (S.cohomology x y) := by
  simp only [subsingleton_iff_not_supportsHom, r.supportsHom]

lemma orthogonal : T.Orthogonal (F.obj x) (F.obj y) ↔ S.Orthogonal x y :=
  and_congr r.subsingleton r.subsingleton

lemma reflectsRetractsOfShifts {P : S → Degree → Prop} :
    T.RetractOfShifts (F.obj x) (fun z d => ∃ y, P y d ∧ z = F.obj y) ↔ S.RetractOfShifts x P := by
  refine ⟨?_, fun h => h.map F⟩
  intro h
  have q : S.gradedHomCategory.GeneratedByList P (r.retractMap (T.one (F.obj x))) := by
    refine h.test (fun a => S.gradedHomCategory.GeneratedByList P (r.retractMap a)) ?_ ?_ ?_
    · rw [map_zero]; exact .zero
    · intro a b ha hb; rw [map_add]; exact .add ha hb
    · rintro _ d i p ⟨y, hy, rfl⟩ gi gp; rw [r.retractMap_comp]
      exact .factor hy (r.retractMap_gr gi) (r.retractMap_gr gp)
  rw [r.retractMap_one] at q
  exact q.map_generation

lemma diagonalGenerated {P : S → Prop} :
    T.DiagonalGenerated (F.obj x) (fun z => ∃ y, P y ∧ z = F.obj y) ↔ S.DiagonalGenerated x P := by
  simp only [DiagonalGenerated, ←r.reflectsRetractsOfShifts]
  apply iff_of_eq
  congr 1
  ext z d
  constructor
  · rintro ⟨⟨y, h, e⟩, g⟩; exact ⟨y, ⟨h, g⟩, e⟩
  · rintro ⟨y, ⟨h, g⟩, e⟩; exact ⟨⟨y, h, e⟩, g⟩

lemma diagonalRetract : T.DiagonalRetract (F.obj x) (F.obj y) ↔ S.DiagonalRetract x y := by
  simpa [DiagonalRetract, DiagonalGenerated] using r.diagonalGenerated (P := fun z => z = y)
    (x := x)

end HomRetraction

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor
