import OAI.CategoryTheory.BigradedDG.Morita.MultivariableFunctors

/-!
A dot action and a splitting identify an object with a pair of shifted copies. These identities pass
through bifunctors.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] QuasiFunctor.mapCohomology QuasiFunctor.compose QuasiFunctor.tensor Bimodule.comp

def Proportional {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : M) : Prop :=
  ∃ u : ℂˣ, a = (u : ℂ) • b

lemma Homogeneous.of_degree_eq {X : Cochain} {x : Cohomology X} {d e : Degree} (h : Homogeneous d x) (p : d = e) : Homogeneous e x := p ▸ h

namespace Proportional

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
variable {a b c : M}

lemma refl (a : M) : Proportional a a :=
  ⟨1, (one_smul ℂ a).symm⟩

lemma of_eq (h : a = b) : Proportional a b := h ▸ refl _

lemma symm (h : Proportional a b) : Proportional b a := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by rw [smul_smul, Units.inv_mul, one_smul]⟩

lemma trans (h : Proportional a b) (k : Proportional b c) : Proportional a c := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := k
  exact ⟨u * v, smul_smul ..⟩

lemma map (h : Proportional a b) (f : M →ₗ[ℂ] N) : Proportional (f a) (f b) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, map_smul ..⟩

lemma of_map {f : M →ₗ[ℂ] N} (inj : Function.Injective f)
    (h : Proportional (f a) (f b)) : Proportional a b :=
  let ⟨u, h⟩ := h
  ⟨u, inj (h.trans (map_smul ..).symm)⟩

variable {I : Type} {A : IndexedCategory I} {x y z : I} {u u' : A.cohomHom y z} {v v' : A.cohomHom x y}

lemma post (h : Proportional v v') (u : A.cohomHom y z) : Proportional (u ⋄ v) (u ⋄ v') :=
  h.map (A.mul u)

lemma pre (h : Proportional u u') (v : A.cohomHom x y) : Proportional (u ⋄ v) (u' ⋄ v) :=
  h.map (A.mul.flip v)

end Proportional

namespace BundledCategory

structure Dotted (S : BundledCategory) (I : Type) where
  obj : S
  dot : I → S.cohomology obj obj
  gr (i) : Homogeneous (0,2) (dot i)
  dot_sq (i) : dot i ⋄ dot i = 0
  comm (i j) : dot i ⋄ dot j = dot j ⋄ dot i

variable {I J K : Type} {S T U : BundledCategory}

namespace Dotted

/-- Pull back the indexing of marks. -/
abbrev reindexDots (x : S.Dotted I) (r : J → I) : S.Dotted J :=
  ⟨x.obj, fun j => x.dot (r j), fun _ => x.gr _, fun _ => x.dot_sq _, fun _ _ => x.comm _ _⟩

abbrev unmarked (x : S) : S.Dotted Empty :=
  ⟨x, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

/-- Carrying each dot, up to scaling. -/
def PreservesDots (x y : S.Dotted I) (a : S.cohomology x.obj y.obj) : Prop :=
  ∀ i, Proportional (a ⋄ x.dot i) (y.dot i ⋄ a)

variable {x y z : S.Dotted I}

lemma PreservesDots.one (x : S.Dotted I) : x.PreservesDots x (S.one x.obj) := by
  intro i
  rw [id_cohomComp, cohomComp_id]
  exact .refl _

lemma PreservesDots.mul {b : S.cohomology y.obj z.obj} {a : S.cohomology x.obj y.obj}
    (h : y.PreservesDots z b) (k : x.PreservesDots y a) : x.PreservesDots z (b ⋄ a) := by
  intro i
  rw [cohomComp_assoc, ← cohomComp_assoc (z.dot i)]
  refine ((k i).post b).trans ?_
  rw [← cohomComp_assoc]
  exact (h i).pre a

lemma PreservesDots.inverse {a : S.cohomology x.obj y.obj} {b : S.cohomology y.obj x.obj}
    (h : x.PreservesDots y a) (e : AreInverses a b) : y.PreservesDots x b := by
  intro i
  have w := ((h i).pre b).post b
  rw [← cohomComp_assoc, ← cohomComp_assoc, e.2, id_cohomComp, cohomComp_assoc (y.dot i), e.1, cohomComp_id] at w
  exact w.symm

lemma PreservesDots.dot (x : S.Dotted I) (i) : x.PreservesDots x (x.dot i) :=
  fun _ => .of_eq (x.comm ..)

lemma PreservesDots.reindexDots {a : S.cohomology x.obj y.obj} (h : x.PreservesDots y a) (r : J → I) :
    (x.reindexDots r).PreservesDots (y.reindexDots r) a := fun j => h (r j)

/-- Existence of an isomorphism of that degree carrying dots. -/
def ShiftedIsomorphic (x y : S.Dotted I) (d : Degree) : Prop :=
  ∃ p : S.ShiftedIso x.obj y.obj d, x.PreservesDots y p.val

abbrev DotIsomorphic (x y : S.Dotted I) := x.ShiftedIsomorphic y 0

variable {d e : Degree}

namespace ShiftedIsomorphic

lemma refl (x : S.Dotted I) : ShiftedIsomorphic x x 0 := ⟨.refl .., .one x⟩

lemma symm (h : ShiftedIsomorphic x y d) : ShiftedIsomorphic y x (-d) :=
  let ⟨p, k⟩ := h; ⟨p.symm, k.inverse p.cancel⟩

lemma trans (h : ShiftedIsomorphic x y d) (k : ShiftedIsomorphic y z e) : ShiftedIsomorphic x z (e + d) :=
  let ⟨p, hp⟩ := h; let ⟨q, hq⟩ := k; ⟨p.trans q, hq.mul hp⟩

lemma cast (h : ShiftedIsomorphic x y d) (he : d = e) : ShiftedIsomorphic x y e := he ▸ h

lemma diagonalRetract (h : ShiftedIsomorphic x y d) (k : DotIsomorphic y z) : ShiftedIsomorphic x z d :=
  (h.trans k).cast (zero_add _)

lemma reindexDots (h : ShiftedIsomorphic x y d) (r : J → I) : ShiftedIsomorphic (x.reindexDots r) (y.reindexDots r) d :=
  let ⟨p, k⟩ := h; ⟨p, k.reindexDots r⟩

lemma of_empty [IsEmpty I] (p : S.ShiftedIso x.obj y.obj d) : ShiftedIsomorphic x y d :=
  ⟨p, fun i => isEmptyElim i⟩

def shiftedIso (h : ShiftedIsomorphic x y d) : S.ShiftedIso x.obj y.obj d := h.choose
lemma preservesDots (h : ShiftedIsomorphic x y d) : x.PreservesDots y h.shiftedIso.val := h.choose_spec

end ShiftedIsomorphic

namespace DotIsomorphic

lemma refl (x : S.Dotted I) : DotIsomorphic x x := ShiftedIsomorphic.refl _

lemma symm (h : DotIsomorphic x y) : DotIsomorphic y x := (ShiftedIsomorphic.symm h).cast (neg_zero)

lemma shiftedIsomorphic (h : DotIsomorphic x y) (k : ShiftedIsomorphic y z d) : ShiftedIsomorphic x z d :=
  (ShiftedIsomorphic.trans h k).cast (add_zero _)

lemma trans (h : DotIsomorphic x y) (k : DotIsomorphic y z) : DotIsomorphic x z := h.shiftedIsomorphic k

lemma reindexDots (h : DotIsomorphic x y) (r : J → I) : DotIsomorphic (x.reindexDots r) (y.reindexDots r) :=
  ShiftedIsomorphic.reindexDots h r

lemma isomorphic (h : DotIsomorphic x y) : S.Isomorphic x.obj y.obj := ⟨h.shiftedIso.iso⟩

lemma of_isomorphic [IsEmpty I] (h : S.Isomorphic x.obj y.obj) : DotIsomorphic x y :=
  ShiftedIsomorphic.of_empty h.some.change

end DotIsomorphic

/-- Carry through an ordinary grade-changing isomorphism. -/
abbrev along (x : S.Dotted I) {y : S} (p : S.ShiftedIso x.obj y d) : S.Dotted I where
  obj := y
  dot i := p.val ⋄ x.dot i ⋄ p.inv
  gr i := by
    simpa only [add_left_comm d, add_neg_cancel, add_zero] using
      p.gr.mul ((x.gr i).mul p.grInv)
  dot_sq i := by
    simp only [cohomComp_assoc, ← cohomComp_assoc p.inv p.val, p.cancel.2, id_cohomComp]
    rw [← cohomComp_assoc (x.dot i), x.dot_sq, map_zero, LinearMap.zero_apply, map_zero]
  comm i j := by
    simp only [cohomComp_assoc, ← cohomComp_assoc p.inv p.val, p.cancel.2, id_cohomComp]
    rw [← cohomComp_assoc (x.dot i), x.comm, cohomComp_assoc]

lemma preservesDots_along (x : S.Dotted I) {y : S} (p : S.ShiftedIso x.obj y d) :
    x.PreservesDots (x.along p) p.val := by
  intro i
  exact .of_eq (by dsimp only [along]; rw [cohomComp_assoc, cohomComp_assoc, p.cancel.2, cohomComp_id])

lemma shiftedIsomorphic_along (x : S.Dotted I) {y : S} (p : S.ShiftedIso x.obj y d) :
    x.ShiftedIsomorphic (x.along p) d := ⟨p, x.preservesDots_along _⟩

end Dotted

/-- Mapping a family of marking dots. -/
abbrev QuasiFunctor.dotted (F : S ⥤ₕ T) (x : S.Dotted I) : T.Dotted I where
  obj := F.obj x.obj
  dot i := F.mapCohomology (x.dot i)
  gr i := F.mapCohomology.map_degree (x.gr i)
  dot_sq i := by rw [← F.h_mul, x.dot_sq, map_zero]
  comm i j := by rw [← F.h_mul, x.comm, F.h_mul]

namespace Dotted
variable {x y z : S.Dotted I} {d e : Degree}

lemma PreservesDots.map {a : S.cohomology x.obj y.obj} (h : x.PreservesDots y a) (F : S ⥤ₕ T) :
    (F.dotted x).PreservesDots (F.dotted y) (F.mapCohomology a) := by
  intro i
  dsimp only [QuasiFunctor.dotted]
  rw [← F.h_mul, ← F.h_mul]
  exact (h i).map F.mapCohomology.toLinearMap

lemma PreservesDots.of_map {a : S.cohomology x.obj y.obj} {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful)
    (h : (F.dotted x).PreservesDots (F.dotted y) (F.mapCohomology a)) : x.PreservesDots y a := by
  intro i
  apply Proportional.of_map (f := F.mapCohomology.toLinearMap) (ff _ _).injective
  change Proportional (F.mapCohomology _) (F.mapCohomology _)
  rw [F.h_mul, F.h_mul]
  exact h i

lemma ShiftedIsomorphic.map (h : x.ShiftedIsomorphic y d) (F : S ⥤ₕ T) : (F.dotted x).ShiftedIsomorphic (F.dotted y) d :=
  let ⟨p, k⟩ := h; ⟨p.map F, k.map F⟩

lemma DotIsomorphic.map (h : x.DotIsomorphic y) (F : S ⥤ₕ T) :
    (F.dotted x).DotIsomorphic (F.dotted y) := ShiftedIsomorphic.map h F

lemma exists_over {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful)
    (a : S) (z : T.Dotted I) (p : T.ShiftedIso (F.obj a) z.obj d) :
    ∃ x : S.Dotted I, x.obj = a ∧ (F.dotted x).ShiftedIsomorphic z d := by
  let y := z.along p.symm
  let dot i := (F.mapCohomology.inv (ff a a)) (y.dot i)
  have hd i : F.mapCohomology (dot i) = y.dot i := F.mapCohomology.apply_inv _ _
  refine ⟨⟨a, dot, fun i => (F.mapCohomology.inv (ff a a)).map_degree (y.gr i), ?_, ?_⟩, rfl, ?_⟩
  · intro i
    apply show Function.Injective F.mapCohomology from (ff _ _).injective
    rw [map_zero, F.h_mul, hd, y.dot_sq]
  · intro i j
    apply show Function.Injective F.mapCohomology from (ff _ _).injective
    rw [F.h_mul, F.h_mul, hd, hd, y.comm]
  · refine ⟨p, fun i => ?_⟩
    change Proportional (p.val ⋄ F.mapCohomology (dot i)) (z.dot i ⋄ p.val)
    rw [hd]
    exact ((preservesDots_along z p.symm).inverse p.symm.cancel) i

end Dotted

namespace Dotted

/-- Splitting off a circle. Two copies of x with inclusion shifts `(0,-1)` (`u`) and `(0,1)` (`d
u`). `v` projects onto the latter. -/
structure Delooping (x : S.Dotted I) (y : S.Dotted (Option I)) where
  u : S.cohomology x.obj y.obj
  v : S.cohomology y.obj x.obj
  u_gr : Homogeneous (0,-1) u
  v_gr : Homogeneous (0,-1) v
  composite_zero : v ⋄ u = 0
  dottedComposite : v ⋄ y.dot none ⋄ u = S.one _
  sum_eq_id : u ⋄ v ⋄ y.dot none + y.dot none ⋄ u ⋄ v = S.one _
  preservesDots : x.PreservesDots (y.reindexDots some) u

def AdmitsDelooping (x : S.Dotted I) (y : S.Dotted (Option I)) : Prop :=
  Nonempty (Delooping x y)

variable {x x' : S.Dotted I} {y y' : S.Dotted (Option I)}

namespace Delooping

variable (b : Delooping x y)
include b

lemma admitsDelooping : AdmitsDelooping x y := ⟨b⟩

lemma top_gr : Homogeneous (0,1) (y.dot none ⋄ b.u) :=
  ((y.gr none).mul b.u_gr).of_degree_eq (by decide)
lemma bot_gr : Homogeneous (0,1) (b.v ⋄ y.dot none) :=
  (b.v_gr.mul (y.gr none)).of_degree_eq (by decide)

lemma detects {z : S} {f g : S.cohomology y.obj z} (h : f ⋄ b.u = g ⋄ b.u)
    (k : f ⋄ y.dot none ⋄ b.u = g ⋄ y.dot none ⋄ b.u) : f = g := by
  rw [← cohomComp_id f, ← cohomComp_id g, ← show _ = S.underlying.one _ from b.sum_eq_id, map_add, map_add,
    ← cohomComp_assoc f, h, cohomComp_assoc g,
    ← cohomComp_assoc (y.dot none) b.u, ← cohomComp_assoc f, k, cohomComp_assoc g]

/-- Dots on retained marks are block diagonal (with common scaling). -/
lemma square (i : I) : ∃ r : ℂˣ,
    y.dot (some i) ⋄ b.u = b.u ⋄ ((r : ℂ) • x.dot i) ∧
    b.v ⋄ y.dot (some i) = ((r : ℂ) • x.dot i) ⋄ b.v := by
  obtain ⟨r, hr⟩ := (b.preservesDots i).symm
  let a := y.dot (some i)
  let c := (r : ℂ) • x.dot i
  have u : a ⋄ b.u = b.u ⋄ c := hr.trans (map_smul ..).symm
  refine ⟨r, u, ?_⟩
  change b.v ⋄ a = c ⋄ b.v
  apply b.detects <;> rw [cohomComp_assoc, cohomComp_assoc c]
  · rw [u, ← cohomComp_assoc, b.composite_zero, map_zero, map_zero, LinearMap.zero_apply]
  · rw [b.dottedComposite, cohomComp_id, ← cohomComp_assoc a]
    rw [show a ⋄ y.dot none = y.dot none ⋄ a from y.comm .., cohomComp_assoc, u]
    rw [← cohomComp_assoc (y.dot none), ← cohomComp_assoc, b.dottedComposite, id_cohomComp]

lemma v_preservesDots : (y.reindexDots some).PreservesDots x b.v := by
  intro i
  obtain ⟨r, _, h⟩ := b.square i
  exact ⟨r, h.trans (by rw [map_smul, LinearMap.smul_apply])⟩

def map (F : S ⥤ₕ T) : Delooping (F.dotted x) (F.dotted y) where
  u := F.mapCohomology b.u
  v := F.mapCohomology b.v
  u_gr := F.mapCohomology.map_degree b.u_gr
  v_gr := F.mapCohomology.map_degree b.v_gr
  composite_zero := by rw [← F.h_mul, b.composite_zero, map_zero]
  dottedComposite := by
    dsimp only [QuasiFunctor.dotted]
    rw [← F.h_mul _ b.u, ← F.h_mul, b.dottedComposite, F.h_one]
  sum_eq_id := by
    dsimp only [QuasiFunctor.dotted]
    simp only [← F.h_mul, ← map_add]
    rw [b.sum_eq_id, F.h_one]
  preservesDots := b.preservesDots.map F

end Delooping

lemma AdmitsDelooping.map (h : AdmitsDelooping x y) (F : S ⥤ₕ T) :
    AdmitsDelooping (F.dotted x) (F.dotted y) :=
  let ⟨b⟩ := h; (b.map F).admitsDelooping

lemma AdmitsDelooping.of_map {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful)
    (h : AdmitsDelooping (F.dotted x) (F.dotted y)) : AdmitsDelooping x y := by
  obtain ⟨b⟩ := h
  let u := F.mapCohomology.inv (ff _ _) b.u
  let v := F.mapCohomology.inv (ff _ _) b.v
  have hu : F.mapCohomology u = b.u := F.mapCohomology.apply_inv ..
  have hv : F.mapCohomology v = b.v := F.mapCohomology.apply_inv ..
  refine ⟨⟨u, v, (F.mapCohomology.inv _).map_degree b.u_gr, (F.mapCohomology.inv _).map_degree b.v_gr, ?_, ?_, ?_, ?_⟩⟩
  · apply show Function.Injective F.mapCohomology from (ff _ _).injective
    rw [F.h_mul, map_zero, hu, hv]
    exact b.composite_zero
  · apply show Function.Injective F.mapCohomology from (ff _ _).injective
    rw [F.h_mul, F.h_mul, F.h_one, hu, hv]
    exact b.dottedComposite
  · apply show Function.Injective F.mapCohomology from (ff _ _).injective
    simp only [map_add, F.h_mul, F.h_one, hu, hv]
    exact b.sum_eq_id
  · apply PreservesDots.of_map ff
    rw [hu]
    exact b.preservesDots

end Dotted

/-! Conjugation by a parallel grade change. -/

namespace ShiftedIso

variable {x y z x' y' z' : S} {d : Degree}
variable (p : S.ShiftedIso x x' d) (q : S.ShiftedIso y y' d) (r : S.ShiftedIso z z' d)

def parallel : CohomologyMap (S.homComplex x y) (S.homComplex x' y') where
  toLinearMap := (S.underlying.mul q.val).comp (S.underlying.mul.flip p.inv)
  graded _ _ g := (q.gr.mul (g.mul p.grInv)).of_degree_eq (by rw [add_left_comm d, add_neg_cancel, add_zero])

lemma parallel_def (a : S.cohomology x y) : p.parallel q a = q.val ⋄ a ⋄ p.inv := rfl

lemma parallel_mul (b : S.cohomology y z) (a : S.cohomology x y) :
    p.parallel r (b ⋄ a) = q.parallel r b ⋄ p.parallel q a := by
  simp only [parallel_def, cohomComp_assoc, ← cohomComp_assoc q.inv q.val, q.cancel.2, id_cohomComp]

lemma parallel_one : p.parallel p (S.one _) = S.one _ := by
  rw [parallel_def, id_cohomComp]
  exact p.cancel.1

end ShiftedIso

namespace Dotted

lemma PreservesDots.parallel {x y : S.Dotted I} {d : Degree} {p : S.ShiftedIso x.obj y.obj d}
    (h : x.PreservesDots y p.val) (i : I) :
    Proportional (p.parallel p (x.dot i)) (y.dot i) := by
  have hr := (h i).pre p.inv
  rwa [cohomComp_assoc, ← ShiftedIso.parallel_def, cohomComp_assoc, p.cancel.1, cohomComp_id] at hr

lemma AdmitsDelooping.shiftedIsomorphic {x x' : S.Dotted I} {y y' : S.Dotted (Option I)} {d : Degree}
    (h : AdmitsDelooping x y) (l : x.ShiftedIsomorphic x' d) (r : y.ShiftedIsomorphic y' d) :
    AdmitsDelooping x' y' := by
  obtain ⟨b⟩ := h
  obtain ⟨p, hp⟩ := l
  obtain ⟨q, hq⟩ := r
  obtain ⟨c, hc⟩ := hq.parallel none
  refine ⟨⟨p.parallel q b.u, (c : ℂ) • q.parallel p b.v,
    (p.parallel q).map_degree b.u_gr, ((q.parallel p).map_degree b.v_gr).smul _, ?_, ?_, ?_, ?_⟩⟩
  · rw [map_smul, LinearMap.smul_apply, ← ShiftedIso.parallel_mul, b.composite_zero, map_zero, smul_zero]
  · rw [map_smul, LinearMap.smul_apply, ← map_smul, ← LinearMap.smul_apply,
        ← map_smul, ← hc, ← ShiftedIso.parallel_mul, ← ShiftedIso.parallel_mul, b.dottedComposite,
        ShiftedIso.parallel_one]
  · rw [map_smul, LinearMap.smul_apply, ← map_smul, ← hc]
    rw [map_smul, map_smul, ← LinearMap.smul_apply, ← map_smul, ← hc]
    simp only [← ShiftedIso.parallel_mul, ← map_add, b.sum_eq_id, ShiftedIso.parallel_one]
  · rw [ShiftedIso.parallel_def]
    exact (hq.reindexDots some).mul (b.preservesDots.mul (hp.inverse p.cancel))

end Dotted

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Binary operations with marks -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] QuasiFunctor.mapCohomology QuasiFunctor.compose QuasiFunctor.tensor Bimodule.comp

namespace BundledCategory
variable {I J : Type} {S T U V W : BundledCategory} {d e : Degree}

/-- Extensionality at one object. -/
lemma Dotted.ext_at (x : S) {a b : I → S.cohomology x x} {g h c g' h' c'}
    (eqn : ∀ i, a i = b i) :
    (Dotted.mk x a g h c) = (Dotted.mk x b g' h' c') := by
  cases funext eqn; rfl

lemma Dotted.ext {x y : S.Dotted I} (eqn : x.obj = y.obj)
    (he : HEq x.dot y.dot) : x = y := by
  cases x; cases y; cases eqn; cases he; rfl

namespace QuasiFunctor

variable (F : Bifunctor S T U)
variable {x x' : S.Dotted I} {y y' : T.Dotted J}

private lemma comm_dot (x : S.Dotted I) (y : T.Dotted J) (i j) :
    (F.right x.obj).mapCohomology (y.dot j) ⋄ (F.left y.obj).mapCohomology (x.dot i) =
    (F.left y.obj).mapCohomology (x.dot i) ⋄ (F.right x.obj).mapCohomology (y.dot j) := by
  rw [F.exchange (x.gr i) (y.gr j)]
  simp [koszulSign]

/-- Evaluate with marks from both slots. -/
abbrev dotted₂ (x : S.Dotted I) (y : T.Dotted J) : U.Dotted (I ⊕ J) where
  obj := F.obj₂ x.obj y.obj
  dot := Sum.elim ((F.left _).dotted x).dot ((F.right _).dotted y).dot
  gr := by
    rintro (i | j)
    · exact ((F.left _).dotted x).gr i
    exact ((F.right _).dotted y).gr j
  dot_sq := by
    rintro (i | j)
    · exact ((F.left _).dotted x).dot_sq i
    exact ((F.right _).dotted y).dot_sq j
  comm := by
    rintro (i|j) (k|l)
    · exact ((F.left _).dotted x).comm i k
    · exact (F.comm_dot x y i l).symm
    · exact F.comm_dot x y k j
    · exact ((F.right _).dotted y).comm j l

lemma preservesDots₂_left {a : S.cohomology x.obj x'.obj} (g : Homogeneous d a) (h : x.PreservesDots x' a)
    (y : T.Dotted J) :
    (F.dotted₂ x y).PreservesDots (F.dotted₂ x' y) ((F.left y.obj).mapCohomology a) := by
  rintro (i|j)
  · exact h.map (F.left y.obj) i
  refine .of_eq ?_
  symm
  refine (F.exchange g (y.gr j)).trans ?_
  simp only [show koszulSign (0,2) d = 1 by simp [koszulSign], one_smul]
  rfl

lemma preservesDots₂_right (x : S.Dotted I) {b : T.cohomology y.obj y'.obj} (g : Homogeneous e b) (h : y.PreservesDots y' b) :
    (F.dotted₂ x y).PreservesDots (F.dotted₂ x y') ((F.right x.obj).mapCohomology b) := by
  rintro (i|j)
  · refine .of_eq ((F.exchange (x.gr i) g).trans ?_)
    simp only [show koszulSign e (0,2) = 1 by simp [koszulSign], one_smul]
    rfl
  exact h.map (F.right x.obj) j

lemma shiftedIsomorphic₂_left (h : x.ShiftedIsomorphic x' d) (y : T.Dotted J) :
    (F.dotted₂ x y).ShiftedIsomorphic (F.dotted₂ x' y) d :=
  ⟨h.shiftedIso.map (F.left y.obj), F.preservesDots₂_left h.shiftedIso.gr h.preservesDots y⟩

lemma shiftedIsomorphic₂_right (x : S.Dotted I) (h : y.ShiftedIsomorphic y' e) :
    (F.dotted₂ x y).ShiftedIsomorphic (F.dotted₂ x y') e :=
  ⟨h.shiftedIso.map (F.right x.obj), F.preservesDots₂_right x h.shiftedIso.gr h.preservesDots⟩

lemma shiftedIsomorphic₂ (h : x.ShiftedIsomorphic x' d) (k : y.ShiftedIsomorphic y' e) :
    (F.dotted₂ x y).ShiftedIsomorphic (F.dotted₂ x' y') (d+e) :=
  (F.shiftedIsomorphic₂_right x k).trans (F.shiftedIsomorphic₂_left h y')

lemma dotIsomorphic₂ (h : x.DotIsomorphic x') (k : y.DotIsomorphic y') :
    (F.dotted₂ x y).DotIsomorphic (F.dotted₂ x' y') :=
  (F.shiftedIsomorphic₂ h k).cast (zero_add _)

lemma dotted₂_inl (x : S.Dotted I) (y : T.Dotted J) (i) :
    (F.dotted₂ x y).dot (.inl i) = F.mapCohomology₂ (x.dot i) (T.one _) :=
  F.left_h ..

lemma dotted₂_inr (x : S.Dotted I) (y : T.Dotted J) (j) :
    (F.dotted₂ x y).dot (.inr j) = F.mapCohomology₂ (S.one _) (y.dot j) :=
  F.right_h ..

lemma after_dotted₂ (G : U ⥤ₕ V) (F : Bifunctor S T U) (x : S.Dotted I) (y : T.Dotted J) :
    (G.after F).dotted₂ x y = G.dotted (F.dotted₂ x y) := by
  refine Dotted.ext rfl (heq_of_eq ?_)
  funext i
  change ((G.after F).dotted₂ x y).dot i = G.mapCohomology ((F.dotted₂ x y).dot i)
  cases i
  · rw [dotted₂_inl, dotted₂_inl, after_mapCohomology₂]
  rw [dotted₂_inr, dotted₂_inr, after_mapCohomology₂]

lemma plug_dotted₂ (G : V ⥤ₕ S) (H : W ⥤ₕ T) (x : V.Dotted I) (y : W.Dotted J) :
    (F.after (G.tensor H)).dotted₂ x y = F.dotted₂ (G.dotted x) (H.dotted y) := by
  refine Dotted.ext rfl (heq_of_eq ?_)
  funext i
  cases i
  · rw [dotted₂_inl, dotted₂_inl, plug_mapCohomology₂, h_one]
  rw [dotted₂_inr, dotted₂_inr, plug_mapCohomology₂, h_one]

end QuasiFunctor

lemma CohomologyNatIso.dotIsomorphic₂ {F G : Bifunctor S T U} (p : CohomologyNatIso F G)
    (x : S.Dotted I) (y : T.Dotted J) :
    (F.dotted₂ x y).DotIsomorphic (G.dotted₂ x y) := by
  refine ⟨(p.app (x.obj,y.obj)).change, ?_⟩
  rintro (i|j)
  · exact .of_eq ((p.left _).nat (x.dot i))
  exact .of_eq ((p.right _).nat (y.dot j))

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita
