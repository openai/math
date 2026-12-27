module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Rapid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy

/-!
# Hypotheses on paired complexes for dyadic torsion

Rapidly approximable deviations from the basic pairing (`FastPair`);
exactness (`Acyclic`) in the ambient abelian category of reduced
sheaves.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

open Paired Paired.Blocks

variable {I : Type*} [AddCommGroup I] [One I]

/-- Fast deviations in all four blocks at each lane. -/
def FastPair (X : Pair (Ban 𝕜 P) I) : Prop :=
  ∀ t i, Fast ((X.blocks - basic X.R).get t i)

/-- Exactness of the underlying complex. -/
def Acyclic (X : Pair (Ban 𝕜 P) I) : Prop :=
  (X.map (Ban.forget 𝕜 P)).complex.Acyclic

/-- Basic paired complex. -/
@[instance_reducible, simps]
def reference {C : Type*} [Category C] [Preadditive C] (R : I → C) : Pair C I :=
  ⟨R, basic R, basic_isDiff R⟩



variable {X Y Z : Pair (Ban 𝕜 P) I} {R : I → Ban 𝕜 P}

section
omit [P.Saturated]

theorem homological_acyclic_iso {C : Type*} [Category C] [Preadditive C]
    {K L : CochainComplex C I} (e : K ≅ L) : K.Acyclic ↔ L.Acyclic :=
  ⟨fun h i => (h i).of_iso e, fun h i => (h i).of_iso e.symm⟩

theorem acyclic_iff (X : Pair (Ban 𝕜 P) I) (s : Sums X.R) :
    Acyclic X ↔ (((Ban.forget 𝕜 P).mapHomologicalComplex _).obj (X.complex' s)).Acyclic :=
  (homological_acyclic_iso (X.complexCompare' s _ _)).symm

theorem acyclic_iso (e : X ≅ Y) : Acyclic X ↔ Acyclic Y :=
  homological_acyclic_iso
    ((Pair.complexFunctor _ I).mapIso ((Pair.mapFunctor I _).mapIso e))

theorem acyclic_complex_iso {s : Sums X.R} {t : Sums Y.R} (e : X.complex' s ≅ Y.complex' t) :
    Acyclic X ↔ Acyclic Y := by
  rw [acyclic_iff X s, acyclic_iff Y t]
  exact homological_acyclic_iso (Functor.mapIso _ e)

theorem acyclic_pivot (hp : ∀ i, IsIso (X.blocks.p i)) : Acyclic X := by
  have : ∀ i, IsIso ((X.map (Ban.forget 𝕜 P)).blocks.p i) :=
    fun i => inferInstanceAs (IsIso ((Ban.forget 𝕜 P).map (X.blocks.p i)))
  exact Pair.acyclic _ _

theorem acyclic_reference (R : I → Ban 𝕜 P) : Acyclic (reference R) :=
  acyclic_pivot fun i => inferInstanceAs (IsIso (𝟙 (R i)))

@[simp] theorem acyclic_real_iff : Acyclic (X.map (Ban.forgetReal 𝕜 P)) ↔ Acyclic X := Iff.rfl

end

theorem fastPair_reference (R : I → Ban 𝕜 P) : FastPair (reference R) := by
  intro t i
  cases t <;> simp [Fast.zero]

theorem fastPair_iff : FastPair X ↔
    ∀ i, Fast (X.blocks.a i) ∧ Fast (X.blocks.b i) ∧ Fast (X.blocks.c i) ∧
      Fast (X.blocks.p i - 𝟙 _) := by
  constructor
  · intro h i
    simpa using And.intro (h .a i) (And.intro (h .b i) (And.intro (h .c i) (h .p i)))
  · intro h t i
    obtain ⟨ha,hb,hc,hp⟩ := h i
    cases t <;> simpa

theorem FastPair.a (h : FastPair X) (i : I) : Fast (X.blocks.a i) :=
  ((fastPair_iff.mp h) i).1

theorem FastPair.b (h : FastPair X) (i : I) : Fast (X.blocks.b i) :=
  ((fastPair_iff.mp h) i).2.1

theorem FastPair.c (h : FastPair X) (i : I) : Fast (X.blocks.c i) :=
  ((fastPair_iff.mp h) i).2.2.1

theorem FastPair.p (h : FastPair X) (i : I) : Fast (X.blocks.p i - 𝟙 _) :=
  ((fastPair_iff.mp h) i).2.2.2

theorem FastPair.finite (h : ∀ i, (X.R i).Finite) : FastPair X :=
  fun _ i => Fast.finite_source (h i)


@[simp]
theorem fastPair_real_iff : FastPair (X.map (Ban.forgetReal 𝕜 P)) ↔ FastPair X := by
  rw [fastPair_iff, fastPair_iff]
  exact forall_congr' fun i =>
    (fast_real_iff (f := X.blocks.a i)).and ((fast_real_iff (f := X.blocks.b i)).and
      ((fast_real_iff (f := X.blocks.c i)).and (fast_real_iff (f := X.blocks.p i - 𝟙 (X.R i)))))

alias ⟨_, FastPair.real⟩ := fastPair_real_iff

theorem FastPair.of_split_mono (h : FastPair Y) (f : X ⟶ Y) (g : ∀ i, Y.R i ⟶ X.R i)
    (e : ∀ i, f.f i ≫ g i = 𝟙 _) : FastPair X := by
  intro t i
  have hy := ((h t i).comp_left (f.f i)).comp_right (g _)
  rwa [(f.comm.sub_blocks (basic_inter _)).get, Category.assoc, e, Category.comp_id] at hy

theorem FastPair.of_split_epi (h : FastPair X) (f : X ⟶ Y) (g : ∀ i, Y.R i ⟶ X.R i)
    (e : ∀ i, g i ≫ f.f i = 𝟙 _) : FastPair Y := by
  intro t i
  have hy := ((h t i).comp_right (f.f _)).comp_left (g i)
  rwa [← (f.comm.sub_blocks (basic_inter _)).get, ← Category.assoc, e, Category.id_comp] at hy

theorem FastPair.iso (h : FastPair X) (e : X ≅ Y) : FastPair Y :=
  h.of_split_epi e.hom e.inv.f (fun i => congrArg (fun k => k.f i) e.inv_hom_id)

theorem fastPair_iso (e : X ≅ Y) : FastPair X ↔ FastPair Y :=
  ⟨fun h => h.iso e, fun h => h.iso e.symm⟩


private theorem fast_block'_iff (x : Blocks R)
    {i j j' k : I} (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k)) :
    Fast (x.block' h e h' s t) ↔ Fast (x.a i) ∧ Fast (x.p j) ∧ Fast (x.b i) ∧ Fast (x.c j) := by
  subst j'
  subst j
  subst k
  rw [block'_rfl, block, fast_mat_iff]

theorem fastPair_d_iff (s : Sums X.R) :
    FastPair X ↔ ∀ i, Fast (X.blocks.d s i - (basic _).d s i) := by
  simp only [← sub_d]
  simp only [d, fast_block'_iff]
  constructor
  · intro h i
    exact ⟨h .a _, h .p _, h .b _, h .c _⟩
  · intro h t i
    have hi := h i
    have hi' := h (i+1)
    rw [add_sub_cancel_right] at hi'
    cases t
    · exact hi'.1
    · exact hi'.2.2.1
    · exact hi.2.2.2
    · exact hi.2.1

theorem FastPair.d (h : FastPair X) (s : Sums X.R) (i : I) :
    Fast (X.blocks.d s i - (basic _).d s i) :=
  (fastPair_d_iff s).mp h i


omit [P.Saturated] in
theorem acyclic_coord {s : Sums X.R} {t : Sums Y.R}
    (f : ∀ i, (s i).pt ⟶ (t i).pt) (hf : ∀ i, IsIso (f i))
    (e : ∀ i, f i ≫ Y.blocks.d t i = X.blocks.d s i ≫ f (i+1)) :
    Acyclic X ↔ Acyclic Y := by
  refine acyclic_complex_iso (s := s) (t := t)
    (HomologicalComplex.Hom.isoOfComponents (fun i => asIso (f i)) ?_)
  intro i j h
  change i + 1 = j at h
  subst j
  rw [Pair.complex'_d, Pair.complex'_d]
  exact e i

theorem fastPair_coord {x y : Blocks R} {hx : IsDiff x} {hy : IsDiff y}
    (s : Sums R)
    (u : ∀ i, (s i).pt ⟶ (s i).pt)
    (hu : ∀ i, Fast (u i - 𝟙 _))
    (e : ∀ i, u i ≫ y.d s i = x.d s i ≫ u (i+1)) :
    FastPair (Pair.mk R x hx) ↔ FastPair (Pair.mk R y hy) := by
  rw [fastPair_d_iff s, fastPair_d_iff s]
  refine forall_congr' fun i => ?_
  have h1 := (hu i).comp (Fast.refl (y.d s i))
  rw [e, Category.id_comp] at h1
  have h2 := (Fast.refl (x.d s i)).comp (hu (i+1))
  rw [Category.comp_id] at h2
  have h := h2.symm.trans h1
  exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
