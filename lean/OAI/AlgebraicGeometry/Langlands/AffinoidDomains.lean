module

public import OAI.AlgebraicGeometry.Langlands.HMap
public import OAI.AlgebraicGeometry.Langlands.TateEval

/-!
# Affinoid domains

We use a universal property with respect to Banach test algebras,
including complete normed field extensions. All types here are small.
-/

@[expose] public section

noncomputable section
open Set Topology

namespace OAI.AlgebraicGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

variable (K) in
/-- Bundled strict affinoid algebra. -/
structure AffinoidAlg where
  carrier : Type
  [ring : NormedCommRing carrier]
  [alg : NormedAlgebra K carrier]
  [ultra : IsUltrametricDist carrier]
  [complete : CompleteSpace carrier]
  [aff : Affinoid K carrier]

instance : CoeSort (AffinoidAlg K) Type := ⟨AffinoidAlg.carrier⟩
attribute [instance] AffinoidAlg.ring AffinoidAlg.alg AffinoidAlg.ultra
  AffinoidAlg.complete AffinoidAlg.aff

abbrev AffinoidAlg.of (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (A : Type) [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] : AffinoidAlg K := ⟨A⟩

namespace Affinoid

structure IsTest (C : Type) [NormedCommRing C] : Prop where
  power {a : C} : (∀ x : Berk C, x a ≤ 1) → PowerBounded a
  unit {a : C} : (∀ x : Berk C, x a ≠ 0) → IsUnit a

lemma IsTest.field (L : Type) [NormedField L] : IsTest L :=
  ⟨fun {_} h => PowerBounded.of_norm_le_one (h (Berk.ofField L)),
   fun {a} h => isUnit_iff_ne_zero.mpr (fun ha => h (Berk.ofField L) (by simp [ha]))⟩

variable
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]
  {D : Type} [NormedCommRing D] [NormedAlgebra K D] [IsUltrametricDist D] [CompleteSpace D]
  {U : Set (Berk A)} {f : A →ₐ[K] B}

/-- Mapping a spectrum into `U` is represented by `B`. -/
structure IsDom (U : Set (Berk A)) (f : A →ₐ[K] B) : Prop where
  mem (y : Berk B) : Berk.map f y ∈ U
  factor {T : Type} [NormedCommRing T] [NormedAlgebra K T]
    [IsUltrametricDist T] [CompleteSpace T] (ht : IsTest T)
    (g : A →ₐ[K] T) (hg : Continuous g)
    (hm : ∀ x, Berk.mapCont g hg x ∈ U) :
    ∃! j : B →ₐ[K] T, Continuous j ∧ j.comp f = g

variable (K) in
def IsRegion (U : Set (Berk A)) : Prop :=
  ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B), IsDom U f

lemma IsDom.isRegion (h : IsDom U f) : IsRegion K U :=
  ⟨AffinoidAlg.of K B, f, h⟩

namespace IsRegion

def alg (h : IsRegion K U) : AffinoidAlg K := h.choose
def res (h : IsRegion K U) : A →ₐ[K] h.alg := h.choose_spec.choose
lemma isDom (h : IsRegion K U) : IsDom U h.res := h.choose_spec.choose_spec

end IsRegion

namespace IsDom

lemma ext_test (h : IsDom U f) (hd : IsTest D) {g g' : B →ₐ[K] D}
    (hg : Continuous g) (hg' : Continuous g') (he : g.comp f = g'.comp f) : g = g' :=
  (h.factor hd (g.comp f) (hg.comp (continuous f))
      (fun x => h.mem (Berk.mapCont g hg x))).unique ⟨hg,rfl⟩ ⟨hg',he.symm⟩

section
variable (h : IsDom U f) {x : Berk A} (hx : x ∈ U)

include h hx
lemma exists_factor_val : ∃ g : B →ₐ[K] x.H K, Continuous g ∧ g.comp f = x.val K :=
  (h.factor (IsTest.field _) _ (x.continuous_val K) (by simpa using hx)).exists

omit hx in
lemma factor_val {y : Berk B} (he : Berk.map f y = x) (g : B →ₐ[K] x.H K)
    (hg : Continuous g) (eq : g.comp f = x.val K) :
    (Berk.mapH f he).comp g = y.val K :=
  h.ext_test (IsTest.field _) ((Berk.continuous_mapH f he).comp hg) (by fun_prop) (by
    rw [AlgHom.comp_assoc, eq]
    ext
    exact Berk.mapH_val ..)

end

lemma surjective_mapH (h : IsDom U f) {y : Berk B} {x : Berk A} (he : Berk.map f y = x) :
    Function.Surjective (Berk.mapH f he) := by
  obtain ⟨g,hg,eq⟩ := h.exists_factor_val (x := x) (he ▸ h.mem y)
  exact Berk.mapH_surjective f he fun b =>
    ⟨g b, DFunLike.congr_fun (h.factor_val he g hg eq) _⟩

lemma range (h : IsDom U f) : Set.range (Berk.map f) = U := by
  apply Set.Subset.antisymm (Set.range_subset_iff.mpr h.mem)
  intro x hx
  obtain ⟨g,hg,eq⟩ := h.exists_factor_val hx
  refine ⟨Berk.mapCont g hg (Berk.ofField _), ?_⟩
  ext a
  change ‖g.comp f a‖ = _
  rw [eq, Berk.norm_val]

lemma surj (h : IsDom U f) {x : Berk A} (hx : x ∈ U) : ∃ y, Berk.map f y = x :=
  show _ ∈ Set.range _ from h.range.symm ▸ hx

lemma injective (h : IsDom U f) : Function.Injective (Berk.map f) := by
  intro y z h'
  obtain ⟨g,hg,eq⟩ := h.exists_factor_val (h.mem y)
  ext b
  have hn {w : Berk B} (hw : Berk.map f w = Berk.map f y) : w b = ‖g b‖ := by
    rw [← w.norm_val K, ← h.factor_val hw g hg eq, AlgHom.comp_apply, Berk.norm_mapH]
  exact (hn rfl).trans (hn h'.symm).symm

lemma isClosedEmbedding (h : IsDom U f) : IsClosedEmbedding (Berk.map f) :=
  (Berk.continuous_map f).isClosedEmbedding h.injective

lemma isClosed (h : IsDom U f) : IsClosed U := h.range ▸ h.isClosedEmbedding.isClosed_range

lemma surj_pt (h : IsDom U f) {x : A →ₐ[K] K} (hx : Berk.pt x ∈ U) :
    ∃ y, AlgHom.comp y f = x := by
  obtain ⟨y,_,eq⟩ := (h.factor (IsTest.field K) x (continuous x)
    (fun z => by rw [Subsingleton.elim z (Berk.ofField K)]; exact hx)).exists
  exact ⟨y,eq⟩

lemma id : IsDom Set.univ (.id K A) := by
  refine ⟨fun _ => trivial, fun _ g hg _ => ⟨g, ⟨hg,rfl⟩, fun _ h => h.2⟩⟩

lemma comp {g : B →ₐ[K] C} {V : Set (Berk B)}
    (k : IsDom V g) (h : IsDom U f) :
    IsDom (Berk.map f '' V) (g.comp f) := by
  refine ⟨fun y => ⟨_, k.mem y, rfl⟩, ?_⟩
  intro T _ _ _ _ ht j hj hm
  have hus : Berk.map f '' V ⊆ U := image_subset_range .. |>.trans (by rw [h.range])
  obtain ⟨i,hi,rfl⟩ := (h.factor ht j hj (fun x => hus (hm x))).exists
  have hu := k.factor ht i hi (fun x => by
    obtain ⟨y,hy,he⟩ := hm x
    rwa [← h.injective (show Berk.map f y = Berk.map f (Berk.mapCont i hi x) from he)])
  obtain ⟨l,hl,e⟩ := hu.exists
  exact ⟨l, ⟨hl,by rw [← AlgHom.comp_assoc,e]⟩, fun t ht' =>
    hu.unique ⟨ht'.1, h.ext_test ht (ht'.1.comp (continuous g)) hi ht'.2⟩ ⟨hl,e⟩⟩

lemma of_comp {g : B →ₐ[K] C} {V : Set (Berk A)}
    (k : IsDom V (g.comp f)) (h : IsDom U f) :
    IsDom (Berk.map f ⁻¹' V) g := by
  refine ⟨k.mem, ?_⟩
  intro T _ _ _ _ ht j hj hm
  have hu := k.factor ht (j.comp f) (hj.comp (continuous f)) hm
  obtain ⟨l,hl,e⟩ := hu.exists
  exact ⟨l, ⟨hl,h.ext_test ht (hl.comp (continuous g)) hj e⟩, fun t ht' =>
    hu.unique ⟨ht'.1, by rw [← AlgHom.comp_assoc,ht'.2]⟩ ⟨hl,e⟩⟩

lemma image_isRegion (h : IsDom U f) {V : Set (Berk B)} (hv : IsRegion K V) :
    IsRegion K (Berk.map f '' V) := (hv.isDom.comp h).isRegion

end IsDom

lemma IsRegion.isClosed (h : IsRegion K U) : IsClosed U := h.isDom.isClosed

end Affinoid

namespace Berk

variable (K) (A : Type) [NormedCommRing A] [NormedAlgebra K A]

/-- Absolute interior (over an algebraically closed field), defined by the requirement
that all power-bounded elements reduce at this point to residue constants. -/
def inner : Set (Berk A) :=
  {x | ∀ a, PowerBounded a → ∃ c : K, x (a - algebraMap K A c) < 1}

end Berk
end OAI.AlgebraicGeometry.Langlands
