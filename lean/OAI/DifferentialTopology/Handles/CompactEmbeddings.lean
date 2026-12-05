module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UnitInterval

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z W : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]
 [TopologicalSpace W]

/-- A continuous injection. Typically used between compact Hausdorff spaces,
so a topological embedding. -/
structure ContinuousInjection (f : X → Y) : Prop where
  continuous : Continuous f
  injective : Injective f

namespace ContinuousInjection

variable {f : X → Y} {g : Y → Z}

lemma join (p : ContinuousInjection f) (q : ContinuousInjection g) : ContinuousInjection
    (g ∘ f) := ⟨q.continuous.comp p.continuous, q.injective.comp p.injective⟩

lemma comp (q : ContinuousInjection g) (p : ContinuousInjection f) : ContinuousInjection
    (g ∘ f) := p.join q

lemma identity (X : Type) [TopologicalSpace X] : ContinuousInjection (id : X → _) :=
    ⟨continuous_id, fun _ _ h => h⟩

lemma of_homeomorph (e : X ≃ₜ Y) : ContinuousInjection ⇑e := ⟨e.continuous, e.injective⟩

lemma isClosedEmbedding [CompactSpace X] [T2Space Y] (p : ContinuousInjection f) :
    IsClosedEmbedding f :=
  p.continuous.isClosedEmbedding p.injective

lemma mem {x y : X} (p : ContinuousInjection f) : f x = f y ↔ x = y := p.injective.eq_iff

lemma pointwise (p : ContinuousInjection f) {f' : X → Y} (h : ∀ x, f x = f' x) : ContinuousInjection f' := funext h ▸ p

lemma subtype (K : Set X) : ContinuousInjection ((↑) : ↥K → X) :=
  ⟨continuous_subtype_val, Subtype.val_injective⟩

lemma prod {t : Z → W} (p : ContinuousInjection f) (q : ContinuousInjection t) :
    ContinuousInjection (Prod.map f t) :=
  ⟨p.continuous.prodMap q.continuous, p.injective.prodMap q.injective⟩

lemma carry (p : ContinuousInjection f) (z : Z) : ContinuousInjection (fun x => (f x, z)) :=
  ⟨p.continuous.prodMk continuous_const, fun _ _ h => p.injective (congr_arg Prod.fst h)⟩

lemma pair_left (p : ContinuousInjection f) (z : Z) : ContinuousInjection (fun x => (z, f x)) :=
  ⟨continuous_const.prodMk p.continuous, fun _ _ h => p.injective (congr_arg Prod.snd h)⟩

lemma codRestrict {K : Set Y} (p : ContinuousInjection f) (h : ∀ x, f x ∈ K) :
    ContinuousInjection (fun x => (⟨f x, h x⟩ : K)) :=
  ⟨p.continuous.subtype_mk _, fun _ _ e => p.injective (congr_arg Subtype.val e)⟩

lemma exists_homeomorph [CompactSpace X] [T2Space Y] (p : ContinuousInjection f) (s : Surjective f) :
    ∃ e : X ≃ₜ Y, ⇑e = f :=
  ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨p.injective, s⟩) p.continuous, rfl⟩

end ContinuousInjection

structure CompactHausdorff where
  space : Type
  topology : TopologicalSpace space
  compact : CompactSpace space
  hausdorff : T2Space space

instance : CoeSort CompactHausdorff Type := ⟨CompactHausdorff.space⟩
attribute [instance] CompactHausdorff.topology CompactHausdorff.compact CompactHausdorff.hausdorff

def compactHausdorff (X : Type) [t : TopologicalSpace X] [k : CompactSpace X] [s : T2Space X] :
    CompactHausdorff :=
  ⟨X, t, k, s⟩

variable {f : X → Y} {g : X → Z} [CompactSpace X] [T2Space Y]

lemma descend_continuous (hf : Continuous f) (sf : Surjective f) (hg : Continuous g)
    (d : ∀ x y, f x = f y → g x = g y) :
    ∃ t : Y → Z, Continuous t ∧ ∀ x, t (f x) = g x := by
  choose a b using (fun y => sf y)
  have e : g ∘ a ∘ f = g := funext fun x => d _ _ (b (f x))
  refine ⟨g ∘ a, (hf.isClosedMap.isQuotientMap hf sf).continuous_iff.mpr ?_, congrFun e⟩
  rwa [Function.comp_assoc, e]

lemma factor_continuousInjection (hf : Continuous f) (sf : Surjective f) (hg : Continuous g)
    (d : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ t : Y → Z, ContinuousInjection t ∧ ∀ x, t (f x) = g x := by
  obtain ⟨t, ct, e⟩ := descend_continuous hf sf hg fun x y => (d x y).mp
  refine ⟨t, ⟨ct,?_⟩, e⟩
  intro x y h
  obtain ⟨u, rfl⟩ := sf x
  obtain ⟨v, rfl⟩ := sf y
  rw [e, e] at h
  exact (d _ _).mpr h

lemma descend_homeomorph [CompactSpace Y] [T2Space Z]
    (hf : Continuous f) (sf : Surjective f) (hg : Continuous g) (sg : Surjective g)
    (d : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ t : Y ≃ₜ Z, ∀ x, t (f x) = g x := by
  obtain ⟨t, p, e⟩ := factor_continuousInjection hf sf hg d
  obtain ⟨q, rfl⟩ := p.exists_homeomorph (fun z => by
    obtain ⟨x, rfl⟩ := sg z
    exact ⟨_, e x⟩)
  exact ⟨q, e⟩

end DifferentialTopology.Handles

end

end

end OAI
