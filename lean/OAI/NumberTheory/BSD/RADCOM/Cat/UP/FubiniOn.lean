module
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-!
# Fubini composition with reindexing

For flattening iterated ultraproducts; evaluation lemmas work without
assuming the reindexing injective, and lifting works in the injective case.
-/

@[expose] public section
open Filter
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM

variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}

/-- Fubini composition, outer index first, with reindexing map `z`.
For `z = Prod.mk`, definitionally `fubiniUl`. -/
def fubiniOn (U : Ultrafilter ι) (V : ∀ i, Ultrafilter (κ i)) (z : ∀ i, κ i → Ω) :
    Ultrafilter Ω :=
  U.bind fun i => (V i).map (z i)

namespace fubiniOn

/-- Joint injectivity condition. -/
def Inj (z : ∀ i, κ i → Ω) : Prop :=
  Function.Injective (fun x : Sigma κ => z x.1 x.2)

theorem inj_sigma : Inj (@Sigma.mk ι κ) := fun _ _ h => h

theorem inj_prod {α : Type*} : Inj (@Prod.mk ι α) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

variable {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}

theorem eventually {P : Ω → Prop} :
    (∀ᶠ w in (fubiniOn U V z : Filter _), P w) ↔
      ∀ᶠ i in (U : Filter _), ∀ᶠ j in (V i : Filter _), P (z i j) :=
  Iff.rfl

theorem tendsto {X : Type*} [TopologicalSpace X] {f : Ω → X} {g : ι → X} {x : X}
    (h : ∀ᶠ i in (U : Filter _), Tendsto (fun j => f (z i j)) (V i) (𝓝 (g i)))
    (hg : Tendsto g U (𝓝 x)) :
    Tendsto f (fubiniOn U V z) (𝓝 x) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [eventually]
  filter_upwards [hg.eventually (eventually_eventually_nhds.2 hs), h] with i hi hf
  exact hf.eventually hi

theorem Inj.extend (hz : Inj z) {X : Ω → Sort*} [∀ w, Nonempty (X w)]
    (f : ∀ i j, X (z i j)) :
    ∃ g : ∀ w, X w, ∀ i j, g (z i j) = f i j := by
  let z' (x : Sigma κ) := z x.1 x.2
  let f' (x : Sigma κ) : X (z' x) := f x.1 x.2
  have h (w : Ω) : ∃ v : X w, ∀ x (e : z' x = w), v = (e ▸ f' x) := by
    by_cases h : ∃ x, z' x = w
    · obtain ⟨x, rfl⟩ := h
      refine ⟨f' x, fun y e => ?_⟩
      cases hz e
      rfl
    · exact ⟨Classical.ofNonempty, fun x e => (h ⟨x, e⟩).elim⟩
  exact ⟨fun w => (h w).choose, fun i j => (h _).choose_spec ⟨i,j⟩ rfl⟩

theorem free [FreeUl U] (hz : Inj z) : FreeUl (fubiniOn U V z) := by
  have : Nonempty ι := nonempty_of_neBot (U : Filter ι)
  obtain ⟨g, hg⟩ := hz.extend (X := fun _ => ι) (fun i _ => i)
  apply FreeUl.of_tendsto (U := U) (f := g)
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [eventually]
  filter_upwards [hs] with i hi
  exact Eventually.of_forall fun j => by rw [hg]; exact hi

end fubiniOn
end OAI.NumberTheory.BSD.RADCOM
