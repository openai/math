module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Resolve
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Original-order terrains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Config

variable {l : g.setup.Scope p} {f : Face}

lemma plain_fits {z : g.setup.clock.Panel → StringTag p} {x : Col → g.clock.Color}
    (hz : (⟨g.slot l,z⟩ : l.Quake).Standard)
    (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (x a)) :
    (g.plain l z x).Fits f where
  legal := {
    legal _ _ := g.slot_legal l z
    standard _ _ := hz
    chamber a ha := ⟨(hx a ha).regular.strict, (hx a ha).spread⟩
  }
  openQ _ _ := .inl (g.slot_ordinary l)
  dividedQ _ _ := .inl (g.slot_ordinary l)

lemma plain_climate {z : g.setup.clock.Panel → StringTag p} {x : Col → g.clock.Color}
    {Z : I → g.setup.clock.Panel → StringTag p} {X : I → Col → g.clock.Color}
    (hz : (⟨g.slot l,z⟩ : l.Quake).Standard)
    (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (x a))
    (tags : ∀ d, ∀ᶠ i in U.f, TagSynch d (Z i) z)
    (colors : ∀ a ∈ f, Tendsto (fun i => X i a) U.f (𝓝 (x a))) :
    Terrain.Climate U f (fun i => g.plain l (Z i) (X i)) (g.plain l z x) where
  toLegal := (plain_fits hz hx).legal
  venue _ _ j d := (tags d).mono fun _ h => h j
  side _ _ := .of_forall fun _ => rfl
  colors := colors

/-- A compact family of standard original-order tags. -/
structure Pond (l : g.setup.Scope p) (C : Set (g.setup.clock.Panel → StringTag p)) :
    Prop where
  standard {z} : z ∈ C → (⟨g.slot l,z⟩ : l.Quake).Standard
  limit {I : Type} {U : UFrame I} {Z : I → g.setup.clock.Panel → StringTag p} :
    (∀ᶠ i in U.f, Z i ∈ C) →
    ∃ z ∈ C, ∀ d, ∀ᶠ i in U.f, TagSynch d (Z i) z

lemma plain_fitting {Z : I → g.setup.clock.Panel → StringTag p}
    {X : I → Col → g.clock.Color}
    {C} (pond : Pond l C) (tag : ∀ᶠ i in U.f, Z i ∈ C)
    (colors : ∀ a ∈ f, ∃ t, g.d.Range g.clock (Real.log p) t ∧
      Tendsto (fun i => X i a) U.f (𝓝 t)) :
    Terrain.Fitting U f (fun i => g.plain l (Z i) (X i)) := by
  classical
  have pockets (a : f) : ∃ D, IsCompact D ∧
      (∀ t ∈ D, g.d.Range g.clock (Real.log p) t) ∧
      ∀ᶠ i in U.f, X i a ∈ D := by
    obtain ⟨t,r,h⟩ := colors a.1 a.2
    obtain ⟨D,k,n,s⟩ := exists_compact_subset (g.d.isOpen_range g.clock _) r
    exact ⟨D,k,fun _ => @s _,h (mem_interior_iff_mem_nhds.mp n)⟩
  choose D cmp sub pocket using pockets
  refine ⟨{t | t = g.plain l (t.venue.tag 0) t.colors ∧ t.venue.tag 0 ∈ C ∧
      ∀ a : f, t.colors a ∈ D a}, ⟨?_,?_⟩, ?_⟩
  · intro t h
    rw [h.1]
    exact plain_fits (pond.standard h.2.1)
      (fun a ha => sub ⟨a,ha⟩ _ (h.2.2 ⟨a,ha⟩))
  · intro J V T h
    obtain ⟨z,hz,k⟩ := pond.limit (U := V) (Z := fun i => (T i).venue.tag 0)
      (h.mono fun _ h => h.2.1)
    have lim (a : f) : ∃ c ∈ D a, Tendsto (fun i => (T i).colors a) V.f (𝓝 c) :=
      (cmp a).ultrafilter_le_nhds' (V.ultra.map fun i => (T i).colors a)
        (h.mono fun _ h => h.2.2 a)
    choose c hc hc' using lim
    let x (a : Col) := if ha : a ∈ f then c ⟨a,ha⟩ else 0
    have hd (a : f) : x a ∈ D a := by simpa only [x,dite_eq_left a.2] using hc a
    exact ⟨g.plain l z x, ⟨rfl,hz,hd⟩, {
      toLegal := (plain_fits (pond.standard hz)
        (fun a ha => sub ⟨a,ha⟩ _ (hd ⟨a,ha⟩))).legal
      venue := fun _ _ j d => (h.and (k d)).mono fun i hi => by
        dsimp only
        rw [hi.1.1]
        exact hi.2 j
      side := fun _ _ => h.mono fun i hi => by rw [hi.1]; rfl
      colors := fun a ha => by
        change Tendsto _ _ (𝓝 (x a))
        simpa only [x,dite_eq_left ha] using hc' ⟨a,ha⟩
    }⟩
  · exact (tag.and (eventually_all.mpr pocket)).mono fun _ h => ⟨rfl,h⟩

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
