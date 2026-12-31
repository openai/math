module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season
import OAI.NumberTheory.Langlands.Sounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Seasonal climates on the coast

No compact-family claim on disk tags themselves. We use color
compactness alone: after each needed epoch colors still have limits
in range; the tags after the same epoch all head towards lids
because their sampling is still after a branch.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub

open Filter Topology LatticeModifications FieldSetup Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {p : Nat.Primes} (l : g.setup.Scope p)
  {s : Stage g.d.N} {y : s.Packet}
  {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
  {k : J → s.Packet → ℤ} {z : J → Cyc.Pt p}
  {X : J → Col → g.clock.Color} {f : Face}

lemma Distant.bay_lids (h : Distant V y k z) (d : ℝ) :
    ∀ᶠ j in V.f, TagSynch d (g.bay y (k j) (z j)) (g.lids p) :=
  eventually_all.mpr (fun i => g.bay_deep h i d)

lemma Distant.climate (h : Distant V y k z)
    {x : Col → g.clock.Color} (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (x a))
    (ht : ∀ a ∈ f, Tendsto (fun j => X j a) V.f (𝓝 (x a))) :
    Terrain.Climate V f (fun j => g.coast l y (k j) (z j) (X j))
      (g.plain l (g.lids p) x) :=
  Config.plain_climate (g.lids_standard l _) hx h.bay_lids ht

variable (g) in
def Breezy (p : Nat.Primes) (V : UFrame J) (f : Face) (X : J → Col → g.clock.Color) : Prop :=
  ∀ a ∈ f, ∃ c, Tendsto (fun j => X j a) V.f (𝓝 c) ∧ g.d.Range g.clock (Real.log p) c

lemma Distant.season (h : Distant V y k z) (hx : Breezy g p V f X) :
    Terrain.Season V f (fun j => g.coast l y (k j) (z j) (X j)) := by
  classical
  choose! c ht hr using hx
  constructor
  · have H : ∀ᶠ j in V.f, ∀ a ∈ f, g.d.Range g.clock (Real.log p) (X j a) :=
      (eventually_all_finset f).mpr fun a ha => (ht a ha).eventually (hr a ha).eventually
    exact H.mono fun j hj => Config.plain_fits (g.bay_standard y (k j) (z j)) hj
  · exact ⟨g.plain l (g.lids p) c,
      Config.plain_fits (g.lids_standard l _) hr,
      h.climate l hr ht⟩

lemma Breezy.after (hx : Breezy g p V f X) (b : U.Branch V) (e : U.Epoch) :
    ∀ᶠ i in U.f, Breezy g p (b.after (e.inn i)) f X := by
  refine (eventually_all_finset f).mpr fun a ha => ?_
  obtain ⟨c,t,r⟩ := hx a ha
  obtain ⟨D,k,n,s⟩ := exists_compact_subset (g.d.isOpen_range g.clock _) r
  have mem : ∀ᶠ j in V.f, X j a ∈ D := t (mem_interior_iff_mem_nhds.mp n)
  filter_upwards [e.eventually_iff.mp (b.eventually_iff.mp mem)] with i hi
  obtain ⟨d,m,t⟩ := k.ultrafilter_le_nhds' ((b.after (e.inn i)).ultra.map fun j => X j a)
    (b.eventually_after_iff.mpr hi)
  exact ⟨d,t,s m⟩

lemma DeepOver.after (h : DeepOver b y k z) (hx : Breezy g p V f X) (e : U.Epoch) :
    Terrain.Season.After f b (fun j => g.coast l y (k j) (z j) (X j)) e := by
  unfold Terrain.Season.After
  filter_upwards [e.eventually_iff.mp h, hx.after b e] with i hi xi
  exact Distant.season l (.of_branch (V := e.inn i) ⟨b.base,b.over,b.back,.rfl⟩ hi) xi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub
