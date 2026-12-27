module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Rite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.PaletteBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Receipt

/-!
# Deepening for one mark
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open P3.Paired Splice Soundings Basin

set_option maxHeartbeats 30000

private lemma full_id {C : Type*} [Category* C] [Abelian C] {H : Pair C ℤ} {u : Cove H}
    (h : u.Maps u (𝟙 _)) : h.full = 𝟙 _ := by
  erw [← cancel_mono u.stable.isSub.ι, Cove.Maps.full,
      HomologicalComplex.IsSub.restrict_ι, CategoryTheory.Functor.map_id, id_comp, comp_id]

variable {B : Basin} {p : Nat.Primes} {S Ω : Finset Nat.Primes} {Y : Primary}

/-- Deep-to-shallow. -/
abbrev slide {s t : Soundings} (a : B.Beachhead t S Ω Y) (b : B.Beachhead s S Ω Y)
    (le : s ≤ t) (w : B.Windrose p Y) (g : Guarded Ω) (hp : p ∈ Ω) :
    Wedge.Hom (a.wedge w g hp) (b.wedge w g hp) where
  G := 𝟙 _
  B := 𝟙 _
  L _ := 𝟙 _
  arch := by rw [id_comp, comp_id]
  fin _ := by rw [id_comp, comp_id]
  compact q i := by
    rw [Pair.id_f, MapsTo.id_iff]
    exact shallows_anti S (B.pair Y) p q le i
  wide _ _ := by rw [Pair.id_f, MapsTo.id_iff]
  R := 𝟙 _
  residue := by
    change Cove.Maps.full (u := a.wide p p) (v := a.wide p p) (f := 𝟙 _) _ ≫
      (a.wedge w g hp).residue = (a.wedge w g hp).residue ≫ 𝟙 _
    rw [full_id, id_comp, comp_id]

open Filter

variable (B)

structure Deep (S Ω : Finset Nat.Primes) (m : Marking Y) (t : Soundings) : Prop where
  base : B.Beachhead t S Ω Y
  extension : B.Beachhead t S Ω m.E
  unit : B.Beachhead t S Ω .unit
  short {r : B.Touch m} : B.Flush t S r → Short B r t S

lemma beachheads (g : Guarded S) (sub : S ⊆ Ω) (e : Entry S Y) :
    ∀ᶠ t in atTop, B.Beachhead t S Ω Y :=
  (B.eventually_brisk Y).mono fun _ h =>
    ⟨e.subset sub, B.seas_of g e, h⟩

lemma deepen (g : Guarded S) (sub : S ⊆ Ω) (e : Entry S Y) (m : Marking Y) :
    ∀ᶠ t in atTop, Deep B S Ω m t := by
  filter_upwards [beachheads B g sub e, beachheads B g sub (m.entry e),
    beachheads B g sub (Entry.unit _), B.receipt S g e m] with t hy he hu hr
  refine ⟨hy, he, hu, fun {r} h => ?_⟩
  obtain ⟨u,z,hz,k⟩ := hr r h
  refine ⟨u,z,hz,?_⟩
  rw [stripe, assoc]
  exact k

lemma flush_mono {m : Marking Y} {s t : Soundings} (le : s ≤ t)
    {r : B.Touch m} (h : B.Flush t S r) : B.Flush s S r :=
  fun q e k hk => h q e k (hk.trans (le q _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
