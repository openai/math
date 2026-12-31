module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack
public import OAI.NumberTheory.Langlands.MP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell.Subdivision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall

/-!
# Finite-join arguments on slots

A property stable under joins and a.e. equality can be proved locally on
subdivisions (variable fineness near each point). Also works parametrically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Cell

/-- Subcells sufficiently small near a point. -/
def micro (c : Cell G) (x : TimeGroup G) : Filter (Cell G) where
  sets := {s | ∃ U ∈ 𝓝 x, ∀ d : Cell G, d.set ⊆ c.set → closure d.set ⊆ U → d ∈ s}
  univ_sets := ⟨univ, univ_mem, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨U, hU, h⟩ e
    exact ⟨U, hU, fun d q f => e (h d q f)⟩
  inter_sets := by
    rintro s t ⟨U, hU, h⟩ ⟨V, hV, k⟩
    exact ⟨_, inter_mem hU hV, fun d q f =>
      ⟨h d q (f.trans inter_subset_left), k d q (f.trans inter_subset_right)⟩⟩

theorem sub_micro (c : Cell G) (x) : ∀ᶠ d in c.micro x, d.set ⊆ c.set :=
  ⟨univ, univ_mem, fun _ q _ => q⟩

theorem small_micro (c : Cell G) {x U} (h : U ∈ 𝓝 x) :
    ∀ᶠ d in c.micro x, closure d.set ⊆ U :=
  ⟨U, h, fun _ _ f => f⟩

theorem Fine.micro {p : Cell G → Prop} (h : Fine p) (c : Cell G) (x) :
    ∀ᶠ d in c.micro x, p d := by
  obtain ⟨U, hU, k⟩ := h x
  exact ⟨U, hU, fun d _ => k d⟩

end Cell

abbrev Strip.onCell (s : Strip G) (c : Cell G) : Strip G := ⟨c, s.age, s.pos⟩

variable {ι κ : Type}

/-- Stable under finite joins and a.e. equality. -/
structure SlotJoin (p : MP G ι → Prop) : Prop where
  zero : p 0
  sup {X Y} : p X → p Y → p (X ⊔ Y)
  change {X Y} : dist X Y = 0 → p X → p Y

namespace SlotJoin

variable {p : MP G ι → Prop}

theorem finset_sup (h : SlotJoin p) {s : Finset κ} {f}
    (g : ∀ i ∈ s, p (f i)) : p (s.sup f) :=
  Finset.sup_induction h.zero (fun _ x _ y => h.sup x y) g

theorem of_single (h : SlotJoin p) {X}
    (g : ∀ i ∈ X.support, p (.single i (X i))) : p X := by
  rw [← MP.sup_single X]
  exact h.finset_sup g

theorem pack (h : SlotJoin p) (B : StripPack G) {i}
    (g : ∀ k, p (.single i (B.strip k).profile)) : p (.single i B.profile) := by
  rw [B.profile_eq_sup]
  refine Finset.sup_induction (p := fun X => p (.single i X)) ?_ ?_ (fun k _ => g k)
  · change p (.single i 0)
    rw [Finsupp.single_zero]; exact h.zero
  · intro f hf e he
    rw [MP.single_sup]; exact h.sup hf he

theorem eventually {α : Type*} {l : Filter α} {p : α → MP G ι → Prop}
    (h : ∀ᶠ a in l, SlotJoin (p a)) :
    SlotJoin (fun X => ∀ᶠ a in l, p a X) where
  zero := h.mono fun _ v => v.zero
  sup x y := by filter_upwards [h, x, y] with a v x y using v.sup x y
  change e x := by filter_upwards [h, x] with a v x using v.change e x

variable [T2Space G]

theorem of_local (h : SlotJoin p) (s : Strip G) (i)
    (g : ∀ x ∈ closure s.cell.set, ∀ᶠ d in s.cell.micro x,
      p (.single i (s.onCell d).profile)) :
    p (.single i s.profile) := by
  let P (d : Cell G) := d.set ⊆ s.cell.set → p (.single i (s.onCell d).profile)
  have k (x) (hx : x ∈ closure s.cell.set) :
      ∃ U ∈ 𝓝 x, ∀ d : Cell G, closure d.set ⊆ U → P d := by
    obtain ⟨U, hU, h⟩ := g x hx
    exact ⟨U, hU, fun d f q => h d q f⟩
  obtain ⟨D, j⟩ := s.cell.exists_subdivision_local k
  refine h.change ?_ (h.pack (D.pack _ (fun _ => s.pos)) (i := i)
    (fun k => j k (D.subset k)))
  rw [MP.dist_single, Profile.dist_eq_zero_iff]
  exact D.pack_ae _

theorem pair_local {p : MP G ι → MP G ι → Prop}
    (left : ∀ Y, SlotJoin (fun X => p X Y)) (right : ∀ X, SlotJoin (p X))
    (s t : Strip G) (i j : ι)
    (h : ∀ x ∈ closure s.cell.set, ∀ y ∈ closure t.cell.set,
      ∀ᶠ c in t.cell.micro y, ∀ᶠ d in s.cell.micro x,
        p (.single i (s.onCell d).profile) (.single j (t.onCell c).profile)) :
    p (.single i s.profile) (.single j t.profile) := by
  refine (left _).of_local s i (fun x hx => ?_)
  have k : SlotJoin (fun Y => ∀ᶠ d in s.cell.micro x, p (.single i (s.onCell d).profile) Y) :=
    SlotJoin.eventually (.of_forall (fun _ => right _))
  exact k.of_local t j (h x hx)

end SlotJoin
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
