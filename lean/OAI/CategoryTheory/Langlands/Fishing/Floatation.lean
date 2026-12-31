module

public import OAI.CategoryTheory.Langlands.Fishing.Halo
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Floating the halo
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set

theorem at_support {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {m : Meter α Ω} {s t} (hs : IsOpen s) (ht : IsClosed t)
    (he : m.cell s ≤ m.cell t) {w} (hw : w ∈ m.law.support) (h : w ∈ s) : w ∈ t := by
  have ae : sᶜ ∪ t ∈ ae m.law := by
    rw [ae_law]
    filter_upwards [(cell_le_iff m hs.measurableSet ht.measurableSet).mp he] with w hw
    exact (em (w ∈ s)).symm.imp_right hw
  exact (Measure.support_subset_of_isClosed (hs.isClosed_compl.union ht) ae hw).resolve_left (not_not.mpr h)

abbrev Signals := ℕ → Bool

def Flash {Ω : Type} (n : ℕ) (f : Ω → Signals) := {w | f w n = true}

theorem flash_clopen {Ω : Type} [TopologicalSpace Ω] (n) {f : Ω → Signals} (hf : Continuous f) :
    IsClopen (Flash n f) :=
  (isClopen_discrete ({true} : Set Bool)).preimage ((continuous_apply n).comp hf)

open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable [S.Attained] {e : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X e) (B : Bays G)

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Joint continuous readings. -/
structure Stream (m : S.Label (X ⊗ₒ X) Ω) (g : Ω → G) (f f' : Ω → Signals) : Prop where
  edge : m.Read e g
  left : m.Read ((lights h B).cyl X) f
  right : m.Read ((lights h B).lcyl X) f'
  cont : Continuous g
  cont_left : Continuous f
  cont_right : Continuous f'

namespace Stream

variable {h B} {m : S.Label (X ⊗ₒ X) Ω} {g : Ω → G} {f f' : Ω → Signals} {w : Ω}
    (s : Stream h B m g f f')

include s

omit [BorelSpace Ω] in
private theorem left_lamp (n) :
    S.ten.cyl X (lamp h (B.meas n)).p = m.cell (Flash n f) := by
  have := (s.left.trans ((lights_read h B n).push (S.rankCyl X))).cell_eq (measurableSet_singleton true)
  rw [cell_push, Buoy.Beacon.cell_true] at this
  exact this

omit [BorelSpace Ω] in
private theorem right_lamp (n) :
    S.ten.lcyl X (lamp h (B.meas n)).p = m.cell (Flash n f') := by
  have := (s.right.trans ((lights_read h B n).push (S.rankLCyl X))).cell_eq (measurableSet_singleton true)
  rw [cell_push, Buoy.Beacon.cell_true] at this
  exact this

theorem halo (hw : w ∈ m.law.support) : g w ∈ B.halo (f w) := by
  intro n hn
  refine at_support ((B.opened n).preimage s.cont) (flash_clopen n s.cont_left).isClosed ?_ hw hn
  rw [← s.left_lamp, ← s.edge.cell_eq (B.meas n)]
  exact (lamp h (B.meas n)).le

theorem carry (hw : w ∈ m.law.support) {x} (hx : x ∈ B.halo (f w)) :
    (g w)⁻¹ * x ∈ B.halo (f' w) := by
  intro n hn
  have hopen := (B.opened n).preimage (show Continuous (fun p : G × G => p.1⁻¹ * p.2) from
    continuous_fst.inv.mul continuous_snd)
  obtain ⟨V,U,hV,hU,h1,h2,he⟩ := isOpen_prod_iff.mp hopen (g w) x hn
  obtain ⟨i, hi, hi'⟩ := B.refines (hU.mem_nhds h2)
  have ht := trap_lamp h (B.meas i) hV.measurableSet (B.meas n)
    (fun y hy z hz => @he (y,z) ⟨hy, hi' hz⟩)
  have hc := hV.isClosed_compl.preimage s.cont
  have hc' := (flash_clopen n s.cont_right).isClosed
  rw [s.left_lamp, s.right_lamp, s.edge.cell_eq hV.measurableSet.compl,
    ← cell_union _ hc.measurableSet hc'.measurableSet] at ht
  have hcase := at_support (flash_clopen i s.cont_left).isOpen (hc.union hc') ht hw (hx i hi)
  exact hcase.resolve_left (not_not.mpr h1)

theorem small {K : Set G} (hc : IsClosed K) (he : ∀ᵐ y ∂e.measure, y ∈ K)
    (hw : w ∈ m.law.support) : B.halo (f w) ⊆ K := by
  intro x hx
  by_contra hnx
  obtain ⟨i, hi, hi'⟩ := B.refines (hc.isOpen_compl.mem_nhds hnx)
  have hbot : e.cell (B.u i) ≤ e.cell ∅ := by
    apply (cell_le_iff _ (B.meas i) .empty).mpr
    filter_upwards [he] with y hy
    exact fun hy' => hi' hy' hy
  suffices w ∈ (∅ : Set Ω) from this
  refine at_support (flash_clopen i s.cont_left).isOpen isClosed_empty ?_ hw (hx i hi)
  rw [← s.left_lamp, cell_empty]
  have hb : (lamp h (B.meas i)).p ≤ ⊥ := by
    apply Buoy.Beacon.upper_bare
    exact le_trans hbot (cell_empty e ▸ bot_le)
  rw [le_bot_iff.mp hb, S.ten.cyl_bot]

end Stream
end OAI.CategoryTheory.Langlands.Fishing
