module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Gear.Pays.Air

/-!
# Bay test with one exact low label
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections

open FundamentalCurve LatticeModifications Supply Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (e : Gear g) (b : Spark g) (W : Pallas g) (D : Daylight g.setup)
  {d : Donor W.T.K} (hd : d.p ∉ g.S₀)
  (ι : Bool)

open Regional

namespace Gear


open Rush

variable {s : Stage g.d.N} {y : s.Packet}
    {I J : Type} {U : UFrame I} {V : UFrame J} {r : U.Branch V}
    {k : J → s.Packet → ℤ} {z : J → Cyc.Pt d.p} {w : J → ℝ}

/-- Apply at `Lantern T`, base `lids`. -/
lemma warm
    (hx : Projects y r k z w) {T : (g.setup.clock.Panel → StringTag d.p) → Prop} (a)
    (glow : ∀ z', (∀ i, ∃ x hx, z' i = Tag.standard d.p x hx) →
      TagSynch a z' (g.lids d.p) → (∃ i, z' i = (g.lids d.p) i) → T z') :
    ∀ᶠ j in V.f, T ((e.tune b W hd ι).site
      ((episode b (W.scope d hd) y r k z w).T j)).s.q.tag := by
  have hn := g.N_pos
  rw [← g.d.length_low] at hn
  filter_upwards [hx.sound.deep.all.bay_lids a] with j syn
  exact glow (g.bay y (k j) (z j)) (g.bay_standard _ _ _) syn ⟨.inl (.inl ⟨0,hn⟩), by rw [g.bay_low,g.lids_low]⟩


lemma slot_rfl (t) :
    ((e.tune b W hd ι).site t).s.q.shape = g.slot (W.scope d hd) := rfl

end Gear
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
