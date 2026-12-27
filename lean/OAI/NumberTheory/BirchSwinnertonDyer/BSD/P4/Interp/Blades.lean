module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable.AllWindows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P2

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

/-- Four bridge tables. -/
inductive Entry
| first (a : Bool)
| last
| middle
deriving DecidableEq, Fintype

/-- Profile bound at level `n`, including radius loss from passage to the
cover (degree dividing n^D). -/
def levelCost (b : Pole) (D : ℕ) (n : ℕ+) : Pole :=
  b + (2 * (D : ℝ)) • (Pole.growth n)⁻

/-- Background tower and source table with uniform disk-cost parameters. -/
structure Stand where
  T : Tower
  M : ℕ
  D : ℕ
  b : Pole
  nonneg : 0 ≤ b
  pin : b.IsPin
  S : DivTable T
  branch : S.Branch

abbrev Stand.cost (s : Stand) (n : ℕ+) : Pole := levelCost s.b s.D n

/-- Four bridge tables on one stand, with disk estimates. -/
structure Fork (s : Stand) where
  table : Entry → DivTable s.T
  ok : ∀ a, (table (.first a)).I → Prop
  select : (table .middle).I → Bool
  kill (a : Bool) (i) : ¬ ok a i →
    ∃ j, (table .middle).pt j = (table (.first a)).pt i ∧
      (table .middle).mult j = (table (.first a)).mult i ∧ select j ≠ a
  lt (a : Bool) (i j) : ok a i → (table (.first a)).mult i < (table .last).mult j
  paired (e) : (table e).Paired
  windows (e) (n) : (table e).AllWindows s.S n s.M (s.cost n)

abbrev Fork.Index {s : Stand} (f : Fork s) (e : Entry) (n : ℕ+) := (f.table e).Index n

structure Blades extends Stand, Fork toStand

abbrev Fork.blades {s : Stand} (f : Fork s) : Blades := { s, f with }

namespace Blades

variable (B : Blades)


variable {n : ℕ+}

lemma kill_index (a : Bool) (i : B.Index (.first a) n) (hi : ¬ B.ok a i.base) :
    ∃ j : B.Index .middle n, j.pt = i.pt ∧ j.mult = i.mult ∧ B.select j.base ≠ a := by
  obtain ⟨j, hj₁, hj₂, hj₃⟩ := B.kill a _ hi
  exact ⟨⟨j, i.pt, i.over.trans (congrArg _ hj₁.symm)⟩, rfl, hj₂, hj₃⟩

/-- The bridge points give the desired endpoints under a target map. -/
structure Anchors {X : Type*} (f : B.T.O.pts Ω → X) (x z : X) : Prop where
  first (a : Bool) (i) : B.ok a i → f ((B.table (.first a)).pt i) = x
  last (j) : f ((B.table .last).pt j) = z

end Blades

variable (p : Pole) (d : ℕ) (n : ℕ+)

lemma pin_level (hp : p.IsPin) : (levelCost p d n).IsPin :=
  hp.add (Pole.IsPin.smul (fun z => by rw [Pole.negPart_apply,Pole.isPin_growth _ z,negPart_zero]) _)

lemma le_level : p ≤ levelCost p d n := by
  intro x
  rw [levelCost, Pole.add_apply, Pole.smul_apply,Pole.negPart_apply]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (negPart_nonneg _))

lemma Stand.cost_pin (s : Stand) (n : ℕ+) : (s.cost n).IsPin := pin_level _ _ _ s.pin

lemma Stand.cost_nonneg (s : Stand) (n : ℕ+) : 0 ≤ s.cost n :=
  s.nonneg.trans (le_level _ _ _)

lemma level_bound (v : AbsPlace) (h : 1 ≤ v.abs (n : ℕ)) :
    levelCost p d n (.inl v) = p (.inl v) := by
  rw [levelCost, Pole.add_apply, Pole.smul_apply, Pole.negPart_apply, Pole.growth_inl,
    negPart_eq_zero.mpr (Real.log_nonneg h), mul_zero, add_zero]

end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
