module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Reeds

/-!
Stocks and kits after the oscillator baseline.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

abbrev Brush (I J W : Type) := I × Bool × J × (W ⊕ W)

def mark (r : Config I J W) : Brush I J W → Plane × ℝ
  | (i,s,j,.inl w) => r.side i s j w
  | (i,s,j,.inr w) => (r.w w, r.d i s j)

variable (B : ℝ)

/-- Side requests (excluding strip center). -/
def dye (z : Brush I J W) : Offer c.s p N L :=
  .step c.frame (a.site (mark r z).1) (x.U z.1 z.2.1 z.2.2.1) ((mark r z).2-B) (step m)

/-- Head requests on V. -/
def head (i : I) : Offer c.s p N L :=
  .step c.frame (a.site r.point) (x.V i) (r.h i-B) (step m)

/-- Gauged requests (with B always zero). -/
def special (i : I) : Offer c.s p N L :=
  .step c.frame (a.site r.point) (x.G i) (t.degree i * r.h i) (step m)

/-- Extra stock for taxation. -/
def wet : Set (Offer c.s p N L) :=
  Set.range (x.dye B) ∪ Set.range (x.head B)

/-- Extra stock for the actual realization. -/
def dry : Set (Offer c.s p N L) :=
  Set.range (x.dye 0) ∪ Set.range x.special

/-- Before special requests. -/
def base : Kit c.s p N L := (x.station 0).add (Set.range (x.dye 0))

/-- Actual realization. -/
def kit : Kit c.s p N L := (x.station 0).add x.dry

lemma base_special : x.base.add (Set.range x.special) = x.kit :=
  Kit.add_add ..
lemma dye_legal : (x.station B).Legal (Set.range (x.dye B)) := by
  rintro _ ⟨⟨i,s,j,_⟩,rfl⟩
  have o : (x.station B).Open (x.U i s j) := ⟨_, (x.live_U ..).here⟩
  exact o.power _ _

lemma head_legal : (x.station B).Legal (Set.range (x.head B)) := by
  rintro _ ⟨i,rfl⟩
  have o : (x.station B).Open (x.V i) := ⟨_, (x.live_V ..).here⟩
  exact o.power _ _

lemma special_legal : (x.station 0).Legal (Set.range x.special) := by
  rintro _ ⟨i,rfl⟩
  have o : (x.station 0).Open (x.G i) := ⟨_, (x.live_G ..).here⟩
  exact o.power _ _

lemma wet_legal : (x.station B).Legal (x.wet B) := (x.dye_legal B).union (x.head_legal B)

lemma dry_legal : (x.station 0).Legal x.dry := (x.dye_legal 0).union x.special_legal

lemma base_good : x.base.Good := (x.station_good 0).add (x.dye_legal 0)

lemma kit_good : x.kit.Good := (x.station_good 0).add x.dry_legal

lemma station_base : (x.station 0).Sub x.base := Kit.sub_add

lemma station_kit : (x.station 0).Sub x.kit := Kit.sub_add

lemma base_kit : x.base.Sub x.kit := by rw [← x.base_special]; exact Kit.sub_add

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
