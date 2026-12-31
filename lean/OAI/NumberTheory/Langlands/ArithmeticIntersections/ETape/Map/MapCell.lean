module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Emit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
## Retention of emitter tape colors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

open Filter

namespace Map

variable {t' : ETape P L}

abbrev TG (f : Map t t') (w : ℝ) :=
  (t.T w).map (t'.T w) (f.T w)

abbrev SG (f : Map t t') (B : Box L) (w : ℝ) :=
  (t.S B w).map (t'.S B w) (f.S B w)

theorem Valid.evG {f : Map t t'} (hf : f.Valid) (B) {w} (h : 0 ≤ w) :
    t.evG B w ≫ₐ f.TG w = f.SG B w ≫ₐ t'.evG B w := by
  rw [ETape.evG, ETape.evG, TG, SG, Bundle.map_seq_map, Bundle.map_seq_map, hf.ev B h]

theorem Valid.radSG {f : Map t t'} (hf : f.Valid) (p B) {u w} (h : u ≤ w) :
    t.radSG p B u w ≫ₐ f.SG B u = f.SG B w ≫ₐ t'.radSG p B u w := by
  unfold ETape.radSG SG
  rw [Bundle.map_seq_map, Bundle.map_seq_map, hf.radS p B h]

variable {U : Arith} {m : Arith.Map R U} {Q : PrimePlaces U} {s : ETape Q L} {F : GField}

/-- Compatibility of colors for a map out of a transported tape. -/
def Retains (f : Map (t.map m Q) s) (c : t.Color F) (d : s.Color F) : Prop :=
  ∀ B w Z, (f.SG B w).push (m.g.sub (c.cell B w Z)) = d.cell B w Z

theorem Valid.retains (ht : t.Laws) (hs : s.Laws)
    {f : Map (t.map m Q) s} (hf : f.Valid)
    {c : t.Color F} {d : s.Color F} (hc : c.Valid) (hd : d.Valid)
    (h : ∀ B Z, ∀ᶠ w in atTop,
      (f.TG w).push (m.g.sub ((t.evG B w).push (c.cell B w Z))) =
        (s.evG B w).push (d.cell B w Z)) :
    f.Retains c d := by
  intro B u Z
  obtain ⟨w, hw, hw0, huw, he⟩ := ((eventually_gt_atTop B.mass).and
    ((eventually_ge_atTop 0).and ((eventually_ge_atTop u).and (h B Z)))).exists
  have he' : (f.SG B w).push (m.g.sub (c.cell B w Z)) = d.cell B w Z := by
    apply (hs.evG_monic hw).push_injective
    rw [← Mor.seq_push, ← hf.evG B hw0, Mor.seq_push, evG_map, ← m.exactG.sub_push, he]
  let p : Nat.Primes := default
  rw [← hc.rad_eq ht p B Z huw, ← hd.rad_eq hs p B Z huw, m.exactG.sub_push,
    ← radSG_map t m Q, ← Mor.seq_push, hf.radSG p B huw, Mor.seq_push, he']

end Map

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
