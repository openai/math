module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Pole
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-! A pulse meets a sufficiently positive seed. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open Supply PIT Mountain Sweep Probe ArithmeticGeometry.Langlands.Slot

namespace Auric

variable {x : Auric K S A U} {d : ℕ} (p : x.Pole d)

lemma Pole.tag (u : ℚ) : (p.sheet u).tag.width = x.b.width u := by
  let w : Width := ⟨1, one_pos⟩
  have k := (p.calibrated w).label (pt u)
  have width : x.F.pack (p.sheet u).tag.width = x.F.pack (x.b.width u) :=
    k.trans (x.b.label _)
  have q : (x.bill w).edict.loom.OK _ := (p.wave w u).ok
  have h : x.F.supports (p.sheet u).tag.width := q.approaches.supports
  funext j
  by_cases hj : j ∈ x.F
  · exact congrFun width ⟨j, hj⟩
  · rw [h j hj, x.b.supports u j hj]

lemma Pole.live (h : x.b.Positive) (w : Width)
    {t u : ℚ} (k : t < u) (v : x.V) (m : v.1.val.width = x.b.width (-t)) :
    (x.bill w).roll.live v (p.wave w u) := by
  change x.F.White ((x.bill w).plate v (p.sheet u)).tag.width
  rw [Playbill.plate_width, p.tag]
  change x.F.White (v.1.val.width + _)
  rw [m, ← x.b.width_add]
  exact h.white (by linarith)
