module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian.Cooked
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Salad.GarnishSalad

/-!
# Cooking an eligible UV yaw latch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Supply Emission Cuisine Tide Filter
open scoped Ac Topology

section

variable {I : Type} {M : Machine I} {p : Lamps M} [Serre.Available.{0}]

private lemma rate_complement {s : Station I} {vol} (h : Salad s p vol)
    {w A} (ha : Swarm s w A) {P : Plate p} {d}
    (k : ∀ A n, OrdMark s w A n → Tendsto (plateQuote s ⊤ P A n) s.U.f (𝓝 d)) :
    (len _).sb (P.salad s.U w A) = len _ (meal s.U p A) * (1 - d / vol w) := by
  have H := h.rate ha k
  rw [Salad.len_defect, h.top ha, top_inf_eq, Length.sb_top] at H
  rw [mul_sub, mul_one, ← H, sub_sub_cancel]

end

namespace Radian

variable [OpenWater] {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} {F : Face} {σ : Bay F} {m : T.Records}
variable {p : x.Buttons} {s : ℕ → ℕ} {d : ℕ} {r : Radian x}

lemma OK.tight (ok : r.OK U m p σ d) (k : Primed U p s F m)
    (sound : σ.Sound) {w w' : Qty} (hw : σ.Wide w)
    (hw' : σ.Wide w') (le : w ≤ w') :
    Tight (m.station U F) w w' (r.plate m) (r.plate m) := by
  obtain ⟨_, age⟩ := k.age
  exact age.aboard.sail.tight
    ((ok.lit.stretch _ _ (ok.live sound hw) _ hw'.1 le).2 false)

lemma OK.cook [Serre.Available.{0}]
    (ok : r.OK U m p σ d) (k : Primed U p s F m) (sound : σ.Sound)
    {vol : Qty → ℝ}
    (c : Calories (m.station U F) (x.lamp m) vol)
    (h : Salad (m.station U F) (x.lamp m) vol) :
    r.Cooked U m σ vol where
  flavor hw := {
    length ha := rate_complement h ha (fun _ _ => ok.fee hw)
    sends ha hb f :=
      h.sends ha hb (ok.tight k sound hw hw le_rfl ha hb f)
  }
  sends hw hw' le ha hb f :=
    h.sends ha hb (ok.tight k sound hw hw' le ha hb f)
  garnished ha hw := h.garnish_sticker c ha (ok.tight k sound hw hw le_rfl)

end Radian

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
