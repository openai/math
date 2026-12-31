module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strike
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Clear
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# The weight-one cyclone
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open ArithmeticGeometry.Langlands

open Studio

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}

lemma Cycler.cyclone (h : Cycler F) : Cyclone F := by
  intro p hp S hs ρ hr χ q hq m clips x y ne e e' he he' d d' f g hf hg C hn cf cg j off
  have hit : (cyclo ℚ p q.aFrob : ℤ_[p]) = q.p.val := by
    have t := q.cycloQ_aFrob (p := p) (fun he => hq (hs.prime _ he))
    rw [FinPlace.q_rat] at t
    exact Subtype.ext (t.trans (PadicInt.coe_natCast _).symm)
  have eq := h.strike hr (hr.clean hs hq m) clips hn ne he he' hf hg cf cg j off
    () () (z := (q.p.val ^ j : ℕ)) (by
      rintro _ ⟨t,rfl⟩
      rw [χ, map_pow,map_mul,map_mul,map_inv,mul_comm (cyclo ℚ p t),mul_inv_cancel_right]
      simp [hit])
  rwa [Fintype.sum_unique, natCast_zsmul] at eq
