module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Travel
import OAI.NumberTheory.Langlands.PlaceAbsoluteValues

/-!
# Taylor return along p-divisible translates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Music
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  (m : Music s)

open Filter _root_.NumberField Real

private lemma close (d : ℝ) (z : Intpt) (n : ℕ) :
    ((⊤ : Spot p).lens d).ge (z - (z + ↑(p^n : ℕ))) n := by
  intro f _
  have hp := (rat p).abv_p
  rw [show (rat p).p = ⟨p,Fact.out⟩ from FinPlace.p_ratEquiv_symm _] at hp
  have h : f.abv p = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ (AlgClosure ℚ)), f.abv_rat]
    exact hp
  rw [show z - (z + ↑(p^n : ℕ)) = -(p:Intpt)^n by rw [Nat.cast_pow]; abel]
  change f.abv ((integralClosure ℤ (AlgClosure ℚ)).val (-(p:Intpt)^n)) ≤ _
  rw [map_neg,map_pow,map_natCast, AbsoluteValue.map_neg, map_pow,h,
    neg_mul,exp_neg, exp_nat_mul,
    exp_log (Nat.cast_pos.mpr (Fact.out : p.Prime).pos), inv_pow]

lemma return_trip {e} (he : s.zone e) (d) {t} (ht : 0 ≤ t) (T : Tile)
    {L : GField} (σ : L.G) (a : 𝓞 L) :
    ∀ᶠ n : ℕ in atTop,
      m.now he d ht (ask T σ a) * m.now he d ht (travel T σ a (p^n)) =
        m.now he d ht (ask T σ a) := by
  have pos : 0 < T.w / 2 - T.w / 4 := by linarith only [T.pos]
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually
    (eventually_ge_atTop (max t (s.duration t)))] with n hn
  obtain ⟨hx,hy⟩ := max_le_iff.mp hn
  exact m.taylor_pair (s.here he ht) (sub_pos.mp pos).le ht (s.duration_nn ht)
    (F.guard_mem (Set.mem_insert ..) (map_nonneg s.tx ht)) ((s.link he).guardY ht)
    (Nat.cast_nonneg n) (close _ (xpt σ a) n) (close _ (ypt a) n) hx hy d

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
