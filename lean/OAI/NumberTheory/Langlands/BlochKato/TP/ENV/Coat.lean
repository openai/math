module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Staff
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Oars
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpProbe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.ShaderMul

/-!
# Unary patch witnesses and movement pricing

A coat for staff consists of unary comparison probes for all cutoffs, and
one positive constant controlling all their fees. The same constant is used
in the movement tariff; the construction can choose a large one for both.
Here we define bare data and the predicate for eligibility of a movement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

/-- Probe precision cost measured in valuation units. -/
def Shader.cost (S : Shader p I) (c A C : ℝ) (m : ℕ) : ℝ :=
  c * S.radius A C * m

structure Coat (S : Shader p I) (T : Staff X I) where
  c : ℝ
  probe (x : ℕ) (A C : ℝ) :
    (X.pow I).Probe (T.patch x A C) (timer p (tack K x)) (S.cost c A C)

namespace Coat

variable {S : Shader p I} {T : Staff X I}
  (O : Coat S T)

abbrev cost (A C : ℝ) := S.cost O.c A C

abbrev due (x : ℕ) (A C : ℝ) (m : ℕ) :=
  timer p (tack K x) (O.cost A C m)

abbrev peek (x : ℕ) (A C : ℝ) (m : ℕ) :=
  (O.probe x A C m).peek

abbrev peekAt (x : ℕ) (A C : ℝ) (m : ℕ) (L) :=
  (O.probe x A C m).peekAt L

theorem cost_nonneg (hc : 0 ≤ O.c) (A C m) : 0 ≤ O.cost A C m :=
  mul_nonneg (mul_nonneg hc (S.radius_nonneg ..)) (Nat.cast_nonneg _)

theorem due_nonneg (hc : 0 ≤ O.c) (x A C m) : 0 ≤ O.due x A C m :=
  map_nonneg _ (O.cost_nonneg hc ..)

theorem cost_mono (hc : 0 ≤ O.c) (A C) : Monotone (O.cost A C) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
    (mul_nonneg hc (S.radius_nonneg ..))

theorem due_mono (hc : 0 ≤ O.c) (x A C) : Monotone (O.due x A C) :=
  (timer p (tack K x)).monotone'.comp (O.cost_mono hc A C)

theorem cost_zero (m) : O.cost 0 0 m = 0 := by rw [cost, Shader.cost, S.radius_zero, mul_zero, zero_mul]

theorem due_zero (x m) : O.due x 0 0 m = 0 := by rw [due, cost_zero, map_zero]

/-- Well priced movement. The auxiliary sash parameters needn't be specified
in the movement op. Prices support both strictly and loosely paid moves: we
may pay the standard tariff on the root or use any grants on the target patch
to offset the difference between the actual fee and this tariff. -/
structure Price (D : Finset (Place ℚ)) (x y : ℕ) (E : Seam K)
    (ax cx ay cy l h b : ℝ) (fee : Paint K) : Prop where
  ne : x ≠ y
  sash : E.Sash l h b
  pos : 0 < b
  eligible : S.Eligible l h b ax cx ay cy
  oars : Oars x y fee
  grants (m : ℕ) : ((T.patch x ax cx).F m).Grants {seam x y E} (fee - tariff K D O.c x b)

variable {O} {D : Finset (Place ℚ)} {x y : ℕ} {E : Seam K}
  {ax cx ay cy l h b : ℝ} {r s : Paint K}

theorem Price.of_le (n : x ≠ y) (s : E.Sash l h b) (p : 0 < b)
    (e : S.Eligible l h b ax cx ay cy) (o : Oars x y r)
    (f : tariff K D O.c x b ≤ r) : O.Price D x y E ax cx ay cy l h b r :=
  ⟨n,s,p,e,o,fun _ => .of_nonneg (sub_nonneg.mpr f)⟩

theorem Price.tariff (H : O.Price D x y E ax cx ay cy l h b r) :
    O.Price D x y E ax cx ay cy l h b (tariff K D O.c x b) :=
  .of_le H.ne H.sash H.pos H.eligible .tariff le_rfl

theorem Price.mono (H : O.Price D x y E ax cx ay cy l h b r)
    (o : Oars x y s) (f : r ≤ s) : O.Price D x y E ax cx ay cy l h b s :=
  ⟨H.ne, H.sash, H.pos, H.eligible,o, fun m => (H.grants m).mono (by gcongr)⟩

end Coat
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
