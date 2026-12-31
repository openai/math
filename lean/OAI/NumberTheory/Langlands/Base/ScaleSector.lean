module

public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.Base.Sector
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PicksNested
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! # Sector selection under scale change -/

public section

namespace OAI.NumberTheory.Langlands.Base
open ArithmeticIntersections Arith
open scoped Ac

variable (B : Base) [B.Regular] (c : {x : ℝ // 0 < x})

private noncomputable def win {R : Arith} (v : R.Place) (a b : ℝ) :
    IsoA (C := R.C) (v.window (a/c) (b/c)) ((v.scale c).window a b) :=
  (v.scales_scale c).windowIso (mul_div_cancel₀ _ c.2.ne') (mul_div_cancel₀ _ c.2.ne')

theorem regular_scale : (B.scale c).Regular where
  coprime F v w h a b a' b' :=
    (Regular.coprime (B := B) F h ..).of_iso
      ((win c (B.place F v) a b).tensor (win c (B.place F w) a' b')).symm
  under h v t ht := (Form.scale_le_scale c _ _).mpr
    (Regular.under (B := B) h v (t/c) (div_nonneg ht c.2.le))
  weight F v := Regular.weight (B := B) F v

theorem sector_scale [HaveGroupingKit] {p : Nat.Primes}
    {e : (B.prime p).Eval} {e' : ((B.scale c).prime p).Eval}
    (he : ∀ X, e'.len X = c * e.len X) (F) :
    (B.scale c).sector p e' F = B.sector p e F := by
  let := B.regular_scale c
  rw [sector_eq_iff]
  let v := B.place F (.finite (B.sector p e F))
  have h : v.SectorOf (B.prime p) := B.subsector_prime (B.p_sector ..)
  have hy := v.isLocal_window (0/c) (1/c)
  change 0 < e'.len ((v.scale c).window 0 1)
  rw [he,e.len_iso_aux (h.under.isLocal hy) (win c v 0 1).symm,
    h.over_part (B.picks_sector p e F) _ hy, Place.Eval.len_window]
  apply mul_pos c.2
  simp [width,c.2]

end OAI.NumberTheory.Langlands.Base
