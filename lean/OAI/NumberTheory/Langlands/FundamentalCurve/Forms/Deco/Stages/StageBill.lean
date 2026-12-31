module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Budget
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages.StageCoord
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages.StageCharge

/-! Bill comparison, entrywise and hence for lists without changing catalog. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages

open CategoryTheory Sites Filter

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {d : Deco R}
variable {U : Stages d} {s : U.S} {B : CommAlgCat.{0} k} {f : B ⟶ R}

private lemma scale {S : CommAlgCat.{0} k} (c : Cost B) (g : B ⟶ S) (D)
    (m : ℕ) (hm : 0 < m) (t : ℝ) :
    c.Covers g D ((m * t)^2) ↔ c.Covers g (((m:ℚ)^2)⁻¹ • D) (t^2) := by
  have r : 0 < (m : ℚ)^2 := by positivity
  have r' : (m : ℝ)^2 ≠ 0 := by positivity
  constructor
  · intro h
    have := h.smul (inv_nonneg.mpr r.le)
    rwa [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, mul_pow (m : ℝ), inv_mul_cancel_left₀ r'] at this
  · intro h
    have := h.smul r.le
    rwa [smul_smul, mul_inv_cancel₀ r.ne', one_smul, Rat.cast_pow,
      Rat.cast_natCast, ← mul_pow] at this

variable [Points k] [Points.AccessAPI k] {n : ℕ}

variable (U) in
public theorem coordCost_iff (hd : ¬ d.unitBills)
    (c : Cost B) (a : BillAtom k n) (p : Phi R) (m : ℕ) (hm : 0 < m) (t : ℝ) :
    Budget.CoordCost c a f d p ((m*t)^2) ↔
      ∃ s u, ∃ h : a.Coord (U.inc s) p u,
        c.Covers (f ≫ U.inc s) (((m:ℚ)^2)⁻¹ • Trop.of_tuple k u h.spans) (t^2) := by
  constructor
  · rintro ⟨⟨u,hu,h⟩,-⟩
    obtain ⟨s,v,hv,rfl⟩ := (coord_stage (U := U) hu).exists
    obtain ⟨t,p',h'⟩ := (covers_iff (U := U) (c := c) (D := Trop.of_tuple k v hv.spans)
      (q := _) (f := f)).mp (by rw [Trop.map_of_tuple]; exact h)
    have hw := hv.post (U.res p')
    rw [inc_res] at hw
    refine ⟨_,_,hw, (scale _ _ _ _ hm _).mp ?_⟩
    rw [Trop.map_of_tuple] at h'
    exact h'
  · rintro ⟨s,v,hv,h⟩
    have hw := hv.post (U.toMer s)
    rw [inc_toMer] at hw
    refine ⟨⟨_,hw,?_⟩, fun hu => (hd hu).elim⟩
    have := ((scale _ _ _ _ hm _).mpr h).post (U.toMer s)
    rw [Category.assoc, inc_toMer,Trop.map_of_tuple] at this
    exact this

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages
