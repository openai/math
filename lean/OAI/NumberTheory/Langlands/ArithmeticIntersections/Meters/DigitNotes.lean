module

public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cat
import OAI.NumberTheory.Langlands.PlacesCenter
import OAI.ArithmeticGeometry.Langlands.PadicAlg

/-! # Remarks on catalyst shells and windows -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
open Digit EN Real Set

variable {K : LabelKit} {G : Geo K} {A : Lab K} {X : Type}
  [Lattice X] {w : ℝ} {g : Geometry X} [g.Laws] {f : X → State G A}

lemma OnDigit.eq_iff_rank (m : OnDigit w g f) (hw : 0 < w)
    {x y : X} (hx : g.valid x) (hy : g.valid y) :
    f x = f y ↔ g.rank x y = 0 := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, m.dSq hx hy, mul_eq_zero,
    g.dSq_eq_zero_iff hx hy, or_iff_right hw.ne']

lemma OnDigit.read_clip (m : OnDigit w g f) (hw : 0 < w)
    {x : X} {a b : ℝ} (hx : g.Window a b x) :
    f (g.clip a b x) = f x :=
  (m.eq_iff_rank hw (g.valid_clip _ _ hx.valid) hx.valid).mpr hx.rank_clip

namespace Reading

open ArithmeticGeometry.Langlands

variable (r : Reading) {p : Nat.Primes}

lemma digitBand {h : ℝ} (hh : 0 ≤ h) : Digit.Band p r.a r.b h :=
  ⟨r.a_pos,r.lt,r.le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) r.a_pos.le),hh⟩

/-- The same periodic catalyst realizes the requested formula
on *any* period slit containing the band. Endpoints per
half-open convention in log-frequency. -/
lemma catalyst_on [CatalystAPI] {D : Type} [AddCommGroup D] [Finite D] [PPower p D] {h : ℝ}
    (d : D →+ DepthRing p (r.b*h)) {x : ℝ}
    (ha : x ≤ -log r.b) (hb : -log r.a ≤ x + logP p) :
    EqOn (catalyst r.a r.b h d) (catalystBand r.a r.b h d) (Ioc x (x + logP p)) := by
  rintro u ⟨hu,hu'⟩
  by_cases hm : -log r.b < u
  · exact catalyst_eq d ⟨hm,hu'.trans (by gcongr)⟩
  have hi : -log r.a < u + logP p := hb.trans_lt (by gcongr)
  have hi' : u + logP p ∈ Ioc (-log r.b) (-log r.b + logP p) :=
    ⟨(neg_lt_neg (Real.log_lt_log r.a_pos r.lt)).trans hi,by gcongr; exact not_lt.mp hm⟩
  have per : FPeriodic (catalyst r.a r.b h d) := fPeriodic_periodize _ _
  have h₁ := per 1 (u + logP p)
  rw [one_smul,add_sub_cancel_right,catalyst_eq d hi'] at h₁
  rw [h₁,catalystBand,piecewise_eq_of_notMem _ _ _ (fun w => hi.not_ge w.2),
    piecewise_eq_of_notMem _ _ _ (fun w => hm w.1)]
  exact (fPeriodic_std 1 u).symm

lemma Match.exists_unit {ι : r.F →+* Cp p} {h : ℝ} {D : Type} [AddCommGroup D]
    {d : D →+ DepthRing p (r.b*h)} {z : r.lab → D} (hm : r.Match ι h d z) :
    ∃ x, IsUnit (d x) := by
  obtain ⟨v,-,hv⟩ := FinPlace.exists_of_hom ι p (PadicAlg.norm_p ..)
  obtain ⟨f,-,hf⟩ := r.active v
  obtain ⟨i⟩ := (inferInstance : Nonempty r.lab)
  refine ⟨z i - z (f i), ?_⟩
  rw [map_sub,hm,hm, ← map_sub, ← map_sub]
  refine IsUnit.map _ ?_
  have : (integerMap ι (r.y i - r.y (f i)) : ↥(integers (Cp p)))
      ∉ IsLocalRing.maximalIdeal ↥(integers (Cp p)) :=
    fun he => hf i ((v.abv_int_lt_one_iff _).mp (by
      rw [← hv]
      exact integers.mem_maximalIdeal.mp he))
  exact (IsLocalRing.notMem_maximalIdeal (R := ↥(integers (Cp p)))).mp this

end Reading
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
