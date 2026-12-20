module
public import OAI.NumberTheory.BSD.C12.Change.Mono.RaySlope
public import OAI.NumberTheory.BSD.C12.Change.Mono.Period
import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C06.LexCut.Good

/-! # The quotient is exact with rank one neutral base -/

public section
namespace OAI.NumberTheory.BSD.C12.Change.Triple

open RankCircuits.EC (Geo)
open AG AC LexMod ShaFiniteness
open scoped ComplexOrder

private theorem step_neutral {A : AC} {B D Q R : A.Bundle}
    {p : B.obj ⟶ₒ D.obj} {q : D.obj ⟶ₒ Q.obj}
    (h : p.Short q) (e : Q.obj ≅ₒ R.obj)
    (hb : B.Neutral) (hd : D.Neutral) :
    R.Neutral ∧ R.rank = D.rank - B.rank := by
  have m : B.mass + Q.mass = D.mass := A.degree_short h
  rw [hb.mass_zero,hd.mass_zero,zero_add] at m
  let t := D.ofObj Q q
  have ge := t.integral.slopesGE (t.surjective_fiber h.surjective) hd.slopesGE
  constructor
  · refine Bundle.Neutral.viaIso (B := Q) ?_ e
    refine (Bundle.semistable_iff_slopes Q).mpr ⟨?_, ge⟩
    have h' := ge.put_eq
    rw [Bundle.put_eq, zero_mul, m, sub_add_cancel] at h'
    exact h'
  · rw [← B.vol_obj, ← D.vol_obj, ← R.vol_obj, ← e.vol_eq, h.vol, add_sub_cancel_left]

variable [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI] [LexPSD]
variable [stage.SetupAPI] [EncodeAPI] [LexCogenAPI]
variable {E : Geo} {A : AC} {P : Triple}
variable {T J : BLex (widthChart E P.scope) A} {σ : ℝ}

theorem Live.finish (h : P.Live T σ)
    {f g : MarkVal} (hf : f ∈ marks E P.delta) (hg : g ∈ marks E P.delta) (hn : NoBase f g)
    {q : (T.over.shift P.delta_valid).Hom J.over}
    (hq : Short (T.over.shiftMap P.delta_valid hf) q) :
    J.Exact ∧ J.base.Neutral ∧ J.base.rank = 1 := by
  let e := hq.shiftMapIso hg hn
  constructor
  · refine J.over.exact_of_good (fun W hw => ?_)
    have period (n : ℕ) :
        J.over.Good W ↔ J.over.Good (W + n • P.delta) := by
      induction n with
      | zero => rw [zero_smul, add_zero]
      | succ n ih =>
        rw [succ_nsmul, ← add_assoc]
        exact ih.trans (e.good_iff.trans (J.over.shift_good_iff P.delta_valid _))
    obtain ⟨n,c,hle⟩ := P.ray_le_late hw
    have hv := hw.add (P.delta_valid.nsmul n)
    exact (period n).mpr (hq.good
      (h.diag.good zero_lt_one hv hle)
      (Good.shift P.delta_valid (h.diag.good zero_lt_one (hv.add P.delta_valid)
        (hle.trans (le_add_of_nonneg_right P.delta_nonneg)))))
  · let e₀ : (J.eval (P.ray 0 1)).obj ≅ₒ J.base.obj := by
      rw [ray, zero_smul, one_smul]
      exact (e.eval 0).symm.trans J.over.evalZero
    have h1 := h.diag.good zero_lt_one (P.ray_valid 0 1) le_rfl
    have hneut {u : ℚ} (hu : 0 < u) : (T.eval (P.ray 0 u)).Neutral := by
      simpa [Bundle.Neutral] using h.semi_ray 0 hu
    obtain ⟨a,b⟩ := step_neutral
      (D := T.eval (P.ray 0 1 + P.delta))
      (Q := J.eval _) (R := J.base)
      (hq.eval h1) e₀ (hneut zero_lt_one)
      (by rw [ray_step]; exact hneut (by positivity))
    rw [ray_step, h.rank_ray _ (by positivity), h.rank_ray _ zero_lt_one] at b
    exact ⟨a, b.trans (by norm_num)⟩

end OAI.NumberTheory.BSD.C12.Change.Triple
