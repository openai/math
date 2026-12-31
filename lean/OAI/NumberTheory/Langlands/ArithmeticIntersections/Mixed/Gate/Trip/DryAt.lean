module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.EmitRay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.CropCap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Fill

/-!
# Dry and filled paths evaluated
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip
open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField} {s : Trip z p F}

def dryAt (s : Trip z p F) (i) (e : (B.prime p).Eval) (y : AinfC p) (t : ℝ) :
    e.system (z.d.crop i).out :=
  cropCap (z.d.crop i) e (s.emitAt i e y t) t

theorem dryAt_same (s : Trip z p F) (i) (e : (B.prime p).Eval) {y y' d t}
    (hy : Thick s.q.b.δ y) (hy' : Thick s.q.b.δ y')
    (close : s.q.r.Close s.q.ι y y' d) (ht : t ∈ s.q.b.J)
    (le : t ≤ s.q.r.rate p * d) :
    s.dryAt i e y t = s.dryAt i e y' t := by
  unfold dryAt emitAt state
  rw [s.stair.close hy hy' close ht le]

namespace Valid

variable {y : AinfC p} {t : ℝ} (h : s.Valid)

include h

theorem dry_good (ok : s.OK y t) (i) :
    (B.prime p).sections.Good (s.dry i y t) :=
  cap_good _ (h.emit ok i) _

theorem rep_dry (ok : s.OK y t) (i e) :
    (B.prime p).sections.rep (s.dry i y t) e = s.dryAt i e y t :=
  (cap_rep (z.d.crop i) e (h.emit ok i) t).trans
    (congrArg (fun x => cropCap (z.d.crop i) e x t) (h.rep ok i e))

theorem eval_filled (ok : s.OK y t) (i) (e : (B.prime p).Eval) :
    e.pt ((B.prime p).grow 0 t (z.d.crop i).out.bdl (s.filled i y t)) =
      s.dryAt i e y t ⊔ 0 := by
  rw [← Place.Lat.rep_pt, s.grow_filled i y ok.mem.1,
    (h.dry_good ok i).rep_sup ((B.prime p).sections.good_zero _), h.rep_dry ok,
    LMS.Sections.rep_zero_exact]

theorem dryAt_cont [Digit.API] {v} (hm : s.Matches v) (i) (e : (B.prime p).Eval)
    (hy : Thick s.q.b.δ y) :
    ContinuousOn (s.dryAt i e y) s.q.b.J := by
  obtain ⟨a,ha,hs⟩ := h.emit_speed hm i
  have hl : LipschitzOnWith ⟨a,ha⟩ (s.emitAt i e y) s.q.b.J :=
    LipschitzOnWith.of_dist_le_mul fun t ht u hu => by
      rw [hs e y hy t ht u hu, Real.dist_eq, mul_comm]
      exact le_rfl
  exact (cropCap_cont (z.d.crop i) e).comp_continuousOn
    (hl.continuousOn.prodMk continuousOn_id)

end Valid
end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
