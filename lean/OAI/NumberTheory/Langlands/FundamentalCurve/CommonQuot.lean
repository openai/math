module

public import OAI.NumberTheory.Langlands.ATQuot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spectator
public import OAI.NumberTheory.Langlands.FundamentalCurve.Loss
import OAI.NumberTheory.Langlands.AFExact
import Mathlib.Tactic.Ring

/-!
# Common quotient of probes

For use in contact splitting. Two separated probes cannot share a nonzero
quotient if that quotient also scales on bundles. For the specific common
quotient arising as a cokernel, that scaling is implied by scaling on tensor
with wires, by polarization as in `Spectator`.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {D : Ac.{0}} [Abel D] {F G H : AF R.C D}
    {c d e : ℝ} {r : D → ℝ}

/-- A probe bound by the values of one probe and arrow ranks of another must vanish
if the two are separated. -/
theorem SeparatesReadings.probe_zero {a b p : R.C → ℝ} (sep : SeparatesReadings a b)
    (ha : IsProbe a c) (hb : IsProbe b d) (hp : IsProbe p e)
    (left : ∀ X, p X ≤ a X)
    (right : ∀ t : PointTest R, rkArrow p t.f ≤ rkArrow b t.f) :
    ∀ X, p X = 0 := by
  apply hp.vanish
  refine le_antisymm ?_ hp.weight_nonneg
  have bd (ε : ℝ) (he : 0 < ε) : e ≤ ε * (d+c) := by
    obtain ⟨t,x,y⟩ := sep ε he
    apply le_of_mul_le_mul_right _ t.pos
    calc
      _ = p t.tgt.obj := (hp.bundle _).symm
      _ = rkArrow p t.f + p t.f.range.quot := (sub_add_cancel ..).symm
      _ ≤ rkArrow b t.f + a t.f.range.quot := add_le_add (right t) (left _)
      _ ≤ ε * b t.tgt.obj + ε * a t.tgt.obj := by
        rw [t.rk_eq hb.read,t.coker_eq ha.read t.f.exact_range t.f.range.proj_epic]
        exact add_le_add (mul_le_mul_of_nonneg_right y (hb.read.nonneg _))
          (mul_le_mul_of_nonneg_right (sub_le_comm.mp x) (ha.read.nonneg _))
      _ = _ := by rw [hb.bundle,ha.bundle]; ring
  open Filter Topology in
    have t : Tendsto (fun ε => ε * (d+c)) (𝓝[>] 0) (𝓝 (0 * (d+c))) :=
      (tendsto_id'.mpr nhdsWithin_le_nhds).mul_const _
    simpa using ge_of_tendsto t (eventually_nhdsWithin_of_forall bd)

/-- Cokernel probe criterion. -/
theorem quotAF_probe [IntervalAPI] {C : Ac} {W : AF C R.B}
    (gen : W.FormGenerates false) (α : AT F G)
    (f : F.RightExact) (g : G.RightExact) (s : IsReading r)
    (p : IsProbe (fun X => r (F X)) c) (q : IsProbe (fun X => r (G X)) d)
    (wire : ∀ Y, Scaler (fun X => r (α.quotAF X)) (W.bundle Y).obj) :
    IsProbe (fun X => r (α.quotAF X)) (r (α.quotAF (tUnit R.C))) := by
  have h := s.precomp (α.rightExact_quotAF f g)
  exact h.probe_of_economy (h.economy s f p q α fun X =>
    s.rk_add (α.quotExact X) (α.quotEpic X)) gen wire

/-- Cokernel of a pair vanishes. -/
theorem overlap_zero [IntervalAPI] {C : Ac} {W : AF C R.B}
    (gen : W.FormGenerates false) (α : AT F G) (β : AT F H)
    (f : F.RightExact) (g : G.RightExact) (h : H.RightExact) (s : IsReading r)
    (p : IsProbe (fun X => r (F X)) c)
    (q : IsProbe (fun X => r (G X)) d)
    (q' : IsProbe (fun X => r (H X)) e)
    (x : ∀ X, (α.app X).Epic) (y : ∀ X, (β.app X).Epic)
    (sep : SeparatesReadings (fun X => r (G X)) (fun X => r (H X)))
    (wire : ∀ Y, Scaler
      (fun X => r (bip.lift (α.app X) (β.app X)).range.quot)
      (W.bundle Y).obj) :
    ∀ X, r (bip.lift (α.app X) (β.app X)).range.quot = 0 := by
  let γ := α.bipTwo β
  have gh := g.bipTwo h
  have qp : IsProbe (fun X => r (G.bipTwo H X)) (d + e) :=
    ⟨s.precomp gh, fun X _ =>
      (s.bip ..).trans ((congrArg₂ _ (q.bundle X) (q'.bundle X)).trans (add_mul ..).symm)⟩
  have w := quotAF_probe gen γ f gh s p qp wire
  change ∀ X, r (γ.quotAF X) = 0
  refine sep.probe_zero q q' w (fun X => s.epic_le (α.pairQuotLeft_epic β (y X))) ?_
  intro t
  rw [s.rk_precomp (γ.rightExact_quotAF f gh),s.rk_precomp h,
    ← s.rk_epic_seq (α.pairQuotRight_epic β (x _)),← (α.pairQuotRight β).natural]
  exact s.rk_seq_le_left ..

end OAI.NumberTheory.Langlands.FundamentalCurve
