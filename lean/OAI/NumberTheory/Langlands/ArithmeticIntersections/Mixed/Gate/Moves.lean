module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Digital
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Continuity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape
import OAI.NumberTheory.Langlands.Digit.Geometry.Distance
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Ordinary stencil membership
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate

open Digit Filter _root_.Topology BLine

class ShowsAPI : Prop where
  shows {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
    {S : Study (Tilt p (Cp p))} {V} {U : Tilt p (Cp p) → DShell p D} {b : ℝ} :
    GenOn S V U → 0 ≤ b → (∀ y, pt y ∈ V → IsShell (U y) ∧
      BetweenOn 0 b (U y) (-logP p) 0) → ShowsOn S V U 0 b

namespace Trip

open ArithmeticGeometry.Langlands

open Arith

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}
  {s : Trip z p F} {S : Study (Tilt p (Cp p))} {V} {c : Cue p}

theorem Valid.moves [Digit.API] [BoxBranchAPI] [ShowsAPI]
    (h : s.Valid) (dom : S.Domain V) (hc : c.Good S V s.q.b)
    {t} (ht : t ∈ s.q.b.J) :
    OMovesOn (L := fun i => s.rep.seq i) z.o.digitScale S V
      (fun z => s.stair.shell (c.y z) t) := by
  let := h.ppower
  constructor
  · refine ⟨0, s.q.S*t, .of_forall fun i => ?_⟩
    rw [mul_zero]
    refine ShowsAPI.shows (s.stair.analytic dom.sub dom.isOpen hc.reg
      (fun _ => hc.thick) ht i) ?_ (fun _ hz => s.stair.bounds (hc.thick hz) ht i)
    have := ht.1
    positivity

  · refine .of_forall fun i => ?_
    obtain ⟨y,hy⟩ := h.task.origin
    refine (harmOn_const ((physical p _).cost (s.stair.shell y t i))).congr fun x hx => ?_
    filter_upwards [(tendsto_pt_cn x).eventually (dom.isOpen.eventually_mem hx)] with u hu
    exact s.stair.cost (hy _ ht).thick (hc.thick hu) ht i
  · intro x hx ε he
    have e : ∀ᶠ y in 𝓝 x, s.stair.shell (c.y y) t = s.stair.shell (c.y x) t := by
      obtain ⟨d,hd⟩ := exists_rat_gt (t / s.q.r.rate p)
      have le : t ≤ s.q.r.rate p * (d : ℝ) := by
        rw [mul_comm]
        exact ((div_lt_iff₀ h.task.plan.fit.choose_spec.rate_pos).mp hd).le
      have thick : ∀ᶠ y in 𝓝 x, Thick s.q.b.δ (c.y y) :=
        (continuous_pt.continuousAt.eventually
          (dom.isOpen.eventually_mem hx)).mono fun _ => hc.thick
      filter_upwards [thick, h.task.plan.atLoc.eventually_close dom.sub hc.reg hx
        s.q.b.pos thick d] with y hy hcl
      exact (s.stair.close (hc.thick hx) hy hcl ht le).symm
    refine ⟨_,e,.of_forall fun i y eq => ?_⟩
    rw [eq, (physical ..).dSq_self (s.stair.bounds (hc.thick hx) ht i).1,
      zero_div]
    exact he

end Trip
end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
