module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Denominator
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Pi
public import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Service
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Launch.Power
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Mask
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Sheet C11EC

variable {C : Sheet}

private def ring {V : C.Ob} {c : Chart V.columnShell ℝ} (hc : c.Law) : Subring V.End where
  carrier := {a | c.Integral V.oneCol V.oneCol a.arr}
  zero_mem' := hc.integral_zero trivial trivial
  add_mem' ha hb := Chart.Integral.add ha hc hb
  neg_mem' ha := Chart.Integral.neg ha hc
  one_mem' := hc.integral_id trivial
  mul_mem' ha hb := Chart.Integral.comp ha hc hb

namespace Ticket
variable [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]
  {β : Beta} {G : Guard C} {D : Desk C} (hD : D.Valid β G)

private def slots {n} (s : Grid.Slots (Fin n)) :
    Slots D.g D.grid.power.act n where
  μ := D.grid.letter.dummy D.spare s
  loc := D.sel.loc
  slot w := s.tag (w.2 D.spare)
  commutes := D.grid.letter.commutes_dummy s hD.spare
  actor _ := rfl
  projector i := by
    rw [Grid.dummy_diag, Grid.mask_apply]
    change D.grid.letter.B _ = _
    refine congrArg _ (funext fun w => ?_)
    by_cases h : s.tag (w.2 D.spare) = i <;> simp [h]

public structure Projected (p : Ticket D) (m : ℕ) (P : PiData D.W) : Prop where
  valid : P.Valid D.r.words
  bound (a) (w : BVec) : IsCoprime (w 0) (w 1) →
    ∀ {L d}, IsTwist L d → 0 < d →
    ∀ S (R : p.c.ι → Finset Γ), (∀ k, R k ⊆ S) →
    ∀ t : p.c.ι → ℝ, (∀ k, t k ≤ (R k).card - (d : ℝ)) →
    ∑ k, siteLoss D.W S (P.point.sec a w L d S) (R k) (p.c.lo k) (p.c.hi k)
    ≤ (∑ k, ((p.d (liftW w)).interval (p.c.lo k) (p.c.hi k)).H (t k)) + 2 / (m : ℝ)^2

variable {p : Ticket D}
include hD

private theorem stable_slots (hr : p.Ready) {n} (s : Grid.Slots (Fin n)) (i j) :
    p.Stable ((slots hD s).μ.e i j) := by
  change p.Stable ((D.grid.letter.dummy _ _).e _ _)
  rw [Grid.dummy_e]
  intro a
  exact ⟨(stabilizer (p.c.lo a)).mul_mem (hr.move _ a).1 (hr.touch _ a).1,
         (stabilizer (p.c.hi a)).mul_mem (hr.move _ a).2 (hr.touch _ a).2⟩

public theorem project [C.Ab] [Projection.Service]
    (h : p.Valid) (hr : p.Ready) (n : ℕ) :
    ∃ m > n, ∃ P, p.Projected m P := by
  obtain ⟨m,mn,b,cols,iso⟩ := h.cols n
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le n) mn
  have : NeZero (m^4) := ⟨(pow_pos hm 4).ne'⟩
  obtain ⟨s⟩ := Grid.nonempty_slots (Fin (m^4))
  obtain ⟨y,gauge,spec⟩ := Projection.Service.make D.g D.grid.power.act p.atlas b iso
    m hm (slots hD s)
  refine ⟨m,mn, ⟨_, D.grid.power, y, gauge⟩,
    ⟨hD.grid.power, hD.integral.power, ?_⟩, ?_⟩
  · intro x t
    have law := hD.raw.law.law_letter x
    have hi := hD.integral.letter x
    have sel := hi.select D.sel
    have mu (i j) : (slots hD s).μ.e i j ∈ ring law := by
      change (D.grid.letter.dummy _ _).e _ _ ∈ _
      rw [Grid.dummy_e]
      exact (ring law).mul_mem (hi.σ _) (hi.B _)
    exact Chart.Integral.isom (spec.mem (ring law) sel.B sel.σ mu t).1 law
      (Ob.Hom.iso_coe_unit _) le_rfl
  intro a w hw L d hL hd S R hR t ht
  have bound := spec.bound a w hw _ (cols w) hL hd _ h.d
    (fun i j k => (stable_slots hD hr s i j k).1)
    (fun i j k => (stable_slots hD hr s i j k).2) S R hR t ht
  rw [hD.raw.rk, mul_one] at bound
  exact bound

end Ticket
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
