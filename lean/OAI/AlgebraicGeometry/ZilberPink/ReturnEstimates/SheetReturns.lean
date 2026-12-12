module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnBound
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sheet
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.AnalyticLifts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.MarkedPaths

/-!
# Passenger supply over a root sheet

At any reachable subdisk.
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems ReturnBounds Period Groups Set Metric

namespace Quote

variable {q H ρ d h δ : ℝ}

lemma coarse {C} (bill : Quote q H ρ d h δ)
    (hr : 0 < ρ) (money : q * H ≤ C) (seats : q^2 ≤ ρ * C) :
    coarsePrice C d h δ := by
  refine ⟨(le_add_of_nonneg_left zero_le_one).trans (bill.1.trans money),?_⟩
  apply le_of_mul_le_mul_right _ hr
  rw [one_mul,mul_assoc,mul_comm C]
  exact bill.2.trans (mul_le_mul_of_nonneg_left seats
    (pos_of_mul_pos_left (hr.trans_le bill.2) (sq_nonneg _)).le)

lemma fine {k η} (bill : Quote q H ρ d h δ)
    (hq : 0 < q) (hk : 0 ≤ k) (saving : q^3 * H ≤ ρ * k^(1-η)) :
    finePrice k η d h δ := by
  refine bill.1.trans (le_of_mul_le_mul_left ?_ (sq_pos_of_pos hq))
  rw [← mul_assoc,← pow_succ,← mul_assoc,mul_comm (q^2) (d*δ)]
  exact saving.trans (mul_le_mul_of_nonneg_right bill.2 (by positivity))

end Quote

variable {ι : Type} [Fintype ι] {i : FI} {X : AffineSystem i} {D : RootModel ι X}

namespace Ticket
variable {π : i → ι} {j : X.patch} {r : Root ι} {x : ι → ℂ} {q : ℝ}
variable (ticket : Ticket D π j r x q) (good : X.Good)
include ticket good

private lemma tag {c : r.σ → ℂ} {s} (hs : 0 < s) {g}
    (an : AnalyticOnNhd ℂ g (ball c s))
    (maps : MapsTo g (ball c s) (area X π j r x)) :
    ∃ P : Port D.Y r.σ, P.disk = ball c s ∧
      EqOn (D.place ∘ P.mark) g P.disk ∧ MapsTo P.mark P.disk (D.region π j r x) := by
  have hc : c ∈ ball c s := mem_ball_self hs
  obtain ⟨m,hit,e⟩ := ticket.aligned.surj (maps hc)
  obtain ⟨y,eq,a⟩ := ticket.faced.face.lift_analytic isOpen_ball
    (convex_ball ..).isPreconnected an (fun _ ht => area_mem (maps ht))
    hc (Sol.equivAlgHom (D.Y.loc m)) e
  let d : ReturnBounds.Disk D.Y r.σ := ⟨c,s,hs,Sol.equivAlgHom.symm ∘ y,a⟩
  obtain ⟨P,f,on⟩ := d.tag m (ticket.faced.inj (e.trans (eq c hc).symm))
  have disk : P.disk = ball c s := congrArg ReturnBounds.Disk.ball f
  have place : EqOn (D.place ∘ P.mark) g P.disk := by
    rw [disk]
    intro t ht
    change display D.Y D.cc (P.surface.pt t) = g t
    rw [f]; exact eq t ht
  refine ⟨P,disk,place,?_⟩
  rw [mapsTo_iff_subset_preimage,← image_subset_iff]
  refine RootModel.together ticket.aligned.coords good
    ((convex_ball ..).isPreconnected.image _ P.continuous) ?_ ⟨_,P.nonempty,on⟩ hit
  rintro _ ⟨t,ht,rfl⟩
  rw [← Function.comp_apply (f := D.place), place ht]
  exact maps (disk ▸ ht)

variable {d H ρ : ℝ} {c : r.σ → ℂ} {s : ℝ}

lemma passengers {z g} (sheet : r.Sheet z d g)
    (maps : MapsTo g (r.globe z d) (area X π j r x))
    (hs : 0 < s) (sub : ball c s ⊆ r.globe z d)
    (hr : 0 < ρ) (reach : Reaches (ball c s) H ρ) :
    Supply D.Y D.cc (D.region π j r x ∩ D.place ⁻¹' (g '' ball c s)) (Quote q H ρ) := by
  obtain ⟨P,disk,eq,lands⟩ := ticket.tag good hs (sheet.analytic.mono sub)
    (maps.mono_left sub)
  refine ticket.supply (P := P) ?_ hr (disk ▸ reach)
    (fun t ht => ⟨lands ht,t,disk ▸ ht,(eq ht).symm⟩)
  intro t ht
  change r.param ((D.place ∘ P.mark) t) = t
  rw [eq ht]
  exact sheet.right (sub (disk ▸ ht))

lemma coarse {z g} (sheet : r.Sheet z d g)
    (maps : MapsTo g (r.globe z d) (area X π j r x))
    (hs : 0 < s) (sub : ball c s ⊆ r.globe z d)
    (hr : 0 < ρ) (reach : Reaches (ball c s) H ρ)
    {C} (money : q * H ≤ C) (seats : q^2 ≤ ρ * C) (depth : d ≤ C) :
    D.Coarse π j r x C := by
  refine (ticket.passengers good sheet maps hs sub hr reach).mono
    (inter_subset_inter_right _ ?_) (fun _ _ _ bill => bill.coarse hr money seats)
  rintro _ ⟨t,ht,e⟩
  rw [mem_ofPred,← e]
  exact (sheet.norm (sub ht)).trans (Real.exp_le_exp.mpr depth)

end Ticket
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
