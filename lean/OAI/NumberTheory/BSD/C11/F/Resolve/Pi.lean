module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.C11.D.Joint.Repeat
public import OAI.NumberTheory.BSD.Prob.Label.Pi
import OAI.NumberTheory.BSD.Prob.Label.Stage

/-!
# Resolution of a finite direct sum
-/

public section
namespace OAI.NumberTheory.BSD.Degree
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MeasureTheory

variable {G : Stage} [G.Full] {ι : Type} [Fintype ι] {X : ι → G.Obj}
  {D : Degree (G.pi X).Cut} {E : (i : ι) → Degree (X i).Cut}
  {α : Type*} [MeasurableSpace α] {x : (i : ι) → Label (X i).Cut α} {g : α → ℝ}

lemma Resolved.pi_iso {V : G.Obj} {e : V ≅ₒ G.pi X}
    {D' : Degree V.Cut} {v : Label V.Cut α}
    (h : D'.PiSplit E e)
    (he : v.Intertwines e.hom (Label.pi x))
    (hx : ∀ i, (E i).Resolved (x i) g) :
    D'.Resolved v g := by
  have hm := (he.mass_le_mono e.injective).antisymm (he.mass_le_epi e.surjective)
  have hev s : v.ev s = e.symm.hom.map ((Label.pi x).ev s) := by
    rw [he.iso_symm.map_ev, Hom.range_eq_top.mpr e.symm.surjective, top_inf_eq]
  exact {
    integrable := by
      rw [hm, Label.mass_pi]
      exact integrable_finsetSum_measure.mpr fun i _ => (hx i).integrable
    reg s := by
      rw [hev, Label.ev_pi]
      exact h.reg.mpr (fun i => (hx i).reg s)
    d {s} hs := by
      rw [hev, Label.ev_pi, hm, Label.mass_pi, ← Measure.restrictₗ_apply,
            map_sum, integral_finsetSum_measure]
      · simpa only [Measure.restrictₗ_apply, fun i => (hx i).d hs]
          using h.d (fun i => (hx i).reg s)
      · exact fun i _ => (hx i).integrable.restrict
    call t := by
      rw [hm, Label.mass_pi, integral_finsetSum_measure, h.call]
      · exact Finset.sum_congr rfl fun i _ => (hx i).call t
      · exact fun i _ => ((hx i).integrable.sub (integrable_const t)).sup (integrable_const 0)
  }

lemma Resolved.pi (h : D.PiSplit E (.refl _)) (hx : ∀ i, (E i).Resolved (x i) g) :
    D.Resolved (Label.pi x) g :=
  Resolved.pi_iso h (Label.intertwines_id _) hx

end OAI.NumberTheory.BSD.Degree
