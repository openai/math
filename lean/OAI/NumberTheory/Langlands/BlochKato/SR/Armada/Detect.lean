module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Diffuse
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower

/-! # Detection by beams -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Armada

open Analysis.Langlands
open _root_.MeasureTheory Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι} {D : Deck} {L : Layer R D}
variable (A : Armada L) (s : Slot L) {X : A.Sample → ℝ}

include A
private lemma integrable (i) : Integrable (fun ω => s.f ((L.s i).label ω)) (L.s i).μ :=
  (A.proj i).integrable_comp_of_integrable s.f.integrable

private lemma guard_empty (h : ¬ Nonempty s.Place) : A.Guard s X := by
  have k := s.pane.detect (fun i ω => -s.f ((L.s i).label ω)) 1
    (.of_forall fun i => ⟨(integrable A s i).neg, .of_forall fun _ => by
      rw [abs_neg, abs_of_nonneg (s.paper.point _), one_mul]⟩)
    (fun p hp => (h ⟨p,hp⟩).elim)
  have e i := Age.int_mp (A.proj i) s.f.integrable.aestronglyMeasurable
  use 0
  rw [A.eventually_iff]
  refine .of_forall fun i => .of_forall fun _ => ?_
  have le : (∫ ω, s.f ((L.s i).label ω) ∂(L.s i).μ) ≤ 0 := by
    rw [← neg_nonneg]
    exact k.le_const (.of_forall fun j => by rw [integral_neg, e j, e i])
  have eq := le.antisymm (integral_nonneg fun _ => s.paper.point _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg
      (f := fun ω => s.f ((L.s i).label ω)) (fun _ => s.paper.point _) (integrable A s i)).mp eq]
    with ω hw hω using ((show 0 < s.f ((L.s i).label ω) from hω).ne' hw).elim

/-- Positivity in every beam implies the liminf collection bound.
There is no measurability restriction here: we applied the pane
detection principle after weak-* recovery. -/
theorem detect_one
    (hx : ∀ p : s.Place, ∃ x, (A.beam p).m.Read X x ∧ 0 ≤ x) :
    Lower A.U.f (A.relay.collect s.f X) 0 := by
  have g : A.Guard s X := by
    by_cases h : Nonempty s.Place
    · obtain ⟨p⟩ := h
      obtain ⟨_,r,_⟩ := hx p
      exact r.guard
    · exact guard_empty A s h
  obtain ⟨C,hc⟩ := A.fog_bdd g
  refine (s.pane.detect (fun i ω => A.fog s i X ω * s.f ((L.s i).label ω)) C ?_ ?_).bind ?_
  · filter_upwards [hc, A.fog_captures g] with i h hi
    refine ⟨hi.integrable (integrable A s i), h.mono fun ω hω => ?_⟩
    rw [abs_mul, abs_of_nonneg (s.paper.point _)]
    exact mul_le_mul_of_nonneg_right hω (s.paper.point _)
  · intro z hz
    let p : s.Place := ⟨z,hz⟩
    obtain ⟨x,r,hx⟩ := hx p
    have h : 0 ≤ A.readout p X := r.eq.trans_ge hx
    exact (Lower.of_tendsto ((A.tendsto_fog p g).mul (Slot.tendsto p s.tile.continuous))).weak
      (mul_nonneg h (s.paper.point _))
  · filter_upwards [A.fog_captures g] with i hi
    refine (Lower.of_tendsto (hi.tendsto (integrable A s i))).congr (.of_forall fun j => ?_)
    refine congrArg (A.bills i j).toLinearMap (a₂ := fun ω => s.f ((L.s i).label ω) * X ⟨⟨i,j⟩,ω⟩) ?_
    funext ω
    change A.mask s i X j ω * s.f ((L.s i).label ω) = s.f ((L.s i).label ω) * _
    rcases (s.paper.point ((L.s i).label ω)).eq_or_lt with h | h
    · rw [show s.f ((L.s i).label ω) = 0 from h.symm, mul_zero, zero_mul]
    · simp only [mask, LinearMap.coe_mk, AddHom.coe_mk,
        Set.indicator_of_mem (show ω ∈ s.patch i from h)]
      exact mul_comm ..

set_option backward.isDefEq.respectTransparency.types false in
theorem detect {c : ℝ} (hc : 0 < c)
    (hx : ∀ p : s.Place, ∃ x, (A.beam p).m.Read X x ∧ 0 ≤ x) :
    Lower A.U.f (A.relay.collect (c • s.f) X) 0 := by
  have h := (A.detect_one s hx).const_mul hc.le
  rw [mul_zero] at h
  exact h.congr (.of_forall fun k => ((A.relay.B k).pay_smul s.f c _).symm)

end OAI.NumberTheory.Langlands.BlochKato.SR.Armada
