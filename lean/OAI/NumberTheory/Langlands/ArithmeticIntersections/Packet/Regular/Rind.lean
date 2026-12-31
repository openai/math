module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits

/-!
# Test strips on a sufficiently thin strip

Use a big first cell and a tiny second cell; no Lie group
volume estimates or patch symmetry needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open TimeGroup _root_.MeasureTheory Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable (G) in
/-- Elementary lemma cutting off the rind of a cell.
Hypothesis to be discharged using `Cell.exists_trim`. -/
def Rind : Prop := ∀ (c : Cell G) (a : ℝ), a < c.area →
  ∃ d : Cell G, a < d.area ∧ closure d.set ⊆ c.set

private lemma area_mono {c d : Cell G} (h : closure d.set ⊆ c.set) :
    d.area ≤ c.area :=
  measureReal_mono (subset_closure.trans h) c.jordanSet.measure_lt_top.ne


variable [T2Space G]

private lemma small_cell {c d : Cell G} (h : closure d.set ⊆ c.set) :
    ∃ e : Cell G, ∀ x ∈ closure d.check.set, ∀ y ∈ closure e.set,
      y * x⁻¹ ∈ c.set := by
  obtain ⟨u,v,hu,_,one,sub,hits⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : TimeGroup G))) d.isCompact
    (c.isOpen.preimage (continuous_fst.mul continuous_snd))
    (by
      rintro ⟨x,y⟩ ⟨(rfl : x = 1), hy⟩
      simpa using h hy)
  obtain ⟨e,_,he⟩ := Cell.exists_mem (hu.mem_nhds (one rfl))
  refine ⟨e,fun x hx y hy => ?_⟩
  rw [Cell.closure_check] at hx
  exact hits (show (y,x⁻¹) ∈ _ from ⟨he hy,sub hx⟩)

lemma tests (rind : Rind G) :
    ∀ᶠ s : Strip G in thin 1, ∃ r t : Strip G,
      Test s.profile r t ∧ (1/8)*s.mass ≤ r.mass ∧ r.mass ≤ s.mass := by
  have near : {x : TimeGroup G | 1/2 < scale x} ∈ 𝓝 1 :=
    (isOpen_lt continuous_const continuous_scale).mem_nhds
      (show 1/2 < scale (1 : TimeGroup G) by norm_num)
  filter_upwards [(tendsto_cell_thin (1 : TimeGroup G)).eventually
    (Cell.eventually_closure_subset near)] with s hs
  obtain ⟨d,half,h⟩ := rind s.cell _ (half_lt_self s.cell.area_pos)
  obtain ⟨e,hits⟩ := small_cell h
  have pos : 0 < s.age/4 := by linarith [s.pos]
  refine ⟨⟨d.check,_,pos⟩,⟨e,_,pos⟩,?_,?_⟩
  · intro x hx y hy
    have m := hits x hx y hy
    have g : 1/2 < scale (y*x⁻¹) := hs (subset_closure m)
    refine ⟨s.age,?_,?_⟩
    · change s.age/4 + (s.age/4)/_ < _
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ (scale_pos _)]
      nlinarith [s.pos]
    · filter_upwards [s.cell.isOpen.mem_nhds m] with z hz
      rw [Strip.profile_apply,indicator_of_mem hz]
  · simp only [Strip.mass_eq,Cell.area_check]
    constructor
    · nlinarith [s.pos]
    · exact mul_le_mul (area_mono h) (by linarith [s.pos]) pos.le s.cell.area_pos.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
