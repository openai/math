module

public import OAI.Geometry.PlaneColoring.StationaryLaw
public import OAI.Geometry.PlaneColoring.Cover.Crown
public import OAI.Geometry.PlaneColoring.PolarInnerProduct

/-!
# Palette tests

Existence and frequent occurrence of angular conditions are easy to test for
Borel conditions open in the angle: it suffices to use rational angles.
This covers, directly or via complements, the various inclusion/exclusion
conditions of the "Recurrence of finite patterns" argument.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Marker

variable {X : Type*} [MeasurableSpace X] {P : X → ℝ → Prop} {t : X → ℝ}

private lemma open_ex (h : ∀ i, IsOpen {s | P i s}) (m : ∀ s, Measurable fun i => P i s) :
    Measurable (fun i => ∃ s, P i s) := by
  have iff (i) : (∃ s, P i s) ↔ ∃ s : ℚ, P i s :=
    ⟨fun ex => Rat.denseRange_cast.exists_mem_open (h i) ex, fun ⟨_,hs⟩ => ⟨_,hs⟩⟩
  simp_rw [iff]
  apply Measurable.exists
  exact fun _ => m _

private lemma open_freq (h : ∀ i, IsOpen {s | P i s}) (m : ∀ s, Measurable fun i => P i s)
    (ht : Measurable t) : Measurable (fun i => ∃ᶠ s in 𝓝 (t i), P i s) := by
  simp_rw [Metric.nhds_basis_ball_inv_nat_succ.frequently_iff, true_implies]
  apply Measurable.forall
  intro n
  exact open_ex (fun i => Metric.isOpen_ball.inter (h i)) fun s =>
    ((measurable_const.dist ht).lt measurable_const).and (m s)

lemma dict_live (H : Cover) (x) (p) :
    H.Live x p ↔ p ⊆ H.M x ∧ ¬ ∃ s, H.M (x + ray s) ⊆ p := by
  refine ⟨fun h => ⟨h.1,fun ⟨s,hs⟩ => h.2 _ (by simp [dist_eq_norm]) hs⟩, ?_⟩
  rintro ⟨h,u⟩
  refine ⟨h,fun y hy => ?_⟩
  obtain ⟨s,rfl⟩ := exists_add_ray_eq hy
  exact fun e => u ⟨_,e⟩

private lemma closed_present (H : Cover) (x) (p) :
    IsClosed {s | p ⊆ H.M (x + ray s)} := by
  simp_rw [Finset.subset_iff, mem_M, ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    (H.closed a).preimage (continuous_const.add continuous_ray)

private lemma open_absent (H : Cover) (x) (p) :
    IsOpen {s | H.M (x + ray s) ⊆ p} := by
  have iff (z) : H.M z ⊆ p ↔ ∀ a ∉ p, z ∉ H a := by
    simp [Finset.subset_iff, mem_M, not_imp_not]
  simp_rw [iff, ofPred_forall]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun _ =>
    (H.closed a).isOpen_compl.preimage (continuous_const.add continuous_ray)

private lemma open_read (H : Cover) (x) (p) :
    IsOpen {s | H.Reading x s p} :=
  isOpen_iff_mem_nhds.mpr fun _ h => eventually_eventually_nhds.mpr h

variable {H : X → Cover} {x : X → ℂ} (h : Measurable H) (hx : Measurable x)
include h hx

lemma test_M : Measurable fun i => (H i).M (x i) := by
  refine measurable_to_countable' fun p => ?_
  change MeasurableSet {i | (H i).M (x i) = p}
  simp_rw [measurableSet_setOfPred, Finset.ext_iff, mem_M]
  apply Measurable.forall
  intro a
  exact (measurableSet_setOfPred.mp ((h.prodMk hx) (isClosed_mem a).measurableSet)).iff
    measurable_const

lemma via_M (F : Palette → Prop) : Measurable fun i => F ((H i).M (x i)) :=
  (measurable_of_countable F).comp (test_M h hx)

lemma cover_test (ht : Measurable t) (p : Palette) :
    Measurable fun i => ∀ᶠ s in 𝓝 (t i), p ⊆ (H i).M (x i + ray s) := by
  have m := open_freq (P := fun i s => ¬p ⊆ (H i).M (x i + ray s))
    (fun i => (closed_present _ _ _).isOpen_compl)
    (fun _ => via_M h (hx.add measurable_const) (fun q => ¬p ⊆ q)) ht
  simpa only [not_frequently, not_not] using m.not

lemma live_test (p : Palette) : Measurable fun i => (H i).Live (x i) p := by
  simp_rw [dict_live]
  exact (via_M h hx (p ⊆ ·)).and (open_ex (fun _ => open_absent _ _ _)
    (fun _ => via_M h (hx.add measurable_const) (· ⊆ p))).not

private lemma read_test (t : ℝ) (p : Palette) : Measurable fun i => (H i).Reading (x i) t p := by
  have iff (H : Cover) (x) : H.Reading x t p ↔
      (∀ᶠ s in 𝓝 t, p ⊆ H.M (x + ray s)) ∧ H.M (x + ray t) ⊆ p := by
    unfold Reading
    refine ⟨fun h => ⟨h.mono (fun _ e => e.ge), h.self_of_nhds.le⟩, ?_⟩
    rintro ⟨pos,neg⟩
    filter_upwards [pos, (open_absent H x p).mem_nhds neg] with _ a b
    exact Finset.Subset.antisymm b a
  simp_rw [iff]
  exact (cover_test h hx measurable_const p).and
    (via_M h (hx.add measurable_const) (· ⊆ p))

lemma freq_test (ht : Measurable t) (p : Palette) :
    Measurable fun i => ∃ᶠ s in 𝓝 (t i), (H i).Reading (x i) s p :=
  open_freq (fun _ => open_read _ _ p) (fun _ => read_test h hx _ p) ht

lemma blocker_test (p : Palette) : Measurable fun i => (H i).Blocker (x i) p :=
  (open_ex (fun _ => open_read _ _ p) (fun _ => read_test h hx _ p)).and measurable_const

lemma crown_test : Measurable fun i => (H i).Crown (x i) := by
  unfold Crown D
  refine .or (.and (via_M h hx (·.card = 4)) ?_) (via_M h hx (·.card = 5))
  apply Measurable.exists
  intro p
  apply Measurable.exists
  intro q
  exact .and measurable_const (.and (blocker_test h hx p) (blocker_test h hx q))

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Marker
