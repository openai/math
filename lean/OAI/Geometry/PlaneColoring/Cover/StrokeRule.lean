module

public import OAI.Geometry.PlaneColoring.Cover.LiveInterfaceGraph
public import OAI.Geometry.PlaneColoring.Cover.OpenPatchRecoloring
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.GeometricTopology.Continuum.BoundaryBumping
import Mathlib.Topology.Separation.Connected

/-!
# Stroke Rule and hardness

The Stroke Rule and hardness at regular arc points use the same perturbation.
In a thin open neighborhood U of a compact part of color a, reassign the
interior of color b to a (assuming no conflict, i.e. no stroke through the
patch). This forces local common-color loci onto U's frontier, while certain
events persist by goodness. We choose the frontier to spoil that persistence.
-/

open OAI.GeometricTopology.Continuum

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open LocalGeometry

variable (H : Cover) {x y : ℂ} {a b c : Color} {K L U : Set ℂ} {p : Palette} {s t : ℝ}

open Bornology

private structure Safe (H : Cover) (a b : Color) (A : Set ℂ) : Prop where
  op : IsOpen A
  bd : IsBounded A
  small : ∀ y ∈ A, ∀ z ∈ A, dist y z < 1
  free : ∀ y ∈ A, y ∈ interior (H b) → ∀ z ∈ interior (H a), dist y z ≠ 1

private lemma choose_safe
    (hf : ∀ᶠ y in 𝓝 x, y ∈ interior (H b) → ∀ z ∈ interior (H a), dist y z ≠ 1)
    (hU : U ∈ 𝓝 x) :
    ∃ A B, Safe H a b A ∧ IsCompact B ∧ B ∈ 𝓝 x ∧ B ⊆ A ∧ B ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hf hU)
    (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1/2)))
  obtain ⟨B, hB, hx, hBA⟩ := exists_compact_subset Metric.isOpen_ball
    (Metric.mem_ball_self (x := x) hr)
  refine ⟨_, B, ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, fun y hy => (hsub hy).1.1⟩, hB,
    mem_interior_iff_mem_nhds.mp hx, hBA, fun _ hy => (hsub (hBA hy)).1.2⟩
  intro y hy z hz
  exact half_disk (hsub hy).2 (hsub hz).2

private lemma force_frontier {A B : Set ℂ}
    (h : Safe H a b A) (hBA : B ⊆ A) (ha : a ∈ p) (hb : b ∈ p.erase a)
    {R : Cover → Prop} (he : ∀ᶠ G in 𝓝 H, AgreeOff (closure A) G H → R G) :
    ∃ V, IsOpen V ∧ B ∩ H a ⊆ V ∧
      ∀ U, IsOpen U → B ∩ H a ⊆ U → closure U ⊆ V →
      ∃ G, R G ∧ B ∩ G.locus p ⊆ frontier U ∩ H.locus (p.erase a) := by
  obtain ⟨W, oW, hW, init, persist⟩ := H.paint_tube he
  refine ⟨A ∩ W a, h.op.inter (oW a), inter_subset_inter hBA (hW a), ?_⟩
  intro U oU hU hUV
  let P := U ∩ interior (H b)
  have hP : P ⊆ A ∩ W a := fun _ hy => hUV (subset_closure hy.1)
  obtain ⟨G, r, g⟩ := init.repaint a P (oU.inter isOpen_interior) hP
    (fun y hy z hz => (h.small y (hP hy).1 z (hP hz).1).ne)
    (fun y hy => h.free y (hP hy).1 hy.2)
  refine ⟨G, persist G g, ?_⟩
  obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
  have hgone : G b ⊆ Uᶜ := r.erase hne oU subset_rfl
  rintro y ⟨hy, hyl⟩
  have hyout := hgone (G.mem_M.mp (hyl hb'))
  rw [oU.frontier_eq]
  refine ⟨⟨?_, hyout⟩, ?_⟩
  · by_contra hn
    have hoff : y ∉ closure P := fun h => hn (closure_mono inter_subset_left h)
    exact hyout (hU ⟨hy, (r.agree y hoff a).mp (G.mem_M.mp (hyl ha))⟩)
  · intro c hc
    obtain ⟨hne, hc⟩ := Finset.mem_erase.mp hc
    exact H.mem_M.mpr (r.shrink hne (G.mem_M.mp (hyl hc)))

section
variable [H.Good]

lemma stroke
    (ha : a ∈ H.M x) (hb : b ∈ (H.M x).erase a)
    (hd : ∃ U ∈ 𝓝 x, Dust (U ∩ H.locus ((H.M x).erase a))) :
    ∃ᶠ y in 𝓝 x, y ∈ interior (H b) ∧ ∃ z ∈ interior (H a), dist y z = 1 := by
  by_contra hn
  rw [not_frequently] at hn
  have hf : ∀ᶠ y in 𝓝 x, y ∈ interior (H b) → ∀ z ∈ interior (H a), dist y z ≠ 1 :=
    hn.mono fun _ h hy z hz hd => h ⟨hy, z, hz, hd⟩
  obtain ⟨T, hT, hd⟩ := hd
  obtain ⟨A, B, h, hB, hBx, hBA, hBT⟩ := H.choose_safe hf hT
  obtain ⟨V, oV, hV, hforce⟩ := H.force_frontier h hBA ha hb
    (Good.persistence_multi H hBx h.bd.closure)
  have hd' : Dust (B ∩ H.locus ((H.M x).erase a)) := hd.mono (inter_subset_inter_left _ hBT)
  obtain ⟨U, oU, hU, hUV, hfront⟩ := hd'.exists_open_frontier
    (hB.inter_right (H.isClosed_locus _)) (hB.isClosed.inter (H.closed a)) oV hV
  obtain ⟨G, ⟨y, hy, hcolors⟩, hsub⟩ := hforce U oU hU hUV
  have hyl : y ∈ G.locus (H.M x) := fun c hc => G.mem_M.mpr (hcolors c (H.mem_M.mp hc))
  obtain ⟨hyf, hyo⟩ := hsub ⟨hy, hyl⟩
  exact disjoint_left.mp hfront hyf ⟨hy, hyo⟩

lemma hard_of_not_live (h : ¬ H.Live x (H.M x)) : H.Hard x := by
  have hfail : ¬ ∀ y, dist x y = 1 → ¬ H.M y ⊆ H.M x :=
    fun hp => h ⟨Finset.Subset.rfl, hp⟩
  push Not at hfail
  obtain ⟨y, hd, hy⟩ := hfail
  intro a ha
  by_contra hn
  have hy' : H.M y ⊆ (H.M x).erase a := by
    intro b hb
    rw [Finset.mem_erase]
    exact ⟨by rintro rfl; exact hn ⟨y, hd, hb⟩, hy hb⟩
  obtain ⟨b, hb⟩ := H.M_nonempty y
  have hs := H.stroke ha (hy' hb) (H.dust_of_not_live (fun hl => hl.2 y hd hy'))
  obtain ⟨_, ⟨_, z, hz, he⟩, hf⟩ := (hs.and_eventually (H.eventually_no_contact hn)).exists
  exact hf z (interior_subset hz) he

end

/-! ## Hardness on arcs -/

/-- Thin neighborhood whose boundary cuts every circle of a given radius finitely.
Take a finite union of balls of smaller radius. -/
private lemma thin_open {V : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hK : IsCompact K) (oV : IsOpen V) (hV : K ⊆ V) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ V ∧
      ∀ z, (frontier U ∩ Metric.sphere z r).Finite := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, isOpen_empty, subset_rfl, by simp, by simp⟩
  · rintro _ _ h ⟨U, oU, hU, hU'⟩
    exact ⟨U, oU, h.trans hU, hU'⟩
  · rintro _ _ ⟨U, oU, hU, hUV, hf⟩ ⟨W, oW, hW, hWV, hg⟩
    refine ⟨U ∪ W, oU.union oW, union_subset_union hU hW,
      by rw [closure_union]; exact union_subset hUV hWV, fun z => ?_⟩
    refine ((hf z).union (hg z)).subset ?_
    rintro y ⟨hy, hs⟩
    exact (frontier_union_subset U W hy).imp (fun h => ⟨h.1, hs⟩) (fun h => ⟨h.2, hs⟩)
  · intro y hy
    obtain ⟨e, he, heV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oV.mem_nhds (hV hy))
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hr he)
    obtain ⟨hdr, hde⟩ := lt_min_iff.mp hd'
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hd), Metric.ball y d,
      Metric.isOpen_ball, subset_rfl, ?_, fun z => ?_⟩
    · rw [closure_ball y hd.ne']
      exact (Metric.closedBall_subset_closedBall hde.le).trans heV
    · rw [frontier_ball y hd.ne']
      by_cases h : y = z
      · subst z
        refine finite_empty.subset ?_
        rintro w ⟨(hw : dist w y = d), hw'⟩
        exact (hdr.ne (hw.symm.trans hw')).elim
      · exact sphere_inter_finite h d r

variable [H.Good]

private lemma arc_contact {n : ℕ} (hn : 0 < n)
    (ha : a ∈ p) (hb : b ∈ p.erase a)
    (hp : ∀ᶠ s in 𝓝 t, p ⊆ H.M (x + (n : ℝ) • ray s)) :
    ∃ y, dist (x + (n : ℝ) • ray t) y = 1 ∧ a ∈ H.M y := by
  by_contra hf
  let r : ℝ := n
  have hr : 0 < r := by unfold r; exact_mod_cast hn
  have hsafe : ∀ᶠ y in 𝓝 (x + r • ray t), y ∈ interior (H b) →
      ∀ z ∈ interior (H a), dist y z ≠ 1 :=
    (H.eventually_no_contact hf).mono fun _ h _ z hz => h z (interior_subset hz)
  obtain ⟨A, B, h, hB, hBx, hBA, -⟩ := H.choose_safe hsafe univ_mem
  obtain ⟨V, oV, hV, hforce⟩ := H.force_frontier h hBA ha hb
    (Good.persistence_arc H n (x := x) (t := t) hBx p
      (hp.mono fun _ hs c hc => H.mem_M.mp (hs hc)) h.bd.closure)
  obtain ⟨U, oU, hU, hUV, hfin⟩ := thin_open hr (hB.inter_right (H.closed a)) oV hV
  obtain ⟨G, ⟨z, hz⟩, hsub⟩ := hforce U oU hU hUV
  have he : ∀ᶠ s in 𝓝 t, z + r • ray s ∈ frontier U ∩ Metric.sphere z r := by
    filter_upwards [hz] with s hs
    have hyl : z + r • ray s ∈ G.locus p := fun c hc => G.mem_M.mpr (hs.2 c hc)
    refine ⟨(hsub ⟨hs.1, hyl⟩).1, ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_ray, mul_one, Real.norm_of_nonneg hr.le]
  obtain ⟨_, -, hc, hnt, hK, -⟩ := arc_continuum hr.ne' he
  exact hc.infinite_of_nontrivial hnt ((hfin z).subset hK)

lemma hard_of_arc_constant {n : ℕ} (hn : 0 < n) (hc : 2 ≤ p.card)
    (hp : ∀ᶠ s in 𝓝 t, H.M (x + (n : ℝ) • ray s) = p) :
    H.Hard (x + (n : ℝ) • ray t) := by
  intro a ha
  rw [hp.self_of_nhds] at ha
  have hcard : 0 < (p.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
  exact H.arc_contact hn ha hb (hp.mono fun _ hs => le_of_eq hs.symm)

lemma Reading.hard {H : Cover} [H.Good] (h : H.Reading x t p) (hp : 2 ≤ p.card) :
    H.Hard (x + ray t) := by
  unfold Reading at h
  simpa only [Nat.cast_one, one_smul] using
    (H.hard_of_arc_constant (x := x) (t := t) (n := 1) Nat.zero_lt_one hp
      (by simpa only [Nat.cast_one, one_smul]))

end OAI.Geometry.PlaneColoring.Cover
