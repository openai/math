module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureComparison
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone

/-! Conformal regularity bridge. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish

set_option autoImplicit false

section
open SmoothBranching SmoothBranching.Cone.Extensions
open Set _root_.Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

open SmoothBranching.Lor

variable {M N : Mfd 4} {g g' : Lor M} {h : Lor N} {U : Set M} {W : Set N} {f : M → N} {x : M}

-- Local agreement of the timelike cone given orientation on one vector.

private lemma chart_time (hx : x ∈ U) (ho : IsOpen U)
    (hg : g.GoodOn U) {v} (hv : g.time x v) :
    ∀ᶠ y in 𝓝 x, g.time y (jac (flat 4) M (M.chart x).symm (M.chart x y) *ᵥ v) := by
  have ht := (hg.cont x hx x (M.mem x)).continuousAt (ho.mem_nhds hx)
  simp only [ContinuousAt, inChart_chart_cone] at ht
  filter_upwards [ht.eventually_time_const hv, (M.chart x).open_source.mem_nhds (M.mem x)] with y hy ym
  change g.time ((M.chart x).symm (M.chart x y)) _ at hy
  rwa [(M.chart x).left_inv ym] at hy

private lemma oriented (hx : x ∈ U) (ho : IsOpen U) (hg : g.GoodOn U) (hg' : g'.GoodOn U)
    (hp : ∀ y ∈ U, ∃ c : ℝ, 0 < c ∧ g'.mat y = c ^ 2 • g.mat y)
    {v} (hv : g.time x v) (hv' : g'.time x v) :
    ∀ᶠ y in 𝓝 x, ∀ w, g.time y w ↔ g'.time y w := by
  filter_upwards [ho.mem_nhds hx, chart_time hx ho hg hv, chart_time hx ho hg' hv'] with y hy h h'
  obtain ⟨c, hc, eq⟩ := hp y hy
  have : g'.cone y = (g.cone y).scale (c ^ 2) :=
    (hg'.good _ hy).eq_of_time ((hg.good _ hy).scale (pow_pos hc 2)) eq h' h
  unfold Lor.time
  rw [this]
  exact fun _ => Iff.rfl

private lemma shrink [LimitAPI] (hg : g.Regular ∞ U) (hx : x ∈ U) :
    ∃ K ∈ 𝓝 x, K ⊆ U ∧ g.StronglyCausal K := by
  obtain ⟨K, hK, _, hs, _, τ, ht⟩ := LimitAPI.exists_compact_temporal hg.toGoodOn
    hg.isOpen.isLocallyClosed hx univ_mem
  rw [hg.isOpen.nhdsWithin_eq hx] at hK
  exact ⟨K, hK, hs, LimitAPI.stronglyCausal ht (hg.toGoodOn.mono hs)⟩

private lemma smoothOriented [PathCalc] [LimitAPI] [Future.ComparisonAPI]
    (hg : g.Regular ∞ U) (hh : h.Regular ∞ W) (hf : g'.LocalIso h 0 U W f)
    (hp : ∀ y ∈ U, ∃ c : ℝ, 0 < c ∧ g'.mat y = c ^ 2 • g.mat y)
    (hx : x ∈ U) {v} (hv : g.time x v) (hv' : g'.time x v) :
    CdAt M N ∞ f x := by
  have : Nonempty M.carrier := ⟨x⟩
  have o := oriented hx hg.isOpen hg.toGoodOn (hf.goodOn hh.toGoodOn) hp hv hv'
  obtain ⟨K, hK, hKU, sK⟩ := shrink hg hx
  obtain ⟨L, hL, hLW, sL⟩ := shrink hh (hf.mapsTo hx)
  obtain ⟨S, hs, hsO, hxS⟩ := mem_nhds_iff.mp
    (inter_mem o (inter_mem hK (hf.continuousAt hx hL)))
  obtain ⟨T, hxT, ht, e⟩ := (hf.mono hsO (fun _ hy => hKU (hs hy).2.1)
    (W' := L) (fun _ hy => (hs hy).2.2)).exists_isoEmb hxS
  have ot : ∀ y ∈ T, ∀ w, g.time y w ↔ g'.time y w := fun _ hy => (hs (ht hy)).1
  have tk : T ⊆ K := fun _ hy => (hs (ht hy)).2.1
  have im := e.mapsTo.image_subset
  have cm : ∀ a ∈ T, ∀ b ∈ T, g.Chron T a b ↔ h.Chron (f '' T) (f a) (f b) := by
    intro a ha b hb
    constructor
    · exact fun p => e.map_chron' (Subset.refl _) (mapsTo_image f _)
        (p.change fun y hy w => (ot y hy w).mp)
    · intro p
      have q := e.invFunOn.map_chron p
      have li := e.injOn.leftInvOn_invFunOn
      rw [li ha, li hb] at q
      exact q.change fun y hy w => (ot y hy w).mpr
  have m : Region.ChronMatch ⟨M, g, T⟩ ⟨N, h, f '' T⟩ f :=
    ⟨e.injOn.bijOn_image, .inl cm⟩
  exact (Future.ComparisonAPI.conformal m (hg.mono e.isOpen (tk.trans hKU)) (sK.mono tk)
    (hh.mono e.isOpen_image (im.trans hLW)) (sL.mono im)).cd.cdAt (e.isOpen.mem_nhds hxT)

public theorem bridge [PathCalc] [LimitAPI] [Future.ComparisonAPI] : BridgeAPI where
  smooth {M N g h U W f} hg hh m cd det hp := by
    refine ⟨hg.isOpen, ?_, m, det, hp⟩
    have e : (h.pullback M f).LocalIso h 0 U W f :=
      localIso_pullback hg.isOpen m (by simpa using cd) det
    intro x hx
    obtain ⟨c, hc, eq⟩ := hp x hx
    have ok := (e.goodOn hh.toGoodOn).good x hx
    obtain ⟨v, hv⟩ := ok.exists_time
    rcases ok.eq_or_reverse ((hg.good x hx).scale (pow_pos hc 2)) eq with r | r
    · have hv' := hv
      rw [r] at hv'
      exact (smoothOriented hg hh e hp hx hv' hv).cdWithinAt
    · have hv' := hv
      rw [r] at hv'
      exact (smoothOriented hg.reverse hh e hp hx hv' hv).cdWithinAt

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Distinguish.bridge

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish
