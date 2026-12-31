module

public import OAI.NumberTheory.Langlands.BLine.Box.Minorant
public import OAI.NumberTheory.Langlands.BLine.Fronds
import OAI.NumberTheory.Langlands.BLine.Limits
import OAI.NumberTheory.Langlands.BLine.DiskSup
import OAI.NumberTheory.Langlands.BLine.PSH

/-! # Passing approximate tests to the limit -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BLine

open Filter Topology Set
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]

structure ApproxTestOn (U : Set (BLine K)) (f : K → ℝ) (ε : ℝ) : Prop where
  bounded ⦃b : Box K⦄ : b.set ⊆ U → HasBound (fun y : b.Sample => f y)
  test ⦃b : Box K⦄ : b.set ⊆ U → ∀ T : b.Test,
    f T.center ≤ T.source (fun y => f y) + ε

variable {U : Set (BLine K)} {f : K → ℝ} {ε : ℝ}

theorem ApproxTestOn.minorant (hf : ApproxTestOn U f ε) {b : Box K} (hb : b.set ⊆ U)
    {z} (hz : pt z ∈ b.set) {c} (hc : c + ε < f z) :
    ∃ g, WPSHOn b.set g ∧ (∀ y, pt y ∈ b.set → g y ≤ f y) ∧ c < g z := by
  obtain ⟨g,hg,h,hz'⟩ := Box.minorant (hf.bounded hb) ⟨z,hz⟩ c (fun T ht => by
    have a := hf.test hb T
    rw [ht] at a
    exact lt_of_add_lt_add_right (hc.trans_le a))
  exact ⟨g,hg,fun y hy => h ⟨y,hy⟩,hz'⟩

theorem ApproxTestOn.disk (hf : ApproxTestOn U f ε) {d : Disk K} (hd : d.closed ⊆ U)
    {M} (h : ∀ᶠ y in d.fronds, f y ≤ M) {z} (hz : z ∈ Metric.closedBall d.c d.r) :
    f z ≤ M + ε := by
  by_contra! hn
  obtain ⟨g,hg,hg',hz'⟩ := hf.minorant (b := d.box) (d.box_set ▸ hd)
    (by rw [d.box_set]; exact hz) hn
  rw [d.box_set] at hg hg'
  have hm : ∀ᶠ y in d.fronds, dist y d.c = d.r :=
    d.eventually_fronds.mpr ⟨{d.c}, fun _ hy h => le_antisymm hy (h _ (by simp))⟩
  obtain ⟨a,-,ha⟩ := d.exists_branch (hm.and h)
  have ha' := (ha a (Metric.mem_ball_self d.pos)).1
  apply hz'.not_ge
  apply (hg.isLUB_closed.1 ⟨z,hz,rfl⟩).trans
  apply ((hg.mono ?_).isLUB_residue (d := d) ha').2
  · rintro _ ⟨y,hy,rfl⟩
    exact (hg' y (ha y hy).1.le).trans (ha y hy).2
  · exact fun _ hx => le_of_eq hx

structure ApproxSeq {J : Type*} (F : Filter J) (U : Set (BLine K))
    (f : K → ℝ) (ε : ℝ) (g : J → K → ℝ) : Prop where
  approx : ∀ᶠ j in F, ApproxTestOn U (g j) ε
  tends (z) : pt z ∈ U → Tendsto (fun j => g j z) F (𝓝 (f z))
  bounded : ∃ M : ℝ, ∀ᶠ j in F, ∀ z, pt z ∈ U → |g j z| ≤ M
  equi (z) : pt z ∈ U → ∀ c > f z, ∀ᶠ d in buds z, ∀ᶠ j in F, ∀ᶠ y in d.fronds, g j y ≤ c

variable {J : Type*} {F : Filter J} {g : J → K → ℝ}

theorem ApproxSeq.equi_nhds (hs : ApproxSeq F U f ε g) (ho : IsOpen U) {z} (hz : pt z ∈ U)
    {c} (hc : f z < c) :
    ∀ᶠ a in F ×ˢ 𝓝 z, g a.1 a.2 ≤ c + ε := by
  obtain ⟨d,⟨rfl,hd⟩,h⟩ := (((buds_center z).and (buds_closed (ho.mem_nhds hz))).and
    (hs.equi z hz c hc)).exists
  exact mem_prod_iff.mpr ⟨_, hs.approx.and h, _, Metric.closedBall_mem_nhds _ d.pos,
    fun _ ha => ha.1.1.disk hd ha.1.2 ha.2⟩

variable [F.NeBot]

theorem wpshOn_of_approxTest (ho : IsOpen U) (h : ∀ ε > 0, ∃ g, ApproxSeq F U f ε g) :
    WPSHOn U f := by
  refine BoundPSH.wpshOn ⟨?_,?_,?_⟩ ho
  · obtain ⟨g,s⟩ := h 1 zero_lt_one
    obtain ⟨M,hM⟩ := s.bounded
    intro x hx
    refine ⟨M,?_⟩
    filter_upwards [tendsto_pt_cn x (ho.mem_nhds hx)] with z hz
    exact le_of_tendsto (s.tends z hz).abs (hM.mono fun _ hi => hi z hz)
  · intro z hz c hc
    obtain ⟨b,hb,hb'⟩ := exists_between hc
    obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr hb')
    obtain ⟨g,s⟩ := h ε hε
    obtain ⟨t,ht,v,hv,k⟩ := mem_prod_iff.mp (s.equi_nhds ho hz hb)
    filter_upwards [continuous_pt.continuousAt (ho.mem_nhds hz),hv] with y hy hy'
    exact lt_of_le_of_lt (le_of_tendsto (s.tends y hy)
      (Eventually.mono ht fun j hj => k (show (j,y) ∈ t ×ˢ v from ⟨hj,hy'⟩))) (by linarith)
  intro b hbu w hw hbd z hz
  by_contra! hn
  let ε := (f z - w z)/6
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨g,s⟩ := h ε hε
  obtain ⟨M,hM⟩ := s.bounded
  obtain ⟨B, hbB, hB⟩ := b.exists_larger (fun x hx =>
    inter_mem (ho.mem_nhds (hbu hx)) (hw x hx).eventually)
  have hBU := hB.trans inter_subset_left
  have hwB : HarmOn B.set w := fun _ hx => (hB hx).2
  obtain ⟨N,hN⟩ := hwB.neg.wpshOn.exists_bound B.isCompact
  obtain ⟨C,hC,hsub,htrap⟩ := Box.compact_test hbB
    (fun x hx => eventually_comap.mp (hbd x hx)) (show 2*ε < 3*ε by linarith) (M+N)
  have he : ∀ᶠ a in F ×ˢ (𝓝ˢ C), g a.1 a.2 < w a.2 + 2*ε := by
    apply hC.mem_prod_nhdsSet_of_forall
    intro y hy
    obtain ⟨h1,h2⟩ := hsub hy
    have h3 : ContinuousAt w y := by
      have hh := hw _ h2
      simpa only [ContinuousAt, cn_pt, hh.extend_pt] using hh.tendsto
    have h4 : f y ≤ w y := h1 y rfl
    have h5 : ∀ᶠ t in 𝓝 y, w y - ε/2 < w t := h3 (lt_mem_nhds (by linarith))
    filter_upwards [s.equi_nhds ho (hbu h2) (show f y < w y + ε/2 by linarith),
      tendsto_snd.eventually h5]
    intro a h1 h2
    linarith
  have hz' : ∀ᶠ j in F, w z + 3*ε + ε < g j z :=
    s.tends z (hbu hz) (lt_mem_nhds (by dsimp [ε]; linarith))
  obtain ⟨j,⟨hj,hM⟩,hz',he⟩ := ((s.approx.and hM).and (hz'.and he.curry)).exists
  have hzB := interior_subset (hbB hz)
  obtain ⟨u,hu,hu',high⟩ := hj.minorant hBU hzB hz'
  have hw' := hu.add hwB.neg.wpshOn
  have low : u z + -w z ≤ 3*ε := by
    refine (hw' _ hzB).extend_pt.symm.trans_le (htrap _ hw' ?_ ?_ _ hz)
    · intro y hy
      apply add_le_add ((hu' y hy).trans (abs_le.mp (hM y (hBU hy))).2)
      exact (hwB.neg _ hy).extend_pt.symm.trans_le (abs_le.mp (hN _ hy)).2
    · intro y hy
      have g1 : g j y < w y + 2*ε := he.self_of_nhdsSet y hy
      have g2 := hu' y (interior_subset (hbB (hsub hy).2))
      linarith
  linarith

end OAI.NumberTheory.Langlands.BLine
