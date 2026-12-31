module

public import OAI.Geometry.PlaneColoring.Cover.BeamAnnulus
public import OAI.Geometry.PlaneColoring.Cover.BeamBand

/-!
# Connected patches in a band
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

variable {K U : Set ℂ} {l r : ℝ}

private theorem patch_conn {P : Set (ℝ × ℝ)} (ho : IsOpen P)
    (hp : IsPreconnected (Prod.fst '' P))
    (hf : ∀ t, IsPreconnected (Prod.mk t ⁻¹' P)) :
    IsPreconnected P := by
  intro A B hA hB h hna hnb
  obtain ⟨a,ha,ha'⟩ := hna
  obtain ⟨b,hb,hb'⟩ := hnb
  have hs : Prod.fst '' P ⊆ Prod.fst '' (P ∩ A) ∪ Prod.fst '' (P ∩ B) := by
    rw [← image_union, ← inter_union_distrib_left]
    exact image_mono (subset_inter Subset.rfl h)
  obtain ⟨t,-,⟨⟨t₁,r⟩,ha,et⟩,⟨t₂,s⟩,hb,et'⟩ :=
    hp _ _ (isOpenMap_fst _ (ho.inter hA)) (isOpenMap_fst _ (ho.inter hB)) hs
      ⟨_,mem_image_of_mem _ ha, a,⟨ha,ha'⟩,rfl⟩
      ⟨_,mem_image_of_mem _ hb, b,⟨hb,hb'⟩,rfl⟩
  change t₁ = t at et
  change t₂ = t at et'
  subst t₁ t₂
  have hc : Continuous (Prod.mk t : ℝ → ℝ × ℝ) := by fun_prop
  obtain ⟨u,hu,hA,hB⟩ := hf t _ _ (hA.preimage hc) (hB.preimage hc)
    (fun _ hx => h hx) ⟨r,ha⟩ ⟨s,hb⟩
  exact ⟨(t,u),hu,hA,hB⟩

private theorem radial_between (hc : Convex ℝ U)
    (hs : x + s • ray t ∈ U) (hr : x + r • ray t ∈ U) (hl : l ∈ Icc s r) :
    x + l • ray t ∈ U := by
  have he : (fun z : ℝ => x + z • ray t) = (AffineMap.lineMap x (x+ray t) : ℝ → ℂ) := by
    ext z : 1
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  have hc' : ((fun z : ℝ => x + z • ray t) ⁻¹' U).OrdConnected := by
    rw [he, ← convex_iff_ordConnected]
    exact hc.affine_preimage _
  exact hc'.out (x := s) hs hr hl

private theorem radial_band (hk : ∀ z ∈ K, dist x z < 1) (hp : 0 < s)
    (hs : x + s • ray t ∈ Band K) (hr : x + r • ray t ∈ Band K)
    (hl : l ∈ Icc s r) : x + l • ray t ∈ Band K := by
  obtain ⟨y,hy,hy'⟩ := hr.1
  obtain ⟨z,hz,hz'⟩ := hs.2
  constructor
  · have hb : x + (0:ℝ) • ray t ∈ Metric.ball y 1 := by simpa using hk y hy
    exact ⟨y,hy,radial_between (convex_ball y 1) hb hy' ⟨hp.le.trans hl.1,hl.2⟩⟩
  · refine ⟨z,hz,not_le.mp fun hn => hz'.not_ge ?_⟩
    have hb : x + (0:ℝ) • ray t ∈ Metric.closedBall z 1 := by simpa using (hk z hz).le
    exact radial_between (convex_closedBall z 1) hb hn ⟨hp.le,hl.1⟩

private theorem make_patch
    (hx : x ∈ K) (hk : ∀ z ∈ K, dist x z < 1)
    (hp : ∀ t ∈ Ioo l r, ¬ Pinch K (x + ray t))
    (hu : IsOpen U) (ha : ∀ t ∈ Ioo l r, x + ray t ∈ U) :
    ∃ V ⊆ Band K ∩ U, IsPreconnected V ∧
      ∀ t ∈ Ioo l r, x + ray t ∈ closure V := by
  let f := fun p : ℝ × ℝ => x + p.2 • ray p.1
  have cf : Continuous f := by fun_prop
  have cg : Continuous (fun p : ℝ × ℝ => x + (1:ℝ) • ray p.1) := by fun_prop
  -- Require the two points to lie in a common open convex subset of U.
  -- This simultaneously gives openness and interval fibers.
  let P := {p : ℝ × ℝ | p.1 ∈ Ioo l r ∧ 0 < p.2 ∧ f p ∈ Band K ∧
    ∃ B ⊆ U, IsOpen B ∧ Convex ℝ B ∧ x + (1:ℝ) • ray p.1 ∈ B ∧ f p ∈ B}
  have ho : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨h₁,h₂,h₃,B,hs,hb,hc,h₄,h₅⟩
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem h₁),
      continuous_snd.continuousAt.eventually (isOpen_Ioi.eventually_mem h₂),
      cf.continuousAt.eventually ((isOpen_band K).eventually_mem h₃),
      cg.continuousAt.eventually (hb.eventually_mem h₄),
      cf.continuousAt.eventually (hb.eventually_mem h₅)] with q h i j k l
    exact ⟨h,i,j,B,hs,hb,hc,k,l⟩
  have hf (t) : IsPreconnected (Prod.mk t ⁻¹' P) := by
    apply OrdConnected.isPreconnected
    constructor
    rintro s ⟨ht,hs,hbs,B,hB,oB,cB,b,b'⟩ v ⟨-, -,hbv,C,hC,oC,cC,c,c'⟩ u hu
    refine ⟨ht,hs.trans_le hu.1,radial_band hk hs hbs hbv hu,?_⟩
    rcases le_total u 1 with h | h
    · exact ⟨B,hB,oB,cB,b,radial_between cB b' b ⟨hu.1,h⟩⟩
    · exact ⟨C,hC,oC,cC,c,radial_between cC c c' ⟨h,hu.2⟩⟩
  have hfp (t) (ht : t ∈ Ioo l r) : ∃ᶠ u in 𝓝 1, (t,u) ∈ P := by
    obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (ha t ht))
    have hm := Metric.mem_ball_self (x := x + ray t) hδ
    have he : ∀ᶠ u in 𝓝 1, f (t,u) ∈ Metric.ball (x + ray t) δ :=
      tendsto_radial_one x t (Metric.isOpen_ball.mem_nhds hm)
    exact ((freq_band_radial hx (hp t ht)).and_eventually (he.and (lt_mem_nhds zero_lt_one))).mono
      fun _ h => ⟨ht,h.2.2,h.1,_,hs,Metric.isOpen_ball,convex_ball _ _,by simpa using hm,h.2.1⟩
  have proj : Prod.fst '' P = Ioo l r := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ h => h.1) ?_
    intro t ht
    obtain ⟨u,hu⟩ := (hfp t ht).exists
    exact ⟨(t,u),hu,rfl⟩
  have hpc := patch_conn ho (by rw [proj]; exact isPreconnected_Ioo) hf
  refine ⟨_,?_,hpc.image _ cf.continuousOn, fun t ht => mem_closure_iff_frequently.mpr ?_⟩
  · rintro _ ⟨p,⟨-, -, h, B, hs, -, -, -, h'⟩,rfl⟩
    exact ⟨h,hs h'⟩
  · exact (tendsto_radial_one x t).frequently <|
      (hfp t ht).mono fun u h => ⟨(t,u),h,rfl⟩

theorem long_patch (H : Cover) (hx : x ∈ K) (hk : ∀ z ∈ K, dist x z < 1)
    (hw : l+2 < r) (hp : ∀ t ∈ Ioo l r, ¬ Pinch K (x + ray t))
    (hu : IsOpen U) (ha : ∀ t ∈ Ioo l r, x + ray t ∈ U) :
    ∃ V ⊆ Band K ∩ U, IsPreconnected V ∧ 3 ≤ (H.used V).card ∧
      ∀ t ∈ Ioo l r, x + ray t ∈ closure V := by
  let W := {y | ∃ s ∈ Ioo l r, 1 < dist y (x + ray s)}
  have ho : IsOpen W := by
    simp only [W,ofPred_exists]
    exact isOpen_iUnion fun s => by
      by_cases h : s ∈ Ioo l r
      · simp only [h,true_and]
        exact isOpen_lt continuous_const (by fun_prop)
      · simp [h]
  have hc : ∀ t ∈ Ioo l r, x + ray t ∈ U ∩ W := by
    intro t ht
    obtain ⟨s,hs,hd⟩ := far_in_arc hw ht
    exact ⟨ha t ht,s,hs,by simpa using hd⟩
  obtain ⟨V,hs,hv,ha⟩ := make_patch hx hk hp (hu.inter ho) hc
  refine ⟨V,fun _ h => ⟨(hs h).1,(hs h).2.1⟩,hv,?_,ha⟩
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (show l < r by linarith)
  refine H.three_of_far ⟨closure_nonempty_iff.mp ⟨_,ha t ht⟩,hv⟩ ?_
  intro y hy
  obtain ⟨s,hsi,hd⟩ := (hs hy).2.2
  exact ((mem_closure_iff_frequently.mp (ha s hsi)).and_eventually
    ((continuous_const.dist continuous_id).continuousAt.eventually (lt_mem_nhds hd))).exists

end OAI.Geometry.PlaneColoring.Cover
