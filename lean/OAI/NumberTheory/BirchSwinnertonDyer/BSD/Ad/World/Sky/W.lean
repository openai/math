module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.IIDW
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Project

/-! # Caps: W-submean, stability and grading energy -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad





open CAT Set _root_.Filter Filter Topology RS H.Row

namespace World.Sky

variable {S : World} {X Y A : Type} [Finite X] [Finite Y]

section
variable [Nonempty X] [Nonempty Y] {x : ℂ → S.Sky X} {y : ℂ → S.Sky Y}


theorem h_center (hx : ContinuousOn x W.edge) (f : X → A) :
    (W.center x).h f ≤ Real.circleAverage (fun z => (x z).h f) 0 1 := by
  simp only [h_def]
  exact Direction.bus_center_le _ _ hx

theorem wobble_center (hx : ContinuousOn x W.edge) (i : Equiv.Perm X) :
    (W.center x).wobble i ≤ Real.circleAverage (fun z => (x z).wobble i) 0 1 := by
  rw [wobble,(preserves_perm i).map_center hx]
  exact W.center_dist hx ((continuous_perm i).comp_continuousOn hx)

theorem quiet_center (hx : ContinuousOn x W.edge) {i : Equiv.Perm X}
    (p : ∀ z ∈ W.edge, (x z).Quiet i) :
    (W.center x).Quiet i := by
  rw [Quiet,(preserves_perm i).map_center hx]
  exact (W.center_congr hx (fun z hz => Eq.symm (p z hz))).symm

theorem ten_contEdge (hx : ContinuousOn x W.edge) (hy : ContinuousOn y W.edge) :
    ContinuousOn (fun z => x z ⊗ₛ y z) W.edge :=
  (continuous_ten continuous_fst continuous_snd).comp_continuousOn (hx.prodMk hy)

theorem beacon_center {t : ℂ → ℝ} (ht : ContinuousOn t W.edge) :
    W.center (fun z => S.beacon X (t z)) = S.beacon X (Real.circleAverage t 0 1) := by
  have h := (S.central X).center_shift ht (continuousOn_const (c:=S.beacon X 0))
  rw [W.center_const] at h
  change W.center (fun z => (S.beacon X 0).shift (t z)) = (S.beacon X 0).shift _ at h
  simpa only [shift_beacon,add_zero] using h

theorem supplies_center (hx : ContinuousOn x W.edge)
    {f : X → A} {l : ℂ → ℝ} (hl : ContinuousOn l W.edge)
    (p : ∀ z ∈ W.edge, (x z).Supplies f (l z)) :
    (W.center x).Supplies f (Real.circleAverage l 0 1) := by
  intro V _ _ g
  have hb : ContinuousOn (fun z => S.beacon V (l z)) W.edge := (S.beacon V).continuous.comp_continuousOn hl
  rw [← beacon_center hl, preserves_ten.map_center hx hb]
  exact quiet_center (ten_contEdge hx hb) (fun z hz => p z hz g)

theorem lower_center (hx : ContinuousOn x W.edge)
    {l : ℂ → ℝ} (hl : ContinuousOn l W.edge)
    (p : ∀ z ∈ W.edge, (x z).Lower (l z)) :
    (W.center x).Lower (Real.circleAverage l 0 1) :=
  supplies_center hx hl p

theorem stable_lower (l : ℝ) : W.Stable {x : S.Sky X | x.Lower l} := by
  refine ⟨isClosed_lower _, ⟨fun _ _ _ _ h k => Lower.mix h k _⟩, fun hx p => ?_⟩
  simpa [Real.circleAverage_const] using lower_center hx (continuousOn_const (c:=l)) (fun _ hz => p hz)

end

section
variable [Nonempty X] [AddCommGroup Y] {x : ℂ → S.Sky X} {y : ℂ → S.Sky Y}

theorem defect_center (hx : ContinuousOn x W.edge) (hy : ContinuousOn y W.edge)
    (f : X → Y) :
    (W.center x).defect f (W.center y) ≤
      Real.circleAverage (fun z => (x z).defect f (y z)) 0 1 := by
  rw [defect,preserves_ten.map_center hx hy,len_center hy]
  let k := fun a : X × Y => a.2 - f a.1
  have ih : CircleIntegrable (fun z => (x z ⊗ₛ y z).h k) 0 1 :=
    ((continuous_h k).comp_continuousOn (ten_contEdge hx hy)).circleIntegrable zero_le_one
  have iy : CircleIntegrable (fun z => (y z).len) 0 1 :=
    (continuous_len.comp_continuousOn hy).circleIntegrable zero_le_one
  exact (add_le_add (h_center (ten_contEdge hx hy) k) le_rfl).trans_eq
    (Real.circleAverage_add ih iy).symm

theorem disp_center (hx : ContinuousOn x W.edge) (hy : ContinuousOn y W.edge)
    (f : X → Y) :
    (W.center x).disp f (W.center y) ≤
      Real.circleAverage (fun z => (x z).disp f (y z)) 0 1 := by
  rw [disp_eq,preserves_ten.map_center hx hy]
  exact wobble_center (ten_contEdge hx hy) _

theorem push_center (hx : ContinuousOn x W.edge) (hy : ContinuousOn y W.edge)
    {f : X → Y} (p : ∀ z ∈ W.edge, (x z).Push f (y z)) :
    (W.center x).Push f (W.center y) := by
  rw [push_iff,preserves_ten.map_center hx hy]
  exact quiet_center (ten_contEdge hx hy) p


theorem upper_center (hy : ContinuousOn y W.edge)
    {u : ℂ → ℝ} (hu : ContinuousOn u W.edge)
    (p : ∀ z ∈ W.edge, (y z).Upper (u z)) :
    (W.center y).Upper (Real.circleAverage u 0 1) := by
  intro V _ _ g
  rw [← beacon_center hu]
  exact push_center ((S.beacon V).continuous.comp_continuousOn hu) hy (fun z hz => p z hz g)

theorem caps_center (hy : ContinuousOn y W.edge)
    {l u : ℂ → ℝ} (hl : ContinuousOn l W.edge) (hu : ContinuousOn u W.edge)
    (p : ∀ z ∈ W.edge, (y z).Caps (l z) (u z)) :
    (W.center y).Caps (Real.circleAverage l 0 1) (Real.circleAverage u 0 1) :=
  ⟨Real.circleAverage_mono (hl.circleIntegrable zero_le_one) (hu.circleIntegrable zero_le_one)
      (by rw [abs_one]; exact fun z hz => (p z hz).le),
    lower_center hy hl (fun z hz => (p z hz).lower),
    upper_center hy hu (fun z hz => (p z hz).upper)⟩

theorem stable_upper (u : ℝ) : W.Stable {x : S.Sky Y | x.Upper u} := by
  refine ⟨isClosed_upper _, ⟨fun _ _ _ _ h k => Upper.mix h k _⟩, fun hy p => ?_⟩
  simpa [Real.circleAverage_const] using
    upper_center hy (continuousOn_const (c:=u)) (fun _ hz => p hz)


theorem stable_caps (l u : ℝ) : W.Stable {x : S.Sky Y | x.Caps l u} := by
  refine ⟨isClosed_caps .., ⟨fun _ _ _ _ h k => Caps.mix h k _⟩, fun hy p => ?_⟩
  simpa [Real.circleAverage_const] using caps_center hy
    (continuousOn_const (c:=l)) (continuousOn_const (c:=u)) (fun _ hz => p hz)

end


variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R] [CompactSpace R] [ConnectedSpace R]
  {ι : Type} [Finite ι] [Nonempty ι] (H : Config R ι)
  {Q K : Type} [Finite Q] [Nonempty Q] [Finite K] [Nonempty K]

theorem j_phase_le (x : ι → S.Sky (Q × K)) (t : ℝ) :
    W.j H (fun i => ((x i).phaseGrade t).fst) + W.j H (fun i => ((x i).phaseGrade t).snd) ≤ W.j H x := by
  let y := fun i => (S.lamp Prod.fst).flow (x i) t
  have p i : (x i).phaseGrade t =
      WithLp.toLp 2 ((y i).part₁.shift (-t),(y i).part₂) :=
    phaseGrade_of _ _ _ _ (fun _ _ => by rw [ten_parts]; exact (nearest_project _).dist_le ⟨_,_,rfl⟩)
  simp only [p,WithLp.toLp_fst,WithLp.toLp_snd,j_shift]
  exact (j_parts_le H y).trans (Direction.j_flow_le _ H x t)


theorem j_grade_le [Nonempty X] (x : ι → S.Sky X) (e : X ≃ Q × K) :
    W.j H (fun i => (x i).head e) + W.j H (fun i => (x i).tail e) ≤ W.j H x := by
  have h : Tendsto (fun t i => ((e ◂ₛ x i).phaseGrade t).fst)
      atTop (𝓝 (fun i => (x i).head e)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_phase_head ..
  have k : Tendsto (fun t i => ((e ◂ₛ x i).phaseGrade t).snd)
      atTop (𝓝 (fun i => (x i).tail e)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_phase_tail ..
  exact le_of_tendsto'
    ((((W.j_continuous H).tendsto _).comp h).add (((W.j_continuous H).tendsto _).comp k))
    (fun t => (j_phase_le H (fun i => e ◂ₛ x i) t).trans_eq (j_perm ..))

theorem j_compare_le [AddCommGroup X] (x y : ι → S.Sky X) :
    W.j H (fun i => (x i).low (y i)) + W.j H (fun i => (x i).high (y i)) ≤ W.j H x + W.j H y :=
  (j_grade_le H (fun i => x i ⊗ₛ y i) (Flag.diff _).e).trans_eq (j_ten ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
