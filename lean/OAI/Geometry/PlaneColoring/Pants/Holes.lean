module

public import OAI.Geometry.PlaneColoring.Pants.Setup.Iteration

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

/-- Input from the tame case. The palette triple may depend on the radius. -/
def RawHoles (P : Post) : Prop :=
  ∀ R : ℝ, ∃ T : Finset Color, T.card = 3 ∧
    ∃ H : Hole, R < ‖H.p‖ ∧ Disjoint (closure H.D) {x | P.Dangerous T x}

variable {P : Post}

structure Good (P : Post) (T : Finset Color) (H : Hole) : Prop where
  card : T.card = 3
  safe : Disjoint (closure H.D) {x | P.Dangerous T x}
  third : (∃ t, P.Center t) → H.Third

def FarHoles (P : Post) : Prop :=
  P.RichPockets ∧ ∀ R : ℝ, ∃ T H, Good P T H ∧ R < ‖H.p‖

namespace FarHoles

lemma of_wheel (h : P.WheelCase) : FarHoles P := by
  obtain ⟨rich,T,hT,hex⟩ := h
  refine ⟨rich, ?_⟩
  intro R
  obtain ⟨x,hx,h⟩ := hex R
  obtain ⟨H,rfl,d,third⟩ := Hole.from_round (F := {y | P.Dangerous T y}) h
  exact ⟨_,H,⟨hT,d,fun _ => third⟩,hx⟩

lemma of_raw (hn : ∀ t, ¬ P.Center t) (raw : RawHoles P) : FarHoles P := by
  refine ⟨fun _ _ _ _ _ hc => (hn _ hc).elim, ?_⟩
  intro R
  obtain ⟨T,hT,H,hp,d⟩ := raw R
  exact ⟨_,H,⟨hT,d,by rintro ⟨t,hc⟩; exact (hn t hc).elim⟩,hp⟩

lemma of_double (h : P.DoubleCase) : FarHoles P := by
  obtain ⟨hn,T,hT,hex⟩ := h
  apply of_raw hn
  intro R
  obtain ⟨x,hx,hp,h⟩ := hex R
  obtain ⟨H,rfl,d⟩ := Hole.from_opposite (P.isClosed_dangerous T) hp h
  exact ⟨_,hT,H,hx,d⟩

lemma pair (h : FarHoles P) :
    ∃ T H L, Good P T H ∧ Good P T L ∧ 100 < dist H.p L.p := by
  have hf : ∃ᶠ R : ℝ in atTop, ∃ T H, Good P T H ∧ R < ‖H.p‖ :=
    (Eventually.of_forall h.2).frequently
  rw [frequently_exists] at hf
  obtain ⟨T,hT⟩ := hf
  obtain ⟨_,H,hH,-⟩ := hT.exists
  obtain ⟨_,hle,L,hL,hlt⟩ := frequently_atTop.mp hT (100+‖H.p‖)
  refine ⟨T,H,L,hH,hL,?_⟩
  have tri := dist_triangle (0:ℂ) H.p L.p
  rw [dist_zero_left,dist_zero_left] at tri
  linarith

private lemma small {T H} (h : Good P T H) :
    ∀ᶠ δ in 𝓝 (0:ℝ), Margin H δ ∧ ball H.p (4*δ) ⊆ H.D ∧
      (∀ C : Carrier P, C.Close δ → ∀ x ∈ closure H.D, ¬ P.Dangerous T (C.proj x)) := by
  obtain ⟨d,pd,-,hd⟩ := H.margin
  obtain ⟨r,pr,hr⟩ := Metric.isOpen_iff.mp H.op H.p H.home
  obtain ⟨s,ps,hs⟩ := H.compact.exists_thickening_subset_open
    (P.isClosed_dangerous T).isOpen_compl h.safe.subset_compl_right
  filter_upwards [gt_mem_nhds pd, gt_mem_nhds (by positivity : 0 < r/4), gt_mem_nhds ps]
    with δ ld lr ls
  change δ < d at ld
  change δ < r/4 at lr
  refine ⟨?_, (ball_subset_ball (by linarith : 4*δ ≤ r)).trans hr, ?_⟩
  · intro x hx y hy hxy
    exact (hd _ hx _ hy (by linarith)).trans (by linarith)
  · intro C hc x hx
    exact hs (mem_thickening_iff.mpr ⟨x,hx, by rw [dist_comm]; exact (hc x).trans ls⟩)

theorem frontier_exists (h : FarHoles P) (hc : P.HasCarriers)
    (light : ∀ C : Carrier P, C.Close (1/1000000) → LightBound C)
    (influence : ∀ C : Carrier P, InfluenceLaw C) :
    ∃ C : Carrier P, Nonempty C.Frontier := by
  obtain ⟨T,H,L,hH,hL,far⟩ := h.pair
  have size : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/1000000 :=
    Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨δ,⟨pos,le⟩,⟨mH,disk,safeH⟩,mL,-,safeL⟩ :=
    (size.and (((small hH).and (small hL)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨C,close⟩ := hc δ pos
  have light' := light C (fun x => (close x).trans_le le)
  have close' : C.Close 1 :=
    fun x => (close x).trans_le (le.trans (by norm_num))
  obtain ⟨B,hB,hbs,hbd,-⟩ := initial L light' close' (safeL C close)
  exact ⟨C, Setup.frontier_exists
    ⟨H, L, T, B, δ, far, hH.card, hB, hbs, hbd, pos, le, mH, mL,
     fun hc => ⟨hH.third hc,hL.third hc⟩, disk, safeH C close,
     close, light', h.1, influence C⟩⟩

end FarHoles

end OAI.Geometry.PlaneColoring.Pants
