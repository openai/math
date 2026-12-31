module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Delta
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.HorizontalMDS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PlaybackMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Gauge trimming and one-sided knee estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Filter
open scoped Topology NNReal

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable {F : MP G ι}

lemma tendsto_trim (F : MP G ι) : Tendsto (trim F) thinU.f (𝓝 F) := by
  have t := (continuous_real_toNNReal.tendsto _).comp ((tendsto_zMass.div_const F.mass).const_sub 1)
  unfold trim
  simpa using t.smul_const F

lemma trim_le (F : MP G ι) (i) : trim F i ≤ F := by
  have le : (1 - zMass i / F.mass).toNNReal ≤ 1 := by
    simpa using Real.toNNReal_le_toNNReal
      (sub_le_self 1 (div_nonneg (zMass_pos i).le (MP.mass_nonneg F)))
  obtain ⟨c,hc⟩ := exists_add_of_le le
  conv_rhs => rw [← one_smul ℝ≥0 F, hc, add_smul]
  exact le_self_add

lemma ev_mass_trim (hf : 0 < F.mass) :
    ∀ᶠ i in thinU.f, (trim F i).mass = F.mass - zMass i := by
  filter_upwards [tendsto_zMass.eventually (ge_mem_nhds hf)] with i hi
  rw [trim,MP.mass_smul,Real.coe_toNNReal _ (sub_nonneg.mpr ((div_le_one hf).mpr hi)),
    sub_mul,one_mul,div_mul_cancel₀ _ hf.ne']

/-- A cut varying to a fixed profile and leaving width at least the band mass. -/
structure HalfKnee (d : ℝ) (X : ZIdx → MP G ι) (X₀ : MP G ι) : Prop where
  lim : Tendsto X thinU.f (𝓝 X₀)
  le : ∀ᶠ i in thinU.f, zMass i ≤ d - (X i).mass

namespace HalfKnee

variable {d e : ℝ} {X Y : ZIdx → MP G ι} {X₀ Y₀ : MP G ι}

lemma knee (hx : HalfKnee d X X₀) (hy : HalfKnee e Y Y₀) :
    Knee thinU.f 1 zMass d e X Y X₀ Y₀ :=
  ⟨hx.lim,hy.lim,by simpa using hx.le,hy.le⟩

lemma const (hf : F.mass < d) : HalfKnee d (fun _ => F) F :=
  ⟨tendsto_const_nhds,tendsto_zMass.eventually (ge_mem_nhds (sub_pos.mpr hf))⟩

lemma zero (hd : 0 < d) : HalfKnee d (fun _ => (0 : MP G ι)) 0 :=
  const (by simpa)

lemma trimmed (hd : 0 < d) (hf : F.mass = d) : HalfKnee d (trim F) F where
  lim := tendsto_trim _
  le := (ev_mass_trim (hf.trans_gt hd)).mono fun i he => by rw [he,hf,sub_sub_cancel]

end HalfKnee

namespace Slots

variable {S : Space} {A : Slots G ι S} {Q : Chart G ι}

lemma ev_width_trim (hq : 0 < Q.width) (hf : F.mass = Q.width) :
    ∀ᶠ i in thinU.f, (Q.cut (trim F i)).width = zMass i :=
  (ev_mass_trim (hf.trans_gt hq)).mono fun i hi => by rw [Chart.width_cut,hi,hf,sub_sub_cancel]

lemma MDS.ev_rk_tab (h : A.MDS) (hq : 0 < Q.width) (hf : F.mass = Q.width) :
    ∀ᶠ i in thinU.f, (A.tab Q F i).rk = zMass i :=
  (ev_width_trim hq hf).mono fun i hi => by rw [tab,h.rk_obj,hi,max_eq_left (zMass_pos i).le]

lemma Mobile.supports_tab (h : A.Mobile) (Q : Chart G ι) (F i) :
    Supports {Q.wire} (A.tab Q F i) :=
  h.supports_obj (Q.cut (trim F i))

lemma framedI_tab (A : Slots G ι S) (Q F) : FramedI (A.tab Q F) :=
  Framed.const (A.obj Q).hi

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
