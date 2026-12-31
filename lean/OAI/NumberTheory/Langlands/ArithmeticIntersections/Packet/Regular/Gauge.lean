module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Compare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric

/-!
# Thin strips, masses, gauges

Existence of gauges and knee lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Langlands

open Cut Pt

open _root_.Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {ι α : Type} {A : Slots G ι S}

variable {l : Filter α} {b : α → Strip G} (t : Tendsto b l (thin 1))
variable {d : ℝ} {U : MP G ι} {W : α → MP G ι}

include t

lemma mass_thin : Tendsto (fun i => (b i).mass) l (𝓝 0) :=
  (Strip.tendsto_mass_thin _).comp t

lemma band_thin : Band l 1 (fun i => (b i).profile) (fun i => (b i).mass) where
  jordan := .of_forall fun _ => Strip.jordan_profile _
  outer := ⟨b,t,.of_forall fun _ => ⟨le_rfl,rfl⟩⟩
  mass := tendsto_const_nhds.congr fun i => (div_self (b i).mass_pos.ne').symm

/-- Trimming as in `Packet.Trim`. -/
lemma gauge_trim (hd : 0 < d) (hu : U.mass = d) :
    Gauge l b d (fun i => (1 - (b i).mass / d).toNNReal • U) U where
  total := hu
  tendsto := by
    have k := (continuous_real_toNNReal.tendsto _).comp
      (((mass_thin t).div_const d).const_sub 1)
    simpa using k.smul_const U
  residual := by
    filter_upwards [(mass_thin t).eventually (ge_mem_nhds hd)] with i hi
    rw [MP.mass_smul, Real.coe_toNNReal _ (sub_nonneg.mpr ((div_le_one hd).mpr hi)),
      sub_mul,one_mul,hu,div_mul_cancel₀ _ hd.ne',sub_sub_cancel]


lemma exists_gauge (p : Leaf A) : ∃ (W : α → MP G ι) (U : MP G ι), Gauge l b p.P.width W U := by
  have : Nonempty ι := ⟨p.many.nonempty.choose⟩
  obtain ⟨U,e⟩ := MP.exists_mass G ι p.pos.le
  exact ⟨_,U,gauge_trim t p.pos e⟩

lemma Gauge.knee (g : Gauge l b d W U) {F : MP G ι} (hf : F.mass < d) :
    Knee l 1 (fun i => (b i).mass) d d (fun _ => F) W F U where
  tendsto_left := tendsto_const_nhds
  tendsto_right := g.tendsto
  left := by
    simp only [TimeGroup.scale_one,one_mul]
    exact (mass_thin t).eventually (ge_mem_nhds (sub_pos.mpr hf))
  right := g.residual.mono fun _ e => e.ge

lemma Gauge.knee' (g : Gauge l b d W U) {F : MP G ι} (hf : F.mass < d) :
    Knee l 1 (fun i => (b i).mass) d d W (fun _ => F) U F where
  tendsto_left := g.tendsto
  tendsto_right := tendsto_const_nhds
  left := by simpa using (g.knee t hf).right
  right := by simpa using (g.knee t hf).left

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
