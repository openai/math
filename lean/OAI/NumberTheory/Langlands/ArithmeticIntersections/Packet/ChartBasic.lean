module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Chart widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

namespace Chart

@[simp] lemma width_cut (P : Chart G ι) (f : MP G ι) :
    (P.cut f).width = P.width - f.mass := by simp [width, sub_add_eq_sub_sub]

@[simp] lemma width_chart (p : Pack) : (p.chart : Chart G ι).width = p.size := by
  simp [width]

end Chart

lemma Pack.exists_size (r : ℝ) : ∃ p : Pack, r < p.size := by
  obtain ⟨n,hn⟩ := exists_nat_gt r
  exact ⟨⟨n+1, default⟩,hn.trans (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩

variable (G ι)

lemma exists_profile_mass {r : ℝ} (hr : 0 ≤ r) : ∃ f : Profile G, f.mass = r :=
  ⟨Profile.slab 0 1 r, by simp [Profile.mass_slab,max_eq_left hr]⟩

variable [Nonempty ι]

lemma MP.exists_mass {r : ℝ} (hr : 0 ≤ r) : ∃ f : MP G ι, f.mass = r := by
  obtain ⟨f,hf⟩ := exists_profile_mass G hr
  exact ⟨Finsupp.single (Classical.ofNonempty : ι) f, (mass_single ..).trans hf⟩

lemma Chart.exists_width (r : ℝ) : ∃ P : Chart G ι, P.width = r := by
  obtain ⟨p,hp⟩ := Pack.exists_size r
  obtain ⟨f,hf⟩ := MP.exists_mass G ι (sub_nonneg.mpr hp.le)
  exact ⟨p.chart.cut f, by rw [width_cut,width_chart,hf,sub_sub_cancel]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
