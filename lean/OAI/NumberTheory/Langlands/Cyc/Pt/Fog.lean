module

public import OAI.NumberTheory.Langlands.Cyc.Point
public import OAI.NumberTheory.Langlands.BLine.Gauss
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Access frames for vertex readings
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc.Pt

open BLine Filter Topology

variable {p : ℕ} [Fact p.Prime] {a : K p} {r : ℝ}

/-- Ultrafilter sample from inside the disk, with simultaneous residual
and weak-subharmonic approach. -/
def fog (a : K p) (r : ℝ) : UFrame (Pt p) :=
  ⟨Ultrafilter.of ((BLine.fog a r).map Pt.at)⟩

lemma fog_tendsto (h : gauss a r ∈ punct p) :
    Tendsto Subtype.val (fog a r).f (BLine.fog a r) := by
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  rw [tendsto_map'_iff]
  apply tendsto_id.congr'
  filter_upwards [(fog_pt a r).eventually ((isOpen_punct p).mem_nhds h)] with z hz
    using (Pt.val_at (pt_mem_punct.mp hz)).symm

lemma fog_residual (h : gauss a r ∈ punct p) :
    (fog a r).f ≤ residual (Pt p) := by
  have hu := (fog_tendsto h).mono_right (BLine.fog_residual a r)
  intro S hS
  have : IsMeagre Sᶜ := by simpa [IsMeagre]
  filter_upwards [hu (IsInducing.subtypeVal.isMeagre_image this)] with x hx
    using of_not_not (fun hn => hx ⟨x, hn, rfl⟩)

lemma wpsh.tendsto_fog {f : Pt p → ℝ} (hf : wpsh f) (hc : Continuous f)
    (h : gauss a r ∈ punct p) :
    Tendsto f (fog a r).f (𝓝 (extend (f ∘ Pt.at) (gauss a r))) := by
  refine Tendsto.mono_left ?_ (Ultrafilter.of_le _)
  rw [tendsto_map'_iff]
  refine (hf _ h).tendsto_fog ?_
  filter_upwards [(tendsto_pt_cn (gauss a r)).eventually
    ((isOpen_punct p).mem_nhds h)] with z hz
    using hc.continuousAt.comp (continuousAt_at (pt_mem_punct.mp hz))

end OAI.NumberTheory.Langlands.Cyc.Pt
