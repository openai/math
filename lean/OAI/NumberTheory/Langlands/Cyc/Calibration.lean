module

public import OAI.NumberTheory.Langlands.Cyc.Vertex
public import OAI.NumberTheory.Langlands.Cyc.Pt.Fog
public import OAI.NumberTheory.Langlands.Cyc.Action
import OAI.NumberTheory.Langlands.Cyc.Contact

/-! Calibration API on classical punctured disk points. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {a : K p} {q : ℝ}

@[expose] def rotate (g : ℤ_[p]ˣ) (z : Pt p) : Pt p :=
  ⟨pow g z.val, z.prop.pow g⟩

namespace Vertex

variable (V : Vertex a q)

lemma residual : (Pt.fog a V.r).f ≤ residual (Pt p) :=
  Pt.fog_residual V.mem

lemma contact : ∀ᶠ z in (Pt.fog a V.r).f, Contact q z.val a ∧ v z.val = v a := by
  filter_upwards [Pt.fog_tendsto V.mem V.fog_contact] with z h
  exact ⟨h.2, (h.2.symm.match V.good z.prop.disk V.deep).2.symm⟩

lemma upper (cost : Pt p → ℝ) (hc : Continuous cost) (hw : Pt.wpsh (-cost))
    (hn : ∀ z, 0 ≤ cost z) (hi : ∀ z u, cost (rotate u z) = cost z)
    {z : Pt p} (hz : v a < v z.val) {c} (hle : cost z ≤ c * v a) :
    ∃ x, Tendsto cost (Pt.fog a V.r).f (𝓝 x) ∧ x ≤ c*q := by
  let f := (-cost) ∘ Pt.at
  refine ⟨-(BLine.extend f V.point), ?_, ?_⟩
  · simpa [f, point] using (hw.tendsto_fog hc.neg V.mem).neg
  · apply le_of_mul_le_mul_left _ V.good.vpos
    refine (fun h => ?_) (V.peak (f:=f) hw ?_ (fun _ _ => neg_nonpos.mpr (hn _)) hz)
    · rw [show f z.val = -cost z by simp [f]] at h
      have h' := mul_le_mul_of_nonneg_left hle (V.good.vpos.trans V.deep).le
      linarith
    · intro z hz g
      show -cost _ = -cost _
      rw [← hi (Pt.at z) g,
        show rotate g (Pt.at z) = Pt.at (pow g z) by
          ext; simp [rotate, Pt.val_at hz, Pt.val_at (hz.pow g)]]

end Vertex
end OAI.NumberTheory.Langlands.Cyc
