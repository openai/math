module

public import OAI.Geometry.Langlands.EF.GlueAPI
public import OAI.Geometry.Langlands.EF.Assembly.API
public import OAI.Geometry.Langlands.EF.Shrink.API
public import OAI.Geometry.Langlands.EF.Tag.API
public import OAI.Geometry.Langlands.EF.UniversalAPI
import OAI.Geometry.Langlands.EF.Glue.Estimates

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

open Filter

theorem violation {k : ℕ} (hk : 0 < k) (hu : UniversalTheorem)
    (ha : Assembly.Claim) (ht : Tag.Theorem k) (hs : Shrink.Theorem) :
    Violation k := by
  obtain ⟨L, hL, hs⟩ := hs
  obtain ⟨δ, hd, ht⟩ := ht L hL
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (8*(k:ℝ) / δ) one_lt_two
  have hp : 8*(k:ℝ) ≤ δ * 2^m := (div_le_iff₀' hd).mp hm.le
  refine ⟨3, δ/2, half_pos hd, fun c => frequently_atTop.mpr fun a => ?_⟩
  obtain ⟨n, hmore, hb, hbo, haa, htt, hss⟩ :=
    ((more hL a).and ((bounds hL k c m).and ((board hu hL).and
      ((ha k L m hk hL).and ((ht (2*c+40)).and (hs (c+8) (m+8))))))).exists
  obtain ⟨hle, htwo, hcard, ⟨comb⟩, z, hz⟩ := hmore
  obtain ⟨u, gu⟩ := hbo
  obtain ⟨w, hw, hheight, hnoise⟩ := finish hb hp haa htt hss gu comb z hz
  refine ⟨_, hle, htwo, _, inferInstance, hcard, w, hw, hheight, fun r => ?_⟩
  have : frameId r = frameTarget r := by
    simp only [frameId, frameTarget, iv, funext_iff]
    split_ifs <;> rfl
  rw [this]
  exact hnoise r

end OAI.Geometry.Langlands.EF.Glue
