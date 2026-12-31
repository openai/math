module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Badge

/-!
# Probe the last image at a chosen width ratio

Given clean at a small ratio α, a last image at width h≪1 is
tested at width h/α.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open Reservoir LatticeModifications Bench Thread Filter Topology

variable {I : Type} {R : River I} {U : UFrame I} {r : Lot R}
  {a B : R.thread U} {z : Win → Badge R U r a B}

lemma small_iff {J : Type*} {l : Filter J} {v : J → Win} :
    Tendsto v l small ↔ Tendsto (fun j => (v j : ℝ)) l (𝓝 0) :=
  tendsto_comap_iff

lemma tendsto_small : Tendsto (fun w : Win => (w : ℝ)) small (𝓝 0) :=
  (small_iff (v := id)).mp tendsto_id

lemma eventually_small (H : Win) : ∀ᶠ h in small, h ≤ H :=
  tendsto_small (ge_mem_nhds H.2)

private lemma estimate {ε H D α t h v : ℝ} (hH : 0 < H)
    (hh : 0 < h) (hD : 0 < D) (e : D * α = h)
    (ht : t ≤ ε * H / 2) (hv : -(α * (ε * H / 2)) ≤ v) :
    h / H * t - D / H * v ≤ ε * h :=
  calc
    _ ≤ h / H * (ε * H / 2) - D / H * -(α * (ε * H / 2)) :=
      sub_le_sub (mul_le_mul_of_nonneg_left ht (div_pos hh hH).le)
        (mul_le_mul_of_nonneg_left hv (div_pos hD hH).le)
    _ = ε * h := by rw [← e]; field_simp; ring

theorem Washed.estimate (ok : Washed z) (H : Win) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h in small, h ≤ H ∧ ∃ D : Win, h ≤ D ∧
      ∀ n hn f hf, Stamp R U n ((D : ℝ) - h) →
        ∃ b ∈ floors, (h : ℝ) / H * (z h).target -
          (D : ℝ) / H * (z D).read n hn f hf b ≤ ε * h := by
  have hd : 0 < ε * (H : ℝ) / 2 := half_pos (mul_pos he H.2)
  obtain ⟨α,ha,c⟩ := ok.clean _ hd
  let w (h : Win) : Win := ⟨(h : ℝ) / α, div_pos h.2 ha.1⟩
  have lim : Tendsto w small small := small_iff.mpr (by
    change Tendsto (fun h : Win => (h : ℝ) / α) _ _
    simpa only [zero_div] using tendsto_small.div_const α)
  filter_upwards [lim.eventually c, eventually_small H, ok.quiet.eventually (ge_mem_nhds hd)]
    with h C hH ht
  refine ⟨hH, w h, ?_, ?_⟩
  · exact (le_div_iff₀ ha.1).mpr (mul_le_of_le_one_right h.2.le ha.2)
  have eq : (w h : ℝ) * α = h := div_mul_cancel₀ _ ha.1.ne'
  intro n hn f hf marked
  obtain ⟨b,hb,hv⟩ := C n hn f hf (by rwa [sub_mul, one_mul, mul_comm α, eq])
  exact ⟨b,hb, Kerf.estimate H.2 h.2 (w h).2 eq ht hv⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
