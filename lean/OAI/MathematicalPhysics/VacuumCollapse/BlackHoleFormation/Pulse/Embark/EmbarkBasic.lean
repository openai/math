module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.Embark
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.Good

/-!
# Collar interface lemmas

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology

variable {k n : ℕ} {a r s : ℝ} {e : Embark}

lemma band_mono (h : r ≤ s) : band a r ⊆ band a s :=
  Icc_subset_Icc (by linarith) (by linarith)

lemma band_mem (h : 0 ≤ r) : a ∈ band a r :=
  ⟨by linarith, by linarith⟩

lemma band_mem_nhds (h : 0 < r) : band a r ∈ 𝓝 a :=
  Icc_mem_nhds (by linarith) (by linarith)

lemma ribbon_mono (h : r ≤ s) : e.ribbon a r ⊆ e.ribbon a s := by
  rintro p ⟨hv, ⟨hw, hw'⟩, hu⟩
  exact ⟨band_mono h hv, ⟨hw, hw'.trans (by gcongr)⟩, hu⟩

lemma Good.lower (h : e.Good k a r) (hle : n ≤ k) : e.Good n a r :=
  { h with
    cargo := h.cargo.lower hle
    cd := fun hp => (h.cd hp).of_le (by exact_mod_cast hle) }

lemma Good.shrink (h : e.Good k a r) (hs : 0 < s) (hle : s ≤ r) :
    e.Good k a s :=
  { h with
    width := hs
    live := {
      cdL := fun hv => h.live.cdL (band_mono hle hv)
      pos := fun hv => h.live.pos (band_mono hle hv)
      cdS := fun hv => h.live.cdS (band_mono hle hv)
      spin := h.live.spin }
    cd := fun hp => h.cd (ribbon_mono hle hp)
    full := fun hp => h.full (ribbon_mono hle hp)
    left := fun hp => h.left (ribbon_mono hle hp)
    bottom := fun hv => h.bottom (band_mono hle hv) }

lemma Conv.lower {E : ℕ → Embark} (h : Conv k a E e) (hle : n ≤ k) :
    Conv n a E e := by
  have hle' : (n:ℕ∞ω) ≤ k := by exact_mod_cast hle
  refine ⟨fun hn => (h.edge hn).of_le hle',
    fun p hp => (h.left p hp).mono fun _ ht => ht.of_le hle', ?_⟩
  obtain ⟨m,hm,he,hc⟩ := h.corner
  exact ⟨m,hm,he,fun p hp => (hc p hp).mono fun _ ht => ht.of_le hle'⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark
