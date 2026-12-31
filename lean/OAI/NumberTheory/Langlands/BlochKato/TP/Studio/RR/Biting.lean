module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Needle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TestAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTrim

/-!
Penalties almost the mass of a seam via jaw, for kinetic estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Set Filter _root_.Topology TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable (K) in
class Fine : Prop where
  gentle (p : Seam K) hp hb : Gentle (p.profile hp hb)

theorem grip_iff {p : Seam K} {x y} :
    p.Grip x y ↔ ∃ a b : Anchor K, 0 ≤ a ∧ 0 ≤ b ∧ x = Pole.anchor a ∧ y = Pole.anchor b ∧
      SumRect p a b := by
  unfold Seam.Grip SumRect
  simp only [scale, Real.exp_neg, ← div_eq_inv_mul]

variable [Fine K]

/-- A jaw against p, penalty width w on the second axis. -/
structure Bite (p : Seam K) (w : ℝ) where
  U : Set (TimeGroup K)
  nb : U ∈ 𝓝 1
  h : ℝ
  pos : 0 < h
  Y : TimeGroup K → Anchor K
  d : ℝ
  mint z : Mint (Y z)
  width z : Anchor.width (Y z) = w
  le z y : Y z y ≤ p.flip (y * z⁻¹)
  after z : After (Y z) (z.1.toAdd - d)
  grip {X z} : Nip U h z X → p.Grip (Pole.anchor X) (Pole.anchor (Y z))

theorem bite {p : Seam K} (hp : 0 ≤ p) {w} (hw : 0 ≤ w)
    (lt : w = 0 ∨ w < p.flip.mass) : Nonempty (Bite p w) := by
  obtain ⟨t, ht, lt⟩ : ∃ t, 0 ≤ t ∧ (w = 0 ∨ w < (p.flip.trim t).mass) := by
    rcases lt with eq|lt
    · exact ⟨0, le_rfl, .inl eq⟩
    obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop 0).and
      (p.flip.mass_trim_tendsto.eventually (lt_mem_nhds lt))).exists
    exact ⟨t, ht, .inr ht'⟩
  have pf := Seam.flip_nonneg.mpr hp
  obtain ⟨X, m, eq, same⟩ := Mint.of_gentle (Fine.gentle _ (Seam.trim_nonneg pf ht)
    ⟨_, p.flip.trim_box ht⟩)
  obtain ⟨U, hu, d, hd, Y, my, wy, le, jaw⟩ := m.jaw hw (eq.symm ▸ lt)
  obtain ⟨r, hr⟩ := After.bound_right Y
  have le' (y) : X y ≤ p.flip y := (same y).trans_le (Seam.trim_le pf t y)
  refine ⟨⟨U, hu, d, hd, Y.right, r, my.right, by simpa, fun z y =>
    (le (y * z⁻¹)).trans (le' _), hr, ?_⟩⟩
  intro A z nip
  rw [← p.flip_flip]
  exact (grip_iff.mpr ⟨_, _, (my.right z).nn, nip.nn, rfl, rfl,
    fun y a hy ha => (jaw z A nip _ _ hy ha).trans (le' _)⟩).flip

variable [T2Space K] [HaveEdgeGeometry]

variable (K) in
theorem jawAPI : JawAPI K where
  jaw p hp ε he := by
    have lt : max (p.flip.mass - ε) 0 = 0 ∨ max (p.flip.mass - ε) 0 < p.flip.mass := by
      rcases max_choice (p.flip.mass - ε) 0 with eq|eq
      · exact .inr (eq.trans_lt (sub_lt_self _ he))
      exact .inl eq
    obtain ⟨b⟩ := bite hp (le_max_right _ _) lt
    exact ⟨_, b.nb, _, b.pos, b.d, fun z => ⟨_, (b.mint z).nn,
      b.width z, b.le z, b.after z, fun _ => b.grip⟩⟩
  probes hu _ _ := needles hu

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
