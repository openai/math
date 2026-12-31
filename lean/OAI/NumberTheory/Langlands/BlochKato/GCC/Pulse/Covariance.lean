module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Curve
import OAI.NumberTheory.Langlands.MackeyWeil

/-! # Moving a joint pair -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false

open Prolongation

variable {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K] [FullLocalMoveFinite K] [GenuineWeil K]
  (c : Cover K W)
  {v : FinPlace ℚ}

theorem covariant (P Q : Prolong K (.id ℚ) v)
    (σ : AbsGal ℚ) (h : Q.loc.comp (.auto σ) = P.loc) :
    ∃ w : W, GalCompact.gal W w = σ ∧ ∀ y,
      pair (.id W) c Q y = w * pair (.id W) c P y * w⁻¹ := by
  obtain ⟨b, hf, hg⟩ := LocalArc.exists_square P Q (.auto σ)
    (.id _) continuous_id (by rw [h, ClosureHom.id_comp])
  obtain ⟨d, hd, hf', hg', -⟩ := b.exists_strictFinite
  refine ⟨(c.π d.a.k)⁻¹, ?_, fun y => ?_⟩
  · rw [map_inv, c.gal]
    apply inv_eq_of_mul_eq_one_left
    apply ClosureHom.auto_injective
    have hk := d.a.eq
    rw [hf', hf, ClosureHom.comp_id] at hk
    exact hk
  · have hy : d.weilFin y = y := by
      simp [LocalArc.weilFin, hg', hg]
    have eq := hd.genuine y
    rw [hy] at eq
    change c.π (Q.genuineLocFin y).2 = _ * c.π (P.genuineLocFin y).2 * _
    rw [eq, d.a.map_snd, d.a.coe_mapK, map_mul, map_mul, map_inv]
    group

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
