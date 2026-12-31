module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Needle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Thin diagonal discs

A symmetric bump in any prescribed neighbourhood, scaled small enough that
its unary cost is at most e, and energy is negligible vs mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Disc (R : Rates K) (e m : ℝ) (F : Profile K) : Prop where
  pos : 0 < m
  small : m ≤ e
  rate : R.Rated F e
  dual : F.dual = F
  width : F.mass = (1+e)*m
  energy : R.energy F ≤ e*m

variable {R : Rates K} [R.Valid] {U : Set (TimeGroup K)} {e m h d : ℝ}

theorem Disc.times {F : Profile K} (g : Disc R e m F)
    {s : ℝ≥0} (hs : 0 < s) (le : s ≤ 1) : Disc R e (s*m) (s • F) where
  pos := mul_pos hs g.pos
  small := (mul_le_of_le_one_left g.pos.le le).trans g.small
  rate := g.rate.smul_le_one le
  dual := by rw [Profile.dual_smul, g.dual]
  width := by rw [Profile.mass_smul, g.width]; ring
  energy := by
    rw [R.energy_smul g.rate.gentle s, sq, mul_assoc, mul_left_comm e]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (R.energy_nonneg g.rate.gentle)
      le).trans g.energy) s.coe_nonneg

private theorem ev {x y : ℝ} (hy : 0 < y) : ∀ᶠ z in 𝓝[>] (0 : ℝ), z*x ≤ y :=
  (continuousAt_id.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    (ge_mem_nhds (by simpa))

variable (R) [HaveEdgeGeometry]

theorem disc (hu : U ∈ 𝓝 1) (hh : 0 < h) (he : 0 < e) (hd : 0 < d) :
    ∃ m ≤ d, ∃ F, Disc R e m F ∧ (∀ x, F x ≤ h) ∧ ∀ x, 0 < F x → x ∈ U := by
  obtain ⟨G,g,sym,pos,near⟩ := (HaveEdgeGeometry.geom K).symmetric hu
  obtain ⟨C,H⟩ := G.bdd
  obtain ⟨r,rate⟩ := g.exists_rated R
  let b := G.mass / (1+e)
  have hb : 0 < b := div_pos pos (by positivity)
  obtain ⟨z,hz,dm,cc,rr,en⟩ : ∃ z : ℝ, 0 < z ∧ z*b ≤ min d e ∧ z*C ≤ h ∧
      z*r ≤ e ∧ z * R.energy G ≤ e*b := by
    apply Eventually.exists (f := 𝓝[>] (0:ℝ))
    exact Eventually.and self_mem_nhdsWithin ((ev (lt_min hd he)).and ((ev hh).and ((ev he).and
      (ev (mul_pos he hb)))))
  let s : ℝ≥0 := ⟨z,hz.le⟩
  refine ⟨z*b, le_trans dm (min_le_left _ _), s • G,
    ⟨mul_pos hz hb, le_trans dm (min_le_right _ _), (rate.smul s).increase rr,
    by rw [Profile.dual_smul, sym], ?_, ?_⟩, fun x => ?_, fun x hx => near x
      (pos_of_mul_pos_right hx hz.le)⟩
  · rw [Profile.mass_smul, mul_left_comm, mul_div_cancel₀ _ (by positivity)]; rfl
  · rw [R.energy_smul g, sq, mul_assoc, mul_left_comm e]
    exact mul_le_mul_of_nonneg_left en hz.le
  · exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (H x)) hz.le).trans cc

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
