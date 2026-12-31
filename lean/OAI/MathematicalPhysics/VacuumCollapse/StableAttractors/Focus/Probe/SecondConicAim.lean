module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondConicTry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probe.SecondConicProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.CarveStereo -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicPulse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

-- internal

/-!
# Aiming at a regular event

[V] J2.2. Send a wave through the vertex, with a prescribed polarization
modulo gauge at a regular beam event. Uses `Probe` (real periodic linear
approximate solutions); take two in quadrature for pure single frequency.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probe

set_option autoImplicit false

open scoped Price
open Veil ER

-- begin internal

open Set Filter Pulse

lemma minus_cast (q b : X 4) :
    Raw.symMul (Complex.ofReal ∘ q) (-(Complex.ofReal ∘ b)) =
      -(Complex.ofReal ∘ Raw.symMul q b) := by
  funext s
  induction s using Sym2.ind with
  | _ i j =>
    simp [Raw.symMul, pack, half, mul_add, add_comm]

/-- At the target, choose blending coefficients by stereo spanning. -/
lemma target {g : Ten ℝ} {q : X 4} {v : Fin 2 → Ten ℝ} {t : Ten ℝ}
    (hs : Carve.Stereo g q v) (hg : Temporal (unpack g))
    (hq : (Mat.inv (unpack g)).bil q q = 0)
    (hf : (Mat.inv (unpack g)).mv q 0 < 0)
    (ht : Raw.symC (invTen g) q t = 0) :
    ∃ z y, blend v z = Complex.ofReal ∘ t + Raw.symMul (Complex.ofReal ∘ q) y := by
  have hq' : Raw.quad (invTen g) q = 0 := by
    rw [← invTen_unpack] at hq
    exact hq
  have hn : q ≠ 0 := by
    rintro rfl
    simp [Mat.mv] at hf
  obtain ⟨a, b, rfl⟩ := hs.span hg hq' hn ht
  refine ⟨Complex.ofReal ∘ a, -(Complex.ofReal ∘ b), ?_⟩
  rw [minus_cast]
  funext
  simp [blend, Finset.sum_apply]

-- end internal

variable {c : Source.Config} [c.Ready]

public theorem aim {j : Job c} (hj : j.Testable) (i : j.Id) (x : Pt)
    (hx : x ∈ j.arena ∩ (j.beam i).punct j.G 0)
    (t : Ten ℝ)
    (ht : Raw.symC (invTen (j.base.pull x)) (grad4 (j.beam i).phase x) t = 0)
    (K : Scale) (w : ℝ) (hw : w ≠ 0)
    (b : ℝ) (hb : b ∈ Set.Ioc 0 (j.w / 8)) :
    ∃ (p r : ℋ Probe) (A : Pt → Ten ℂ),
      Good j K b p ∧ Good j K b r ∧ Leading j K w i p r A ∧
      COn ⊤ A (j.arena ∩ (j.beam i).punct j.G j.w) ∧
      ∃ y, A x = Complex.ofReal ∘ t +
        Raw.symMul (Complex.ofReal ∘ grad4 (j.beam i).phase x) y := /-impl-/ by
  obtain ⟨v, hv⟩ := hj.scene
  have hV := hv.voice hj.deck
  have h₈ : 8*j.w ≤ 32*j.w := by price only [hv.pos]
  have hx₈ := Beam.punct_mono (show 0 ≤ 8*j.w by price only [hv.pos]) hx.2
  have h := (hv.beam i).mono h₈
  have he := (h.eikonal hx₈).self_of_nhds.2
  obtain ⟨z, y, e⟩ := target (hV.wave i x ⟨hx.1, hx₈⟩)
    ((h.metric (Beam.punct_tube hx₈)).self_of_nhds.eventually_temporal.self_of_nhds) he.1 he.2 ht
  have hd : Ev (b / 8 ∈ Ioc 0 (b / 8)) :=
    Ev.const_iff.mpr ⟨by price only [hb.1], le_rfl⟩
  obtain ⟨p, r, hp, hr, _, _, hl⟩ := play (K := K) hj i hb cv_const hd (.const _) (.const z) hv 0 hw
  refine ⟨p, r, packet v i (j.beam i).o (b/8) z, hp, hr, hl, ?_, y, ?_⟩
  · intro q hq
    have hq₈ := Beam.punct_mono (show j.w ≤ 8*j.w by price only [hv.pos]) hq.2
    have ha := hV.regular i q ⟨hq.1, hq₈⟩
    exact without_expected_type
      ((envelope_reg (b/8) (j.beam i).o _).comp q (h.dec_reg hq₈)).smul
        (blend.reg ha (contDiffAt_const (c := z)))
  · rw [packet, dec_nominal hv hx.2, envelope_center, one_smul, e]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probe
