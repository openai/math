module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Restore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Packet transfer (Stock)

Rules for the one-phase packet property `Packet`. Pullback by coordinate
changes converging in C³ near the point is OK: compose the phase,
transform the amplitude like the metric, preserving its size estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock

set_option autoImplicit false
public section
noncomputable section

open ER Filter
open scoped Accelerate

section
variable {K : Scale} {x : ℋ (X 4)} {x₀ : X 4}
    {φ : ℋ VecF} {φ₀ : VecF}

theorem cv_pull {g : ℋ TenF} {g₀ : TenF} {n : ℕ∞}
    (hf : CvJet (n + 1) φ x φ₀ x₀)
    (hg : CvJet n g (φ x) g₀ (φ₀ x₀)) :
    CvJet n (pullTen φ g) x (pullTen φ₀ g₀) x₀ := /-impl-/
  (hf.pull_metric (hg.clm unpackCLM)).clm packCLM

-- begin internal

private def amp (f : VecF) (V : X 4 × ℝ → Ten ℝ) (z : X 4 × ℝ) : Ten ℝ :=
  pullSym (jac f z.1) (V (f z.1, z.2))

private theorem pull_eqn (f : VecF) (V : X 4 × ℝ → Ten ℝ)
    (g : TenF) (k : ℝ) (ψ : ScalF) :
    pullTen f g - chirp k (ψ ∘ f) (amp f V) =
      pullTen f (g - chirp k ψ V) := by
  ext1
  simp only [Pi.sub_apply, chirp, amp, Function.comp_apply, pullTen_eq, map_sub, map_smul]

private theorem amp_sym
    {V : ℋ (X 4 × ℝ → Ten ℝ)} {θ m : ℋ ℝ}
    (hf : CvJet 3 φ x φ₀ x₀)
    (hV : K.g.Sym 2 V (φ x, θ) 1 m) :
    K.g.Sym 2 (amp φ V) (x, θ) 1 m := by
  have i : K.g.Drift 2 (fun z : X 4 × ℝ => z) (x, θ) 1 1 := .id
  have pf := i.fst.fits_one
  have hf' := pf.postSym (hf.lower (by decide)).sym.of_ordinary
  have hj := pf.postSym (CvJet.jacobian (k := 2) hf).sym.of_ordinary
  have hv := (hf'.drift.prodMk i.snd).fits_one.postSym hV
  unfold amp
  simpa only [pullSym_apply, mul_one, one_mul] using! ((hv.clm unpackCLM).pull hj).clm packCLM

variable {ψ : ℋ ScalF} {V : ℋ (X 4 × ℝ → Ten ℝ)}

private theorem Chirp.pull
    (hf : CvJet 3 φ x φ₀ x₀) (hc : Chirp K ψ V (φ x)) :
    Chirp K (ψ ∘ φ) (amp φ V) x := by
  rcases hc with hc | ⟨h, hh, hp, hv⟩
  · left
    evt [hc, hf.uc 3 (by decide)] with h hf'
    filter_upwards [hf'.continuousAt.eventually h] with z hz
    intro θ
    simp only [amp, hz, map_zero]
  exact .inr ⟨h, hh, hp.comp
    (hf.lower (by decide)).sym.of_ordinary.drift.fits_one, amp_sym hf hv⟩

-- end internal

end

namespace Packet

variable {D D' : ℋ (Set (X 4))} {y : X 4}
    {g g' : ℋ TenF} {g₀ g₀' : TenF}

/-- Criterion from a single oscillating phase in a neighborhood. -/
theorem chirping (K : Scale) (φ : ℋ ScalF) (V : ℋ (X 4 × ℝ → Ten ℝ))
    (h : ∀ᶠ z in nhds y, ∀ x : ℋ (X 4), Ev (x ∈ D) → Cv x z →
      Chirp K φ V x ∧ CvJet 2 (g - chirp K.val φ V) x g₀ z) :
    Packet g D g₀ y :=
  ⟨K, φ, V, h⟩

/-- Pullback by converging changes of coordinates. -/
theorem pull {φ : ℋ VecF} {φ₀ : VecF}
    (h : Packet g D g₀ (φ₀ y))
    (h₀ : ContinuousAt φ₀ y)
    (hc : ∀ᶠ z in nhds y, ∀ x : ℋ (X 4), Ev (x ∈ D') → Cv x z →
      CvJet 3 φ x φ₀ z ∧ Ev (φ x ∈ D)) :
    Packet (pullTen φ g) D' (pullTen φ₀ g₀) y := /-impl-/ by
  obtain ⟨K', w, v, h⟩ := h
  refine ⟨K', w ∘ φ, amp φ v, ?_⟩
  filter_upwards [hc, h₀ h] with z hc' hw
  intro x hx hxc
  obtain ⟨hf, him⟩ := hc' x hx hxc
  obtain ⟨ch, low⟩ := hw _ him hf.val
  refine ⟨ch.pull hf, ?_⟩
  simp_rw [pull_eqn]
  exact cv_pull hf low

theorem mono (h : Packet g D g₀ y)
    (hD : ∀ᶠ z in nhds y, ∀ x : ℋ (X 4), Ev (x ∈ D') → Cv x z → Ev (x ∈ D)) :
    Packet g D' g₀ y := by
  obtain ⟨K, w, v, h⟩ := h
  refine ⟨K, w, v, ?_⟩
  filter_upwards [h, hD] with z hz hz' x hx hc
  exact hz x (hz' x hx hc) hc

theorem congr (h : Packet g D g₀ y)
    (hc : ∀ᶠ z in nhds y, ∀ x : ℋ (X 4), Ev (x ∈ D) → Cv x z →
      CvJet 2 (g' - g) x (g₀' - g₀) z) :
    Packet g' D g₀' y := /-impl-/ by
  obtain ⟨k, w, v, h⟩ := h
  refine ⟨k, w, v, ?_⟩
  filter_upwards [hc, h] with z hz hv
  intro t ht htc
  obtain ⟨hv', low⟩ := hv t ht htc
  refine ⟨hv', ?_⟩
  simpa only [Pi.sub_apply, sub_add_sub_cancel, sub_add_cancel] using!
    (hz t ht htc).add low

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock
