module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Colimit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Flare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Finite
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Ink
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Monic

/-!
# Identifying the rectangular ideal

For wide enough rectangles, a local Grip kernel identifies via binding
with sections vanishing along the seam. Taking an increasing union of such
kernels, this works already on every rectangle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {P : Packets K} {L : D.Binding P} {R : Rates K}
  {U : Coef} {d : ℕ →₀ Pole K} {i j : ℕ} {e : Seam K}

lemma localKernel_iff (h : L.Fixture R) (ready : L.fixed.stage.Ready) (ne : i ≠ j)
    (he : 0 ≤ e) (ce : HasCompactSupport e)
    (high : ∀ k, 0 ≤ D.b k + Pole.width (d k))
    (hi : e.mass ≤ D.b i + Pole.width (d i)) (hj : e.flip.mass ≤ D.b j + Pole.width (d j))
    {z} (hz : z ∈ D.X U d) :
    Lens.eta D.E.R _ (L.ink U z) ∈ (L.fixed.stage.F U).W (rect d - seam i j e) ↔
      z ∈ (D.rect U).J i j e.Grip d := by
  refine ((h.decorated.reveals U).eta_W _ _).trans ?_
  let S := L.fixed.signed U
  have eq : (P.bar D.b).sat (L.X U) (rect d - seam i j e) = S.J i j e.Grip (rect d) := by
    apply sat_sub_seam (h.decorated.signed U) (fun k => (D.pos k).le) (ready.deck U)
      ne he ce (P.null_rect d)
    · intro k; rw [Bed.w_rect]; exact high k
    · rw [Bed.w_rect]; exact hi
    · rw [Bed.w_rect]; exact hj
  change L.ink U z ∈ (P.bar D.b).sat (L.X U) _ ↔ _
  rw [eq]
  exact ink_J (h.jacket U) hz

open Filter

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma eventually_wide (D : Cadre K) (i : ℕ) (m : ℝ) :
    ∀ᶠ d : ℕ →₀ Pole K in atTop, m ≤ D.b i + Pole.width (d i) := by
  let p := Pole.pin K (m • Pin.H)
  have hw : Pole.width p = m := by simp [p, Pole.width_pin, Pin.width_H]
  filter_upwards [eventually_ge_atTop (Finsupp.single i p)] with d hd
  apply le_add_of_nonneg_of_le (D.pos i).le
  simpa only [Finsupp.single_eq_same, hw] using Pole.width_mono (hd i)

lemma colimitKernel_iff (h : L.Fixture R) (ready : L.fixed.stage.Ready) (ne : i ≠ j)
    (he : 0 ≤ e) (ce : HasCompactSupport e) {z} (hz : z ∈ D.X U d) :
    Lens.eta D.E.R _ (L.ink U z) ∈ (L.fixed.stage.F U).W (rect d - seam i j e) ↔
      z ∈ colimitKernel D U i j e := by
  have hh := (h.equipped.rect U).toRect
  rw [mem_colimitKernel hh]
  have t : ∀ᶠ v in atTop, Lens.eta D.E.R _ (L.ink U z) ∈
      (L.fixed.stage.F U).W (rect d - seam i j e) ↔ z ∈ (D.rect U).J i j e.Grip v := by
    filter_upwards [eventually_ge_atTop d, eventually_ge_atTop 0,
      eventually_wide D i e.mass, eventually_wide D j e.flip.mass] with v hv nn hi hj
    exact (mem_rect_sub_seam_iff (ready.weft U).toBasicWeft ne he ce hv
      (((h.draws U).draws d).mem hz)).trans
      (localKernel_iff h ready ne he ce (fun k => add_nonneg (D.pos k).le
        (Pole.width_nonneg (nn k))) hi hj (hh.mono hv hz))
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := t.exists
    exact ⟨v, hv.mp hz⟩
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw, le⟩ := (t.and (eventually_ge_atTop v)).exists
    exact hw.mpr (J_mono hh le hv)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
