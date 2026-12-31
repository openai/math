module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Blip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Finite
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Ink

/-!
# Single-row recognition
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale

variable [Burst]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} {r : Radar K J} {A : Aura K}

lemma seam_row (h : A.Shines r.R) [r.R.Valid] {U : Coef} {x y : ℕ} (ne : x ≠ y)
    {e : Seam K} {p : ℕ} (read : r.Reads p e (r.comb p e))
    {v : Paint K} (rect : v.2 = 0)
    (hi : (A.P.bar A.b).High v)
    (hx : r.span p e ≤ A.fixed.bed.w v x) (hy : r.span p e ≤ A.fixed.bed.w v y)
    {z : A.D.M U} (hz : z ∈ A.D.X U v.1) :
    A.L.ink U z ∈ (A.P.bar A.b).sat (A.L.X U) (v - seam x y e) ↔
      z ∈ kernel A.D U x y e.Grip v.1 := by
  let c := r.comb p e
  have se : 0 ≤ e := fun t => (c.P.nonneg t).trans_eq (read.seam t)
  have ce : HasCompactSupport e := by
    rw [← show (c.P : TimeGroup K → ℝ) = e from funext read.seam]
    exact c.P.hasCompactSupport
  have loss : c.r ≤ r.span p e := le_abs_self _
  let S := A.fixed.signed U
  have eq : (A.P.bar A.b).sat (A.L.X U) (v - seam x y e) = S.J x y e.Grip v :=
    sat_sub_seam (h.fixture.decorated.signed U)
      (fun i => (A.D.pos i).le) (h.bright.ready.deck U) ne se ce
      hi.1 hi.2
      ((seam_mass read.seam).1.le.trans (read.ok.large.mass_le.trans (loss.trans hx)))
      ((seam_mass read.seam).2.le.trans (read.ok.large.dual.mass_le.trans (loss.trans hy)))
  rw [eq]
  rw [show v = Studio.rect v.1 from Prod.ext rfl rect]
  exact ink_J (h.fixture.jacket U) hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
