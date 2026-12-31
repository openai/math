module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Bindery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Dime
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.VeilRows

/-!
# One feedback round in good standing
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Scale _root_.Filter Local

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {A : Aura K} {R : Rates K} (h : A.Shines R)
variable {G : ℕ → Globe} {g : A.D.Gnomon G} (m : A.L.Meridian g)
variable (p : ℕ) [Fact p.Prime] (x : ℕ)

def signal : A.Feedback p x where
  toToll := dime K x
  mDark := line m x dark
  mLight := line m x (light p)

include h in
theorem signal_ok (bal : g.Balanced A.dye) : (signal m p x).OK where
  dark := stroke m x dark
  light := stroke m x (light p)
  square n := m.natural x (record (G x) n) (flit p n)
  rows r _ := by
    refine h.veil_rows x _ ?_ r
    intro H hn qp
    obtain ⟨B, bq, be⟩ := play_gross h.toStageLights m bal x H hn qp
    refine ⟨B, bq, ?_⟩
    filter_upwards [be] with n he
    refine ⟨he.1, ?_⟩
    rintro a F ⟨rfl, rfl⟩ d hd -
    have e := he.2 (mg n) d hd
    have le : Raw.vol A.P A.b (paid d x n) / H n ≤
        (Raw.vol A.P A.b d + Raw.vol A.P A.b (paid d x n)) / H n :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_left (vol_nonneg A hd))
        ((by norm_num : (0:ℝ) ≤ 2).trans (hn n))
    exact ⟨e.one_le, e.nonneg.trans le, fun _ hu =>
      (e.le _ hu).trans (ENNReal.ofReal_le_ofReal le)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
