module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.HeardAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Brush
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Frequency
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Tuning

/-!
# Preparations for movement
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Pixel Scale _root_.Filter

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} {r : Radar K J} {I : ℕ → Type} {D : Dial K I}

def Dial.brush (D : Dial K I) (r : Radar K J) : Brush I K :=
  ⟨fun n i => r.comb (D.p n) (D.e n i)⟩

abbrev Dial.pin (D : Dial K I) (S : Finset (Place ℚ)) : HP I K :=
  HP.stamp S (D.index ^ cost)

lemma Heard.etches (s : Heard r D) (h : D.OK) :
    (D.brush r).Etches r.R D.E false (D.pin r.S) where
  nn := (h.envoy r.S).nonneg
  short := (h.envoy r.S).short
  pin := by
    refine HP.stamp_isPin _ (pow_nonneg ((draw_zero.le h.draw).mpr ?_) _)
    exact Eventually.of_forall (fun _ _ => Nat.cast_nonneg _)
  qp := s.qp.of_abs_le (Eventually.of_forall (fun _ _ => le_rfl))
  draw := by
    refine ((h.draw.pow cost).stamp (K := K) r.S).iff.mpr ?_
    filter_upwards [s.reads] with n rd i
    exact congrArg (Pole.pin K) (rd i).fee.symm
  ok := by
    filter_upwards [s.reads, h.edge.eventually, h.juiced.min] with n rd e p i
    rw [e]
    exact ⟨(rd i).ok, (rd i).seam, (rd i).loss.trans (blur_anti p), (rd i).side⟩

lemma Heard.read (s : Heard r D) (h : D.OK) {l : LieQuotient K} (rate : Rated r l) (i j) :
    (D.brush r).Reads (fun _ _ z => r.X z i j) := by
  filter_upwards [s.reads, h.juiced.min] with n rd p k
  refine ⟨(rate.letter i j).continuous, fun t z nz => ((rd k).sampled i j t z nz).trans ?_⟩
  exact div_le_div_of_nonneg_right (blur_anti p) (by norm_num)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
