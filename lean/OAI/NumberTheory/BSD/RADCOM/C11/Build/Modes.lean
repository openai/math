module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Flat
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Translate
public import OAI.NumberTheory.BSD.RADCOM.C11.World.PSDTest
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Plane phases and tests in limit modes

For a word of modes, take the effective phase and the effective
positive semidefinite test. These vary continuously in the sense of
restricting modes along a Fubini ultrafilter.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open C11 Filter Topology

variable {G : QGroup} {I : Type} {ι : Type*}

namespace WaveCfg

def phase (u : Ultrafilter ι) (m : I → WaveMode G ι PProbe) : I → UQuat :=
  PProbe.qs (probes u PProbe.translate m)

variable [Fintype I] [DecidableEq I]

def test (β : Beta) (u : Ultrafilter ι) (m : I → WaveMode G ι PProbe) :
    β.Form (I × Fin 2) :=
  β.sq (PProbe.xs (probes u PProbe.translate m))

theorem test_nonneg (β : Beta) (u : Ultrafilter ι) (m : I → WaveMode G ι PProbe) :
    0 ≤ test β u m :=
  β.sq_nonneg _

end WaveCfg

section
variable [Fintype I] [DecidableEq I] [Nonempty I]
  {C : Sheet} [C.Tensor] {X : C.Ob} {β : Beta}

theorem C11.Plane.test_mode (w : Plane β X) (u : Ultrafilter ι) (m : I → WaveMode G ι PProbe)
    (A : (X.word I).Col) :
    ((w.phase (WaveCfg.phase u m)).lat A).test (WaveCfg.test β u m) =
      (w.words.chart (WaveCfg.probes u PProbe.translate m)).lat A :=
  congrArg (fun c => c.lat A) (w.test_sq _ _)

end

variable {κ : ι → Type*} {Ω : Type*}
  (u : Ultrafilter ι) (U : ∀ i, Ultrafilter (κ i))
  (z : ∀ i, κ i → Ω)

-- As in C12.Calibration.Run row_lim.
theorem ZSeq.tendsto_row_lim (x : ZSeq G Ω) :
    Tendsto (fun i => (x.comp (z i)).lim (U i)) u (𝓝 (x.lim (fubiniOn u U z))) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨t, ht, hc, h⟩ := exists_mem_nhds_isClosed_subset hs
  filter_upwards [fubiniOn.eventually.mp ((x.tendsto _).eventually_mem ht)] with i hi
  exact h (hc.mem_of_tendsto ((x.comp (z i)).tendsto (U i)) hi)

namespace WaveCfg

theorem tendsto_effective_q (m : WaveMode G Ω PProbe) :
    Tendsto (fun i => (effective (U i) PProbe.translate (m.comp (z i))).q) u
      (𝓝 (effective (fubiniOn u U z) PProbe.translate m).q) := by
  cases m with
  | blank | H => exact tendsto_const_nhds
  | V p x =>
      exact (p.continuous_translate_q.tendsto _).comp (x.tendsto_row_lim u U z)

theorem tendsto_effective_x (m : WaveMode G Ω PProbe) :
    Tendsto (fun i => (effective (U i) PProbe.translate (m.comp (z i))).x) u
      (𝓝 (effective (fubiniOn u U z) PProbe.translate m).x) := by
  cases m with
  | blank | H => exact tendsto_const_nhds
  | V p x =>
      exact (p.continuous_translate_x.tendsto _).comp (x.tendsto_row_lim u U z)

theorem tendsto_phase (m : I → WaveMode G Ω PProbe) :
    Tendsto (fun i => phase (U i) (fun j => (m j).comp (z i))) u
      (𝓝 (phase (fubiniOn u U z) m)) :=
  tendsto_pi_nhds.mpr fun j => tendsto_effective_q u U z (m j)

theorem tendsto_test (β : Beta) [Fintype I] [DecidableEq I] (m : I → WaveMode G Ω PProbe) :
    Tendsto (fun i => test β (U i) (fun j => (m j).comp (z i))) u
      (𝓝 (test β (fubiniOn u U z) m)) := by
  unfold test
  apply ((Energy.Form.continuous_sq (β.dims _) ()).tendsto _).comp
  exact tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp (tendsto_effective_x u U z (m j.1)) j.2

end WaveCfg
end OAI.NumberTheory.BSD.RADCOM
