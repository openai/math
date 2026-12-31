module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
import all OAI.NumberTheory.Langlands.FundamentalCurve.LocalTower
import OAI.NumberTheory.Langlands.FiniteKernelEval
import OAI.NumberTheory.Langlands.FiniteOutside
import OAI.NumberTheory.Langlands.FiniteRegProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.ArtinBoundProof
import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveProof
import OAI.NumberTheory.Langlands.ArchTail
import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteTail
import OAI.NumberTheory.Langlands.Param.Sp

/-!
# Assembling the local-parameter spine
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve

open GlobalLanglandsGroup

theorem artinBound (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
    [MeasurableSpace K] [BorelSpace K] [Wave K] [Wave.Laws K] [PicardTrace K] :
    Wave.ArtinBound K :=
  Wave.artinBound_of_trace K (Wave.Laws.basic) (fun ι _ hs hc => PicardTrace.trace_one K ι hs hc)

theorem enoughLocal_of_exists
    [HavePrimeDistribution] [HaveWeilMap] [HaveWave] [HaveNoDiffusion]
    [HaveContact] [HavePicardTrace] [HavePicardWave] [Wave.FieldAPI]
    (existsLocal : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], ∃ L : FullLocal T.K,
      letI := L
      FullLocalLaws T.K ∧ FullLocalPicard T.K ∧ FullFiniteContact T.K ∧ FullArchContact T.K) :
    EnoughLocal := by
  let hl {B : Base} [B.Valid] (T : Tower B) [T.Valid] := towerFullLocal_spec T (fun _ => rfl) (existsLocal T)
  let param : EnoughParam :=
    { fullLocalLaws := fun T => (hl T).1
      fullLocalPicard := fun T => (hl T).2.1 }
  let finite {B : Base} [B.Valid] (T : Tower B) [T.Valid] := (hl T).2.2.1
  let arch {B : Base} [B.Valid] (T : Tower B) [T.Valid] := (hl T).2.2.2
  let moment {B : Base} [B.Valid] (T : Tower B) [T.Valid] := finiteMoment_of_decomp T.K Param.sum_spFactors
  let outside {B : Base} [B.Valid] (T : Tower B) [T.Valid] := finiteOutside T.K
  exact
   { finiteContact := finite
     archContact := arch
     fieldWave := fun T => fieldWaveContact T.K
     finiteTail := fun T => finiteContactTail T.K
     archNoZero := fun T => archNoZero_of_formula (K := T.K)
     artinBound := fun T => artinBound T.K
     moment := moment
     outside := outside
     reg := fun T _ _ => finiteReg_of_moment }


end OAI.NumberTheory.Langlands.FundamentalCurve
