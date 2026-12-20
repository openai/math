module

public import OAI.NumberTheory.BSD.Cat.Env.Build
public import OAI.NumberTheory.BSD.Cat.Gen.API
import OAI.NumberTheory.BSD.Cat.Env.Filled
import OAI.NumberTheory.BSD.Cat.Env.Windows
import OAI.NumberTheory.BSD.Cat.Henkin.Envelope
import OAI.NumberTheory.BSD.C09.Chart.WindowTensor

/-!
# Building the abelian envelope

Replace the chart by its window chart. The latter already realizes all
needed subquotients, so `Filled` applies. There is an envelope via Henkin;
we restrict its realization to our original chart, maintaining generation.
For tensors use the warp between window charts, which gives the
exactness and mass hypotheses, and coherence by `Coherent.win`.
-/

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj Envelope

namespace Palette.TensorData

variable {G : Stage} [G.Full] [G.Tensor] [G.TensorFlat] [G.TensorVol]
  {P : Palette G} {D : Chart P} {T : P.TensorData}

private theorem reliable (h : T.Valid D) : T.Reliable D where
  toLegal := h.legal
  mass x y := (h.warp.grid x y).d_top
  satMono h' y := h.warp.satMono h' (D.satMono_id y)
  strictEpi h' y := h.warp.strictEpi h' (D.strictEpi_id y)

end Palette.TensorData

open Palette.TensorData

private theorem expand {G : Stage} [G.Full] [G.Tensor] [G.TensorFlat] [G.TensorVol]
    {P : Palette G} {D : Chart P} {T : P.TensorData} (h : T.Valid D) :
    ∃ W : D.domain.palette.Warp D.domain.palette D.domain.palette,
      T.WinTest W ∧ (T.win W).Reliable D.win := by
  obtain ⟨W, valid, full⟩ := h.warp.exists_win
  have k : T.WinTest W := ⟨full, valid.satMono, valid.strictEpi⟩
  exact ⟨W, k, reliable ⟨h.toCoherent.win k, valid⟩⟩

public theorem Envelope.buildGap [Generators] : BuildGap where
  build {G _ _ P _} D hs hc := by
    have : Nonempty D.domain.palette.Expr :=
      ⟨winExpr D (Classical.ofNonempty)⟩
    have h : D.win.Filled := by
      rintro ⟨X, w⟩ U hu
      exact ⟨_, _, _, _, D.satMono_sub le_rfl w U hu,
        D.strictEpi_quot le_rfl w U hu, U.range_incl, U.ker_proj⟩
    obtain ⟨C, _, -, ⟨M⟩⟩ := h.regular.envelope hs.win.seed (fun _ _ => inferInstance)
    obtain ⟨A, R, gen, tensor⟩ := h.build M (hc.windows _)
    have g : R.Generates := fun B =>
      let ⟨x, ⟨e⟩⟩ := gen B
      ⟨x, .of_iso e⟩
    refine ⟨A, R.unwin, g.unwin, ?_⟩
    intro _ _ _ inj T valid
    obtain ⟨W, k, validW⟩ := expand valid
    obtain ⟨U, good⟩ := tensor inj _ validW
    let := U.toTensor
    exact ⟨U, good.unwin k⟩

end OAI.NumberTheory.BSD
