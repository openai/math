module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Clean
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.BoilerPrices

/-!
# Fee stability under model movements
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Wires.Frame
open ArithmeticIntersections Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d} {s : Scores A d.R} {R : Arith}

public lemma Agrees.clean {b : W.Boiler R} {ℓ : R.TorsionLength} {fee : d.R → ℝ}
    (ha : F.Agrees b ℓ fee) (h : F.Good s) (hb : b.Valid) (ht : b.Tensorial) (t : ℓ.Tariff)
    {σ g} (hg : F.Clean σ g) {x : d.R} (hx : s.rat x) : fee (g x) = fee x := by
  classical
  obtain ⟨w,f,rfl⟩ := h.cover x
  have hf := (h.pres w).rat_iff.mp hx
  obtain ⟨v,hv⟩ := P.exists_word (w.rows.image σ)
  obtain ⟨Y,i,p,hi,heq⟩ := hg w v (fun _ hj => hv.symm ▸ Finset.mem_image_of_mem _ hj)
  have hw := (W.whisker Y p).rat hf
  have hu := (W.transport hi hi).rat hw
  rw [heq, ha w _ hf, ha v _ hu,hb.fee_conj t hi hw,hb.fee_whisker ht t p hf]

end Wires.Frame

namespace Tower.Level
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] (L : T.Level) [L.TransversePrices]
variable [L.CoreScores] [L.Running]

public lemma transverseFee_clean {σ g} (hg : L.frame.Clean σ g)
    {x : B.model.R} (hx : L.score.rat x) : L.transverseFee (g x) = L.transverseFee x :=
  L.agrees_transverseFee.clean L.frame_good L.boiler_valid L.boiler_tensorial
    L.transverse_tariff hg hx

end Tower.Level
end OAI.NumberTheory.Langlands.FundamentalCurve
