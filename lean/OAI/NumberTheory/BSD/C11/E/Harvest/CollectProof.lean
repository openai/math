module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Collect
public import OAI.NumberTheory.BSD.C11.D.Bench.Spec
public import OAI.NumberTheory.BSD.C11.A.Bridge.GradeAPI
public import OAI.NumberTheory.BSD.C05.Frame.Output
public import OAI.NumberTheory.BSD.C05.Frame.StudioAPI
public import OAI.NumberTheory.BSD.C11.E.Conv.API
public import OAI.NumberTheory.BSD.C11.E.Init.API
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Seed
import OAI.NumberTheory.BSD.C11.E.Harvest.Ground
import OAI.NumberTheory.BSD.C11.E.Harvest.Sprout

/-!
# Collecting
-/

namespace OAI.NumberTheory.BSD.C11.E

open ShaFiniteness Walk D

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
  [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
  {S : InitialSeries C} {σ : ∀ n, (C n).KLin Kalg}
  {a : ℝ} {β : Set.Ioc (0:ℝ) 1}
  {F : ∀ n, Store (C n)}

lemma finish [Word.Coherence] [PreAmp.GardenAPI]
    (ha : 0 < a) (hb : β.val = a⁻¹)
    {R} (r : Stored R β a F) {p : PreAmp R} (h : p.Good σ)
    (i : ∀ n, (F n).Issued β) :
    ∃ T : RawW C, T.Good a β ∧ (∀ n, (F n).has (T.P n).S) ∧ ∃ g : T.Garden, g.Good σ :=
  ⟨R.pad, (r.pad i).good ha hb, (r.pad i).has, PreAmp.GardenAPI.exists_garden h
    (fun n => (r.blue n).vol)⟩

lemma grid (h : S.Good σ a β) (n) : (S.stage n).scene.Grid (σ n) :=
  ⟨(h.stage n).coherent, (h.stage n).integral, (h.stage n).scal, (h.stage n).lines⟩

public theorem collect [BuildBench] [GFrame.Extraction] [GFrame.Palette]
    [Word.Coherence] [AtlasGap] [Lines.PowerAPI] [BridgeGrade]
    [Germination] [PowGrid.ConvAPI] [PreAmp.GardenAPI] :
    Collect where
  get h _ has issued := by
    have ha := zero_lt_one.trans_le h.a
    obtain ⟨f, hf, α, y, warm⟩ := h.sprout
    have i := fun n => @issued (f n)
    obtain ⟨R, r, p, hp⟩ := warm.thresh ha (fun n => (h.stage (f n)).blue)
      (fun n => grid h (f n)) (fun n => has (f n)) i
    exact ⟨f, hf, finish ha h.beta r hp i⟩

end OAI.NumberTheory.BSD.C11.E
