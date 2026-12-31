module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Dial.Holds

/-!
# Basic consequences of dial transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Topology

namespace Cartridge

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {C : Cartridge μ L} {u : Ultrafilter ℕ} {F E : GField}
variable {w : ℝ} {a : μ → ℝ} {c : ℝ} {d : Dial μ}

variable {k : L} {m : ℝ}

lemma Tells.part (h : C.Tells u w a c) (F : GField) :
    C.TellsFor u F w a c := fun _ t => h _ t
lemma TellsAt.part (h : C.TellsAt u w a c k m) (F : GField) :
    C.TellsAtFor u F w a c k m := fun hd t => h _ t hd

lemma tells_of_frequently (h : ∃ᶠ F in atTop, C.TellsFor u F w a c) :
    C.Tells u w a c := by
  intro d t
  obtain ⟨_,hF,hd⟩ := (h.and_eventually d.eventually_over).exists
  exact hF hd t

lemma tellsAt_of_all (h : ∀ F, C.TellsAtFor u F w a c k m) :
    C.TellsAt u w a c k m := fun _ t _ hd => h _ hd t

lemma TellsFor.down (h : C.TellsFor u E w a c) (hF : F ≤ E) :
    C.TellsFor u F w a c := fun hd => h (hd.mono hF)

variable [Finite μ] [SceneAPI]

lemma TellsAtFor.down (h : C.TellsAtFor u E w a c k m)
    (hu : (u : Filter ℕ) ≤ atTop) (hF : F ≤ E) :
    C.TellsAtFor u F w a c k m :=
  fun hd t _ hp hw => (h (hd.mono hF) t (hp.mono hF) hw).down hu hF hp hd

lemma tellsAt_of_frequently (hu : (u : Filter ℕ) ≤ atTop)
    (h : ∃ᶠ F in atTop, C.TellsAtFor u F w a c k m) :
    C.TellsAt u w a c k m := by
  refine tellsAt_of_all fun F => ?_
  obtain ⟨_,hE,hF⟩ := (h.and_eventually (eventually_ge_atTop F)).exists
  exact hE.down hu hF

namespace TellsFor

variable (H : C.TellsFor u F w a c) (hu : (u : Filter ℕ) ≤ atTop)
include H hu

lemma rk_top :
    rk (⊤ : L) = c * (breadth 0 a * max w 0) := by
  have e := H (d := .const 0) trivial 0
  rw [Dial.pile_const hu] at e
  simpa using e

lemma low (hd : d.Over F) {t} (h : t ≤ d.ebb) : (C.eval d).ge t = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [H.rk_top hu, H hd, Dial.pile_low hu h]

lemma high (hd : d.Over F) {t} (h : d.flood w a < t) :
    (C.eval d).ge t = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [H hd, Dial.pile_high hu h, mul_zero, rk_bot]

omit hu [Finite μ] [SceneAPI] in
lemma gt_eq (hd : d.Over F) (t : ℝ) (ct : ContinuousAt (d.pile u w a) t) :
    (C.eval d).gt t = (C.eval d).ge t := by
  let := Ranked.metricSpace L
  have h₁ : Tendsto (fun s => rk ((C.eval d).ge s)) (𝓝[>] t)
      (𝓝 (rk ((C.eval d).gt t))) :=
    continuous_rk.continuousAt.tendsto.comp ((C.eval d).tendsto_ge_right t)
  have h₂ : Tendsto (fun s => rk ((C.eval d).ge s)) (𝓝[>] t)
      (𝓝 (rk ((C.eval d).ge t))) := by
    simp only [H hd]
    exact tendsto_const_nhds.mul ct.continuousWithinAt
  exact eq_of_le_of_rk_ge ((C.eval d).gt_le_ge t) (tendsto_nhds_unique h₂ h₁).le

lemma site_gt {i : μ} {x} (hx : (Dial.site i x).Over F) (t : ℝ) :
    (C.site i x).gt t = (C.site i x).ge t :=
  H.gt_eq hx t (continuous_pile_site hu w a i x).continuousAt

lemma pin_gt {q : Pin} (hq : 0 < q) (hq' : q.Through F) (t : ℝ) :
    (C.pin q).gt t = (C.pin q).ge t :=
  H.gt_eq (d := .pin q) hq' t (Dial.continuous_pile_pin hu hq).continuousAt

end TellsFor

end Cartridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
