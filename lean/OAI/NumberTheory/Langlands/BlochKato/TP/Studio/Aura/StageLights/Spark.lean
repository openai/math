module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Ember
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Quarto
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Flare

/-!
# Palette gauge estimates
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.StageLights

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
include h

lemma glyph (U : Coef) :
    RR.DrawsIso (A.D.X U) (fun d => (A.paint U).W (rect d)) (A.glyph U) :=
  h.fixture.draws U

lemma mono (U : Coef) : Monotone (A.D.X U) :=
  (h.fixture.equipped.rect U).mono

variable {C : ℝ}

theorem mist (s : A.dye.Sane C) (m : ℕ) [NeZero m] :
    PrintOK A.b A.E (A.fixed.X (Coef.pair m)) m C (A.mist m) :=
  ⟨(s m).image (h.fixture.jacket _).iso (h.mono _)⟩

theorem flare (s : A.dye.Sane C) (m : ℕ) [NeZero m] :
    PrintOK A.b A.E (A.canvas m).W m C (A.flare m) :=
  ⟨(s m).image (h.glyph _) (h.mono _)⟩

lemma mist_mem (m : ℕ) [NeZero m] {d} (hd : Quarto A.P A.b d) {r} (hr : 1 ≤ r) :
    A.mist m d r ⊆ (A.fixed.X (Coef.pair m) d : Set _) :=
  (h.mist h.ok.choose_spec m).mem hd hr

theorem flare_to_mist
    {m : ℕ} [NeZero m] {d e} (hd : Quarto A.P A.b d)
    (f : Module.End A.E.R (A.fixed.M (Coef.pair m)))
    {g : (A.canvas m).W d →ₗ[A.E.R] (A.canvas m).W e}
    (comm : ∀ x (y : (A.canvas m).W d), A.eta _ x = y.val → A.eta _ (f x) = (g y).val)
    {B cost : ℝ} (pay : Expense A.E (A.flareW m d) (A.flareW m e) g B cost) :
    Expense A.E (A.mist m d) (A.mist m e) f B cost where
  one_le := pay.one_le
  nonneg := pay.nonneg
  le r hr := by
    apply Point.Force.h_le
    intro x hx
    have hy := (A.mem_flare _ _ _ x).mpr hx
    let y : (A.canvas m).W d := ⟨_,(h.flare h.ok.choose_spec m).mem hd hr hy⟩
    refine (Point.Force.of_h pay.nonneg (pay.le r hr) (x := y) hy).imp ?_
    intro t ht
    apply (A.mem_flare m e _ (f (t • x))).mp
    rw [comm _ (t • y)]
    · exact ht
    · rw [A.E.equivar_linearMap]
      exact (A.E.equivar_linearMap ((A.canvas m).W d).subtype _ y).symm

end Aura.StageLights

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
