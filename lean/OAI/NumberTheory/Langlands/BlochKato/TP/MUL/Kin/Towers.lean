module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Budget
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Glacier
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Chorus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Cash
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Read
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll

/-!
Geometry inputs for quoting cuff windows on towers.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

variable {S : Finset (Place ℚ)} {q : Bells I} {l : LieQuotient K}

def tint (t : HT I) (α : TimeGroup K → ℝ) : Hue I K :=
  fun n i => cuffed (reps t n i) α

variable {t : HT I} {α : TimeGroup K → ℝ} {R : Rates K}
    {x y : ℕ} {E : HS I K} {r : HD I K}

omit [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K] in
lemma tint_cash (h : Letter l α) : Cash (tint t α) :=
  Cash.cuff (I := I) (f := fun _ _ => α) h.cash _

lemma tint_wall {b : Brush I K} {side} {fee} (etch : b.Etches R E side fee)
    (h : Letter l α) (read : b.Reads (fun _ _ => α)) (cue : Cue E t) :
    b.Reads (tint t α) ∧ ∀ᶠ n in uf.f,
      b.sample (fun _ _ => α) n = b.sample (tint t α) n := by
  apply Brush.Reads.change etch read
  apply cue.mono
  intro n g i
  refine ⟨continuous_cuffed h.continuous _, ?_⟩
  intro z hz
  have one := cuff_eq_one ((g i z hz.ne').trans (by norm_num))
  rw [tint, cuffed, one, one_mul]

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
lemma sounds (tax : Taxed l S) (tick : Tick S q) : Soundings l q :=
  ⟨tick.qp, tick.outside.mono fun _ h i => tax.good (h i)⟩

omit [SecondCountableTopology K] [HasContact K] in
lemma tower_cue (s : Soundings l q) (e : Envoy S x y E r) (cue : Cue E t) : Tower q t E where
  nn := e.nonneg
  short := e.short
  support := by
    filter_upwards [cue, s.good] with n g h
    intro i z hz
    exact (g i z hz.ne').trans (by linarith [(h i).tall])

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
lemma tower_zero : Tower q t (0 : HS I K) where
  nn := le_refl _
  short := HS.short_zero
  support := draw_zero.eventually.mono fun _ h i => by
    rw [h]
    exact fun _ hz => False.elim (lt_irrefl (0:ℝ) hz)

lemma Hall.sound_tower (H : Hall F) (s : Soundings l q) (t : HT I) (a b : HB I) :
    ∃ E : HS I K, Tower q t E ∧ Hails q a b E := by
  obtain ⟨E,_,_,h⟩ := H.tower.raise a b s (tower_zero (t := t)) tower_zero
  exact ⟨_,h⟩

lemma tint_tower (chorus : ChorusAPI R) (s : Soundings l q) (tower : Tower q t E)
    (h : Letter l α) :
    ∃ (fee : HP I K) (b : Brush I K), b.Etches R E false fee ∧ b.Reads (tint t α) ∧
      ∀ a, fee ⊓ ink K q a = 0 := by
  obtain ⟨o,fee,stage⟩ := chorus.stage s (α := fun _ : Unit => α) (fun _ => h)
    (Eventually.of_forall fun _ _ _ _ => ⟨0,by simp⟩)
    (c := fun _ : Unit => t) (P := fun _ => E) (fun _ => tower)
  exact ⟨_,_,stage.etch (),stage.reads () (),fun a => stage.apart a.2 (coin ..)⟩

lemma Hall.waive_envoy (H : Hall F) (tick : Tick S q) (e : Envoy S x y E r)
    (a b : Ink I) :
    F.Waive (pinPair K q x y a b) r := by
  obtain ⟨z,p,hz,rfl,d⟩ := e.exempt tick
  exact H.waive_pin hz (fun c => d _ c.2) _ _

lemma Hall.glacier (H : Hall F) (s : Soundings l q) (t : HT I) (ne : x ≠ y)
    {Q : Quote F → Prop}
    (tower : ∀ ⦃w⦄, Q w → ∃ E, Tower q t E ∧ w.K = {seam x y E})
    (all : ∀ ⦃E⦄, Tower q t E → ∃ w, Q w ∧ w.K = {seam x y E})
    (waive : ∀ ⦃w⦄, Q w → ∀ a b, F.Waive (pinPair K q x y a b) w.r)
    (refines : ∀ ⦃w w'⦄, Q w → Q w' → ∀ h, w.Refines w' h) :
    Glacier (ink K q) x y Q where
  waive hw := waive hw
  refines hw hw' := refines hw hw'
  wide a b := by
    obtain ⟨E,t,h⟩ := H.sound_tower s t a.1 b.1
    obtain ⟨w,hw,r⟩ := all t
    refine ⟨w,hw,?_⟩
    rw [r]
    exact H.port ne t.nn t.short h
  directed hw hw' := by
    obtain ⟨e,te,re⟩ := tower hw
    obtain ⟨f,tf,rf⟩ := tower hw'
    obtain ⟨g,eg,fg,tg,_⟩ := H.tower.raise 0 0 s te tf
    obtain ⟨w,wg,rg⟩ := all tg
    refine ⟨w,wg,?_⟩
    rw [re, rf, rg]
    exact ⟨CX.Roll.cover_smaller F x y eg te.nn, CX.Roll.cover_smaller F x y fg tf.nn⟩

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
