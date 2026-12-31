module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Booster
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots.RootTrace
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Meter
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelBipro

/-!
Small bridge: from the A `scanner` in passive rooms (`Balanced`
interface; proved in `StageBalance`), to `meter` through roots.
Negative-or-zero centered trace on every regular cut.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var Pivot Mount

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]

def scanner (S : Stage M N C) (w : Ctx Noise) (E : N) : Meter (S.room w E) where
  d U := traceBill M w (S.g w E U) ((len C).sb U)
  reg := S.Regular w E

/-- Stage assumptions for A trace tracking. -/
structure Balanced (S : Stage M N C) : Prop where
  bot (w E) : S.Regular w E ⊥
  lo (w E) : (scanner S w E).d ⊥ = 0
  move {w E F} (u : Mor E F) : (scanner S w E).Flow (scanner S w F) (S.move w u)
  matched {w E} (m : Matching w) :
    let U : Sb (S.room w E) := (S.matched m).tensor ⊤
    S.Regular w E U ∧ (scanner S w E).d U = 0 ∧
      ∀ V ≤ U, S.Regular w E V → (scanner S w E).d V ≤ 0
  amp (F) {w E U} : S.Regular w E U →
    let V := (ampRoom S w E F).hom.push (U.tensor ⊤)
    S.Regular w _ V ∧ (scanner S w _).d V = (scanner S w E).d U * len C (S.amp F)

variable {S : Stage M N C} {w : Ctx Noise} {E F : N} {X Y : C}

def meter (a : Mor X (S.room w E)) := (scanner S w E).induced a

variable {σ : Type} [Finite σ]

lemma Roots.Valid.trace_eq {X : σ → C} {r : Roots S w X} (hr : r.Valid) (U) :
    r.trace U = (meter r.map).d U := by
  rw [Roots.trace, ← (len C).sb_push_monic hr.monic_map]
  rfl

namespace Balanced

open CategoryTheory.Langlands

variable (h : Balanced S) {a : Mor X (S.room w E)} {b : Mor Y (S.room w F)}
include h

lemma meter_bot : (meter a).reg ⊥ := by
  simpa only [meter, Meter.induced, Mor.push_bot, scanner] using h.bot w E

lemma meter_lo : (meter a).d ⊥ = 0 := by
  simpa only [meter, Meter.induced, Mor.push_bot] using h.lo w E

lemma flow {f : Mor X Y} {u : Mor E F} (hb : b.Monic)
    (hf : Fits (office S w) a b f u) :
    (meter a).Flow (meter b) f :=
  Meter.Flow.induced (h.move u) hb hf

lemma level {m : Matching w} (hr : a.range = (S.matched m).tensor ⊤) : (meter a).Level := by
  have hm := h.matched (E := E) m
  dsimp only at hm
  rw [← hr, ← Mor.push_top] at hm
  exact ⟨h.meter_bot, hm.1, h.meter_lo, hm.2.1,
    fun {_} hu => hm.2.2 _ (a.push_mono le_top) hu⟩

variable {X : σ → C} {r : Roots S w X}

lemma roots_level (hr : r.Valid) : (meter r.map).Level :=
  Meter.bipro_level (biproData X) h.meter_bot h.meter_lo
    (fun i => h.level (hr.range i))
    (fun i => h.flow hr.monic_map (r.incl i))
    (fun i => h.flow (hr.monic i) (r.proj i))

lemma trace_bot (hr : r.Valid) : r.trace ⊥ = 0 := (hr.trace_eq _).trans (h.roots_level hr).lo
lemma trace_top (hr : r.Valid) : r.trace ⊤ = 0 := (hr.trace_eq _).trans (h.roots_level hr).hi

lemma trace_nonpos (hr : r.Valid) {U} (hu : r.Regular U) : r.trace U ≤ 0 := by
  rw [hr.trace_eq]
  exact (h.roots_level hr).bound hu

variable [TensorExact C] (e : IsoA Y (S.amp F))

lemma amp_level (hr : r.Valid) : (meter (Booster.mount r.map e)).Level :=
  Meter.bipro_level ((tRight Y).mapBipro (biproData X)) h.meter_bot h.meter_lo
    (fun i => h.level (Booster.range (b := e) (hr.range i)))
    (fun i => h.flow (Booster.monic hr.monic_map)
      (Booster.fits (r.incl i) (.refl _)))
    (fun i => h.flow (Booster.monic (hr.monic i))
      (Booster.fits (r.proj i) (.refl _)))

lemma amp_meter (hr : r.Valid) {U} (hu : r.Regular U) :
    (meter (Booster.mount r.map e)).reg (U.tensor ⊤) ∧
    (meter (Booster.mount r.map e)).d (U.tensor ⊤) = r.trace U * len C Y := by
  rw [hr.trace_eq]
  simp only [meter, Meter.induced, Booster.pushes]
  rw [(len C).iso e]
  exact h.amp F hu

end Balanced

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
