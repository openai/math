module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Dim
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
# Restrictions and loss

Restrictions of U will be arrows into U that cover the quiet part in a
split sense (`Ar.Large`). This condition enables entropy where imposition of
quiet on a probe costs its dimension while proper refinements at quiet
probes have infinite cost.

Loss of an arrow is dimension difference corrected for quiet fiber.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe

open Ar
open scoped ENNReal

variable {T K A : Type} [CommRing A] {P : Palette T K A} {U V W : Obj P}

@[ext] theorem Ar.ext {f g : Ar U V} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; cases h; rfl

def Ar.Quiet (f : Ar U V) : Prop := ∀ x, V.quiet (f.fn x)

def Ar.Large (f : Ar U V) : Prop :=
  ∀ {W} (g : Ar W V), g.Quiet → ∃ h : Ar W U, h.Quiet ∧ f.comp h = g

theorem Ar.Large.id : (Ar.id U).Large := fun g hg => ⟨g,hg,rfl⟩

theorem Ar.Large.comp {g : Ar V W} {f : Ar U V} (hg : g.Large) (hf : f.Large) :
    (g.comp f).Large := by
  intro I a ha
  obtain ⟨b,hb,rfl⟩ := hg a ha
  obtain ⟨c,hc,rfl⟩ := hf b hb
  exact ⟨c,hc,rfl⟩

theorem Ar.Large.includeFiber (f : Ar U V) : f.includeFiber.Large := fun g hg =>
  ⟨f.liftFiber g (fun _ => f.quiet (hg _)), hg, rfl⟩

theorem Ar.Large.fst : (fst U V).Large := fun g hg =>
  ⟨g.pair (Ar.zero _ _), fun _ => Obj.prod_quiet _ (hg _) (fun _ => P.quiet_zero), rfl⟩

/-- Split an arrow into the first coordinate and the residual arrow into
the second coordinate on the first quiet fiber. -/
def Ar.second (f : Ar W (U.prod V)) : Ar ((fst U V).comp f).fiber V :=
  ((snd U V).comp f).comp ((fst U V).comp f).includeFiber

theorem Ar.Large.second {f : Ar W (U.prod V)} (hf : f.Large) : f.second.Large := by
  intro I g hg
  let g' := (Ar.zero I U).pair g
  obtain ⟨a,ha,e⟩ := hf g' (fun _ => Obj.prod_quiet _ (fun _ => P.quiet_zero) (hg _))
  let f' := (Ar.fst U V).comp f
  exact ⟨f'.liftFiber a (fun _ => f'.quiet (ha _)), ha, congrArg (Ar.snd U V).comp e⟩

def fee (p : Obj P → ℝ) (f : Ar U V) : ℝ≥0∞ :=
  ENNReal.ofReal (p V + p f.fiber - p U)

namespace Valid
variable {p : Obj P → ℝ} (hp : Valid p)

include hp

theorem mono (f : Ar U V) (hf : f.Reflect) : p U ≤ p V := by
  have := hp.loss f
  rwa [hp.quiet (U := f.fiber) (fun x => hf _ (f.include_quiet x)), add_zero] at this

theorem fee_id : fee p (.id U) = 0 := by
  simp [fee, hp.quiet (U := (Ar.id U).fiber) (Ar.id U).include_quiet]

theorem fee_comp (g : Ar V W) (f : Ar U V) :
    fee p (g.comp f) ≤ fee p g + fee p f := by
  let a := g.pullFiber f
  have h : p a.fiber ≤ p f.fiber :=
    hp.mono (f.liftFiber ((g.comp f).includeFiber.comp a.includeFiber) a.include_quiet)
      (fun _ hx => hx)
  unfold fee
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith [hp.loss a]

theorem fee_quiet (f : Ar U V) (hf : f.Quiet) : fee p f = ENNReal.ofReal (p V) := by
  have e : p f.fiber = p U := le_antisymm
    (hp.mono f.includeFiber (fun _ hx => hx))
    (hp.mono (f.liftFiber (.id U) hf) (fun _ hx => hx))
  simp [fee,e]

theorem fee_include (f : Ar U V) : fee p f.includeFiber ≤ ENNReal.ofReal (p V) := by
  have e := hp.quiet (U := f.includeFiber.fiber) f.includeFiber.include_quiet
  exact ENNReal.ofReal_le_ofReal (by linarith [hp.loss f])

theorem fee_split (f : Ar W (U.prod V)) :
    fee p ((fst U V).comp f) + fee p f.second ≤ fee p f := by
  let a := (fst U V).comp f
  have h : p f.second.fiber ≤ p f.fiber :=
    hp.mono (f.liftFiber (a.includeFiber.comp f.second.includeFiber)
      (fun _ => Obj.prod_quiet _ (a.include_quiet _) (f.second.include_quiet _)))
      (fun _ hx => hx)
  unfold fee
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hp.loss _)) (sub_nonneg.mpr (hp.loss _))]
  exact ENNReal.ofReal_le_ofReal (by linarith [hp.prod U V])

end Valid

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe
