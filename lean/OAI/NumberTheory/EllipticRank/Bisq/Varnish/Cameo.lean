module
public import OAI.NumberTheory.EllipticRank.Bisq.Varnish.Trial
public import OAI.NumberTheory.RankCircuits.Glaze.Ribbon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E : EC.Env}

namespace Relay
variable [s : Smelt z]
open Hearth

open Glaze

@[internal] def mount (a : Facade E) : Hue E :=
  ★(NumberField.InfinitePlace.mk a)

@[internal] def origin (v : Hue E) : Schema E :=
  packSec (fun r => ribbon v (rowLevel r)) (by legal)

@[internal] def stamp (E : EC.Env) : Passport E :=
  opack fun a => origin (mount a)

theorem stamp_drift (a : Facade E) (r x) :
    drift (stamp E a) r x = radius (stepLine E r (ribbon (mount a) (rowLevel r)) x) := by
  standardize; rfl

@[internal] def peel (F : Rule E) : Span E ⟶ᵢ Actor E :=
  opack fun i => F (mount (ifst i)) (isnd i)

@[internal] def castKey (F : Rule E) : Span E ⟶ᵢ Pixel E :=
  opack fun i => ipair (mount (ifst i)) (peel F i)

theorem peel_gobo (f : Fuel) (F : Rule z.E) :
    z.Gobo (castKey F)
      (s.pad.showreel (refresh s f (stamp z.E) (peel F))) := by
  apply s.show_gobo
  intro i j e
  rw [refresh_eval,refresh_eval]
  have h : peel F i = peel F j ∧ stamp z.E (ifst i) = stamp z.E (ifst j) := by
    standardize with e
    dsimp only at *
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact ⟨b,by rw [a]⟩
  rw [h.1,h.2]

theorem peel_drop {f : Fuel} (ok : f.OK) {r t} (has : f.Has r t)
    {F : Rule z.E} (flash : ∀ v, Glaze.Flash r t v (F v)) :
    z.Zdrop (remote s (stamp z.E) f) =
    z.Zdrop (s.pad.showreel (refresh s f (stamp z.E) (peel F))) := by
  refine refresh_drop _ (fun c => ?_)
  obtain ⟨k,x,e,small⟩ :=
    (flash (mount (hue c))).quiet (ifst c) (ifst (isnd (isnd c)))
  rw [refresh_dab _ _ _ _ (inset r k x)]
  · refine s.glossy.costed.whisper _ _ ok has k x ?_
    rw [stamp_drift]
    exact small
  · intro i
    rw [e _ (seat_tile ..) (by standardize; rfl)]
    standardize; rfl
