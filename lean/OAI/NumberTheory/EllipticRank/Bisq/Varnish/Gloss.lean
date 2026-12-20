module
public import OAI.NumberTheory.EllipticRank.Bisq.Varnish.Cameo
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Form
public import OAI.NumberTheory.RankCircuits.Glaze.Lights
public import OAI.NumberTheory.RankCircuits.Rocket.Satellite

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

open Glaze Archive.HaloLights Harp

/-- Precision drop and return to integral view (cf. RC.Glaze.Chain). -/
def returnTrip (z : Archive) : z.Z.Drop z.High where
  map x := z.walk (z.Zdrop x)
  legal := by
    change Legal (fun x hx => z.walk (z.Zdrop.map' x hx))
    legal
  le := z.Zdrop.le
  pair a b := by rw [z.walk.pair]; exact z.Zdrop.pair a b
  const t := by rw [z.Zdrop.const t,z.walk.embeds.const]
  add a b := by rw [z.Zdrop.add a b,z.walk.embeds.add]
  sup a b := by rw [z.Zdrop.sup a b,z.walk.embeds.sup]
  inf a b := by rw [z.Zdrop.inf a b,z.walk.embeds.inf]
  smul a t := by rw [z.Zdrop.smul a t,z.walk.embeds.smul]

@[implicit_reducible] def lacquer : z.Lacquer where
  satellite := remote s (stamp z.E)
  gala := returnTrip z
  stats_seed := ⟨z.box_seed.fits (by rtrop), (gobo z.seedCast).walk⟩
  satFits _ := remote_fit ..
  sat_cost ok := remote_cost _ _ ok
  sat_d sg := remote_d _ sg
  sat_tail sg := remote_tail _ sg
  sat_leak {f} ok := by
    refine f.total_uses _ _ (proxy z.E) fun r t h => ?_
    refine (proxy_frost r t (ok.cap h)).mono ?_
    rintro a ⟨F,flash,spots⟩
    unfold returnTrip
    dsimp only
    rw [peel_drop ok h flash]
    refine dark z a F spots ?_
    rw [show beam z F = z.scrKey (castKey F) by standardize; rfl]
    exact (peel_gobo f F).projected
