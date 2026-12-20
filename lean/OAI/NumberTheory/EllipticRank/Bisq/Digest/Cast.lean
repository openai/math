module
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Relay
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Scene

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

variable {B : NSA.Obj.{0}} {X : Packet z.E ⟶ᵢ B}

theorem ray_dab (x : ThinArrow X) :
    s.pad.dab (z.penRay X) = s.pot.ray X := by
  change s.pad.dab (s.plus _) = _
  rw [s.plus_eq,s.chip,s.refill_light x]

theorem back_dab (x : ThinArrow X) :
    s.pad.dab (z.penBack X) = s.pot.back X := by
  change s.pad.dab (s.minus _) = _
  rw [s.minus_eq,s.chip,s.refill_dark x]

theorem mt_dab (t) :
    s.pad.dab (z.penMT t) = s.pot.mt t := by
  change s.pad.dab (s.land _) = _
  rw [s.land_eq,s.coat,s.rebake_beacon]

theorem shade_dab (m t) :
    s.pad.dab (z.penShadow m t) = s.pot.shade m t := by
  change s.pad.dab (s.veil _ _) = _
  rw [s.veil_eq,s.coat,s.rebake_mask]

theorem seed_dab (t) :
    s.pad.dab (z.penSeed t) = s.pot.seed t := by
  change s.pad.dab (s.spark _) = _
  rw [s.spark_eq,s.dab_fuse,s.rebake_beacon,s.refill_light (by brief)]
  rfl

theorem enact_dab (v : z.Cast) (q : OnEar z.E z.Ink) (h : ∀ a, v a = q (seen a)) :
    z.enact v = s.pad.dab q := by
  have eq : printFilm v = stageFilm q :=
    arr_ext fun i => by rw [print_eval,h,stageFilm_eval]; rfl
  rw [print,← s.pad.reel,eq]

theorem ray_pot (x : ThinArrow X) : z.ray X = s.pot.ray X :=
  (enact_dab _ _ (z.rayCast_apply X)).trans (ray_dab x)

theorem back_pot (x : ThinArrow X) : z.back X = s.pot.back X :=
  (enact_dab _ _ (z.backCast_apply X)).trans (back_dab x)

theorem scene_print (v : z.Cast) (c i) :
    scene (printFilm v) c i = v (seat c i) := by
  rw [scene_eval,print_eval,watch]
  simp

theorem scene_cast (v : z.Cast) (q : Tile → OnEar z.E z.Ink)
    (h : ∀ a, v a = q (ifst a) (seen a)) (c) :
    scene (printFilm v) c = q (ifst c) :=
  arr_ext fun i => by rw [scene_print,h,seat_tile,seen_seat]

theorem plays_cast (v : z.Cast) (q : Tile → OnEar z.E z.Ink)
    (h : ∀ a, v a = q (ifst a) (seen a))
    (t : Tile → z.Z.Pt) (k : ∀ b, s.pad.dab (q b) = t b) :
    s.pad.Sceneplays (z.enact v) (fun c => t (ifst c)) :=
  ⟨printFilm v,rfl,fun c => by rw [scene_cast v q h,k]⟩

theorem plays_ray (x : ThinArrow X) :
    s.pad.Sceneplays (z.ray X) (fun _ => s.pot.ray X) :=
  plays_cast _ (fun _ => z.penRay X) (z.rayCast_apply X) (fun _ => _) (fun _ => ray_dab x)

theorem plays_back (x : ThinArrow X) :
    s.pad.Sceneplays (z.back X) (fun _ => s.pot.back X) :=
  plays_cast _ (fun _ => z.penBack X) (z.backCast_apply X) (fun _ => _) (fun _ => back_dab x)

theorem plays_mt :
    s.pad.Sceneplays z.mt (fun c => s.pot.mt (ifst c)) :=
  plays_cast _ _ z.mtCast_apply _ mt_dab

theorem plays_shade (m) :
    s.pad.Sceneplays (z.shadowMT m) (fun c => s.pot.shade m (ifst c)) :=
  plays_cast _ _ (z.shadowCast_apply m) _ (shade_dab m)

theorem plays_seed :
    s.pad.Sceneplays z.seed (fun c => s.pot.seed (ifst c)) :=
  plays_cast _ _ z.seedCast_apply _ seed_dab
