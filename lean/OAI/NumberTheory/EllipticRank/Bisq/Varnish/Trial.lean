module
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Cast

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

/-- Which Schema to try at each Facade. -/
abbrev Passport (E : EC.Env) := Facade E ⟶ᵢ Schema E

def swipe (s : Smelt z) (f : Fuel) :
    Schema z.E ⟶ᵢ Tile ⟶ᵢ OnEar z.E (Ramp.Ink z.E) :=
  opack fun a => opack fun b => dress (glazeCoat z.E) (s.pot.enamel f a b)

theorem dab_swipe (f a b) :
    s.pad.dab (swipe s f a b) = s.pot.trial f a b := by
  rw [show swipe s f a b = dress (glazeCoat z.E) (s.pot.enamel f a b) by
    unfold swipe; standardize; rfl]
  exact s.coat _

/-- trial with actor rewrite -/
def refresh (s : Smelt z) (f : Fuel) (p : Passport z.E)
    (k : Span z.E ⟶ᵢ Actor z.E) : Film z.E (Ramp.Ink z.E) :=
  opack fun i => swipe s f (p (ifst i)) (ifst (k i)) (seen (k i))

variable (f : Fuel) (p : Passport z.E)

theorem refresh_eval (k i) :
    refresh s f p k i = swipe s f (p (ifst i)) (ifst (k i)) (seen (k i)) := by
  unfold refresh; standardize; rfl

def remote (s : Smelt z) (p : Passport z.E) (f : Fuel) :=
  s.pad.showreel (refresh s f p (actorTag z.E))

theorem plays_remote : s.pad.Sceneplays (remote s p f)
    (fun c => s.pot.trial f (p (hue c)) (ifst c)) := by
  refine ⟨_,rfl,fun c => ?_⟩
  dsimp only
  rw [← dab_swipe]
  refine congrArg s.pad.dab (arr_ext fun i => ?_)
  rw [scene_eval,refresh_eval,show actorTag z.E (watch c i) = seat c i by standardize; rfl,
    seat_tile,seen_seat,watch]
  simp

theorem refresh_dab (k : Span z.E ⟶ᵢ Actor z.E) (c) (R : Registry z.E)
    (e : ∀ i, k (watch c i) = actorShift (opack fun _ => R) (seat c i)) :
    s.pad.dab (scene (refresh s f p k) c) =
      s.horn.twist (advance R) (s.pot.trial f (p (hue c)) (ifst c)) := by
  rw [← dab_swipe,← s.twist]
  refine congrArg s.pad.dab (arr_ext fun i => ?_)
  have tile (x : Stroke z.E) (a) : ifst (actorShift x a) = ifst a := by standardize; rfl
  rw [scene_eval,refresh_eval,e,tile,seen_actorShift,seen_seat,seat_tile,bend_eval]
  rw [show (opack fun _ => R) (ifst c) = R by standardize; rfl,watch]
  simp

theorem refresh_fit (k) : (s.pad.showreel (refresh s f p k)).Fits gS :=
  (s.show_box _).fits (by rtrop)

theorem remote_fit : (remote s p f).Fits gS := refresh_fit ..

theorem remote_cost (ok : f.OK) :
    (remote s p f).d z.seed ^ 2 ≤ topS.res (f.debit z.E + U^1600) := by
  obtain ⟨_,c,_,h⟩ := (plays_remote (z:=z) f p).d_trap plays_seed
  exact (pow_le_pow_left₀ (Arena.Pt.d_nonneg ..) h 2).trans (s.glossy.costed.cost ok ..)

variable {f}

theorem remote_d {g} (h : f.Swing g) :
    (remote s p f).d (remote s p g) ≤
      topS.res (f.sigma g) + topS.res (f.sigma g/U^60 + U^530) := by
  obtain ⟨_,c,_,m⟩ := (plays_remote (z:=z) f p).d_trap (plays_remote g p)
  exact m.trans (s.glossy.costed.swing h _ _).1

theorem remote_tail {g} (h : f.Swing g) (t) :
    (remote s p f).tail (remote s p g) t ≤
      Normal.rtail (topS.res (f.sigma g)) t + topS.res (f.sigma g/U^60 + U^530) := by
  obtain ⟨c,m⟩ := (plays_remote (z:=z) f p).tail_trap (plays_remote g p) t
  exact m.trans ((s.glossy.costed.swing h _ _).2 t)

/-- If the whispers transport the repainting on each scene,
they transport through the creature globally. -/
theorem refresh_drop {k}
    (h : ∀ c, (s.pot.trial f (p (hue c)) (ifst c)).Near gS
      (s.pad.dab (scene (refresh s f p k) c))) :
    z.Zdrop (remote s p f) = z.Zdrop (s.pad.showreel (refresh s f p k)) := by
  have a : s.pad.Sceneplays (s.pad.showreel (refresh s f p k))
      (fun c => s.pad.dab (scene (refresh s f p k) c)) := ⟨_,rfl,fun _ => rfl⟩
  rw [z.Zdrop.eq_iff (remote_fit ..) (refresh_fit ..)]
  obtain ⟨_,c,_,m⟩ := (plays_remote f p).d_trap a
  rtrop only [h c,m]
