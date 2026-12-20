module
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Film
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Flow

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits

namespace Needle.Cast

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {n : Needle z} (p : n.Cast)

variable (x : CoatFilm z.E)

private theorem fired_of (i : Beat) (j : Pipe) (f : ℕˢ → z.Z.Pt)
    (h : ∀ u, u < 2^full → p.cell x (jobRow i full) (socket u) = f u) :
    Fired full f (p.cell x (jobRow i 0) j) := by
  refine ⟨fun k u => p.cell x (jobRow i k) (dive j k u),
    ⟨by legal,fun {k u} l g => ?_⟩,
    by simp only [dive_start], fun u hu => by simp only [dive_end _ hu, h u hu]⟩
  rw [p.branch_cell x i k _ l,(dive_step _ l g).1,(dive_step _ l g).2]

theorem unison (t) (l : t ≤ breaths) (j : Pipe) :
    p.cell x (row t 0) j = p.cell x (row t 0) lip := by
  by_cases h : t = 0
  · have b : count (row t 0) = 0 := (count_row _ _ l).trans h
    rw [p.start _ _ _ b,p.start _ _ _ b]
  obtain ⟨i,rfl⟩ : ∃ i : Beat, t = hval i + 1 := by
    standardize with l h; exact ⟨⟨t-1,by omega⟩,by simp; omega⟩
  have e (u) := (p.fired_of x i u (fun a => p.cell x (jobRow i full) (socket a))
    (fun _ _ => rfl)).bake le_rfl
  exact (e j).symm.trans (e lip)

def coat (s : Sheet z.E) := p.cell (stageFilm s) last lip

@[legal] theorem legal_coat : Legal p.coat := by unfold coat; legal

theorem cook (s : Sheet z.E) :
    ∃ t : ℕˢ → z.Z.Pt, Legal t ∧ t 0 = 0 ∧ t breaths = p.coat s ∧
      ∀ i, i < breaths → Fired full (fun j => t i + n.chip (stripe s i j)) (t (i+1)) := by
  refine ⟨fun i => p.cell (stageFilm s) (row i 0) lip,by legal,
    p.start _ _ _ (count_row _ _ (by standardize; omega)),rfl,fun i l => ?_⟩
  obtain ⟨i,rfl⟩ : ∃ j : Beat, i = hval j := by standardize with l; exact ⟨⟨i,l⟩,rfl⟩
  refine p.fired_of _ i _ _ (fun u h => ?_)
  have e : noteFilm (stageFilm s) i (socket u) = stageFilm (stripe s (hval i) u) := by
    standardize with h
    push_cast at h
    funext
    simp [h,Nat.mod_eq_of_lt h]
  rw [feed_cell,p.unison _ _ l.le,e, Pad.reel]
  rfl

theorem silent : p.coat (opack fun _ => wash z.E) = 0 := by
  obtain ⟨t,lt,a,b,h⟩ := p.cook (opack fun _ => wash z.E)
  have e (i j) : stripe (opack fun _ => wash z.E) i j =
      opack (fun _ => blank z.E) := by standardize; funext; simp
  have d : (t breaths).d 0 ≤ (t 0).d 0 := by
    apply Legal.descend (f:=fun i => (t i).d 0) (by legal) (by trop)
    intro i l
    rw [← (h i l).bake le_rfl]
    simp only [e,n.blank_chip,Arena.Pt.add_zero_pt,bake_const le_rfl, le_refl]
  rw [a,Arena.Pt.d_self,b] at d
  exact (Arena.Pt.d_eq_zero ..).mp (le_antisymm d (Arena.Pt.d_nonneg ..))

def horn : Horn z.E z.Z where
  action := action z
  legal_action := by legal
  air := n.air
  legal_air := by legal
  mute := n.mute
  d_air := n.d_air
  tail_air := n.tail_air
  spin p _ m := n.spin p m
  keep_red := n.keep_red
  keep_blue := n.keep_blue
  click := n.click
  chip := n.chip
  legal_chip := by legal
  box_chip := n.box_chip
  hit_chip := n.hit_chip
  blank_chip := n.blank_chip
  act_chip := n.act_chip
  coat := p.coat
  legal_coat := by legal
  cook := p.cook

theorem dab (v) : p.inkpad.dab v = p.horn.voice v := by
  rw [← Pad.reel,result,
    show partOne (stageFilm v) = stageFilm (opack fun i => ifst (v i)) by standardize; rfl,
    show partTwo (stageFilm v) = stageFilm (opack fun i => isnd (v i)) by standardize; rfl,
    Pad.reel]
  rfl
