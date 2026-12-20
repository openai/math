module
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Beat
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Anneal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

namespace Needle

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (n : Needle z)

open Cast

section
variable {f : Fire} {q : (f.chamber z).Pt → Prop}
variable (k : Arena.Kiln q) (b : z.RawBaking (fun v => q (f.shed z v)))

theorem tip_fits (f : Fire) (v) : (n.tips.showreel v).Fits f.g :=
  ((n.tips.pile v).plant_box 980 (by decide) (fun i => n.box_dot (v i))).fits (by rtrop [f.lo])

include k b in
theorem tip_heat (v) (u : Uniform v) : q (f.shed z (n.tips.showreel v)) :=
  (n.tips.pile v).heat k b (fun i => n.pure_dot (v i)) (fun i => n.box_dot (v i))
    (fun i j e => by rw [Pad.grain,Pad.grain,u i j e])

variable {n} (p : n.Cast)

theorem cell_fits (f : Fire) (x r j) : (p.cell x r j).Fits f.g :=
  (p.box_cell ..).fits (by rtrop [f.lo])

include k b

theorem cell_heat (x) (u : Uniform x) (r j) : q (f.shed z (p.cell x r j)) := by
  let D := f.shed z
  have c := cell_fits p f x
  have t := n.tip_fits f
  apply Anneal.heat f.lo k
    (fun r j => D (p.cell x r j))
    (fun i j => D (n.tips.showreel (noteFilm x i j)))
  · change Legal (fun r j => D.map' _ (c r j))
    legal
  · change Legal (fun i j => D.map' _ (t (noteFilm x i j)))
    legal
  · intro r j a
    rw [p.start x r j a,D.zero]
  · intro i j
    rw [feed_cell,D.add (c ..) (t ..)]
  · intro i u j h
    rw [p.branch_cell x i u j h]
    exact D.seg (c ..) (c ..) (by rtrop)
  · intro i j
    refine n.tip_heat k b _ ?_
    unfold Uniform at *
    standardize with u
    intro _ _ e; dsimp only; rw [u _ _ e]

theorem reel_heat (v) (u : Uniform v) : q (f.shed z (p.inkpad.showreel v)) := by
  rw [result,(f.shed z).add (cell_fits p ..) (n.tip_fits ..)]
  refine k.add (cell_heat k b p _ ?_ _ _) (n.tip_heat k b _ ?_)
  all_goals
    unfold Uniform at *
    standardize with u
    intro i j e; dsimp only; rw [u _ _ e]

end

def plate {n : Needle z} (p : n.Cast) : Plate z where
  horn := p.horn
  act := rfl
  wiped := p.silent
  pad := p.inkpad
  box := p.inkpad_box
  dab := p.dab
  heat _ _ k b := reel_heat k b p

end Needle

variable [z.Ukulele] [z.Paver] [z.PaverOK]

/-- Lower ramp. -/
theorem lower [z.main.C.FullStock] (r : z.CutRecord (ticket z.E)) :
    Nonempty (Plate z) := by
  obtain ⟨n⟩ := needle r
  obtain ⟨p⟩ := n.cast
  exact ⟨Needle.plate p⟩
