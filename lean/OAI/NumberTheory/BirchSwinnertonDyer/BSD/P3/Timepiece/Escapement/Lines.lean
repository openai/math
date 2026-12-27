module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Batten
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sync

/-!
# Vertical variations at seam sources
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type} {i j k : I}

section

variable [DecidableEq I] {X Y : Fob p} {f : Prof p}
variable {s : Act → State p I} {w : Wet R p}

/-- A vertical variation at a spectator remains vertical at every source. -/
theorem Vertical.source (v : Vertical s k w) (hi : k ≠ i) (hj : k ≠ j) (q : Print X Y f) :
    Vertical (fun a => q.src i j (s a)) k w := by
  classical
  constructor
  · intro a
    simp only [Print.src, Print.light, State.rim_restore, State.rim_bend,
      State.rim_shade, _root_.ite_eq_right hi, _root_.ite_eq_right hj, v.rim]
    rfl
  intro a b
  constructor
  · simp only [Print.src, Print.light, State.seam_restore, State.seam_bend,
      State.seam_shade, State.live_shade, (v.solo a b).seam]
    rw [State.Live, State.Live, (v.solo a b).rim hi.symm, (v.solo a b).rim hj.symm]
  intro t ne
  simp only [Print.src, Print.light, State.rim_restore, State.rim_bend,
    State.rim_shade, (v.solo a b).rim ne]

end

namespace Drama

variable [R.World] [Fintype I] [LinearOrder I] (A : Drama R z c p n) (B : Block z I)
variable (X Y : Fob p) (f : Prof p)

theorem sync_runOn (hi : k ≠ i) (hj : k ≠ j)
    {s : Act → State p I} {w : Wet R p} (v : Vertical s k w)
    {a b : Act} (g : Hop (Cinema R) a b) :
    (A.sync B i j X Y f (s a)).push (A.runOn B v g) ≤ A.sync B i j X Y f (s b) := by
  rw [sync, Subobject.push_iSup]
  refine iSup_le fun q => ?_
  rw [← Subobject.image_comp,
    ← runOn_push _ _ (v.source hi hj q) v (fun _ => q.step ..)]
  exact (imageSubobject_comp_le ..).trans (A.step_le_sync ..)

/-- Spectator operations preserve the synchronized ideal. -/
theorem sync_lone (w : I → Wet R p) (hi : k ≠ i) (hj : k ≠ j)
    {a b : Act} {g : Hop (Cinema R) a b}
    {x y : I → Act} {l : Dance (Cinema R) x y} (h : Lone k g l) :
    (A.sync B i j X Y f (State.mount w x)).push ((A.production B w).fire l) ≤
      A.sync B i j X Y f (State.mount w y) :=
  A.lone_transfer B w g (fun s t k =>
    (A.sync B i j X Y f s).push k ≤ A.sync B i j X Y f t)
    (fun v => A.sync_runOn B X Y f hi hj v g) h

end Drama
end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
