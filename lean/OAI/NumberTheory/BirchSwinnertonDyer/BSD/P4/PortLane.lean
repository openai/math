module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinLane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StarPilot

/-!
# Lane pilots
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth


namespace Context

variable (C : Context)

abbrev buoyPilot (Y : Primary) (a : C.Coast) : (C.buoy Y a).QPilot :=
  (C.rock_valid a).pilot Y

variable {a b : C.Coast} {j r : ℝ}

lemma legal_cCoeff {Y Z : Primary} (f : Y ⟶ Z) (a : C.Coast) :
    Calm.Legal (C.buoyPilot Y a) (C.buoyPilot Z a) (C.cCoeff f a) :=
  (C.rock_valid a).legal_coeff f

lemma legal_cArr (Y : Primary) (h : a ≤ b) (e : a.center = b.center) :
    Calm.Legal (C.buoyPilot Y a) (C.buoyPilot Y b) (C.cArr Y h e) :=
  (C.rock_valid a).legal_steer (C.rock_valid b) (C.rock_steer h e) Y

lemma legal_cRemove (Y : Primary) (m : Paddle C.R.b) (h : a.Cover b j r m.w) :
    Calm.Legal (C.buoyPilot Y b) (C.buoyPilot Y a) (C.cRemove Y m h) :=
  (C.rock_run m h).legal_prune Y

end Context
namespace Basin


open Rope

variable (B : Basin) (D : Design) (Y : Primary) (v : Place ℚ)
variable {a b : Petal} {i : ℕ}

abbrev dotPilot (a : Petal) : (B.skiff D Y a).QPilot := B.buoyPilot Y (B.dot D a)

lemma legal_insert (h : a.Add b i) :
    Calm.Legal (B.dotPilot D Y a) (B.dotPilot D Y b) (B.insertLeaf D Y h) :=
  B.legal_cArr Y (B.graft D h).le (B.graft D h).center.symm

lemma legal_delete (h : a.Add b i) :
    Calm.Legal (B.dotPilot D Y b) (B.dotPilot D Y a) (B.deleteLeaf D Y v h) :=
  B.legal_cRemove Y (D.oar B v) (B.cover D v h)

lemma legal_tap (a : Petal) (i : ℕ) :
    Calm.Legal (B.dotPilot D Y a) (B.dotPilot D Y a) ((B.wheel D Y v).tap a i) := by
  unfold Wheel.tap
  split
  next h => exact (B.legal_delete D Y v (Petal.add h)).comp (B.legal_insert D Y (Petal.add h))
  · exact Calm.Legal.id _

lemma legal_spool (a : Petal) (l : List ℕ) :
    Calm.Legal (B.dotPilot D Y a) (B.dotPilot D Y a) ((B.wheel D Y v).spool a l) := by
  induction l with
  | nil => rw [Wheel.spool_nil]; exact Calm.Legal.id _
  | cons i l ih =>
    rw [Wheel.spool_cons]
    exact ih.comp ((Calm.Legal.id _).sub (B.legal_tap D Y v a i))


lemma legal_weight (a : Petal) :
    Calm.Legal (B.dotPilot D Y a) (B.dotPilot D Y a) (B.weight D Y v a) :=
  B.legal_spool D Y v a a.leaves.toList

variable {n : ℤ} (k : ℕ)

abbrev spurPilot (i : Center n) : (B.spur D Y k i).QPilot :=
  B.buoyPilot Y (B.land (D.P.cell k n i))

lemma legal_give_haul (i j : Center n) (e : Bool) :
    Calm.Legal (B.spurPilot D Y 0 i) (B.spurPilot D Y 0 j)
      (B.give D Y i ≫ B.haul D Y j e) := by
  by_cases h : i = j
  · subst j
    rw [give_haul]
    exact B.legal_weight D Y (Design.pay e) (.cell n i)
  rw [give_haul_ne _ _ _ _ h]
  exact Calm.Legal.zero ..

@[instance_reducible]
def hubLines (n) : Calm.Lines (fun i : Center n => B.spurPilot D Y 0 i) (B.hub D Y n) where
  enter i := B.give D Y i
  leave i := B.take D Y i
  total := B.take_total D Y n
  legal i j := B.legal_give_haul D Y i j false

@[instance_reducible]
def harborLines (n) : Calm.Lines (fun i : Center n => B.spurPilot D Y k i) (B.harbor D Y k n) where
  enter i := Calm.ι (B.spur D Y k) i
  leave i := Calm.π (B.spur D Y k) i
  total := Calm.total _
  legal i j := by
    by_cases h : i = j
    · subst j; rw [Calm.ι_π_self]; exact Calm.Legal.id _
    rw [Calm.ι_π_ne _ h]; exact Calm.Legal.zero ..


abbrev hubPilot (n) : (B.hub D Y n).QPilot := (B.hubLines D Y n).pilot

abbrev harborPilot (n) : (B.harbor D Y k n).QPilot := (B.harborLines D Y k n).pilot

abbrev lanePilot (n) : (B.lane Y n).QPilot := B.hubPilot D₀ Y n

abbrev pierPilot (n) : (B.pier Y k n).QPilot := B.harborPilot D₀ Y k n

lemma legal_give (i : Center n) :
    Calm.Legal (B.spurPilot D Y 0 i) (B.hubPilot D Y n) (B.give D Y i) :=
  (B.hubLines D Y n).legal_enter i

lemma legal_haul (i : Center n) (e : Bool) :
    Calm.Legal (B.hubPilot D Y n) (B.spurPilot D Y 0 i) (B.haul D Y i e) :=
  (B.hubLines D Y n).legal_of_enter (fun j => B.legal_give_haul D Y j i e)

lemma legal_take (i : Center n) :
    Calm.Legal (B.hubPilot D Y n) (B.spurPilot D Y 0 i) (B.take D Y i) :=
  B.legal_haul D Y i false

lemma legal_ι (i : Center n) :
    Calm.Legal (B.spurPilot D Y k i) (B.harborPilot D Y k n)
      (Calm.ι (B.spur D Y k) i) :=
  (B.harborLines D Y k n).legal_enter i

lemma legal_π (i : Center n) :
    Calm.Legal (B.harborPilot D Y k n) (B.spurPilot D Y k i)
      (Calm.π (B.spur D Y k) i) :=
  (B.harborLines D Y k n).legal_leave i


variable {Y} {Z : Primary}

lemma legal_spurCoeff (f : Y ⟶ Z) (k) (i : Center n) :
    Calm.Legal (B.spurPilot D Y k i) (B.spurPilot D Z k i) (B.spurCoeff D f k i) :=
  B.legal_cCoeff f _

lemma legal_hubCoeff (f : Y ⟶ Z) (n) :
    Calm.Legal (B.hubPilot D Y n) (B.hubPilot D Z n) (B.hubCoeff D f n) := by
  refine (B.hubLines D Y n).legal_of_enter (fun i => ?_)
  change Calm.Legal _ _ (B.give D Y i ≫ _)
  rw [give_coeff]
  exact (B.legal_spurCoeff D f 0 i).comp (B.legal_give D Z i)

lemma legal_harborCoeff (f : Y ⟶ Z) (k n) :
    Calm.Legal (B.harborPilot D Y k n) (B.harborPilot D Z k n)
      (Calm.diag (fun i : Center n => B.spurCoeff D f k i)) := by
  refine (B.harborLines D Y k n).legal_of_enter (fun i => ?_)
  change Calm.Legal _ _ (Calm.ι (B.spur D Y k) i ≫ _)
  rw [Calm.ι_diag]
  exact (B.legal_spurCoeff D f k i).comp (B.legal_ι D Z k i)

variable (Y)
variable {q r : ℝ}

/-- Horizontal identification. -/
def giveSlot (i : Center 1) (h : q ≤ r) :
    (B.spurPilot D Y 0 i).chart.K h ≅ (B.hubPilot D Y 1).chart.K h where
  hom := (B.legal_give D Y i).dmap h
  inv := (B.legal_take D Y i).dmap h
  hom_inv_id := (B.legal_give D Y i).dmap_pair h (B.legal_take D Y i) (B.give_haul_one D Y i false)
  inv_hom_id := (B.legal_take D Y i).dmap_pair h (B.legal_give D Y i) (B.haul_give_one D Y i false)

lemma zeroHubSlot (h : q ≤ r) (hn : n ≤ 0) :
    Limits.IsZero ((B.hubPilot D Y n).chart.K h) :=
  Calm.Legal.zero_K h _ (B.hub_zero D Y n hn)

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
