module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Load
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide

/-!
# Incidence geometry for the heavy seam

For a seam E of small first mass (plus first allowance), pad
in the second axis. Set up the incidence for E and a pin of
first mass d. The first wire can be taken to have small mass h
after subtracting the pin.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Fence
open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat

variable (p : Nat.Primes)


abbrev arch : Place ℚ := .infinite ratInf

def track (s d : ℝ) : Pole :=
  (-s) • Pole.atBase (.finite p) + (s + d) • Pole.atBase arch

@[simp] lemma mass_track (s d) : mass (track p s d) = d := by
  simp [track]

@[simp] lemma width_track (s d) : (track p s d).width = d := mass_track p s d

lemma track_mono (s) : Monotone (track p s) :=
  fun _ _ e => add_le_add le_rfl (smul_le_smul_of_nonneg_right
    (add_le_add le_rfl e) (Pole.atBase_nonneg _))

lemma track_add (s d a) :
    track p s (d+a) = track p s d + a • Pole.atBase arch := by
  unfold track; rw [← add_assoc,add_smul (s+d),add_assoc]

variable {I : Type} {u : I → ℝ}

def rail (s d : Ctrl u ℝ) : Ctrl u Pole :=
  ⟨fun i => track p (s i) (d i),
    ((Controlled.const ..).pole_smul s.expLin.neg).add
      ((Controlled.const ..).pole_smul (s.expLin.add d.expLin))⟩

lemma rail_mono (s : Ctrl u ℝ) : Monotone (rail p s) :=
  fun _ _ e i => track_mono p _ (e i)

@[simp] lemma mass_rail (s d : Ctrl u ℝ) : mass (rail p s d) = d :=
  Ctrl.ext (funext fun _ => mass_track ..)


abbrev Tw (u : I → ℝ) := Twist Bool (Ctrl u Pole) (Ctrl u Seam)

abbrev box (s d b : Ctrl u ℝ) : Tw u :=
  .unary false (rail p s d) + .unary true (rail p 0 b)

abbrev spike (a : Cut (Ctrl u ℝ)) : Cut (Ctrl u Pole) :=
  RefinesPole.pinCutCtrl Pole (fun _ => arch) (.const ..) a

abbrev peg (i : Bool) (a : Cut (Ctrl u ℝ)) : Cut (Tw u) :=
  unaryCut i (spike a)

lemma rail_add (s d : Ctrl u ℝ) (a : Cut (Ctrl u ℝ)) :
    rail p s (d + a.val) = rail p s d + (spike a).val :=
  Ctrl.ext (funext fun _ => track_add ..)

lemma box_mono (s : Ctrl u ℝ) {d d' b b'} (x : d ≤ d') (y : b ≤ b') :
    box p s d b ≤ box p s d' b' :=
  add_le_add (Twist.unary_mono _ (rail_mono p _ x)) (Twist.unary_mono _ (rail_mono p _ y))

lemma box_x (s d b : Ctrl u ℝ) (a : Cut (Ctrl u ℝ)) :
    box p s (d+a.val) b = box p s d b + (peg false a).val := by
  unfold box
  rw [rail_add,Twist.unary_add,add_right_comm]; rfl

lemma box_y (s d b : Ctrl u ℝ) (a : Cut (Ctrl u ℝ)) :
    box p s d (b+a.val) = box p s d b + (peg true a).val := by
  unfold box
  rw [rail_add,Twist.unary_add,← add_assoc]; rfl

abbrev wave (E : Cut (Ctrl u Seam)) : Cut (Tw u) :=
  seamCut false true E


lemma roomy (s d b : Ctrl u ℝ) (E : Cut (Ctrl u Seam))
    (x y) (h : Allowance E.val x y) (ix : mass E.val + x ≤ d)
    (iy : mass (rev E.val) + y ≤ b) :
    (box p s d b - (wave E).val).Wide := by
  let c (i j : Bool) := if i = j then 0 else if i then y else x
  rw [Twist.wide_iff]
  refine ⟨c, SeamTuple.Bill.mk_univ ?_, ?_⟩
  · rintro (_|_) (_|_) <;> simp [box,wave,c]
    · exact h
    · exact h.rev
  · intro i
    have ne : false ≠ true := by decide
    rw [SeamTuple.due_univ_eq_sum]
    cases i <;> simp [box,wave,Twist.width_pair ne,c,le_sub_iff_add_le']
    · exact ix
    · exact iy


structure Yard (u : I → ℝ) where
  s : Ctrl u ℝ
  d : Ctrl u ℝ
  b : Ctrl u ℝ
  h : Ctrl u ℝ
  hd : 0 ≤ d
  hb : 0 ≤ b
  hh : 0 ≤ h
  E : Cut (Ctrl u Seam)

namespace Yard

variable (k : Yard u)

abbrev src := box p k.s k.d k.b
abbrev out (y) := box p k.s k.h y
abbrev big (y) := box p k.s (k.h+k.d) y
abbrev gap := peg false ⟨k.d,k.hd⟩
abbrev wave := Fence.wave k.E

lemma d_big : k.d ≤ k.h+k.d := le_add_of_nonneg_left k.hh

lemma h_big : k.h ≤ k.h+k.d := le_add_of_nonneg_right k.hd

lemma src_le {y} (by' : k.b ≤ y) : k.src p ≤ k.big p y :=
  box_mono p _ k.d_big by'

lemma out_le (y) : k.out p y ≤ k.big p y :=
  box_mono p _ k.h_big le_rfl

lemma sub_gap (y) : k.big p y - k.gap.val = k.out p y :=
  sub_eq_of_eq_add (box_x p k.s k.h y ⟨k.d,k.hd⟩)

structure Fits (y : Ctrl u ℝ) : Prop where
  le : k.b ≤ y
  wide : (k.big p y - k.wave.val - k.gap.val).Wide
  guard : ∃ g, FrameRule k.wave k.gap g ∧ k.src p + g.val ≤ k.big p y

structure Cheap : Prop where
  short : Seam.Short u k.E.val
  cost : ∃ δ : I → ℝ, (∀ i, 0 < δ i) ∧ ExpLin u (fun i => (δ i)⁻¹) ∧
    ∀ i, mass (k.E.val i) + δ i ≤ k.h i


lemma fits (hk : k.Cheap) : ∃ y, k.Fits p y := by
  have cap : k.E.val.Capped := by
    obtain ⟨t,ht,s⟩ := hk.short
    exact ⟨t,ht,fun i z nz => (le_abs_self _).trans (s i z nz)⟩
  obtain ⟨g,G⟩ := RefinesPole.exists_costPin_ctrl Pole k.E cap
    (fun _ => arch) (.const ..) ⟨k.d,k.hd⟩
  obtain ⟨δ,pos,cheap,ok⟩ := hk.cost
  obtain ⟨l,r,allow,ix⟩ := k.E.val.exists_allowance_le pos cheap
  obtain ⟨y,hy,iy⟩ := exists_ge_ge (k.b + g.val) (mass (rev k.E.val) + r)
  refine ⟨y, (le_add_of_nonneg_right g.2).trans hy, ?_,
    peg true g,.costPin (by decide) G,?_⟩
  · rw [sub_right_comm, k.sub_gap]
    exact roomy p _ _ _ _ _ _ allow
      (fun i => (add_le_add le_rfl (ix i)).trans (ok i)) iy
  · simpa only [src,← box_y] using
      (box_mono p k.s k.d_big hy)

end Yard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Fence
