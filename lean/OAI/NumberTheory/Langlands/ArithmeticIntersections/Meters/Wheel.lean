module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FilmSpot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Double

/-!
# Arbitrary repetition wire on a belt
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab Epoch

structure Wheel where
  lane : Type
  [finite : Finite lane]
  page : Lab finiteKit → Lab finiteKit
  read (X : Lab finiteKit) : page X ≃ (lane → X)

attribute [instance] Wheel.finite

namespace Wheel

@[instance_reducible] def mono (J : Type) [Finite J] : Wheel where
  lane := J
  page := Power J
  read _ := Equiv.refl _

@[instance_reducible] def stereo (J K : Type) [Finite J] [Finite K] : Wheel where
  lane := J × K
  page := Double J K
  read _ := ⟨fun w i => w i.1 i.2, fun w i j => w (i,j), fun _ => rfl, fun _ => rfl⟩

variable (f : Wheel)

def size : ℝ := Nat.card f.lane

lemma size_nonneg : 0 ≤ f.size := Nat.cast_nonneg _

def gate {X Y} (g : Gate X Y) : Gate (f.page X) (f.page Y) :=
  ⟨(f.read X).trans ((Equiv.piCongrRight fun _ => g.toEquiv).trans (f.read Y).symm), trivial⟩

def join (X Y) : Gate ((f.page X).prod (f.page Y)) (f.page (X.prod Y)) :=
  ⟨((f.read X).prodCongr (f.read Y)).trans
    (Shelf.Decor.zip.trans (f.read (X.prod Y)).symm), trivial⟩

lemma read_gate {X Y} (g : Gate X Y) (w i) :
    f.read _ ((f.gate g).toEquiv w) i = g (f.read _ w i) :=
  congrFun ((f.read Y).apply_symm_apply _) i

lemma read_join (X Y) (w i) :
    f.read _ ((f.join X Y).toEquiv w) i = (f.read _ w.1 i, f.read _ w.2 i) :=
  congrFun ((f.read (X.prod Y)).apply_symm_apply _) i

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
variable (X Y : Lab finiteKit)

def spin (x : r.Clip (fun _ => X)) : r.Clip (fun _ => f.page X) :=
  pull (fun _ => f.read X) (echo f.lane x)

open Measurements

lemma pull_spin (x : r.Clip (fun _ => X)) (s) {A : Type} [Finite A]
    (e : A → f.page X) :
    (f.spin X x s).pull e = ⨆ i, (x s).pull (fun w => f.read _ (e w) i) := by
  rw [spin, pull, ← State.pull_comp]
  exact pull_echo f.lane x s _

lemma spin_eq (x : r.Clip (fun _ => X)) (s) :
    f.spin X x s = ⨆ i, (x s).pull (fun w => f.read X w i) := pull_echo f.lane x s (f.read X)

lemma mono_spin (J : Type) [Finite J] (x : r.Clip (fun _ => X)) :
    (mono J).spin X x = echo J x :=
  funext fun _ => State.pull_id _

lemma stereo_spin (J K : Type) [Finite J] [Finite K] (x : r.Clip (fun _ => X)) :
    (stereo J K).spin X x = echo J (echo K x) := by
  funext s
  symm
  refine (State.pull_id _).symm.trans ((pull_echo J (echo K x) s id).trans ?_)
  erw [spin_eq, iSup_prod]
  exact iSup_congr (fun i => pull_echo K x s _)

lemma spin_heat (r : Epoch p N) (t : ℝ) :
    f.spin X (r.heat t) = r.heat t := by
  rw [spin,echo_heat,heat_pull]

lemma spin_gate (g : Gate X Y) (y : r.Clip (fun _ => Y)) :
    pull (fun _ => (f.gate g).toEquiv) (f.spin Y y) =
      f.spin X (pull (fun _ => g.toEquiv) y) := by
  funext s
  rw [pull, pull_spin]
  simp only [read_gate, spin_eq, pull, ← State.pull_comp]
  rfl

lemma spin_prod (x : r.Clip (fun _ => X)) (y : r.Clip (fun _ => Y)) :
    pull (fun _ => (f.join X Y).toEquiv) (f.spin (X.prod Y) (bothClip x y)) =
      bothClip (f.spin X x) (f.spin Y y) := by
  funext s
  simp only [bothClip, Cuts.twin, pull, pull_spin, State.pull_sup, ← State.pull_comp,
    read_join, iSup_sup_eq]
  rfl

lemma tame {m} {x : r.Clip (fun _ => X)} (hx : r.Tame m x) :
    r.Tame m (f.spin X x) :=
  (hx.echo _).pull _

lemma curve {m v} {x y : r.Clip (fun _ => X)} (hx : r.Curve m x y v) :
    r.Curve m (f.spin X x) (f.spin X y) (f.size * v) :=
  (hx.echo _).pull _

end Wheel

open Epoch
variable {p : ℕ} [Fact p.Prime] {N I : Type} [Finite I] {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C (Shelf I)} [L.Law]

variable (B : Belt I) (f : Wheel)

def Belt.serial (L : LabelCat C (Shelf I)) [L.Law] (X Y : Lab finiteKit) :=
  ((B.wire L).mulIso _ _).trans ((B.wire L).iso (f.join X Y))

namespace Stand
variable (w : Stand L r) (k : w.film.price.Recovery)

def printWheel (B : Belt I) (f : Wheel) (X : Lab finiteKit)
    (x : I → r.Clip (fun _ => X)) :=
  w.spot k B _ (fun i => f.spin X (x i))

namespace Scans

variable {w k} (X Y : Lab finiteKit)
variable {x : I → r.Clip (fun _ => X)} {y : I → r.Clip (fun _ => Y)}
variable (s : w.Scans k)
include s

lemma mul_wheel (hx : ∀ i, r.Tame (fun _ => 1) (x i))
    (hy : ∀ i, r.Tame (fun _ => 1) (y i)) :
    k.S.act (B.serial f L X Y) (k.S.mul (w.printWheel k B f X x) (w.printWheel k B f Y y)) =
      w.printWheel k B f (X.prod Y) (fun i => bothClip (x i) (y i)) := by
  unfold printWheel
  rw [Belt.serial, LMS.act_trans,
    s.mul_spot B _ _ (fun i => f.tame X (hx i)) (fun i => f.tame Y (hy i))]
  have h := s.gate_spot B (f.join X Y) (fun i => f.tame (X.prod Y) ((hx i).pair (hy i)))
  simpa only [f.spin_prod] using h

lemma gate_wheel (g : Gate X Y) (hy : ∀ i, r.Tame (fun _ => 1) (y i)) :
    k.S.act ((B.wire L).iso (f.gate g))
      (w.printWheel k B f X (fun i => pull (fun _ => g.toEquiv) (y i))) =
      w.printWheel k B f Y y := by
  simpa only [printWheel, f.spin_gate] using s.gate_spot B (f.gate g) (fun i => f.tame Y (hy i))

lemma dist_wheel {y : I → r.Clip (fun _ => X)} (hx : ∀ i, r.Tame (fun _ => 1) (x i))
    (hy : ∀ i, r.Tame (fun _ => 1) (y i)) {v : I → ℝ}
    (h : ∀ i, r.Curve (fun _ => 1) (x i) (y i) (v i)) :
    dist (w.printWheel k B f X x) (w.printWheel k B f X y) ^ 2 =
      f.size * (∑ᶠ i, (B.spool i).rate * v i) := by
  refine (s.dist_spot B _ (fun i => f.tame X (hx i)) (fun i => f.tame X (hy i))
    (fun i => f.curve X (h i))).trans ?_
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

lemma blank_wheel :
    w.printWheel k B f X (fun _ => r.blank) = 0 := by
  simpa only [printWheel, blank_eq, Wheel.spin_heat] using s.blank_spot B (f.page X)

lemma rank_wheel (hx : ∀ i, r.Tame (fun _ => 1) (x i)) :
    rk (w.printWheel k B f X x) = 0 :=
  s.rank_spot B _ (fun i => f.tame X (hx i))

end Scans
end Stand
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
