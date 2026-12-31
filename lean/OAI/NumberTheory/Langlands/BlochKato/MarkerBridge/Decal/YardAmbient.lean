module

public import OAI.NumberTheory.Langlands.BlochKato.MarkerBridge.Yard
public import OAI.NumberTheory.Langlands.BlochKato.Ambient.Weave
import OAI.NumberTheory.Langlands.Mark.Register

/-!
# The stabilized external reference geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.MarkerBridge

open ArithmeticIntersections Packet Mega Mark EN Lab

open scoped Pointwise Ac

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
variable (m : MarkerBridge r M)
variable {a b : Word} {A B : Lab finiteKit} {z : Set Wire}
variable {c : Circuit}
variable [M.Quality] [LMS.CompletionTheory.{0}]
variable {v : M.S.Place} (s : Arith.Specialization v)
variable (d : PosReal)

variable (v)

/-- A system of local readings on the panel rows. -/
structure Decal (G : Geo finiteKit) where
  app {A : Lab finiteKit} : State G A → v.system (m.panel A)
  centered {A : Lab finiteKit} (x : State G A) : v.system.Centered (app x)
  dist_app {A : Lab finiteKit} (x y : State G A) : dist (app x) (app y) = dist x y
  zero (A : Lab finiteKit) : app (0 : State G A) = 0
  push {A B : Lab finiteKit} (e : Gate A B) (x : State G A) :
    app (push e x) = v.system.act (m.socket e) (app x)
  tens {A B : Lab finiteKit} (x : State G A) (y : State G B) :
    app (x ⊗ₑ y) = v.system.act (m.union A B) (v.system.mul (app x) (app y))

variable {m v} {G : Geo finiteKit} (i : m.Decal v G)

namespace Decal

def seat (p : Place A) (x : State G A) : m.Yard s d :=
  Yard.mk _ ((m.centered_mark s p _).mpr (i.centered x))

theorem ref_seat (p : Place A) (x : State G A) :
    (i.seat s d p x).ref = m.mark s p (i.app x) := rfl

variable [s.Good]

def weave :
    Ambient.Weave (X := m.Yard s d) Yard.tensor G d where
  app := i.seat s d
  dist_app p x y := by
    rw [Yard.dist_eq, ref_seat, ref_seat, (m.isometry_mark s p).dist_eq, i.dist_app]
  zero p := by
    apply Yard.ext
    rw [Yard.ref_zero, ref_seat, i.zero, mark_zero]
  on p x :=
    ⟨⟨p.finite,p.marker⟩,(Yard.holds_iff (.of_finite p.finite)).mpr (m.supports_mark s p (i.app x))⟩
  sends h _ := Yard.ext (m.drive_mark s h _)
  relabel p e x := by
    apply Yard.ext
    rw [ref_seat, ref_seat, i.push]
    exact m.mark_relabel ..
  tens p q h x y := by
    apply Yard.ext
    rw [Yard.ref_tensor, ref_seat, ref_seat, ref_seat, i.tens]
    exact (m.tensor_mark ..).symm

def ambient : Ambient (m.Yard s d) where
  tensor := Yard.tensor
  line := (i.weave s d).line

abbrev exterior : Geo finiteKit := (i.ambient s d).stab

variable {s d}

private theorem local_on {x : m.Yard s d} (hx : On z x) : Local z :=
  .of_finite hx.1.finite

private theorem supports_on {x : m.Yard s d} (hx : On z x) : Supports z x.ref :=
  Yard.supports_ref.mpr hx.2.1

private theorem apart_on {z'} {x y : m.Yard s d} (hx : On z x) (hy : On z' y)
    (h : Disjoint z z') : Apart x.ref y.ref :=
  ⟨_,_,local_on hx,local_on hy,supports_on hx,supports_on hy,h⟩

variable (s d)

theorem law : (i.ambient s d).Law where
  zero_sym := Yard.smul_zero
  zero_circuit := Yard.circuit_zero
  dist_sym := Yard.dist_smul
  dist_circuit := Yard.dist_circuit
  tensor_on hx hy _ :=
    ⟨hx.1.union hy.1,(Yard.holds_iff ((local_on hx).union (local_on hy))).mpr
      (Ref.supports_tensor ((supports_on hx).mono Set.subset_union_left)
        ((supports_on hy).mono Set.subset_union_right))⟩
  tensor_zero _ := Yard.ext (Ref.tensor_zero _)
  tensor_comm _ _ _ := Yard.ext (Ref.tensor_comm ..)
  tensor_assoc hx hy hz h k l :=
    Yard.ext (Ref.tensor_assoc (apart_on hx hy h) (apart_on hx hz k) (apart_on hy hz l))
  tensor_circuit _ hx hy h hc :=
    Yard.ext (m.drive_tensor (local_on hx) (local_on hy) h hc (supports_on hx) (supports_on hy))
  dist_tensor {a b x x' y y'} hx hx' hy hy' h := by
    change dist (x.tensor y) (x'.tensor y') ^ 2 = _
    rw [Yard.dist_eq,Yard.dist_eq,Yard.dist_eq,Yard.ref_tensor,Yard.ref_tensor,mul_pow,
      Ref.centered_dist_tensor_sq x.centered x'.centered
        ⟨a,b,local_on hx,local_on hy,(supports_on hx).prod (supports_on hx'),
          (supports_on hy).prod (supports_on hy'),h⟩]
    ring
  line_on := (i.weave s d).line_on
  line_zero := (i.weave s d).line_zero
  dist_line := (i.weave s d).dist_line
  line_tensor := (i.weave s d).line_tensor
  control := (i.weave s d).control

theorem line (p : Place A) (t) :
    (i.ambient s d).line p.wires t = i.seat s d p (anchor G A (t/d)) :=
  (i.weave s d).line_wires ..

theorem aligned : Ambient.Weave.Aligned (i.ambient s d) (i.weave s d) :=
  fun p t => i.line s d p t

abbrev project {A} : State G A → State (i.exterior s d) A :=
  Ambient.Weave.install (i.ambient s d) (i.weave s d)

end Decal

end OAI.NumberTheory.Langlands.BlochKato.MarkerBridge
