module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.StripSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Digital

/-!
# Packet macro interfaces

## Static shear interface

In a frame where static words are placed in the default layout,
we can issue an exact lifted shear in offsets with dyadic strength
computed from the words. This contract is a version used in CK;
other users have slightly different contexts, precisions and
auxiliary header fields.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC

open Filter NC Macro

/-- Radius of offsets in static frame. -/
def radius (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (-0.8 * k.A)

/-- Allowable strength limit: large quadratic/cubic and small translation or constant. -/
def allowance (k : Knobs) (n degree : ℕ) : ℝ :=
  scaleL n ^ (if degree < 2 then -0.1 * k.A else 0.1 * k.A)

/-- Test domain: both initial and final offsets must be in range. -/
def domain {d : ℕ} (k : Knobs) (n : ℕ) (s : Shape d) (t : ℝ) : Set (Pairs d ℂ) :=
  {z | ‖z‖ ≤ radius k n ∧ ‖s.step (t : ℂ) z‖ ≤ radius k n}

/-- Denominator exponent `10 * n` in this interface. -/
def dy (n : ℕ) (m : ℤ) : ℝ := m / 2 ^ (10 * n)

variable {D : Dim} {A : CB.Alphabet D.d}

/-- Static shear contract.

`s` is public, `m` private. Contract length in tokens is the same as
a calibration strip. Memory is initially and finally blank.
-/
def Shear (E : CB.Engine A) (k : Knobs) : Prop :=
  ∀ (S : Setup D) (s : Job D → Shape D.d) (m : Priv D → ℤ),
    Runs .nc (Job.ctx D) s →
    Runs (.rate (k.lo 33000)) (Priv.ctx S k) m →
    (∀ᶠ p in (Priv.ctx S k).l, |dy p.n (m p)| ≤ allowance k p.n (s p.job).degree) →
    ∃ plan : Job D → Plan D.d,
      Index .nc (Job.ctx D) plan ∧
      (∀ᶠ j in (Job.ctx D).l, (plan j).length = k.stripLen j.n) ∧
      Exec (.rate (k.lo 32500)) (Priv.ctx S k)
        (fun p => E.fmt (k.width p.n)) (fun p => plan p.job)
        (fun p => domain k p.n (s p.job) (dy p.n (m p)))
        (fun p => ⟨0, CE.staticPlace k p⟩)
        (fun p => ⟨0, CE.staticPlace k p * (s p.job).lift (dy p.n (m p) : ℂ)⟩)

def ShearTheorem : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
    A.bands = CD.alphabet → E.Spec → ∀ᶠ k in hierarchy, Shear E k

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC

open Filter NC Macro

/-- Segment indices. -/
abbrev Seg (k : Knobs) := Fin k.segments

/-- Small parameter for interpolating one deletion. We interpolate
the blocks even at `δ ^ 2`, for small variation at `δ` later. -/
def δ (k : Knobs) (n : ℕ) : ℝ :=
  scaleL n ^ (-(k.lo 14500 / k.K))

def deletion (k : Knobs) (n : ℕ) (s : Finset (Seg k)) (x : Mask.State) : Mask.State :=
  (x.1, Mask.retain (k.segWidth n) sᶜ x.2)

/-- Packet radix value (`M`) and dyadic representation of its
actual displacement (in W units). -/
structure Packet where
  value (n : ℕ) (x : Mask.State) : ℝ
  num (n : ℕ) (x : Mask.State) : ℤ

namespace Packet

def disp (P : Packet) (k : Knobs) (n : ℕ) (x : Mask.State) : ℝ :=
  k.live n * P.value n x

structure Good (P : Packet) (k : Knobs) : Prop where
  runs_value {α : Type} {m : NC.Mode} {C : Ctx α} {n : α → ℕ} {x : α → Mask.State} :
    Runs m C n → C.Poly n → Runs m C x →
      RunsR m C (fun i => P.value (n i) (x i))
  runs_num {α : Type} {m : NC.Mode} {C : Ctx α} {n : α → ℕ} {x : α → Mask.State} :
    Runs m C n → C.Poly n → Runs m C x →
      Runs m C (fun i => P.num (n i) (x i))
  bound : ∀ᶠ n in atTop, ∀ x, |P.value n x| ≤ 1
  dyadic : ∀ᶠ n in atTop, ∀ x, P.disp k n x = dy n (P.num n x)
  erasable : ∀ᶠ n in atTop, ∀ x,
    ∃ g : (Seg k → ℝ) → ℝ,
      ABound 1 g 0 1 ∧
      ∀ s, P.value n (deletion k n s x) = g (Mask.mute (δ k n ^ 2) s)

/-- Translation in the first position axis. -/
def trans {d : ℕ} [NeZero d] (t : ℝ) : Lift d ℂ :=
  (Shape.lin (.inr 0)).lift (t : ℂ)

variable {D : Dim} {A : CB.Alphabet D.d}

/-- Packed seat. -/
def place (P : Packet) (E : CB.Engine A) (k : Knobs) (p : Priv D)
    (lane : Bool) (off mem : ℕ) (x : Mask.State) : Lift D.d ℂ :=
  CE.seat E k p lane off mem * trans (P.disp k p.n x)

/-- Convert a command to level units. -/
def action {d : ℕ} [NeZero d] (k : Knobs) (n : ℕ) (a : Cmd d) : Lift d ℂ :=
  Lift.rescale (Units.mk0 (k.h n : ℂ) (Complex.ofReal_ne_zero.mpr (grain_pos _ _).ne'))
    (a.elem (k.eta n : ℂ)).lift

def reach (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (-0.955 * k.A)

abbrev Machine (D : Dim) (k : Knobs) := Mask.Mealy k.segments (Cmd D.d)

variable {k : Knobs}

def flag (M : Machine D k) (x : Mask.State) : ℕ :=
  (M.emit x).isHatch.toNat

/-- Required nominal path at the given deck position. -/
def ExactPath (P : Packet) (E : CB.Engine A) (k : Knobs) (p : Priv D)
    (lane post : Bool) (off len : ℕ) (M : Machine D k)
    (x : Mask.State) (u : StrictPath E) : Prop :=
  u.On (Metric.closedBall 0 (reach k p.n)) (len * E.time (k.width p.n))
    (P.place E k p lane off (bif post then 0 else flag M x) x)
    (bif post then
      P.place E k p lane (off + len) (flag M (M.step x)) (M.step x) *
        action k p.n (M.emit x)
    else
      P.place E k p lane (off + len) 0 x)

variable {E : CB.Engine A}

/-- Interior data have interpolation on all nonmandatory segments.
In particular the tag does not change. We control variation (not
absolute size) because of cot. -/
def Locality (k : Knobs) (n : ℕ) (M : Machine D k) (C : ℝ)
    (u : Mask.State → StrictPath E) (ptr j : ℕ) : Prop :=
  ∃ t : Finset (Seg k), t.card ≤ 6 * k.K ∧
    ∀ x, x.1 = ptr → M.Valid x →
      ∃ g : (Seg k → ℝ) × Pairs D.d ℝ → Pairs D.d ℝ × ℝ,
        ABound 1 (fun y => g y - g 0) 0 C ∧
        ∀ s, Disjoint t s →
          let v := u (deletion k n s x)
          let a := (v.loc j).realPart
          v.tag j = (u x).tag j ∧
            ∀ z : Pairs D.d ℝ,
            (a.f (reach k n • z), a.cot (reach k n • z)) =
              g (Mask.mute (δ k n ^ 2) s, z)

abbrev machine (k : Knobs) (p : Priv D) (c : Mask.Controller (Cmd D.d)) : Machine D k :=
  c.machine k p.n Cmd.blank

/-- Live packet compiler contract. One can book either the pre or post
block at any public address and allow padding. As usual length and
address are measured in tokens, path length in slots. -/
def Compiles (P : Packet) (E : CB.Engine A) (k : Knobs) : Prop :=
  ∀ (S : Setup D) (lane post : Bool)
    (off len : Job D → ℕ)
    (c : Priv D → Mask.Controller (Cmd D.d)),
    Runs .nc (Job.ctx D) off →
    Runs .nc (Job.ctx D) len →
    (∀ᶠ j in (Job.ctx D).l, k.stripLen j.n ≤ len j) →
    Mask.Output (Priv.ctx S k) k Cmd.blank Cmd.hatch c →
    ∃ (ops : Job D → List (CB.Op A))
      (path : Priv D → Mask.State → StrictPath E) (C : ℝ),
      Index .nc (Job.ctx D) ops ∧
      (∀ᶠ j in (Job.ctx D).l, (ops j).length = len j) ∧
      (∀ {α : Type} {B : Ctx α} {p}, Ext (Priv.ctx S k) B p →
        ∀ {x}, Runs .nc B x →
          (∀ᶠ i in B.l, (machine k (p i) (c (p i))).Valid (x i)) →
          RunsPath (.rate (k.lo 31600)) B (fun i => path (p i) (x i))) ∧
      0 < C ∧
      ∀ᶠ p in (Priv.ctx S k).l,
        Deck E (p.job.boot k) lane (off p.job) (ops p.job) →
          let M := machine k p (c p)
          (∀ x, M.Valid x →
            ExactPath P E k p lane post (off p.job) (len p.job) M x (path p x)) ∧
          ∀ ptr j, j < len p.job * E.time (k.width p.n) →
            Locality k p.n M C (path p) ptr j

end Packet

def PacketTheorem : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
    A.bands = CD.alphabet → E.Spec →
    ∀ᶠ k in hierarchy, ∃ P : Packet, P.Good k ∧ P.Compiles E k

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC
