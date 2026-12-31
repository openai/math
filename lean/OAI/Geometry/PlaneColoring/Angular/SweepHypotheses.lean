module

public import OAI.Geometry.PlaneColoring.Angular.Tone

/-!
# Interface isolating the geometric input for angular sweep rules

All fields are proved separately. In particular the blocker challenge
forces the existence of a pipe with some specified letter(s) as a
consequence of that letter's realization as a blocker.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD
open Filter _root_.Topology

def diagonal (t : Ty) (m : Mask) : Bool :=
  t.crown &&
    (m == 5 || m == 10 || (t == 1 && (m == 9 || m == 18 || m == 20)))

def blocker (t : Ty) (m n : Mask) : Bool :=
  if t == 3 then
    m == t.mark && n == t.mark
  else
    diagonal t m && diagonal t n && (t == 0 || !(m == n))

def nudge (a : Ang) (side : Bool) (e : ℝ) : Ang :=
  a + ↑(if side then e else -e)

/-- Realization of tone `t` by the corresponding quiet pipe. -/
def pad (q : Q) (t : Tone) : Bool :=
  !q.on && q.l == q.r && tone q false == t && tone q true == t && q == hush q.ty t

variable {H : Cover}

def Padding (s : Score H) : Prop :=
  ∀ {ι : Type} [Finite ι] (v : ι → View s) (a : Ang) (side : Bool),
    ∃ᶠ e in 𝓝[>] (0 : ℝ), ∀ i j,
      pad ((v i).pipe (shift (v i).f (nudge a side e) j))
        (tone ((v i).pipe (shift (v i).f a j)) (side ^^ (v i).f.rev))

class SweepHypotheses (s : Score H) : Prop where
  regular : RegularSigned s
  padding : Padding s
  challenge : ∀ (v : View s) (m n : Mask), blocker v.ty m n →
    ∃ z : Mask, (z = m ∨ z = n) ∧ ∃ t : ℝ, ∀ᶠ a : ℝ in 𝓝 t,
      (v.pipe a).l = z ∧ (v.pipe a).r = z ∧ ¬(v.pipe a).on

end OAI.Geometry.PlaneColoring.Angular
