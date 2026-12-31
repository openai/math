module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondConicVoice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Reading the leading order of the focal construction

Interface on top of the standard estimates, for a high-order injection
(Carve variant with focus). Besides standard estimates these are:

* profile change localized to tail patches and small;
* leading regular beam amplitude on any fixed packet piece;
* sharpened focal-point estimate, with leading wave given by vertex
  synthesis;
* dependence on parameters (continuity modulo negligible errors).

Regular beam amplitude here is only tested in the reference echo.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open Veil Aug ER

variable {c : Source.Config} {j : Job c}

def Job.insertTick (j : Job c) : Tick := ⟨j.order, false⟩

variable (v : j.Venue) (K : Scale)

def Job.Venue.chord (u : Harp j) (i : j.Id) (z : Pt × ℝ) : Ten ℝ :=
  fun m => (∑ r ∈ j.insertTick.tones,
    r.cis z.2 * v.strum u i r.k z.1 m).re

def Job.Venue.center (freq : ℝ) (u : Harp j) (i : j.Id) : TenF :=
  Corner.profile freq j.insertTick (v.tip u i) ∘ (j.beam i).a.localize

local notation "k" => K.val
local notation "size" => (a k ^ j.order)
local notation "tiny" => (size * a k ^ (1/4 : ℝ))

structure Lead (u : ℋ (Harp j)) (p : ℋ (Play c)) : Prop where
  support : Ev (tsupport (p.profile - j.base.profile) ⊆ ⋃ i, v.patch i (32 * j.w))
  msg (x : ℋ (X 3)) :
    K.g.Sym ⊤ (p.profile - j.base.profile) x (fun _ => k) size
  image : ∃ f : ℋ Image, Resolves j K p f ∧
    ∀ (i : j.Id) (x : ℋ Pt) (θ : ℋ ℝ),
      j.Optic x → Ev (x ∈ (j.beam i).tube j.G j.w) → (∃ x₀ ∈ j.arena, Cv x x₀) →
      K.g.Sym ⊤ (f.V - size • v.chord u i) (x, θ) 1 tiny
  center (i : j.Id) (x : ℋ Pt) (_ : Cv x (j.vertex i))
      (_ : Ev (radius ((j.beam i).a.localize x) ≤ a k ^ 3)) :
    K.g.Sym ⊤ (p.pull - j.base.pull - size • v.center k u i) x (fun _ => k) tiny
  outer (i : j.Id) (x : ℋ Pt) (_ : Cv x (j.vertex i))
      (_ : Ev (a k ^ 3 ≤ radius ((j.beam i).a.localize x))) :
    K.g.Sym ⊤ (p.pull - j.base.pull) x (fun _ => k) tiny

variable {N : ℕ}

def Harp.mix (u : Fin N → Harp j) (z : X N) : Harp j :=
  ∑ i, z i • u i

/-- Very weak continuity requirement (no derivative bounds, and
negligible jumps allowed). -/
def Together (j : Job c) (K : Scale) (p : ℋ (X N → Play c)) : Prop :=
  ∀ z z' : ℋ (X N), Ev (‖z‖ ≤ 1) → Ev (‖z'‖ ≤ 1) → K.Negl (z - z') →
    (∀ x : ℋ (X 3), K.Negl ((p z).profile x - (p z').profile x)) ∧
    (∀ t : ℋ ℝ, K.Negl ((p z).slots t - (p z').slots t)) ∧
    (∀ x : ℋ Pt, Ev (x ∈ j.arena) → K.Negl ((p z).pull x - (p z').pull x))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
