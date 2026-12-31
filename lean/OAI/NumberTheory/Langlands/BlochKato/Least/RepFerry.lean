module

public import OAI.NumberTheory.Langlands.BlochKato.Least.Ferry
public import OAI.NumberTheory.Langlands.RepEmbed

/-!
# Replica maps: base inclusion (a similarity), and
small-to-external inclusion (an isometry) with projection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN

namespace Least

variable {K : LabelKit} [ReplicaAPI] (d : PosReal) (G : Geo K)

def lower : Ferry G (replica d G) where
  lift x := repEmbed (n := 0) d x
  anchor A t := repEmbed_anchor d G A 0 t
  push e x := repEmbed_push (n := 0) d e x
  tens {A B} x y := by
    erw [← repEmbed_tens]
    exact congrArg _ (push_refl (x ⊗ₑ y)).symm

theorem lower_like : (lower d G).Like (d.val ^ 2) where
  scale {A} x y := by
    change dist (repEmbed (n := 0) d (A := A) x) (repEmbed (n := 0) d (A := A) y) ^ 2 = _
    erw [dist_repEmbed, repScale_zero, mul_pow]
    rfl

variable {G} {H : Geo K} (e : G.Embed H)
variable (ha : ∀ A t, e (anchor G A t) = anchor H A t)

include ha in
theorem upper_anchor (A t) :
    e.rep d (anchor (replica d G) A t) = anchor (replica d H) A t := by
  rw [← repEmbed_anchor d G A 0, e.rep_repEmbed, ha, repEmbed_anchor]

variable [FlipAPI]

def upper (swap : Swap G) (_ha : ∀ A t, e (anchor G A t) = anchor H A t) :
    Bridge (replica d G) (replica d H) where
  up := { lift := (e.rep d).app
          push := (e.rep d).map_push
          tens := (e.rep d).map_tens
          anchor := upper_anchor d e _ha }
  down := { lift := (e.rep d).project
            push := (e.rep d).project_push
            tens := e.project_tens swap
            anchor := by intro A t; rw [← upper_anchor d e _ha,(e.rep d).project_apply] }
  like := ⟨by simp⟩
  retract := (e.rep d).project_apply
  shrinks := (e.rep d).dist_project_le

end Least

end OAI.NumberTheory.Langlands.BlochKato
