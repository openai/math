module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Peel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.PeelAccess

/-!
# The local formula for peeling a scalar spectator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log

variable {C : Context}

/-- Peel after coefficient push. -/
abbrev Dress.peelG (X Y Z : Dress C) (g : Glass C.R) :
    Knot (X.rawG g) (Y.rawG g) (Z.rawG g) :=
  (X.peel Y Z).push g.f

lemma Dress.Peel.tightG {X Y Z : Dress C} (h : Peel X Y Z) (g : Glass C.R) :
    (peelG X Y Z g).Tight :=
  h.tight.push _

namespace WX.Limb.PeelBox

variable {W : WX C} {L M : W.Limb} {g : Glass C.R}
variable {x : L.wx.Box} {y : M.wx.Box} {z : W.Box}
variable (b : L.PeelBox M x y z)

section
variable {X Y Z : Dress C} {i : W.α}
variable (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (hz : z.SeesG g i Z)

lemma ties : b.Ties hx hy hz (X.peelG Y Z g) := by
  unfold Dress.peelG; rw [Dress.peel_impl]; exact Dress.Kanon.ties hx hy hz b

lemma peelG_vec (v : Vec (x.secG g)) (w : Vec (y.secG g)) :
    (X.peelG Y Z g).vec (hx.vec v) (hy.vec w) = hz.vec (b.vec hx.blank hy.blank hz.blank v w) :=
  b.ties hx hy hz v w

lemma peel_vec (hx : x.Sees i X) (hy : y.Sees i Y) (hz : z.Sees i Z)
    (v : Vec x.sec) (w : Vec y.sec) :
    (X.peel Y Z).vec (hx.vec v) (hy.vec w) = hz.vec (b.vec hx.blank hy.blank hz.blank v w) :=
  b.ties hx hy hz v w

end

variable {X Y Z : W.α → Dress C}

section
variable (hx : x.CapturesG g X) (hy : y.CapturesG g Y) (hz : z.CapturesG g Z)

lemma vpIso_peelG (i) :
    VP.knot (b.vpIso hx hy hz) i = (X i).peelG (Y i) (Z i) g :=
  b.vpIso_knot hx hy hz ((b.peel (hx.sees i) (hy.sees i) (hz.sees i)).tightG _)
    (b.ties _ _ _)

include b in
/-- Strictness iff tameness of the explicit peeling change on coordinates. -/
lemma strict_iffG (tx : hx.Strict) (ty : hy.Strict) :
    hz.Strict ↔ Knot.Tame g.plot W.b (fun i => (X i).peelG (Y i) (Z i) g) := by
  rw [← funext (b.vpIso_peelG hx hy hz)]
  exact ⟨VP.knot_tame _ tx ty,
    fun k => VP.Saturated.concrete hz.saturated (VP.relaxed_of_knot _ tx ty k)⟩

end

variable (hx : x.Captures X) (hy : y.Captures Y) (hz : z.Captures Z)

lemma vpIso_peel (i) :
    VP.knot (b.vpIso hx hy hz) i = (X i).peel (Y i) (Z i) :=
  b.vpIso_peelG hx hy hz i

include b in
lemma strict_iff (tx : hx.Strict) (ty : hy.Strict) :
    hz.Strict ↔ Knot.Tame C.R.plot W.b (fun i => (X i).peel (Y i) (Z i)) :=
  b.strict_iffG hx hy hz tx ty

end WX.Limb.PeelBox
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
