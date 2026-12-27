module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Launch

/-!
# Unambiguous solvability for branch removal

In a window, with positions for source and target stars and the hook,
we can pass through the zigzag between caps allowing the cost of the
removal. For the variant with a root mark (band readings), the last
check is no longer monic; but charging the fee a second time factors
through that check.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory


namespace WX

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)

variable [Nonempty W.α]

/-- The edge F is regular on the retained slot (and resulting slot blank). -/
lemma blank_F : (hy.box.toTray.cut h.needle.F).Blank := by
  exact h.blank_F_impl

/-- The leaf pin Z is regular on the retained slot. -/
lemma blank_Z : (hy.box.toTray.cut h.needle.Z).Blank := by
  exact h.blank_Z_impl


variable {a c : W.Cap}

/-- Local removal at arbitrary caps allowing the fee. -/
lemma fired (pay : a + h.cost ≤ c) :
    h.needle.Fired (hx.wireBox.boxE a) (hy.wireBox.boxE c) := by
  exact h.fired_impl pay


variable (v : W.Plc) {t u : W.Depth}

/-- Variant with root mark; separate length arguments for convenience. -/
lemma passR (pay : a + h.cost ≤ c) (len : t = u) :
    h.needle.Pass (hx.wireBox.boxR v a t) (hy.wireBox.boxR v c u) := by
  exact (h.readyR v pay len).toPass

variable (pay : a + h.cost ≤ c)
lemma gateR (len : t = u) :
    IsIso (h.passR v pay len).zig.gate := by
  exact h.gateR_impl v pay len

omit [Nonempty W.α] in
lemma le_more (c : W.Cap) : c ≤ c + h.cost :=
  le_add_of_nonneg_right h.cost_nonneg

lemma moreR (len : t = u) :
    ∃ g, (h.passR v pay len).zig.check ≫ g =
      (hy.wireBox.refinesR v u (h.le_more c)).hom := by
  exact h.moreR_impl v pay len (hy.wireBox.refinesR v u (h.le_more c)).sends

end BranchPose
end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
