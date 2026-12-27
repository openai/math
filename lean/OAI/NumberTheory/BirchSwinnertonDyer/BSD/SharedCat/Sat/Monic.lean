module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MotionDefs

/-! Motions into monic systems: comparing representatives. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.SharedCat
noncomputable section

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [IsDirectedOrder T] [Category* C]
variable {F G : T ⥤ C} [Sat.Monic G] {d e : T}

lemma Sat.app_eq_of_motion {f : Sat F G d} {g : Sat F G e}
    (h : f.motion = g.motion) {x y : T} (p : x + d ≤ y) (q : x + e ≤ y) :
    f.app x y p = g.app x y q := by
  obtain ⟨t, _, _, h⟩ := (motion_eq ..).1 h
  obtain ⟨z, r, s⟩ := directed_of (· ≤ ·) (x + t) y
  have := Monic.mono (F := G) (homOfLE s)
  rw [← cancel_mono (G.map (homOfLE s)), post, post]
  exact congrArg (fun f => f.app x z r) h

lemma Sat.admits_of_factor (f : Sat F G e) (p : d ≤ e)
    (h : ∀ x : T, ∃ g, g ≫ G.map (homOfLE (add_le_add_right p x)) = f.app x _ le_rfl) :
    f.motion.Admits d := by
  choose g hg using h
  let nat : F ⟶ translate d ⋙ G :=
    { app := g
      naturality := by
        intro x y u
        let v := homOfLE (add_le_add_right p y)
        have := Monic.mono (F := G) v
        change F.map u ≫ g y = g x ≫ G.map (homOfLE (add_le_add_left u.le d))
        rw [← cancel_mono (G.map v)]
        rw [Category.assoc, hg, pre, Category.assoc, ← G.map_comp]
        rw [show (homOfLE (add_le_add_left u.le d)) ≫ v =
              (homOfLE (add_le_add_right p x)) ≫ homOfLE (add_le_add_left u.le e)
              from Subsingleton.elim ..]
        rw [G.map_comp, ← Category.assoc, hg, post] }
  have eq : (ofAsNat nat).relax p = f := ext' fun x => hg x
  exact ⟨ofAsNat nat, by rw [← eq, relax_motion]⟩

end
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
