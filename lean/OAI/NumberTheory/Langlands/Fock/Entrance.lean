module

public import OAI.NumberTheory.Langlands.Fock.Portal
public import OAI.NumberTheory.Langlands.Fock.Hotel

import OAI.NumberTheory.Langlands.Fock.LobbyProof
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri

/-! Pure integer coefficients admit the generator principle. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory DG

section

variable {E : Ac.{0}} {C : DGCat.{0}} [Stable C]

/-- Entrance from generators. -/
@[instance_reducible]
def enter (i : AF E C.triCat.ac) : E ⥤ C.Obj where
  obj x := C.triCat.unpack (i x)
  map g := (i.map g).untri
  map_id x := i.map_aid x
  map_comp f g := i.map_seq f g

instance (i : AF E C.triCat.ac) : (enter i).Additive where
  map_add := fun {_ _ f g} => i.map_add f g

end

namespace Venue

variable {E : Ac.{0}} [Abel E] {C : DGCat.{0}} [Stable C]
    {P : Price C.triCat} {r : Length E ℝ} {i : AF E C.triCat.ac}
    (h : Venue r P i)

include h

lemma vanishing (x y : E) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton ((C.hom ((enter i).obj x) ((enter i).obj y)).H n) := by
  have e := DGCat.Shift.targetTri C ((enter i).obj x) ((enter i).obj y) n
  suffices ∀ f : (enter i).obj x ⟶ C.triCat.shift ((enter i).obj y) n, f = 0 from
    ⟨fun _ _ => e.injective ((this _).trans (this _).symm)⟩
  rcases lt_or_gt_of_ne (show (n : ℝ) ≠ 0 by exact_mod_cast hn) with l|g
  · have b := (P.low_shift_int n).mpr (h.image y).2
    rw [zero_add] at b
    exact P.orth ((h.image x).1 l) b
  · have b := (P.high_shift_int n).mpr ((h.image y).1 (neg_neg_of_pos g))
    rw [neg_add_cancel] at b
    exact h.pure (h.image x).2 b

lemma generates : C.Generates (enter i).obj := by
  intro R t u
  exact P.heart_induction middle
    (fun X => by
      obtain ⟨x,⟨v⟩⟩ := h.onto (pure_center h.integral X.2)
      exact t.mid ((C.triCat.id₁ ((enter i).obj x)).ext.of_iso (.refl _) v (.refl _)) (u x) t.zero)
    (fun _ _ s => (t.susp s).symm)
    (fun _ _ _ _ k => t.mid k.2.2)

/-- Use Morita through the discrete coefficient category. -/
lemma portal [MoritaLaw] [QLinear E] : Portal (A:=C) (enter i) :=
  portal_of_pure _ (fun _ _ => ⟨fun _ _ e => h.faithful e,
    fun f => h.full (C.triCat.packMor f)⟩) h.generates h.vanishing

end Venue
end OAI.NumberTheory.Langlands.Fock
