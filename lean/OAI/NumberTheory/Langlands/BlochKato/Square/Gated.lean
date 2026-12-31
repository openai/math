module

public import OAI.NumberTheory.Langlands.Mark.Action
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.Combinatorics.Langlands.RankAction

/-!
# Gate action in a predicate space

As for the Sym action on predicates, ensure the instance data is
unambiguous in any given context: if two spaces have definitionally
equal predicate types, use distinct type wrappers or definitionally
equal action data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Mark ArithmeticIntersections.Packet

/-- Marker gates as symmetries of the PP structure compatible with
arbitrary wire permutations. -/
class Gated (S : Space) where
  gate : Circuit → S.Hom S
  one {a} (x : S.pred a) : gate 1 x = x
  mul (c d) {a} (x : S.pred a) : gate (c*d) x = gate c (gate d x)
  len (c) {a} (x : S.pred a) : S.len (gate c x) = S.len x
  conj (g : Sym) (c d : Circuit)
    (h : ∀ q : Config, g • c q = d (g • q)) {a} (x : S.pred a) :
    g • gate c x = gate d (g • x)
  rename (s : Set Wire) (hs : s.Finite) (hm : ∀ w ∈ s, IsMarker w.tag)
    (g : Sym) (hg : ∀ w, w ∉ s → g • w = w)
    (c : Circuit) (h : ∀ q : Config, g • q = c q) {a} (x : S.pred a) :
    g • x = gate c x
  local_gate {s} (hs : Local s) {a} {x : S.pred a} (hx : Supports s x)
    (c : Circuit) (hc : Moves sᶜ c) : gate c x = x

namespace Gated

open Combinatorics.Langlands

variable (S : Space)

instance (a : Mat) : RankAction Sym (S.pred a) where
  mono g {_ _} h := inf_eq_left.mp (by
    change S.rename g _ ⊓ S.rename g _ = _
    rw [← (S.rename g).app_inf, inf_eq_left.mpr h]
    rfl)
  rk_smul g x := S.len_smul g x

variable [Gated S] {a : Mat}

instance : MulAction Circuit (S.pred a) where
  smul c x := gate (S := S) c x
  one_smul := one (S := S) (a := a)
  mul_smul := mul (S := S) (a := a)

instance : RankAction Circuit (S.pred a) where
  mono c {_ _} h := inf_eq_left.mp (by
    change gate (S := S) c _ ⊓ gate (S := S) c _ = _
    rw [← (gate (S := S) c).app_inf, inf_eq_left.mpr h]
    rfl)
  rk_smul := len (S := S) (a := a)

instance : Compatible (S.pred a) where
  conj := conj (S := S) (a := a)
  rename := rename (S := S) (a := a)

theorem gate_eq (c : Circuit) (x : S.pred a) : gate (S := S) c x = c • x := rfl

end Gated

end OAI.NumberTheory.Langlands.BlochKato.Square
