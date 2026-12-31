module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scene
public import OAI.NumberTheory.Langlands.Mark.Action
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Support

/-!
# Gate action on families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

variable {D : DivSys}

open ArithmeticIntersections.Packet Mark

/-- Marker gates as symmetries of the family lattice. -/
class Gates (F : Fam D) [Scene F] where
  gate : Circuit →* F.Aut
  conj (g : Sym) (c d : Circuit)
    (h : ∀ q : Config, g • c q = d (g • q)) (x : F) :
    g • (gate c) x = (gate d) (g • x)
  rename (s : Set Wire) (hs : s.Finite) (hm : ∀ w ∈ s, IsMarker w.tag)
    (g : Sym) (hg : ∀ w, w ∉ s → g • w = w)
    (c : Circuit) (h : ∀ q : Config, g • q = c q) (x : F) :
    g • x = (gate c) x
  local_gate {s} (hs : Local s) {x : F} (hx : Supports s x)
    (c : Circuit) (hc : Moves sᶜ c) : (gate c) x = x

variable (F : Fam D) [Scene F] [Gates F]

abbrev Fam.gate : Circuit →* F.Aut := Gates.gate

instance : MulAction Circuit F where
  smul c x := (F.gate c) x
  one_smul x := by change (F.gate 1) x = x; rw [map_one]; rfl
  mul_smul c d x := by change (F.gate (c*d)) x = _; rw [map_mul]; rfl

instance : Compatible F where
  conj := Gates.conj
  rename := Gates.rename

variable (c : Circuit) (x y : F)

theorem smul_eq_gate : c • x = (F.gate c) x := rfl

@[simp] theorem circuit_scalar (d) : c • F.scalar d = F.scalar d :=
  (F.gate c).scalar d

@[simp] theorem circuit_cut (p) : c • F.cut p x = F.cut p (c • x) :=
  (F.gate c).cut p x

@[simp] theorem ell_circuit (w) : F.ell w (c • x) (c • y) = F.ell w x y :=
  (F.gate c).ell w x y

theorem holds_of_supports {s} (hs : Local s) (hx : Supports s x) :
    Holds s x := ⟨hx,Gates.local_gate hs hx⟩


omit [Gates F] in
/-- Every family has local nominal support. -/
def Fam.Localized := ∀ x : F, Supported x

variable {F}
omit [Gates F] in
theorem Fam.Localized.focused (h : F.Localized) : F.Focused := fun x _ => h x

theorem Fam.Localized.nominal (h : F.Localized) : Mark.Nominal F := by
  intro x
  obtain ⟨s,hs,hx⟩ := h x
  exact ⟨s,hs,holds_of_supports F x hs hx⟩

end OAI.NumberTheory.Langlands.BlochKato.Section
