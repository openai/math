module

public import OAI.NumberTheory.BSD.C09.Vol.PGraph
public import OAI.NumberTheory.BSD.C08.Diag.Cost

/-! # Regular profile graphs -/

@[expose] public section
namespace OAI.NumberTheory.BSD.C09.Edges

variable {G : PhaseGroup} {ι κ : Type}

/-- All edges regular. -/
abbrev Regular (P : PGraph G ι) (C : Cost G) : Prop :=
  ∀ i j, C.Regular (P i j)

variable {C : Cost G} {P : PGraph G ι} {Q : PGraph G κ}

theorem Regular.sub (h : P.Regular C) (f : κ → ι) : (P.sub f).Regular C :=
  fun _ _ => h _ _

theorem regular_zero (g : C.Good) : (0 : PGraph G ι).Regular C :=
  fun _ _ => g.regular_zero

theorem Regular.block (h : P.Regular C) (h' : Q.Regular C)
    (g : C.Good) {p : ι → κ → Profile G} (hp : ∀ i j, C.Regular (p i j)) :
    (P.block Q p).Regular C := by
  rintro (i|i) (j|j)
  · exact h i j
  · exact hp i j
  · exact g.regular_star (hp j i)
  · exact h' i j

theorem Regular.join (h : P.Regular C) (h' : Q.Regular C) (g : C.Good) :
    (P.join Q).Regular C :=
  h.block h' g (fun _ _ => g.regular_zero)

theorem Regular.aug (h : P.Regular C) (g : C.Good)
    {p : ι → Profile G} (hp : ∀ i, C.Regular (p i)) :
    (P.aug p).Regular C :=
  h.block (regular_zero g) g (fun _ _ => hp _)

theorem regular_single (g : C.Good) (i j : ι) {p : Profile G} (hp : C.Regular p) :
    (single i j p).Regular C := by
  classical
  intro a b
  rw [single_apply]
  repeat' split
  · exact g.regular_zero
  · exact hp
  · exact g.regular_star hp
  · exact g.regular_zero

end OAI.NumberTheory.BSD.C09.Edges
