module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Arith
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Realizing tokens precisely
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

section
variable {R S : Arith} (m : Map S R)

private theorem trans_inj {A B : Ac} (F : AF A B) (h : F.Faithful)
    {X Y : A} {Z : B} (k : IsoA Z (F X)) {i j : IsoA X Y}
    (e : k.trans (F.iso i) = k.trans (F.iso j)) : i = j :=
  IsoA.ext (h (k.hom_isIso.cancel_left.mp (congrArg IsoA.hom e)))

private theorem inj_token (inj : ∀ s : Side, Injective (s.functor m)) :
    Injective m.token := by
  have faith (s : Side) : (s.functor m).toAF.Faithful :=
    match s with
    | .c => m.faithfulC
    | .g => m.faithfulG
  intro a b e
  cases a <;> cases b <;> simp only [Map.token] at e <;> try contradiction
  · cases (Token.obj.inj e).1
    cases inj _ (eq_of_heq (Token.obj.inj e).2)
    rfl
  · cases (Token.arr.inj e).1
    obtain ⟨-, x, y, z⟩ := Token.arr.inj e
    cases inj _ (eq_of_heq x)
    cases inj _ (eq_of_heq y)
    cases faith _ (eq_of_heq z)
    rfl
  · cases (Token.mul.inj e).1
    obtain ⟨-, x, y, z, w⟩ := Token.mul.inj e
    cases inj _ (eq_of_heq x)
    cases inj _ (eq_of_heq y)
    cases inj _ (eq_of_heq z)
    cases trans_inj _ (faith _) _ (eq_of_heq w)
    rfl
  · cases (Token.unit.inj e).1
    obtain ⟨-, x, w⟩ := Token.unit.inj e
    cases inj _ (eq_of_heq x)
    cases trans_inj _ (faith _) _ (eq_of_heq w)
    rfl
  · obtain ⟨x, y, w⟩ := Token.fiber.inj e
    cases inj .c x
    cases inj .g y
    cases trans_inj m.g (faith .g) _ (eq_of_heq w)
    rfl
end

namespace Setup

variable {R : Arith} {D : Set R.Token} (p : Setup D) (pc : Pieces D)

theorem token_injective : Injective (p.map pc).token :=
  inj_token _ (by rintro (_|_) x y e <;> exact Subtype.ext e)


variable {p} {s : Side}

theorem Host.transport {A : s.cat R} {t : p.scene.Tag A} (h : Host t)
    (Y : p.cat s) (i : IsoA A (p.inc Y)) :
    (∃ j, h.i.trans (p.inc.iso j) = i) ↔ p.scene.Ok t (p.tag Y) i.hom := by
  constructor
  · rintro ⟨j, rfl⟩
    exact p.laws.comp h.ok (p.ok _)
  · intro ok
    refine ⟨iso h.chart (base Y) i ok, IsoA.ext ?_⟩
    have a := rel_iso h.chart (base Y) i ok
    unfold Rel at a
    rw [base_i, Mor.seq_aid] at a
    exact a.symm

variable (p)

/-- The object part is immediate. -/
private theorem object (s) (X) :
    Token.obj s X ∈ range (p.map pc).token ↔ Token.obj s X ∈ D := by
  rw [Map.obj_mem_range_iff]
  cases s <;> constructor
  all_goals first
    | exact fun h => ⟨⟨X, h⟩, rfl⟩
    | rintro ⟨Y, rfl⟩; exact Y.2

-- Other tokens when endpoints in range.
private theorem arrows {X Y : p.cat s} (f : Mor (p.inc X) (p.inc Y)) :
    Token.arr s f ∈ range (p.map pc).token ↔ Token.arr s f ∈ D := by
  refine Iff.trans (b := ∃ g, p.inc.map g = f) ?_ ?_
  · cases s
    · exact Map.arr_mem_range_iff _ (p.token_injective pc) .c _
    · exact Map.arr_mem_range_iff _ (p.token_injective pc) .g _
  · constructor
    · rintro ⟨g, rfl⟩; exact p.mem _
    · exact fun h => ⟨p.ofMem f h, rfl⟩

private theorem products {X Y Z : p.cat s} (i : IsoA (p.inc X ⊗ₒ p.inc Y) (p.inc Z)) :
    Token.mul s i ∈ range (p.map pc).token ↔ Token.mul s i ∈ D := by
  refine Iff.trans ?_ (((pairHost X Y).transport Z i).trans p.laws.prod)
  cases s
  · exact Map.mul_mem_range_iff _ (p.token_injective pc) .c _
  · exact Map.mul_mem_range_iff _ (p.token_injective pc) .g _

private theorem units {X : p.cat s} (i : IsoA (tUnit _) (p.inc X)) :
    Token.unit s i ∈ range (p.map pc).token ↔ Token.unit s i ∈ D := by
  refine Iff.trans ?_ (((p.unitHost s).transport X i).trans p.laws.unit)
  cases s
  · exact Map.unit_mem_range_iff _ (p.token_injective pc) .c _
  · exact Map.unit_mem_range_iff _ (p.token_injective pc) .g _

private theorem fibers {X : p.cat .c} {Y : p.cat .g}
    (i : IsoA (R.η (p.inc X)) (p.inc Y)) :
    Token.fiber i ∈ range (p.map pc).token ↔ Token.fiber i ∈ D :=
  Iff.trans (Map.fiber_mem_range_iff _ (p.token_injective pc) _)
    (((fiberHost X).transport Y i).trans p.laws.fiber)


theorem token_range : range (p.map pc).token = D := by
  have ends (t) : Ends D ((p.map pc).token t) := by
    have ob (s : Side) X : Token.obj s (s.functor (p.map pc) X) ∈ D := by cases s <;> exact X.2
    cases t with
    | obj => exact trivial
    | arr s => exact ⟨ob s _, ob s _⟩
    | mul s => exact ⟨ob s _, ob s _, ob s _⟩
    | unit s => exact ob s _
    | fiber => exact ⟨ob .c _, ob .g _⟩
  have bridge t (e : Ends D t) : t ∈ range (p.map pc).token ↔ t ∈ D := by
    cases t with
    | obj => exact p.object pc ..
    | arr => exact p.arrows pc (X := ⟨_, e.1⟩) (Y := ⟨_, e.2⟩) _
    | mul => exact p.products pc (X := ⟨_, e.1⟩) (Y := ⟨_, e.2.1⟩) (Z := ⟨_, e.2.2⟩) _
    | unit => exact p.units pc (X := ⟨_, e⟩) _
    | fiber => exact p.fibers pc (X := ⟨_, e.1⟩) (Y := ⟨_, e.2⟩) _
  ext
  constructor
  · rintro ⟨t, rfl⟩
    exact (bridge _ (ends t)).mp (mem_range_self _)
  · exact fun h => (bridge _ (p.closed.ends _ h)).mpr h


end Setup

theorem maps (R : Arith) :
    ∀ᶠ D in test R,
      ∃ S : Arith, ∃ m : Map S R, Injective m.token ∧ range m.token = D := by
  filter_upwards [exists_setup R, pieces R]
  rintro D ⟨p⟩ pc
  exact ⟨_, _, p.token_injective pc, p.token_range pc⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
