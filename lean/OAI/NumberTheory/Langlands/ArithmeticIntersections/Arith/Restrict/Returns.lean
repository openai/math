module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import Mathlib.Order.Filter.CountableInter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Club

/-!
# Club sets of tokens and Maneuvers
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

variable {R : Arith}

/-- Weak retraction toward `D`. -/
structure Maneuver (D : Set R.Token) where
  I : Type
  l : Filter I
  ne : l.NeBot
  inter : CountableInterFilter l
  f : I → Map R R
  strong (i) : (f i).Strong
  lands (i) (t) : (f i).token t ∈ D
  fixed {t} (h : t ∈ D) : ∀ᶠ i in l, (f i).token t = t

attribute [instance] Maneuver.ne Maneuver.inter

theorem Maneuver.of_fixed {D : Set R.Token} (m : Maneuver D)
    {t} (h : ∀ᶠ i in m.l, (m.f i).token t = t) : t ∈ D := by
  obtain ⟨i, e⟩ := h.exists
  exact e ▸ m.lands i t

def test (R : Arith) := club R.Token ⊔ 𝓟 {D | Nonempty (Maneuver D)}

open scoped Ac
open Token

namespace Maneuver

variable {D : Set R.Token} (m : Maneuver D)

theorem stationary {t} : t ∈ D ↔ ∀ᶠ i in m.l, (m.f i).token t = t :=
  ⟨m.fixed, m.of_fixed⟩

theorem stationary_obj {s : Side} {X : s.cat R} :
    Token.obj s X ∈ D ↔ ∀ᶠ i in m.l, s.functor (m.f i) X = X := by
  rw [m.stationary]
  simp [Map.token]

end Maneuver

theorem maneuver {D : Set R.Token}
    (h : ∀ Z ⊆ D, Z.Countable →
       ∃ m : Map R R, m.Strong ∧ (∀ t, m.token t ∈ D) ∧ ∀ t ∈ Z, m.token t = t) :
    Nonempty (Maneuver D) := by
  let I := {m : Map R R // m.Strong ∧ ∀ t, m.token t ∈ D}
  let g (t : D) := {i : I | i.1.token t = t}
  refine ⟨{
    I := I
    l := countableGenerate (range g)
    ne := ⟨mt empty_mem_iff_bot.mpr ?_⟩
    inter := (countableGenerate_isGreatest _).1.1
    f := Subtype.val
    strong := fun i => i.2.1
    lands := fun i => i.2.2
    fixed := fun {t} ht =>
      (countableGenerate_isGreatest _).1.2 (mem_range_self (f := g) ⟨t, ht⟩)
  }⟩
  intro e
  obtain ⟨S, s, n, bad⟩ := mem_countableGenerate_iff.mp e
  choose t ht using fun x : S => s x.2
  obtain ⟨m, w, v, q⟩ := h (range (Subtype.val ∘ t)) (range_subset_iff.mpr fun i => (t i).2)
    (by have := n.to_subtype; exact countable_range _)
  apply @bad ⟨m, w, v⟩
  apply mem_sInter.mpr
  rintro a ha
  exact (Set.ext_iff.mp (ht ⟨a, ha⟩) _).mp (q _ (mem_range_self _))

open Token in
theorem maneuver_univ : Nonempty (Maneuver (univ : Set R.Token)) := by
  refine maneuver fun _ _ _ => ⟨_, Map.id_strong R, fun _ => trivial, ?_⟩
  have k {C : Ac} {X Y : C} (i j : IsoA X Y)
      (e : i.hom = Mor.seq (aid _) j.hom) : i = j :=
    IsoA.ext (e.trans (Mor.aid_seq _))
  rintro (_|_|_|_|_) _
  · rename_i s _ _; cases s <;> rfl
  · rename_i s _ _ _ _; cases s <;> rfl
  · rename_i s _ _ _ _ _; cases s <;> refine congrArg (mul _) (k _ _ rfl)
  · rename_i s _ _ _; cases s <;> refine congrArg (Token.unit _) (k _ _ rfl)
  · exact congrArg fiber (k _ _ rfl)

theorem test_of {p : Set R.Token → Prop} (r : Reflects p)
    (w : ∀ D, Maneuver D → p D) :
    ∀ᶠ D in test R, p D := by
  obtain ⟨m⟩ := maneuver_univ (R := R)
  exact ⟨r (w _ m), fun d h => h.elim (w d)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
