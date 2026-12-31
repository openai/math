module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Returns
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Reflection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Scenes
import OAI.NumberTheory.Langlands.AFExact
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Basic categorical closure of tokens
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

variable {R : Arith} {D : Set R.Token}

/-- All the object arguments of a token are in D. -/
def Ends (D : Set R.Token) : R.Token → Prop
  | .obj .. => True
  | @Token.arr _ s X Y _ => Token.obj s X ∈ D ∧ Token.obj s Y ∈ D
  | @Token.mul _ s X Y Z _ => Token.obj s X ∈ D ∧ Token.obj s Y ∈ D ∧ Token.obj s Z ∈ D
  | @Token.unit _ s X _ => Token.obj s X ∈ D
  | @Token.fiber _ X Y _ => Token.obj .c X ∈ D ∧ Token.obj .g Y ∈ D

@[mk_iff]
structure Closed (D : Set R.Token) : Prop where
  ends (t) : t ∈ D → Ends D t
  zero (s) : ∃ X, Token.obj s X ∈ D ∧ aid X = 0
  bip {s X} : Token.obj s X ∈ D → ∀ {Y}, Token.obj s Y ∈ D →
    ∃ (Z : _) (i : Mor X Z) (j : Mor Y Z) (p : Mor Z X) (q : Mor Z Y),
    Token.arr s i ∈ D ∧ Token.arr s j ∈ D ∧ Token.arr s p ∈ D ∧ Token.arr s q ∈ D ∧
    i ≫ₐ p = aid X ∧ i ≫ₐ q = 0 ∧ j ≫ₐ p = 0 ∧ j ≫ₐ q = aid Y ∧
    p ≫ₐ i + q ≫ₐ j = aid Z
  kernels {s X} : Token.obj s X ∈ D → ∀ {Y}, Token.obj s Y ∈ D →
    ∀ {f : Mor X Y}, Token.arr s f ∈ D →
    (∃ (K : _) (i : Mor K X), Token.arr s i ∈ D ∧ i.Monic ∧ ExactA i f) ∧
    (∃ (Q : _) (p : Mor Y Q), Token.arr s p ∈ D ∧ p.Epic ∧ ExactA f p)
  prod {s X} : Token.obj s X ∈ D → ∀ {Y}, Token.obj s Y ∈ D →
    ∃ (Z : _) (i : IsoA (X ⊗ₒ Y) Z), Token.mul s i ∈ D
  unit (s) : ∃ (X : _) (i : IsoA (tUnit _) X), Token.unit s i ∈ D
  fiber {X} : Token.obj .c X ∈ D → ∃ (P : _) (i : IsoA (R.η X) P), Token.fiber i ∈ D

theorem reflects_closed : Reflects (Closed (R := R)) := by
  change Reflects fun D => Closed D
  simp only [closed_iff]
  ec_reflect
  · exact Ranges.token injective_id
  · cases b <;> simp only [Ends] <;> ec_reflect

namespace Maneuver

variable (m : Maneuver D)

theorem arr (i) (s : Side) {X Y : s.cat R} (f : Mor X Y) :
    Token.arr s ((s.functor (m.f i)).map f) ∈ D := m.lands i (.arr s f)

theorem obj (i) (s) (X) :
    Token.obj s (s.functor (m.f i) X) ∈ D := m.lands i (.obj s X)


include m
theorem closed : Closed D := by
  constructor
  case ends =>
    intro t h
    obtain ⟨i, e⟩ := (m.fixed h).exists
    rw [← e]
    cases t <;> simp [Map.token, Ends]
    all_goals repeat' first | exact m.obj _ _ _ | constructor
  case zero =>
    intro s
    obtain ⟨i⟩ := m.l.nonempty_of_neBot
    exact ⟨_, m.obj i s 0, by rw [← AF.map_aid, Mor.aid_zero, AF.map_zero]⟩
  case bip =>
    intro s X hx Y hy
    obtain ⟨i, x, y⟩ := ((m.stationary_obj.mp hx).and (m.stationary_obj.mp hy)).exists
    rw [← x, ← y]
    refine ⟨_, _, _, _, _, m.arr _ _ bip.inl, m.arr _ _ bip.inr,
      m.arr _ _ bip.fst, m.arr _ _ bip.snd, ?_⟩
    simp [← AF.map_seq, ← AF.map_add, bip.total]
  case kernels =>
    intro s X hx Y hy f hf
    have rep : ∃ t i, (m.f i).token t = Token.arr s f :=
      ⟨_, (m.fixed hf).exists⟩
    obtain ⟨t, i, e⟩ := rep
    cases t <;> cases e
    rename_i X Y g
    have he : (s.functor (m.f i)).toAF.Exact :=
      match s with | .c => (m.f i).exactC | .g => (m.f i).exactG
    obtain ⟨_, _, a, b⟩ := Abel.good.hasKer g
    obtain ⟨_, _, c, d⟩ := Abel.good.hasCoker g
    exact ⟨⟨_, _, m.arr _ _ _, (he.leftExact b a).symm⟩,
      ⟨_, _, m.arr _ _ _, (he.rightExact d c).symm⟩⟩
  case prod =>
    intro s X hx Y hy
    obtain ⟨i, x, y⟩ := ((m.stationary_obj.mp hx).and (m.stationary_obj.mp hy)).exists
    rw [← x, ← y]
    exact ⟨_, _, m.lands i (.mul s (.refl (X ⊗ₒ Y)))⟩
  case unit =>
    intro s
    obtain ⟨i⟩ := m.l.nonempty_of_neBot
    exact ⟨_, _, m.lands i (.unit s (.refl _))⟩
  case fiber =>
    intro X hx
    obtain ⟨i, x⟩ := (m.stationary_obj.mp hx).exists
    rw [← x]
    exact ⟨_, _, m.lands i (.fiber (.refl (R.η X)))⟩

end Maneuver

structure Setup (D : Set R.Token) where
  closed : Closed D
  scene : Scene D
  laws : scene.Laws

theorem exists_setup (R : Arith) : ∀ᶠ D in test R, Nonempty (Setup D) := by
  have h : ∀ᶠ D in test R, ∃ v : Scene D, v.Laws :=
    ⟨Scene.club_scene, fun _ m => m.elim fun m => ⟨_, m.scene_laws⟩⟩
  filter_upwards [test_of reflects_closed (fun _ m => m.closed), h]
  rintro D c ⟨v, e⟩
  exact ⟨⟨c, v, e⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
