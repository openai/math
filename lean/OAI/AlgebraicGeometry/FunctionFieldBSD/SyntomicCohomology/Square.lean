module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Basic

/-!
# Two-row total complex for squares

A syntomic window complex has shape

    T —top→ T
    ↓       ↓
    B —bot→ B,

a commuting square of abelian groups with horizontal (group)
endomorphisms. This file provides the total cochain complex for such
squares, functorial here for maps equal left & right.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn

open OAI.NumberTheory.Transcendence

universe u v w

structure Square (T B : Type u) [AddCommGroup T] [AddCommGroup B] where
  top : T →+ T
  bot : B →+ B
  left : T →+ B
  right : T →+ B
  comm : ∀ x, right (top x) = bot (left x)

namespace Square

variable {T B : Type u} [AddCommGroup T] [AddCommGroup B]
  {T' B' : Type v} [AddCommGroup T'] [AddCommGroup B']
  {T'' B'' : Type w} [AddCommGroup T''] [AddCommGroup B'']

@[ext]
structure Hom (S : Square T B) (S' : Square T' B') where
  top : T →+ T'
  bot : B →+ B'
  comm_top : ∀ x, S'.top (top x) = top (S.top x)
  comm_bot : ∀ x, S'.bot (bot x) = bot (S.bot x)
  comm_left : ∀ x, S'.left (top x) = bot (S.left x)
  comm_right : ∀ x, S'.right (top x) = bot (S.right x)

attribute [simp] Square.comm Hom.comm_top Hom.comm_bot Hom.comm_left Hom.comm_right

variable (S : Square T B) (S' : Square T' B') (S'' : Square T'' B'')

def d₀ : T →+ T × B := S.top.prod S.left

def d₁ : T × B →+ B :=
  S.right.comp (AddMonoidHom.fst ..) - S.bot.comp (AddMonoidHom.snd ..)

@[simp] lemma d₀_apply (x : T) : S.d₀ x = (S.top x, S.left x) := rfl
@[simp] lemma d₁_apply (x : T × B) : S.d₁ x = S.right x.1 - S.bot x.2 := rfl

lemma d₁_d₀ (x : T) : S.d₁ (S.d₀ x) = 0 := by simp

@[implicit_reducible]
def term (T B : Type u) [AddCommGroup T] [AddCommGroup B] : ℤ → AddCommGrpCat
| 0 => .of T
| 1 => .of (T × B)
| 2 => .of B
| _ => .of PUnit

def next : (i : ℤ) → term T B i →+ term T B (i+1)
| 0 => S.d₀
| 1 => S.d₁
| _ => 0

@[implicit_reducible]
def cx : Cx where
  E := term T B
  d {i j} h := h ▸ S.next i
  d_d {i j k} h g x := by
    subst k; subst j
    change S.next (i+1) (S.next i x) = 0
    by_cases h : i = 0
    · subst i; exact S.d₁_d₀ x
    by_cases h' : i = 1
    · subst i; rfl
    have : S.next i = 0 := by rw [next] <;> assumption
    rw [this, AddMonoidHom.zero_apply, map_zero]

lemma ss {i : ℤ} (h₀ : i ≠ 0) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
    Subsingleton (S.cx.E i) := by
  change Subsingleton (term T B i)
  rw [term]
  · exact inferInstanceAs (Subsingleton PUnit)
  all_goals assumption

lemma d_zero_one : S.cx.d (show 0+1=1 from rfl) = S.d₀ := rfl
lemma d_one_two : S.cx.d (show 1+1=2 from rfl) = S.d₁ := rfl

lemma d_other {i j : ℤ} (h : i+1=j) (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    S.cx.d h = 0 := by
  subst j
  change S.next i = 0
  rw [next] <;> assumption

namespace Hom

variable {S S' S''} (f : S.Hom S')

def map : (i : ℤ) → S.cx.E i →+ S'.cx.E i
| 0 => f.top
| 1 => f.top.prodMap f.bot
| 2 => f.bot
| _ => 0

def cx : S.cx ⟶ₖ S'.cx where
  f := f.map
  comm {i j} h x := by
    subst j
    by_cases h₀ : i = 0
    · subst i
      exact Prod.ext (f.comm_top _) (f.comm_left _)
    by_cases h₁ : i = 1
    · subst i
      change S'.right (f.top x.1) - S'.bot (f.bot x.2) = f.bot (S.right x.1 - S.bot x.2)
      simp
    rw [d_other _ _ h₀ h₁, d_other _ _ h₀ h₁]
    simp

lemma cx_zero : f.cx.f 0 = f.top := rfl
lemma cx_one : f.cx.f 1 = f.top.prodMap f.bot := rfl
lemma cx_two : f.cx.f 2 = f.bot := rfl

lemma cx_ext {X : Cx} {u v : X ⟶ₖ S.cx} (h₀ : u.f 0 = v.f 0) (h₁ : u.f 1 = v.f 1)
    (h₂ : u.f 2 = v.f 2) : u = v := by
  apply Cx.Hom.f_injective
  funext i
  by_cases e₀ : i = 0
  · exact e₀ ▸ h₀
  by_cases e₁ : i = 1
  · exact e₁ ▸ h₁
  by_cases e₂ : i = 2
  · exact e₂ ▸ h₂
  have := S.ss e₀ e₁ e₂
  exact AddMonoidHom.ext fun _ => Subsingleton.elim ..

@[simps]
def id (S : Square T B) : S.Hom S where
  top := .id _
  bot := .id _
  comm_top _ := rfl
  comm_bot _ := rfl
  comm_left _ := rfl
  comm_right _ := rfl

@[simp] lemma id_cx : (id S).cx = .id _ := cx_ext rfl rfl rfl

@[simps]
def comp (g : S'.Hom S'') (f : S.Hom S') : S.Hom S'' where
  top := g.top.comp f.top
  bot := g.bot.comp f.bot
  comm_top _ := by simp
  comm_bot _ := by simp
  comm_left _ := by simp
  comm_right _ := by simp

@[simp] lemma comp_cx (g : S'.Hom S'') : (g.comp f).cx = g.cx.comp f.cx := cx_ext rfl rfl rfl

end Hom
end Square
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
