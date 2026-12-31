module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.AF.AFIso
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Extensionality and composition on diagram tokens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac
open Token

variable {R S T : Arith}

private theorem af_ext (s : Side) {F G : AF (s.cat R) (s.cat S)}
    (e : ∀ X, Token.obj s (F X) = Token.obj s (G X))
    (f : ∀ {X Y} (a : Mor X Y), Token.arr s (F.map a) = Token.arr s (G.map a)) :
    F = G := by
  have h : F.obj = G.obj := funext fun X => eq_of_heq (Token.obj.inj (e X)).2
  cases F
  cases G
  cases h
  congr
  funext X Y a
  exact eq_of_heq (Token.arr.inj (f a)).2.2.2

private theorem mon_ext (s : Side) (F : AF (s.cat R) (s.cat S)) (u v : F.Monoidal)
    (e : ∀ {X Y Z} (i : IsoA (X ⊗ₒ Y) Z), Token.mul s ((u.mul X Y).trans (F.iso i)) =
      Token.mul s ((v.mul X Y).trans (F.iso i)))
    (f : ∀ {X} (i : IsoA (tUnit _) X), Token.unit s (u.unit.trans (F.iso i)) =
      Token.unit s (v.unit.trans (F.iso i))) :
    u = v := by
  have m : u.mul = v.mul := by
    funext X Y
    have h := eq_of_heq (Token.mul.inj (e (.refl (X ⊗ₒ Y)))).2.2.2.2
    simpa [AF.iso_refl] using h
  have k : u.unit = v.unit := by
    have h := eq_of_heq (Token.unit.inj (f (.refl _))).2.2
    simpa [AF.iso_refl] using h
  obtain ⟨⟨⟩⟩ := u
  obtain ⟨⟨⟩⟩ := v
  cases m
  cases k
  rfl

theorem token_ext {m n : Map R S} (h : ∀ t, m.token t = n.token t) : m = n := by
  have c : m.c = n.c := af_ext .c (fun X => h (.obj .c X)) (fun a => h (.arr .c a))
  have g : m.g = n.g := af_ext .g (fun X => h (.obj .g X)) (fun a => h (.arr .g a))
  obtain ⟨⟨⟨C,G,F,_,_,_⟩,c₁,g₁,_,_⟩,_,_⟩ := m
  obtain ⟨⟨⟨_,_,F',_,_,_⟩,c₂,g₂,_,_⟩,_,_⟩ := n
  cases c
  cases g
  cases mon_ext .c C c₁ c₂ (fun i => h (.mul .c i)) (fun i => h (.unit .c i))
  cases mon_ext .g G g₁ g₂ (fun i => h (.mul .g i)) (fun i => h (.unit .g i))
  have e : F = F' := AI.ext fun X => by
    have k : (F.app X).trans (G.iso (.refl (R.η X))) =
        (F'.app X).trans (G.iso (.refl (R.η X))) :=
      eq_of_heq (Token.fiber.inj (h (.fiber (.refl (R.η X))))).2.2
    simpa [AF.iso_refl] using congrArg IsoA.hom k
  cases e
  rfl

private theorem witness_seq {A B : Ac} (F : AF A B) {X Y Z : A} {W : B}
    (a : IsoA W (F X)) (b : IsoA X Y) (i : IsoA Y Z) :
    (a.trans (F.iso b)).trans (F.iso i) = a.trans (F.iso (b.trans i)) := by
  rw [IsoA.trans_assoc, AF.iso_trans]

theorem token_seq (m : Map R S) (n : Map S T) (t : R.Token) :
    (m.seq n).token t = n.token (m.token t) := by
  have side (s : Side) : s.functor (m.seq n) = (s.functor m).seq (s.functor n) := by
    cases s <;> rfl
  cases t with
  | obj s => cases s <;> rfl
  | arr s => cases s <;> rfl
  | @mul s X Y Z i =>
    let F := s.functor m
    let G := s.functor n
    rw [token, side]
    exact congrArg (Token.mul s)
      (witness_seq G.toAF (G.mul _ _) (F.mul X Y) (F.iso i))
  | unit s i =>
    let F := s.functor m
    let G := s.functor n
    rw [token, side]
    exact congrArg (Token.unit s)
      (witness_seq G.toAF G.unit F.unit (F.iso i))
  | @fiber X Y i =>
    exact congrArg Token.fiber
      (witness_seq n.g (n.fiber.app (m.c X)) (m.fiber.app X) (m.g.iso i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
