module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Strict returns to the EC filter API
-/

@[expose] public section

noncomputable section

open Set Function

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Strict

open scoped Ac
open Cardinal Filter Token

variable {R S : Arith}


open Classical in
def back {A : Ac} (X Y : A) : Mor X Y :=
  if h : X = Y then (show Mor X Y from h ▸ aid X) else 0

@[simp] theorem back_self {A : Ac} (X : A) : back X X = aid _ := by simp [back]

variable {s : Side}

theorem iso {X Y : s.cat R}
    (e : Token.obj s X = Token.obj s Y) : (back X Y).IsIso := by cases e; simp; exact (IsoA.refl _).hom_isIso

theorem nat {X Y X' Y' : s.cat R} {f : Mor X Y} {g : Mor X' Y'}
    (e : Token.arr s f = Token.arr s g) :
    f ≫ₐ back Y Y' = back X X' ≫ₐ g := by cases e; simp

theorem mul {X Y Z X' Y' : s.cat R}
    {i : IsoA (X ⊗ₒ Y) Z}
    (e : Token.mul s i = Token.mul s (.refl (X' ⊗ₒ Y'))) :
    i.hom ≫ₐ back Z (X' ⊗ₒ Y') = back X X' ⊗ₐ back Y Y' := by cases e; simp

theorem unit {X : s.cat R} {i : IsoA (tUnit _) X}
    (e : Token.unit s i = Token.unit s (.refl _)) :
    i.hom ≫ₐ back X (tUnit _) = aid _ := by cases e; simp

theorem fib {X Y : R.C} {P : R.G} {i : IsoA (R.η X) P}
    (e : Token.fiber i = Token.fiber (.refl (R.η Y))) :
    i.hom ≫ₐ back P (R.η Y) = R.η.map (back X Y) := by cases e; simp


theorem returns {κ : Cardinal} (hr : κ.IsRegular) (m : Map R S)
    (h : ∀ Z : Set R.Token, #Z < κ →
      ∃ n : Map S R, n.Strong ∧ ∀ z ∈ Z, n.token (m.token z) = z) :
    Nonempty (ReturnFilter m κ) := by
  let I := {n : Map S R // n.Strong}
  let fix (t : R.Token) : Set I := {i | i.1.token (m.token t) = t}
  let l := cardinalGenerate (range fix) (hr.nat_lt 2)
  have : CardinalInterFilter l κ := cardinalInter_ofCardinalGenerate ..
  have ev (t : R.Token) : ∀ᶠ i in l, i.1.token (m.token t) = t :=
    CardinalGenerateSets.basic (mem_range_self (f := fix) t)
  have : l.NeBot := by
    refine ⟨mt empty_mem_iff_bot.mpr ?_⟩
    intro e
    obtain ⟨S, hs, sz, bad⟩ := (mem_cardinalGenerate_iff (hreg := hr)).mp e
    choose t ht using fun s : S => hs s.2
    obtain ⟨n, hn, works⟩ := h (range t) (mk_range_le.trans_lt sz)
    exact @bad ⟨n, hn⟩ (fun s hs => Set.ext_iff.mp (ht ⟨s, hs⟩) _ |>.mp
      (works _ (mem_range_self _)))
  let r (i : I) : Return m := ⟨i.1, i.2, fun _ => back _ _, fun _ => back _ _⟩
  have mul' (s : Side) (X Y : s.cat R) :
      let F := s.functor m
      ∀ᶠ i in l, let G := s.functor i.1
        (G.mul _ _).hom ≫ₐ G.map (F.mul X Y).hom ≫ₐ back _ _ =
        back _ X ⊗ₐ back _ Y := by
    filter_upwards [ev (.mul s (.refl (X ⊗ₒ Y)))] with i e
    rw [Map.token, Map.token] at e
    simpa using mul e
  have unit' (s : Side) : ∀ᶠ i in l, let G := s.functor i.1
        G.unit.hom ≫ₐ G.map (s.functor m).unit.hom ≫ₐ back _ _ = aid _ := by
    filter_upwards [ev (.unit s (.refl _))] with i e
    rw [Map.token, Map.token] at e
    simpa using unit e
  refine ⟨{
    l := l.map r
    neBot := inferInstance
    inter := inferInstance
    isoC X := eventually_map.mpr ((ev (.obj .c X)).mono fun _ e => iso e)
    isoG X := eventually_map.mpr ((ev (.obj .g X)).mono fun _ e => iso e)
    naturalC f := eventually_map.mpr ((ev (.arr .c f)).mono fun _ e => nat e)
    naturalG f := eventually_map.mpr ((ev (.arr .g f)).mono fun _ e => nat e)
    mulC X Y := eventually_map.mpr (mul' .c X Y)
    mulG X Y := eventually_map.mpr (mul' .g X Y)
    unitC := eventually_map.mpr (unit' .c)
    unitG := eventually_map.mpr (unit' .g)
    fiber X := eventually_map.mpr ((ev (.fiber (.refl (R.η X)))).mono fun i e => ?_)
  }⟩
  rw [Map.token, Map.token] at e
  simpa [r] using fib e

end Strict
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
