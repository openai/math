module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Calibration

/-!
# Same pages on all overlaps

Our chronicles are all literally taking pages of the same system
on sheets.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

set_option autoImplicit false

open _root_.CategoryTheory CategoryTheory P3 Spec Raw
open BSDSpec Laurent Ports Thermo

variable (T : Basin) (S : Finset Nat.Primes)
    (I : Finset ℝ) (live : ↑I ⊆ T.model.axes)
    (J : Finset ℝ) (also : ↑J ⊆ T.model.axes)

namespace Alignment

variable {I J}

private lemma sheet_pad (d : History.Page I) (i : ℝ) :
    sheet T.toContext live d i = SAC.poles (pad (sky T) d i) := by
  by_cases h : i ∈ I
  · rw [pad, dite_eq_left h]
    exact sheet_hit _ _ _ ⟨i,h⟩
  · rw [sheet_miss _ _ _ h, pad, dite_eq_right h, map_smul, SAC.poles_H]

private lemma pages {d : History.Page I} {d' : History.Page J}
    (e : pad (sky T) d = pad (sky T) d') :
    sheet T.toContext live d = sheet T.toContext also d' := by
  ext i : 1
  rw [sheet_pad, sheet_pad, e]

private lemma both {d : History.Page I} {d' : History.Page J}
    {a : Laurent.Shape I} {a' : Laurent.Shape J}
    (e : Match (sky T) d a d' a') :
    sheet T.toContext live d = sheet T.toContext also d' ∧ spokes a = spokes a' := by
  refine ⟨pages T live also e.1, ?_⟩
  obtain ⟨⟩ := a
  obtain ⟨⟩ := a'
  obtain ⟨-,hf,hr,hs⟩ := e
  dsimp at hf hr hs
  cases hf; cases hr; cases hs; rfl

private lemma conjugate {A B : Type*} {C : A → B → Sort*}
    (f : ∀ a b, C a b) {a a' b b'} (e : a = a' ∧ b = b') :
    f a b ≍ f a' b' := by
  obtain ⟨rfl,rfl⟩ := e
  rfl

section
variable {C : Context}
  {D D' E E' : Sheet C} {a a' b b' : Spokes}

private abbrev arrow {m n : Node} (i : m ≤ n)
    (u : Pass D E a b) (B : FAb) :=
  (D.jump a i ≫ u.change _ (u.nodeReady n)).app B

private lemma arrow_eq {m n : Node} (i : m ≤ n)
    (u : Pass D E a b) (v : Pass D' E' a' b') (B : FAb)
    (s : D = D' ∧ a = a') (t : E = E' ∧ b = b') :
    arrow i u B ≍ arrow i v B := by
  obtain ⟨rfl,rfl⟩ := s
  obtain ⟨rfl,rfl⟩ := t
  rfl

end

/-- Same arrow precomposed with casts from two aliases. -/
private lemma cast {C : Type*} [Category* C] {W W' X Y Z : C}
    (e : W = X) (e' : W' = X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (eqToHom e ≫ g) ≫ h ≍ (eqToHom e' ≫ g) ≫ h := by
  subst W W'
  rfl

end Alignment

open Alignment

local notation "SheetT" => Sheet T.toContext

public lemma agree : Agree (sky T) (scene S)
    (entry T S I live) (entry T S J also) where
  wire d d' e := by
    have p := pages T live also e
    refine ⟨congrArg (fun D : SheetT => D.W) p, ?_⟩
    change embed (sheet T.toContext live d) ≍ embed (sheet T.toContext also d')
    rw [p]
  value _ _ _ _ e m B :=
    eq_of_heq (conjugate (fun (D : SheetT) a => (D.view (node m).panel a).obj (ab B))
      (both T live also e))
  tap _ _ _ _ e m B :=
    conjugate (fun (D : SheetT) a =>
      (D.seed a ≫ D.jump a (node m).glob_empty_le).app (ab B))
      (both T live also e)
  map _ _ _ _ e m B E u :=
    conjugate (fun (D : SheetT) a => (D.view (node m).panel a).map (arr B E u))
      (both T live also e)
  depth _ _ _ _ e v B k :=
    conjugate (fun (D : SheetT) a => ((D.wide a (ab B)).band v.val).depth k)
      (both T live also e)
  act _ a _ a' e m h h' B E u := by
    obtain ⟨p,q⟩ := both T live also e
    have r : wheel T.toContext live (m := m) ⟨a,h⟩ =
        wheel T.toContext also (m := m) ⟨a',h'⟩ := Subtype.ext q
    exact conjugate (fun (D : SheetT) b => D.act b (fun x => arr B E (u x))) ⟨p,r⟩
  move _ _ _ _ _ _ _ _ s t {_ _} i j k j' k' B :=
    arrow_eq (node_le i) (History.pass live j k) (History.pass also j' k') (ab B)
      (both T live also s) (both T live also t)
  enter _ _ _ _ _ _ _ _ := Alignment.cast _ _ _ _
  reserve := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
