module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Plaza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.FTag.Gallery

/-!
# Supplying `Spell`
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec Laurent Raw

abbrev ab (B : FiniteAb) : Raw.FAb := ⟨B.val,B.property⟩
abbrev arr (B C : FiniteAb) (f : B.obj ⟶ C.obj) : ab B ⟶ ab C := ⟨f⟩

variable {S : Finset Nat.Primes} {C : P4.Context} {I : Finset ℝ}
variable (live : (I : Set ℝ) ⊆ C.model.axes)
variable {m n : Laurent.Mode (world S)}

lemma node_le (e : m ≤ n) : node m ≤ node n := by
  obtain rfl|rfl := e
  · cases n
    · exact le_rfl
    · exact .toLaur ..
  · exact le_rfl

abbrev wheel (C) (live : (I : Set ℝ) ⊆ (C : P4.Context).model.axes)
    (a : Windmill m I) : Wheel C (node m) :=
  ⟨spokes a.val,(ok_iff live).mp a.property⟩

lemma wheel_le {a : Windmill m I} {b : Windmill n I} (h : a.val ≤ b.val) :
    (wheel C live a).val ≤ (wheel C live b).val :=
  spokes_le.mpr h

lemma wheel_label {a : Windmill m I} {B E : FiniteAb}
    {f : Laurent.Paint → (B.obj ⟶ E.obj)}
    (hf : m.Label a.val.face f) :
    (node m).Label (wheel C live a).val.face (fun x => arr B E (f x)) :=
  (label_iff.mp hf).map (arr B E)

open Classical in
abbrev spell (S : Finset Nat.Primes) (D : Sheet C)
    (live : (I : Set ℝ) ⊆ C.model.axes) :
    Spell (plaza C) (world S) I D.W where
  V _ a B := (D.tag (wheel C live a) (ab B)).f
  move e h B := (move_maps (le_refl D) (node_le e) (wheel_le live h) (ab B)).f
  tap _ a B := (D.tag (wheel C live a) (ab B)).cert
    (x := (Formal.incl C).map (D.tap (wheel C live a) (ab B))) (D.tap_factors (wheel C live a) (ab B))
  act m a _ _ f := if hf : m.Label a.val.face f then
    (D.act_maps (wheel C live a) (wheel_label live hf)).f else 0

lemma spell_act (D : Sheet C) (a : Windmill m I) {B E : FiniteAb}
    {f : Laurent.Paint → (B.obj ⟶ E.obj)}
    (hf : m.Label a.val.face f) :
    (spell S D live).act m a B E f =
      (D.act_maps (wheel C live a) (wheel_label live hf)).f := by
  simp only [spell, dite_eq_left hf]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
