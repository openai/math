module

public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.Reamp
public import OAI.NumberTheory.Langlands.PackOn.Stitch
import OAI.NumberTheory.Langlands.WireSys.PullStrict

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Compatibility of changing batteries along an isomorphism. -/

open WireSys
open scoped Ac
variable {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B]
  [Abel A] [Measured A] [TensorMeasured A]
  [Abel B] [Measured B] [TensorMeasured B]
  {Ω S T : Store.{0}} {D : ChartBook Ω}

section
variable {P Q P' Q' : WireSys K} {k : PackOn D K}
  {ρ : Ω.Hom S} {V : ∀ X, Storage S (Q.pred X)}

private theorem castD (p : P = P') (q : Q = Q')
    {A : P.Amplifier k Q} (h : A.Dances ρ V) :
    ∃ B : P'.Amplifier k Q', B.Dances ρ (fun X => cast (by rw [q]) (V X)) ∧
      ∀ (i : D.Chart) {X} (x : P'.pred (k.bat i ⊗ₒ X)),
        B.close i x = cast (by rw [q]) (A.close i (X := X) (cast (by rw [p]) x)) := by
  subst P'
  subst Q'
  exact ⟨A,h,fun _ _ _ => rfl⟩

theorem adjust [Reamp.{0}] {l : PackOn D K} (c : k.Transport l (.id D) (.id K))
    {A : P.Amplifier l Q} (h : A.Dances ρ V) :
    ∃ B : P.Amplifier k Q, B.Dances ρ V ∧
      ∀ (i : D.Chart) {X} (x : P.pred (k.bat i ⊗ₒ X)),
        B.close i x = A.close i (P.map ((c.bat i).inv ▷ₐ X) x) := by
  obtain ⟨B,r,s⟩ := castD (pull_id P) (pull_id Q) ((A.pull_spec c).dances h)
  refine ⟨B,r,fun i X x => (s i x).trans ?_⟩
  refine ((A.pull_spec c).close i x).trans ?_
  change A.close i (P.map (aid _ ≫ₐ (c.bat i).inv ▷ₐ X) x) = _
  rw [Mor.aid_seq]

end


variable (k : PackOn D K)

set_option backward.isDefEq.respectTransparency.types false in
@[expose] def shuttle (m : TFun K A) :
    k.Transport (k.after m) (.id D) m where
  bat _ := .refl _
  join h := by
    change (_ ≫ₐ _) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ _
    simp
    rfl
  ren h := by
    change m.map _ ≫ₐ aid _ = aid _ ≫ₐ _
    simp
    rfl

set_option backward.isDefEq.respectTransparency.types false in
@[expose] def compound (m : TFun K A) (j : TFun A B) :
    (k.after (m.seq j)).Transport ((k.after m).after j) (.id D) (.id B) where
  bat _ := .refl _
  join h := by
    change ((j.mul ..).hom ≫ₐ j.map ((m.mul ..).hom ≫ₐ _)) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ (_ ≫ₐ _) ≫ₐ _
    simp
    rfl
  ren h := by
    change j.map _ ≫ₐ aid _ = aid _ ≫ₐ j.map _
    simp
    rfl

@[expose] def twist {m : TFun K A} {j : TFun A B} {n : TFun K B}
    (i : TI n (m.seq j)) :
    ((k.after m).after j).Transport (k.after n) (.id D) (.id B) where
  bat t := i.app (k.bat t)
  join h := by
    change ((n.mul ..).hom ≫ₐ n.map _) ≫ₐ _ = _ ≫ₐ aid _ ≫ₐ _ ≫ₐ j.map (_ ≫ₐ _)
    erw [Mor.seq_assoc,i.natural, ← Mor.seq_assoc,i.mul,Mor.seq_assoc,Mor.aid_seq,j.map_seq,
      ← Mor.seq_assoc (j.mul ..).hom]
    rfl
  ren h := i.natural _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
