module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.PushCut

/-!
# Action on generic scores
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

/-- Action on simple scores. -/
def RIso.act (e : RIso X Y) (F : SimpleScore (Cut X)) : SimpleScore (Cut Y) :=
  F.move e.gen

scoped infixr:74 " ▶ᵣ " => RIso.act

lemma RHom.isTensorMap (f : RHom X X') (g : RHom Y Y') :
    SimpleScore.IsTensorMap f.gen g.gen (f.tensor g).gen := rfl

namespace RIso

variable (e : RIso X Y) (F F' : SimpleScore (Cut X))

@[simp] lemma level_act (t) : (e ▶ᵣ F).level t = e.push (F.level t) := rfl
@[simp] lemma strict_act (t) : (e ▶ᵣ F).strict t = e.push (F.strict t) :=
  F.strict_move _ _

lemma act_trans (g : RIso Y Z) :
    e.trans g ▶ᵣ F = g ▶ᵣ e ▶ᵣ F := F.move_trans e.gen g.gen

@[simp] lemma act_refl : refl X ▶ᵣ F = F := F.move_refl

lemma act_mul (e g : RIso X X) : (e*g) ▶ᵣ F = e ▶ᵣ g ▶ᵣ F := act_trans ..

@[simp] lemma act_one : (1 : RIso X X) ▶ᵣ F = F := act_refl ..

@[simp] lemma act_symm_act : e.symm ▶ᵣ e ▶ᵣ F = F := by rw [← act_trans]; simp
@[simp] lemma act_act_symm (G : SimpleScore (Cut Y)) :
    e ▶ᵣ e.symm ▶ᵣ G = G := act_symm_act e.symm _

@[simp] lemma act_inv_act (e : RIso X X) : e⁻¹ ▶ᵣ e ▶ᵣ F = F := act_symm_act ..
@[simp] lemma act_act_inv (e : RIso X X) : e ▶ᵣ e⁻¹ ▶ᵣ F = F := act_act_symm ..

@[simp] lemma act_zero : e ▶ᵣ 0 = 0 := SimpleScore.move_zero e.gen
@[simp] lemma act_const (r : ℝ) :
    e ▶ᵣ SimpleScore.const r = SimpleScore.const r := SimpleScore.move_const e.gen _
@[simp] lemma act_ind (S : Cut X) :
    e ▶ᵣ SimpleScore.ind S = SimpleScore.ind (e.push S) := SimpleScore.move_ind e.gen _
@[simp] lemma act_shift (r : ℝ) : e ▶ᵣ F.shift r = (e ▶ᵣ F).shift r := rfl
@[simp] lemma act_scale (r : ℝ) : e ▶ᵣ F.scale r = (e ▶ᵣ F).scale r :=
  SimpleScore.move_scale ..
@[simp] lemma act_add : e ▶ᵣ (F + F') = e ▶ᵣ F + e ▶ᵣ F' := SimpleScore.move_add ..
@[simp] lemma act_inf : e ▶ᵣ (F ⊓ F') = e ▶ᵣ F ⊓ e ▶ᵣ F' := SimpleScore.move_inf ..
@[simp] lemma act_sup : e ▶ᵣ (F ⊔ F') = e ▶ᵣ F ⊔ e ▶ᵣ F' := SimpleScore.move_sup ..

@[simp] lemma act_inj : e ▶ᵣ F = e ▶ᵣ F' ↔ F = F' := SimpleScore.move_inj ..

@[simp] lemma act_le_act : e ▶ᵣ F ≤ e ▶ᵣ F' ↔ F ≤ F' := SimpleScore.move_le_move ..

@[gcongr] lemma act_mono {F F' : SimpleScore (Cut X)} (h : F ≤ F') :
    e ▶ᵣ F ≤ e ▶ᵣ F' := (act_le_act ..).mpr h

lemma act_eq (G : SimpleScore (Cut Y)) :
    e ▶ᵣ F = G ↔ F = e.symm ▶ᵣ G := by rw [← act_inj e F, act_act_symm]

lemma act_le_iff (G : SimpleScore (Cut Y)) :
    e ▶ᵣ F ≤ G ↔ F.Maps e.hom.gen G := Iff.rfl

@[simp] lemma d₁_act : (e ▶ᵣ F).d₁ (e ▶ᵣ F') = F.d₁ F' := SimpleScore.d₁_move ..

@[simp] lemma trace_act : (e ▶ᵣ F).trace = F.trace := SimpleScore.trace_move ..

open scoped SimpleScore

lemma act_map (i : X ≅ Y) : map i ▶ᵣ F = i ▶ₐ F := rfl

lemma act_tensor (e : RIso X X') (g : RIso Y Y') (G : SimpleScore (Cut Y)) :
    e.tensor g ▶ᵣ (F ⊠ₐ G) = e ▶ᵣ F ⊠ₐ g ▶ᵣ G := by
  have h : SimpleScore.IsTensorMap e.hom.gen g.hom.gen (e.tensor g).hom.gen :=
    e.hom.isTensorMap _
  exact h.push_tensor

lemma act_tensor_cylL (e : RIso X X') (g : RIso Y Y') :
    e.tensor g ▶ᵣ F.cylL Y = (e ▶ᵣ F).cylL Y' := by
  simpa using act_tensor F e g 0

lemma act_tensor_cylR (e : RIso X X') (g : RIso Y Y') (G : SimpleScore (Cut Y)) :
    e.tensor g ▶ᵣ G.cylR X = (g ▶ᵣ G).cylR X' := by
  simpa using act_tensor 0 e g G

lemma act_left (g : RIso Y Y') (G : SimpleScore (Cut Y)) :
    g.left X ▶ᵣ (F ⊠ₐ G) = F ⊠ₐ g ▶ᵣ G := by simp [left, act_tensor]

lemma act_right (e : RIso X X') (G : SimpleScore (Cut Y)) :
    e.right Y ▶ᵣ (F ⊠ₐ G) = e ▶ᵣ F ⊠ₐ G := by simp [right, act_tensor]

lemma conjIso_act (f : RIso X X) : e.conjIso f ▶ᵣ e ▶ᵣ F = e ▶ᵣ f ▶ᵣ F := by
  simp [conjIso_apply, act_trans]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Rational.act {F : SimpleScore (Cut X)}
    (h : F.Rational) : (e ▶ᵣ F).Rational :=
  fun t => (h t).push_r _

@[simp] lemma rational_act : (e ▶ᵣ F).Rational ↔ F.Rational :=
  ⟨fun h => by simpa using h.act e.symm, fun h => h.act e⟩

lemma d₁_act_eq (G : SimpleScore (Cut Y)) :
    (e ▶ᵣ F).d₁ G = F.d₁ (e.symm ▶ᵣ G) := by rw [← d₁_act e F, act_act_symm]

lemma d₁_conjIso_act (f : RIso X X) :
    (e.conjIso f ▶ᵣ e ▶ᵣ F).d₁ (e ▶ᵣ F') = (f ▶ᵣ F).d₁ F' := by
  rw [conjIso_act, d₁_act]

lemma d₁_inv_act_self (e : RIso X X) :
    (e⁻¹ ▶ᵣ F).d₁ F = (e ▶ᵣ F).d₁ F := by
  rw [← d₁_act e (e⁻¹ ▶ᵣ F), act_act_inv, F.d₁_comm]

lemma d₁_mul_act_self (e g : RIso X X) :
    ((e*g) ▶ᵣ F).d₁ F ≤ (e ▶ᵣ F).d₁ F + (g ▶ᵣ F).d₁ F := by
  simpa [act_mul, add_comm] using
    SimpleScore.d₁_triangle ((e*g) ▶ᵣ F) (e ▶ᵣ F) F

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Grid.act {F : SimpleScore (Cut X)}
    {s : Finset ℝ} (h : F.Grid s) : (e ▶ᵣ F).Grid s :=
  h.push e.hom.gen

@[simp] lemma act_le_const (r : ℝ) : e ▶ᵣ F ≤ SimpleScore.const r ↔ F ≤ SimpleScore.const r := by
  simpa using act_le_act e F (.const r)

@[simp] lemma const_le_act (r : ℝ) : SimpleScore.const r ≤ e ▶ᵣ F ↔ SimpleScore.const r ≤ F := by
  simpa using act_le_act e (.const r) F

@[simp] lemma act_le_zero : e ▶ᵣ F ≤ 0 ↔ F ≤ 0 := act_le_const ..
@[simp] lemma zero_le_act : 0 ≤ e ▶ᵣ F ↔ 0 ≤ F := const_le_act ..

end RIso
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
