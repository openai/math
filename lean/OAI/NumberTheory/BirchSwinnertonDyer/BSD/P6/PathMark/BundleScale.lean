module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Tensor

/-!
# Scaling bundles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark

namespace VB

universe u v
variable {X Y : QP ℚ} {F G H : Fabric X} {E : VB X}
variable {C : Type u} [Category.{v} C] {D A : C ⥤ Fabric X} {V : C ⥤ VB X}

/-- Twist by a scale. -/
@[instance_reducible] def twist (E : VB X) (s : Scale X) : VB X where
  fiber := E.fiber
  rule u := Rule.of ((E.pull u).fabric.twist (s.pull u))
  ribbon_rule u := (E.pull u).ribbon.twist (s.pull u)
  change_rule u v := fun hv ↦ E.change_rule u v hv

theorem pull_twist (E : VB X) (s : Scale X) (u : Y ⟶ X) :
    (E.twist s).pull u = (E.pull u).twist (s.pull u) := rfl

theorem fabric_twist (E : VB X) (s : Scale X) :
    (E.twist s).fabric = E.fabric.twist s := rfl

variable {J : VB X}

def Hom.twist (f : E ⟶ J) (s : Scale X) : E.twist s ⟶ J.twist s :=
  Hom.ofFabric (f.fabric.twist s)

@[instance_reducible] def twisting (s : Scale X) : VB X ⥤ VB X where
  obj E := E.twist s
  map f := f.twist s
  map_id _ := rfl
  map_comp _ _ := rfl

theorem twisting_pull (s : Scale X) (u : Y ⟶ X) :
    twisting s ⋙ pulling u = pulling u ⋙ twisting (s.pull u) := rfl

theorem Short.twist {J' : VB X} {f : E ⟶ J} {g : J ⟶ J'}
    (h : Short f g) (s : Scale X) : Short (f.twist s) (g.twist s) := ⟨h.inj,h.surj,h.exact⟩

def twistingMul (s t : Scale X) : twisting (s*t) ≅ twisting s ⋙ twisting t :=
  NatIso.ofComponents (fun E => {
    hom := ⟨fun _ ↦ .id,(E.fabric.valid_twist_mul s t _ _).mp⟩
    inv := ⟨fun _ ↦ .id,(E.fabric.valid_twist_mul s t _ _).mpr⟩
    hom_inv_id := rfl
    inv_hom_id := rfl
  }) (fun _ ↦ rfl)

theorem valid_twistOne (E : VB X) {v x} : (E.twist 1).Valid v x ↔ E.Valid v x := by
  simpa only [Scale.frm_one,inv_one,one_smul] using! E.fabric.valid_twist 1 v x

def twistingOne (X : QP ℚ) : twisting 1 ≅ 𝟭 (VB X) :=
  NatIso.ofComponents (fun E => {
    hom := ⟨fun _ ↦ .id,E.valid_twistOne.mp⟩
    inv := ⟨fun _ ↦ .id,E.valid_twistOne.mpr⟩
    hom_inv_id := rfl
    inv_hom_id := rfl
  }) (fun _ ↦ rfl)

end VB

variable {X Y : QP ℚ}

namespace Scale

@[instance_reducible] def line (s : Scale X) : VB X := (VB.one X).twist s

theorem line_rank (s : Scale X) : s.line.Rank 1 := VB.one_rank X

theorem line_fabric (s : Scale X) : s.line.fabric = s.fabric := rfl

theorem pull_line (s : Scale X) (u : Y ⟶ X) : s.line.pull u = (s.pull u).line := rfl

def lineOne (X : QP ℚ) : line 1 ≅ VB.one X := (VB.twistingOne X).app _

end Scale

namespace VB

def tensorTwist (s : Scale X) (E : VB X) : s.line.tensor E ≅ E.twist s :=
  isoOfBijective
    (tensorLift (fun _ => (TensorProduct.lid ℂ _).toLinearMap)
      (fun h k => E.fabric.scale_in (s := s) h k))
    (fun _ => (TensorProduct.lid ℂ _).bijective)

def tensorTwisting (s : Scale X) : leftTensor s.line ≅ twisting s :=
  NatIso.ofComponents (tensorTwist s)
    (fun f ↦ tensor_ext fun x a b => (map_smul (f.atPt x) (show ℂ from a) b).symm)

end VB

def Scale.lineMul (s t : Scale X) : Scale.line (s*t) ≅ s.line.tensor t.line :=
  (VB.twistingMul s t).app (VB.one X) ≪≫
  (VB.tensorTwist t s.line).symm ≪≫ VB.comm t.line s.line

namespace Scale

private theorem koszul_fiber (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    let i := fun z : ℂ ↦ (a*z,b*z)
    let p := fun w : ℂ × ℂ ↦ -(b*w.1) + a*w.2
    Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p := by
  refine ⟨fun _ _ e ↦ h.elim (fun ha ↦ mul_left_cancel₀ ha (congrArg Prod.fst e))
    (fun hb ↦ mul_left_cancel₀ hb (congrArg Prod.snd e)), fun z ↦ ?_, fun w ↦ ⟨fun e ↦ ?_,?_⟩⟩
  · rcases h with ha|hb
    · exact ⟨(0,a⁻¹*z), by simp [ha]⟩
    · exact ⟨(-(b⁻¹*z),0), by simp [hb]⟩
  · rcases h with ha|hb
    · refine ⟨a⁻¹*w.1,Prod.ext (by simp [ha]) (mul_left_cancel₀ ha ?_)⟩
      dsimp
      rw [mul_left_comm,mul_inv_cancel_left₀ ha]
      linear_combination -e
    · refine ⟨b⁻¹*w.2,Prod.ext (mul_left_cancel₀ hb ?_) (by simp [hb])⟩
      dsimp
      rw [mul_left_comm,mul_inv_cancel_left₀ hb]
      linear_combination e
  · rintro ⟨c,rfl⟩; dsimp; ring

variable {s : Scale X} {a b : X.space.All → ℂ}

def enter (ha : ∀ x, s.Reg a x) : VB.one X ⟶ s.line :=
  ⟨fun x ↦ LinearMap.lsmul ℂ ℂ (a x), fun hv ↦ (Fabric.plain X).scale_in (ha _) hv⟩

def leave (ha : ∀ x, s.Reg a x) : line s⁻¹ ⟶ VB.one X :=
  ⟨fun x ↦ LinearMap.lsmul ℂ ℂ (a x), by
    intro v x hv
    change Reg s⁻¹ v x at hv
    exact Reg.one_iff.mp (by simpa only [mul_inv_cancel] using! (ha x).mul hv)⟩

theorem koszul (ha : ∀ x, s.Reg a x) (hb : ∀ x, s.Reg b x)
    (h : ∀ x, a x ≠ 0 ∨ b x ≠ 0) :
    VB.Short (VB.prodLift (leave ha) (leave hb)) (VB.prodDesc (-(enter hb)) (enter ha)) := by
  have k x := koszul_fiber _ _ (h x)
  exact ⟨fun x ↦ (k x).1, fun x ↦ (k x).2.1, fun x ↦ (k x).2.2⟩

end Scale

theorem Scale.pull_zpow (s : Scale X) (v : Y ⟶ X) (n : ℤ) :
    Scale.pull v (s^n) = Scale.pull v s ^ n := by
  apply Subtype.ext
  funext y
  exact map_zpow (front v) (s.val _) n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
