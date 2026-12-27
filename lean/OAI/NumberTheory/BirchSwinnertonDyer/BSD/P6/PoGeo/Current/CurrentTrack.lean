module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Absolute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TreadPoint

/-!
# Arithmetic transport for the middle anti lattice
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

open CategoryTheory

noncomputable section

namespace Current

variable {L : Latch} {n : ℕ} {t : Tip L.U} {X : QP L.R} {d : X ⟶ X}
  (J : Current n t d)

private def act (p : Track (L.probe t)) :
    X.B (L.probe t) ℚ_[2] →ₗ[ℚ_[2]] X.B (L.probe t) ℚ_[2] :=
  cycl₂ (p.absGal (algebraMap ℚ L.R)) ^ n •
    (J.woven.tread_linear L.webBase ℚ_[2] p).map

private theorem act_def (p : Track (L.probe t)) (x) :
    J.act p x = cycl₂ (p.absGal (algebraMap ℚ L.R)) ^ n •
      J.woven.tread L.webBase ℚ_[2] p x := rfl

private theorem act_one (x) : J.act 1 x = x := by
  rw [show (1 : Track (L.probe t)) = Trail.refl _ by rfl, act_def,
    Trail.absGal_refl, map_one, one_pow, one_smul, J.woven.tread_refl]

private theorem act_mul (p q : Track (L.probe t)) (x) :
    J.act (p*q) x = J.act p (J.act q x) := by
  rw [show p*q = q.trans p from rfl, act_def, act_def, act_def,
    Trail.absGal_trans, map_mul, mul_pow, J.woven.tread_trans,
    J.woven.tread_linear _ _ p _ _, smul_smul, RingHom.id_apply]

private theorem act_deck (p : Track (L.probe t)) (x) :
    J.act p (d.B _ _ x) = d.B _ _ (J.act p x) := by
  rw [act_def, act_def, J.woven.tread_naturality L.webBase ℚ_[2] J.woven,
    d.B_linear _ _ ℚ_[2] _ _, RingHom.id_apply]

private theorem exists_R :
    ∃ R : Track (L.probe t) →* Matrix J.ι J.ι ℤ_[2], ∀ p v,
      (J.pins.basis ℚ_[2]).eval (extendMat ℚ_[2] (R p) *ᵥ v) =
        J.act p ((J.pins.basis ℚ_[2]).eval v) := by
  refine J.pins.representation (algebraMap ℤ_[2] ℚ_[2])
    (Subtype.val_injective) J.spans J.act J.act_one J.act_mul J.act_deck ?_
  intro p x
  refine ⟨(cycl₂unit (p.absGal (algebraMap ℚ L.R))).val ^ n •
    J.woven.tread L.webBase ℤ_[2] p x, ?_⟩
  rw [Pins.coeff_smul, J.woven.bCoeff_tread, act_def, map_pow]
  rfl

/-- Arithmetic representation on the dyadic lattice. -/
def R : Track (L.probe t) →* Matrix J.ι J.ι ℤ_[2] := J.exists_R.choose

theorem pins_R (p : Track (L.probe t)) (v) :
    (J.pins.basis ℚ_[2]).eval (extendMat ℚ_[2] (J.R p) *ᵥ v) =
      cycl₂ (p.absGal (algebraMap ℚ L.R)) ^ n •
        J.woven.tread L.webBase ℚ_[2] p ((J.pins.basis ℚ_[2]).eval v) :=
  J.exists_R.choose_spec p v

theorem continuous_R : Continuous J.R := by
  refine J.pins.continuous (algebraMap ℤ_[2] ℚ_[2]) .subtypeVal (fun p ↦ J.act p)
    ?_ J.R J.exists_R.choose_spec
  intro e x
  simp_rw [J.act_def, map_smul, smul_eq_mul]
  exact ((continuous_cycl₂.comp (Trail.continuous_absGal _)).pow n).mul
    (J.woven.continuous_tread L.webBase _ e x)

theorem spin (g : Loop t.base) (v) :
    extendMat ℚ_[2] (J.R (L.spin t g)) *ᵥ v =
      extendMat ℚ_[2] (J.M g) *ᵥ v := by
  apply (J.pins.basis ℚ_[2]).injective
  rw [J.pins_R, J.pins_M, L.absGal_spin, map_one, one_pow, one_smul]
  have e : L.spin t g = L.minus.trail (Loop.arc g⁻¹) := by
    rw [Loop.arc_inv, Strip.trail_symm]
    rfl
  rw [e, J.woven.tread_trail]

theorem tangent (g : L.G) (v) :
    (J.basis ℚ_[2] (.refl _)).eval (extendMat ℚ_[2] (J.R (L.tangent t g)) *ᵥ v) =
      cycl₂ g.val ^ n • J.woven.tread L.webBase ℚ_[2] (L.tangent t g)
        ((J.basis ℚ_[2] (.refl _)).eval v) := by
  rw [eval_refl, eval_refl, pins_R, L.absGal_tangent]

theorem atAux (a : Arc t.base L.one) (g : L.G) (v) :
    (J.basis ℚ_[2] a).eval (extendMat ℚ_[2] (J.R (L.atAux t a g)) *ᵥ v) =
      cycl₂ g.val ^ n • J.woven.tread L.webBase ℚ_[2] (L.auxiliaryGal g)
        ((J.basis ℚ_[2] a).eval v) := by
  have e : (L.atAux t a g).trans (L.minus.trail a) =
      (L.minus.trail a).trans (L.auxiliaryGal g) := by
    rw [Latch.atAux, MonoidHom.comp_apply, Trail.pull_def, Trail.trans_assoc,
      Trail.trans_assoc, Trail.symm_trans_self, Trail.trans_refl]
  rw [eval_def, eval_def, pins_R, L.absGal_atAux,
    ← J.woven.tread_trail, ← J.woven.tread_trail,
    J.woven.tread_linear L.webBase ℚ_[2] _ _ _, RingHom.id_apply,
    ← J.woven.tread_trans, e, J.woven.tread_trans]

end Current
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
