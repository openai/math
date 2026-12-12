module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalAction
import OAI.NumberTheory.Transcendence.Groups.Group.Descent

/-!
# Linearization of actions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Multiplicative

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

/-- A vector group model. -/
structure VectorModel (B : QGrp) (n : Type) [Fintype n] where
  e : B ≃* Multiplicative (n → ℂ)
  regular : Regular e
  gal (σ b) : e (B.gal σ b) = twist σ (e b)

namespace VectorModel
variable {T B : QGrp} {n : Type} [Fintype n]
variable (m : B.VectorModel n)

/-- Vector coordinates. -/
def vec : B ≃ (n → ℂ) := m.e.toEquiv.trans toAdd

lemma regular_vec : Regular m.vec := regular_toAdd.comp m.regular

lemma regular_symm : Regular m.vec.symm := m.regular.symm_mulEquiv.comp regular_ofAdd

lemma vec_mul (x y) : m.vec (x*y) = m.vec x + m.vec y :=
  congrArg toAdd (map_mul m.e x y)

lemma symm_add (v w) : m.vec.symm (v+w) = m.vec.symm v * m.vec.symm w :=
  map_mul m.e.symm (ofAdd v) (ofAdd w)

lemma vec_gal (σ x) : m.vec (B.gal σ x) = twist σ (m.vec x) :=
  congrArg toAdd (m.gal σ x)

lemma symm_gal (σ v) : m.vec.symm (twist σ v) = B.gal σ (m.vec.symm v) := by
  apply m.vec.injective
  rw [Equiv.apply_symm_apply,m.vec_gal,Equiv.apply_symm_apply]

lemma scales (f : B →* B) (hf : Regular f) (c : ℂ) (v) :
    m.vec (f (m.vec.symm (c • v))) = c • m.vec (f (m.vec.symm v)) := by
  let r (w) : Multiplicative ℂ →* B :=
    MonoidHom.mk' (fun x => m.vec.symm (x.toAdd • w)) (by
      intros; rw [toAdd_mul,add_smul,m.symm_add])
  have rr (w) : Regular (r w) := m.regular_symm.comp (regular_toAdd.smul regular_const)
  have u (w) : r w (ofAdd 1) = m.vec.symm w := by
    change m.vec.symm (1 • w) = _
    rw [one_smul]
  have e : f.comp (r v) = r (m.vec (f (m.vec.symm v))) :=
    additive_hom_ext (hf.comp (rr _)) (rr _) (by rw [MonoidHom.comp_apply,u,u,Equiv.symm_apply_apply])
  rw [← m.vec.eq_symm_apply]
  exact DFunLike.congr_fun e (ofAdd c)

variable [DecidableEq n]

lemma exists_linear (a : T.Acts B) :
    ∃ f : T.Rep n, ∀ t x, stdOp (f t) (m.vec x) = m.vec (a.act t x) := by
  have r (t) : Regular (a.act t) := a.regular.comp (regular_const.prodMk regular_id)
  let l (t) : (n → ℂ) →ₗ[ℂ] (n → ℂ) :=
    { toFun v := m.vec (a.act t (m.vec.symm v))
      map_add' := by intros; rw [m.symm_add,map_mul,m.vec_mul]
      map_smul' := m.scales (a.act t).toMonoidHom (r t) }
  let ρ : Representation ℂ T (n → ℂ) :=
    { toFun := l
      map_one' := LinearMap.ext fun v => by
        change m.vec (a.act 1 (m.vec.symm v)) = v
        rw [map_one,MulAut.one_apply,Equiv.apply_symm_apply]
      map_mul' := fun s t => LinearMap.ext fun v => by
        change m.vec (a.act (s*t) _) = m.vec (a.act s (m.vec.symm (m.vec (a.act t _))))
        rw [map_mul,MulAut.mul_apply,Equiv.symm_apply_apply] }
  have hr : CoeffRegular ρ :=
    coeffRegular_iff.mpr fun _ => (m.regular_vec.comp
      (a.regular.comp (regular_id.prodMk regular_const))).vPi
  have hg (σ t v) : ρ (T.gal σ t) (twist σ v) = twist σ (ρ t v) := by
    change m.vec (a.act _ (m.vec.symm (twist σ v))) = _
    rw [m.symm_gal,a.gal,m.vec_gal]; rfl
  refine ⟨ofAction ρ hr hg, fun t x => ?_⟩
  rw [stdOp_ofAction]
  change m.vec (a.act _ (m.vec.symm (m.vec x))) = _
  rw [Equiv.symm_apply_apply]

lemma of_linear (f : T.Rep n) :
    ∃ a : T.Acts B, ∀ t x, stdOp (f t) (m.vec x) = m.vec (a.act t x) := by
  let l (t : T) (x) := m.vec.symm (stdOp (f t) (m.vec x))
  have v (t x) : m.vec (l t x) = stdOp (f t) (m.vec x) := m.vec.apply_symm_apply _
  have one (x) : l 1 x = x := m.vec.injective (by rw [v,map_one,map_one,Module.End.one_apply])
  have mul (s t x) : l (s*t) x = l s (l t x) :=
    m.vec.injective (by rw [v,v,v,map_mul,map_mul]; rfl)
  let a (t) : MulAut B :=
    { toFun := l t
      invFun := l t⁻¹
      left_inv := fun _ => by rw [← mul,inv_mul_cancel,one]
      right_inv := fun _ => by rw [← mul,mul_inv_cancel,one]
      map_mul' := fun x y => m.vec.injective (by rw [v,m.vec_mul,m.vec_mul,map_add,v,v]) }
  let A : T.Acts B :=
    { act := MonoidHom.mk' a (fun s t => DFunLike.ext _ _ (mul s t))
      regular := m.regular_symm.comp (regular_stdOp (f.regular.comp regular_fst)
        (m.regular_vec.comp regular_snd))
      gal := fun σ t x => by
        change l _ _ = B.gal σ (l t x)
        apply m.vec.injective
        rw [v,m.vec_gal,m.vec_gal,v,f.gal,stdOp_gal] }
  exact ⟨A,fun t x => (v t x).symm⟩
