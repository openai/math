module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Targets
import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Feasible
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Theorem
import OAI.NumberTheory.Transcendence.Groups.Group.Descent

/-!
# The instability target
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor

open Matrix
open OAI.NumberTheory.Transcendence Groups
open Pink U ClassNumber

private lemma taut (G : QGrp) (red : Reductive G.sub)
    (v : G.n → ℂ) (rv : IsRationalPoint ℚ v) (hv : v ≠ 0)
    (g : G) (a : ℂ) (na : ¬ IsOfFinOrder a) (hg : g.val.val *ᵥ v = a • v) :
    ∃ u : ℂˣ →* G,
      u ≠ 1 ∧ Regular u ∧ (∀ σ t, u (twist σ t) = G.gal σ (u t)) ∧
      ∀ h : G, (∃ b : ℂ, h.val.val *ᵥ v = b • v) →
        ∃ f : ℂ → G, Regular f ∧ ∀ t : ℂˣ, f t = u t * h * (u t)⁻¹ := by
  have := assemblyStepChevalley
  obtain ⟨P⟩ := exists_orbitPresentation G.closed G.rational red
  obtain ⟨_, _, init⟩ := initial G.closed hv g na hg P
  obtain ⟨m, _, _, best⟩ := optimize one_pos init
  obtain ⟨d, q, h, grade, rat⟩ := best.correct rv
  let u : ℂˣ →* G := (weightedBasisHom d q⁻¹).codRestrict _
    (by simpa only [weightedBasisHom_apply, inv_inv, TrueGrade] using grade)
  have eq (t) : (u t).val = q⁻¹ * weightDiag d t * q :=
    congrArg (q⁻¹ * weightDiag d t * ·) (inv_inv _)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro e
    have one (t) : weightDiag d t = (1 : GL G.n ℂ) := by
      specialize eq t; rw [e] at eq
      change 1 = _ at eq
      simpa [mul_assoc] using congrArg (fun x => q * x * q⁻¹) eq.symm
    obtain ⟨i, hi⟩ := coord_ne hv q
    have z : d i = 0 := by
      apply zpowGroupHom_injective (k := ℂ)
      refine MonoidHom.ext fun t => Units.ext ?_
      change (t ^ d i).val = (t ^ (0:ℤ)).val
      simpa [weightDiag_val] using congrArg (fun x => x.val i i) (one t)
    exact hi (inFlag.mp h.good.high i (z ▸ h.pos))
  · exact regular_subtype_iff.mpr
      (((regular_const.mul (regular_weightDiag d)).mul regular_const).congr (fun t => (eq t).symm))
  · intro σ t
    apply Subtype.ext
    change _ = twist σ (u t).val
    rw [eq, eq, twist_mul, twist_mul, twist_inv, rat σ (.rat _),
      show twist σ (weightDiag d t) = weightDiag d (twist σ t) from map_weightDiag d t σ.toRingHom]
  · rintro s ⟨b, hs⟩
    obtain ⟨f, reg, path⟩ := compare_path (h.right s b hs)
    let z (t) := q⁻¹ * f t * q
    have r : Regular z := (regular_const.mul reg).mul regular_const
    have p (t : ℂˣ) : z t = (u t * s * (u t)⁻¹).val := by
      unfold z
      rw [path, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, eq]
      group
    have mem : ∀ t, z t ∈ G.sub :=
      closed_fill _ (G.closed.preimage r) (fun t => p t ▸ (u t * s * (u t)⁻¹).property)
    exact ⟨fun t => ⟨_, mem t⟩, regular_subtype_iff.mpr r, fun t => Subtype.ext (p t)⟩

public theorem instability_theorem : InstabilityBound := by
  rintro G red n _ _ ρ reg gal v rv hv ⟨g, a, na, hg⟩
  let f := glSum.comp (G.sub.subtype.prod ρ)
  have regf : Regular f := regular_glSum.comp (regular_subtype_val.prodMk reg)
  have inj : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg Prod.fst (glSum_injective h))
  have eq (x) : f x = glSum (x.val, ρ x) := rfl
  have galf (σ x) : f (G.gal σ x) = twist σ (f x) := by
    rw [eq, eq, twist_glSum, gal]; rfl
  let := G.closed.affine_subgroup
  let H : QGrp := {
    n := G.n ⊕ n
    sub := f.range
    closed := regf.zClosed_monoidHom_range
    rational := by
      rintro σ _ _ ⟨x, rfl⟩
      exact ⟨_, galf σ x⟩ }
  let e : G ≃* H := .ofBijective f.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let := H.closed.affine_subgroup
  have rege : Regular e := regular_subtype_iff.mpr regf
  have inv : Regular e.symm := rege.symm_mulEquiv
  let w := Sum.elim (0 : G.n → ℂ) v
  have nw : w ≠ 0 := fun z => hv (funext fun i => congrFun z (Sum.inr i))
  have rat : IsRationalPoint ℚ w := by
    intro σ s
    funext i
    rcases i with i|i
    · exact map_zero σ
    exact congrFun (rv σ s) i
  have act (x : G) (b : ℂ) (scale : (ρ x).val *ᵥ v = b • v) :
      (e x).val.val *ᵥ w = b • w := by
    change (f x).val *ᵥ w = _
    unfold w
    rw [eq, glSum_val, fromBlocks_mulVec_sumElim, mulVec_zero, zero_mulVec,
      add_zero, zero_mulVec, zero_add, scale]
    ext i
    rcases i with i|i
    · exact (smul_zero b).symm
    rfl
  obtain ⟨u, n, ru, gu, p⟩ := taut H (red.range f regf) w rat nw (e g) a na (act _ _ hg)
  refine ⟨e.symm.toMonoidHom.comp u, ?_, inv.comp ru, ?_, ?_⟩
  · intro z
    apply n
    refine MonoidHom.ext (fun t => e.symm.injective ?_)
    rw [MonoidHom.one_apply, map_one]
    exact DFunLike.congr_fun z t
  · intro σ t
    have gale (x) : e (G.gal σ x) = H.gal σ (e x) := Subtype.ext (galf σ x)
    change e.symm (u (twist σ t)) = G.gal σ (e.symm (u t))
    apply e.injective
    rw [gale, e.apply_symm_apply, e.apply_symm_apply, gu]
  · rintro x ⟨b, hx⟩
    obtain ⟨q, r, h⟩ := p (e x) ⟨b, act x b hx⟩
    refine ⟨_, inv.comp r, fun t => ?_⟩
    rw [Function.comp_apply, h, map_mul, map_mul, map_inv, e.symm_apply_apply]
    rfl

end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor
