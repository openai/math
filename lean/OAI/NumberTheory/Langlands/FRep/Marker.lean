module

public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs
import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.FRep.Frobenius

/-! # Marked induction

Preservation of intertwining numbers by induction, given auxiliary action
separating the identity coset. Used with a twist detecting a single place.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {H G : Type*} [Group H] [Group G]
  {f : H →* G} [f.range.FiniteIndex] {X Y : FRep k H}

private theorem eval_zero
    (g : G) {h h' : H} (hc : f h' = g⁻¹ * f h * g)
    {a : k} (ha : a ≠ 1) (hx : X.ρ h = a • 1) (hy : Y.ρ h' = 1)
    (u : X.Hom ((Y.ind f).comp f)) (x : X) :
    Y.indEval f g⁻¹ (u x) = 0 := by
  have hu := u.comm h x
  rw [hx, LinearMap.smul_apply, Module.End.one_apply, map_smul, ρ_comp] at hu
  have hv := congrArg (Y.indEval f g⁻¹) hu
  have hc' : g⁻¹ * f h = f h' * g⁻¹ := by rw [hc, mul_inv_cancel_right]
  rw [map_smul, indEval_ρ, hc', indEval_mul, hy, Module.End.one_apply] at hv
  rw [← smul_eq_zero_iff_right (sub_ne_zero.mpr ha), sub_smul, hv, one_smul, sub_self]


private theorem homDim_marker_aux
    (e : ((Y.ind f).comp f).Hom Y) (he : ∀ y, e y = Y.indEval f 1 y)
    (i : Y.Hom ((Y.ind f).comp f)) (hi : ∀ y, e (i y) = y)
    (h : ∀ g ∉ f.range, ∃ (m n : H) (a : k), f n = g⁻¹ * f m * g ∧
      a ≠ 1 ∧ X.ρ m = a • 1 ∧ Y.ρ n = 1) :
    X.homDim ((Y.ind f).comp f) = X.homDim Y := by
  let r : X.Hom ((Y.ind f).comp f) →ₗ[k] X.Hom Y := {
    toFun := e.comp
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  refine (LinearEquiv.ofBijective r ⟨?_, ?_⟩).finrank_eq
  · apply (injective_iff_map_eq_zero r).mpr
    intro u hu
    ext x
    have he0 : e (u x) = 0 := congrArg (fun v : X.Hom Y => v x) hu
    rw [he] at he0
    change u x = 0
    refine ind_ext fun g => ?_
    rw [map_zero]
    by_cases hg : g ∈ f.range
    · obtain ⟨m, rfl⟩ := hg
      rw [← mul_one (f m), indEval_mul, he0, map_zero]
    · obtain ⟨m,n,a,hc,ha,hx,hy⟩ := h g⁻¹ (by simpa using hg)
      simpa using eval_zero g⁻¹ hc ha hx hy u x
  · intro v
    refine ⟨i.comp v, ?_⟩
    ext x
    exact hi (v x)


public theorem homDim_ind_marker (hf : Function.Injective f)
    (h : ∀ g ∉ f.range, ∃ (m n : H) (a : k), f n = g⁻¹ * f m * g ∧
      a ≠ 1 ∧ X.ρ m = a • 1 ∧ Y.ρ n = 1) :
    (X.ind f).homDim (Y.ind f) = X.homDim Y := by
  rw [X.homDim_ind_left _ hf]
  exact homDim_marker_aux (Y.indCounit f) (fun _ => rfl) (Y.indUnit hf)
    (Y.indCounit_unit hf) h

/-- Suppose some `m : H` marked by a twist has unmarked lifts of its
outside conjugates. If `X` and `Y` don't see these elements (`X` acts trivially on
`m` and `Y` acts trivially on the unmarked lifts), then the intertwining number
is preserved on twisting both sides and then inducing. -/
public theorem homDim_ind_twist_marker (hf : Function.Injective f)
    {χ : H →* k} {m : H} (hχ : χ m ≠ 1) (hx : X.ρ m = 1)
    (h : ∀ g ∉ f.range, ∃ n, f n = g⁻¹ * f m * g ∧ χ n = 1 ∧ Y.ρ n = 1) :
    ((X.twist χ).ind f).homDim ((Y.twist χ).ind f) = X.homDim Y := by
  rw [homDim_ind_marker hf, homDim_twist]
  intro g hg
  obtain ⟨n,hc,hn,hy⟩ := h g hg
  exact ⟨m, n, χ m, hc, hχ, by rw [ρ_twist, hx], by rw [ρ_twist, hy, hn, one_smul]⟩

end OAI.NumberTheory.Langlands.FRep
