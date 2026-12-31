module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.SameTransfer
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Action
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A discrepancy at one type

Price d(f) is relevant on the stabilizer and reads transfer on that irreducible.
For each fixed type we only have to check transfer for one invertible item;
Schur gives the rest.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {G P : Roof Γ}

lemma Frame.kernel_pair (D : Frame G P) (x : G.ker) : D.r x (D.e x) := by
  obtain ⟨p, hp⟩ := D.pair.left x
  let y : P.ker := ⟨p, (D.pair.π_eq hp).symm.trans x.property⟩
  obtain ⟨c, h⟩ := isConj_iff.mp (D.match_ker x y hp).symm
  rw [← h, show (x:G) = 1*x*(1:G)⁻¹ by simp]
  exact D.pair.conj hp ((map_one _).trans c.property.symm)

/-- A discrepancy for the type x. -/
structure Price (D : Frame G P) (x : UDual G.ker) (d : D.F → Circle) : Prop where
  cont : ContinuousOn d {f | act (D.L f) x = x}
  mul (f b : D.F) : act (D.L f) x = x → act (D.L b) x = x → d (f*b) = d f * d b
  witness (f : D.F) : act (D.L f) x = x →
    ∃ u : x.rep ≃ₗ[ℂ] x.rep, Item (ad (D.L f)) x.rep u.toLinearMap ∧
      Scales (D.rel f) (tt x.rep u.toLinearMap) (d f)

namespace Price

private lemma proportional {H : Type} [Group H] {X : FRep ℂ H} (sx : X.Simple)
    {θ : H → H} {T : Module.End ℂ X} (hT : Item θ X T)
    (u : X ≃ₗ[ℂ] X) (hu : Item θ X u.toLinearMap) :
    ∃ a : ℂ, T = a • u.toLinearMap := by
  let j := u.symm.toLinearMap ∘ₗ T
  have left v : u (j v) = T v := u.apply_symm_apply _
  have commute h : Commute j (X.ρ h) := by
    apply LinearMap.ext; intro v
    apply u.injective
    change ∀ h v, u _ = X.ρ (θ h) (u v) at hu
    rw [Module.End.mul_apply, Module.End.mul_apply, left, hu, left, hT]
  obtain ⟨a, e⟩ := sx.exists_smul_of_commutes j commute
  exact ⟨a, LinearMap.ext fun v => by
    change T v = a • u v
    rw [← left, e]
    exact map_smul u a v⟩

private lemma stable {H : Type} [Group H] (θ : H →* H) (onto : Function.Surjective θ)
    (X : FRep ℂ H) (sx : X.Simple)
    (T : Module.End ℂ X) (hT : Item θ X T) (hne : T ≠ 0) :
    ∀ h, X.char (θ h) = X.char h := by
  let i : X.Hom (X.comp θ) := ⟨T, fun h => LinearMap.ext (hT h)⟩
  have hi : i ≠ 0 := fun e => hne (congrArg Representation.IntertwiningMap.toLinearMap e)
  have iso := sx.iso (sx.comp_of_surjective onto) hi
  intro h
  rw [← FRep.char_comp]
  exact congrFun iso.char.symm h

private lemma fixed_of_item (x : UDual G.ker) (g : G)
    (T : Module.End ℂ x.rep) (hT : Item (ad g) x.rep T) (hne : T ≠ 0) :
    act g x = x := by
  rw [act_eq]
  change ∀ h, x.urep.char (ad g h) = x.urep.char h
  rw [← x.urep.char_rep]
  exact stable (ad g).toMonoidHom (ad g).surjective _ x.simple T hT hne

variable {D : Frame G P} {x : UDual G.ker} {d : D.F → Circle}

lemma scales (p : Price D x d) (f : D.F) (c : ℂ)
    (hd : act (D.L f) x = x → (d f : ℂ) = c)
    (T : Module.End ℂ x.rep) (hT : Item (ad (D.L f)) x.rep T) :
    Scales (D.rel f) (tt x.rep T) c := by
  by_cases he : T = 0
  · subst T; intro h k _; simp [tt]
  have fix := fixed_of_item _ _ _ hT he
  rw [← hd fix]
  obtain ⟨u, hu, hs⟩ := p.witness f fix
  obtain ⟨a, rfl⟩ := proportional x.simple hT u hu
  have eq h : tt x.rep (a • u.toLinearMap) h = a • tt x.rep u.toLinearMap h := by
    rw [tt, LinearMap.comp_smul, map_smul, tt]
  intro h k e
  rw [eq, eq, hs h k e, mul_smul_comm]

private lemma vertical (p : Price D x d) (f : D.F) (y z : G.ker)
    (l : D.L f = y) (r : D.R f = D.e z)
    (h k : G.ker) (e : h * y = k * z) :
    x.char (h*y) = (d f : ℂ) * x.char (k*y) := by
  have rel : D.rel f h k := by
    rw [Frame.rel, l, r]
    change D.r ((h*y : G.ker):G) _
    rw [e, ← Subgroup.coe_mul, ← map_mul]
    exact D.kernel_pair _
  have item : Item (ad (D.L f)) x.rep (x.rep.ρ y) := by
    intro g v
    rw [l, ad_ker, ← Module.End.mul_apply, ← Module.End.mul_apply,
      ← map_mul, ← map_mul, inv_mul_cancel_right]
  change x.urep.char (h*y) = _ * x.urep.char (k*y)
  rw [← x.urep.char_rep, FRep.char, FRep.char, map_mul, map_mul _ k y]
  exact p.scales f _ (fun _ => rfl) _ item h k rel

lemma diag (p : Price D x d) (y : G.ker) : d (D.diag y) = 1 := by
  have h := p.vertical (D.diag y) y y rfl rfl y⁻¹ y⁻¹ rfl
  rw [inv_mul_cancel] at h
  have ne : x.char 1 ≠ 0 := by
    change x.urep.char 1 ≠ 0
    rw [← x.urep.char_rep, FRep.char_one_group]
    exact Nat.cast_ne_zero.mpr x.simple.dim_pos.ne'
  exact Subtype.ext (mul_right_cancel₀ ne (h.symm.trans (one_mul _).symm))

lemma right (p : Price D x d) (z : G.ker) (hz : z ∈ Subgroup.center _) :
    x.char z = (d (D.right z hz) : ℂ) * x.char 1 := by
  simpa using p.vertical (D.right z hz) 1 z rfl rfl z 1 (by simp)

end Price
end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
