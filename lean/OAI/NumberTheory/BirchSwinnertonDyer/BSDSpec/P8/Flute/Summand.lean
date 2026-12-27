module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianProjective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TracePlusTate

/-!
# Identifying the summand as dual to the projected Tate representation
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Abelian Trace BSD BSD.Common
open scoped TensorProduct RepNotation


private lemma dual_step {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    {f : Module.End ℂ V}
    {r : Representation ℂ G (LinearMap.range f)}
    {s : Representation ℂ G (LinearMap.range f.dualMap)}
    (hr : Restricted ρ r) (hs : Restricted ρ.dual s)
    (hf : IsIdempotentElem f) :
    (Rho.of s).Iso (Rho.of r).dual := by
  let j := (LinearMap.range f).subtype.dualMap ∘ₗ (LinearMap.range f.dualMap).subtype
  have idem x : f (f x) = f x := DFunLike.congr_fun hf x
  have inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, φ, rfl⟩ h
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    have : φ (f (f x)) = 0 := DFunLike.congr_fun h (f.rangeRestrict x)
    rw [idem] at this
    exact this
  have sur : Function.Surjective j := by
    intro φ
    refine ⟨f.dualMap.rangeRestrict (φ.comp f.rangeRestrict), LinearMap.ext ?_⟩
    rintro ⟨_, x, rfl⟩
    exact congrArg φ (Subtype.ext (show f (f (f x)) = f x by rw [idem,idem]))
  refine ⟨.ofLinearEquiv (.ofBijective j ⟨inj,sur⟩) (fun g φ => LinearMap.ext fun x => ?_)⟩
  change (s g φ).val x = φ.val (r (g⁻¹) x)
  rw [hr,hs]; rfl

variable {K : Type} [Field K] [CharZero K] (A : AV K)
  (e : A.spec.Coeff) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

public abbrev model := (A.projRep ℓ (coeffEquiv _ e)).dual

variable (he : IsIdempotentElem e) (H : H1 A.spec ℓ)
include he

private lemma idem {p} (hp : H.Pullback p) : IsIdempotentElem (p e) := by
  obtain ⟨i, hi⟩ := H.dual_equiv A hp
  refine LinearMap.ext fun x => (Module.evalEquiv ℂ H.V).injective
    (LinearMap.ext fun φ => ?_)
  have h : (p e).dualMap ((p e).dualMap φ) = (p e).dualMap φ := by
    apply i.injective
    change i _ = i _
    rw [hi,hi]
    exact DFunLike.congr_fun ((he.map (coeffEquiv _)).map (A.actVpC ℓ)) _
  exact DFunLike.congr_fun h x

public lemma restricted_model {p} (hp : H.Pullback p)
    {r : Representation ℂ (Galois K) (LinearMap.range (p e))} (hr : Restricted H.ρ r) :
    (Rho.of r).Iso (model A e ℓ) := by
  obtain ⟨q,hq,s,hs,h⟩ := H.exists_dual_range A e
  obtain rfl := hp.unique hq
  exact (Rho.of r).dual_dual.symm.trans
    (((dual_step hr hs (idem A e ℓ he H hp)).symm.trans h).dual)

public lemma summand_iff (V) :
    Summand A.spec e ℓ V ↔ V.Iso (model A e ℓ) := by
  constructor
  · rintro ⟨H,p,hp,r,hr,h⟩
    exact h.trans (restricted_model A e ℓ he H hp hr)
  · intro h
    obtain ⟨H⟩ := H1.nonempty A ℓ
    obtain ⟨p,hp,r,hr,-⟩ := H.exists_range A e
    exact ⟨H,p,hp,r,hr,h.trans (restricted_model A e ℓ he H hp hr).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
