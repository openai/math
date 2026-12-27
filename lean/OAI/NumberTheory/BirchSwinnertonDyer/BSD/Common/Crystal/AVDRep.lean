module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl

/-!
# Crystalline results for good reduction

Transfer the SpecialAction via the isomorphism from integral Tate.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Hodge IsLocalRing CategoryTheory Function
open scoped BSD.LocalIntAlgebra BSD.ModuleTop

variable {p : Nat.Primes} (K : Base p)

namespace Model

variable {A : AV K} (M : GroupModel (LocalInt K) A.toGS)
  [M.scheme.IsSmooth] [M.scheme.Separated] [M.scheme.FiniteType]

@[expose] def inc : M.scheme.intTateV K ⟶ A.VpRep p :=
  M.scheme.intTateVIncl K ≫ M.generic.onVpRep p

variable [IsIso M.generic]

lemma inc_injective : Injective (inc K M) :=
  (GS.isoVp p (asIso M.generic)).injective.comp (M.scheme.intTateVIncl_injective K)

lemma inc_surjective [AlgebraicGeometry.IsProper M.scheme.scheme.hom] : Surjective (inc K M) :=
  (GS.isoVp p (asIso M.generic)).surjective.comp (M.scheme.intTateVIncl_surjective K)

end Model

variable (A : AV K)

local notation "G" => A.localNeron.scheme
local notation "U" => GS.intTateV K G
local notation "V" => A.VpRep p

private lemma inc_sq (f : A.toGS ⟶ A.toGS) :
    (GS.neronMap (LocalInt K) f).intTateVMap K ≫ Model.inc K A.localNeron =
      Model.inc K A.localNeron ≫ f.onVpRep p := by
  ext x
  let m := A.localNeron.generic
  let u := GS.neronMap (LocalInt K) f
  let v := u.bc (algebraMap _ K)
  have e : v ≫ m = m ≫ f := GS.extends_neronMap (LocalInt K) f
  change m.onVp p ((G).intTateVIncl K (u.intTateVMap K x)) = _
  rw [GS.intTateVIncl_map]
  have := congrArg (fun w => w.onVp p) e
  rw [GS.onVp_comp,GS.onVp_comp] at this
  exact LinearMap.congr_fun this _

private lemma neron (h : A.Good) :
    IsCris K V ∧ Nonempty (SpecialAction K G) := by
  have := h.proper
  have := h.isAV
  obtain ⟨a,_,_,b⟩ := comparison K G
    (GS.FiniteHeight.of_iso (asIso A.localNeron.generic).symm (GS.finiteHeight A.toGS))
    (GS.finiteHeight A.special)
  exact ⟨a.surj _ (Model.inc_surjective K A.localNeron), b⟩

theorem av_isCris (h : A.Good) : IsCris K V := (neron K A h).1

attribute [local instance] Hodge.D.crisFinite

theorem good_action (h : A.Good) :
    ∃ ρ : End A.special →+* Module.End K.unr (Cris K V),
      Cris.phiLin K V * ρ A.special.frob = 1 ∧
      (∀ f : A.toGS ⟶ A.toGS, ∀ x,
        ρ (A.specialMap A f) x = Cris.map K (f.onVpRep p) x) ∧
      ∀ f : A.special ⟶ A.special, f.IsIsogeny →
        ‖((GS.ker f).finOrder : K.unr)‖ ≤ ‖LinearMap.det (ρ f)‖ := by
  obtain ⟨_,⟨r⟩⟩ := neron K A h
  have := h.proper
  let i := Model.inc K A.localNeron
  let j : U ≅ V := CRep.isoOfRepEquiv (.ofLinearEquiv (.ofBijective i.hom
    ⟨Model.inc_injective .., Model.inc_surjective K A.localNeron⟩) i.comm)
  let e : Cris K U ≃ₗ[K.unr] Cris K V := D.mapIso .cris K j
  have phi (x) (n : ℕ) :
      (Cris.phi K V ^ n) (e x) = e ((Cris.phi K U ^ n) x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,ih]; rfl
  let ρ : End A.special →+* Module.End K.unr (Cris K V) :=
    (e.conjAlgEquiv K.unr).toRingEquiv.toRingHom.comp r.ρ
  have rho (u : End A.special) (x) : ρ u (e x) = e (r.ρ u x) := by
    change e (r.ρ u (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  refine ⟨ρ,mul_eq_one_comm.mpr (LinearMap.ext ?_),?_,?_⟩
  · intro x; obtain ⟨x,rfl⟩ := e.surjective x
    rw [Module.End.mul_apply,Cris.phiLin_apply,phi,rho]
    exact congrArg e (LinearMap.congr_fun r.frob x)
  · intro f x; obtain ⟨x,rfl⟩ := e.surjective x
    rw [rho, show r.ρ (A.specialMap A f) = _ from r.natural (GS.neronMap (LocalInt K) f)]
    exact congrArg (fun u => Cris.map K u x) (inc_sq K A f)
  · intro f hf
    rw [show LinearMap.det (ρ f) = _ from LinearMap.det_conj (r.ρ f) e]
    exact r.det f hf

/-- The specialization for good reduction over ℚ_p. -/
theorem av_exists_special_action (A : AV ℚ_[p]) (h : A.Good) :
    ∃ ρ : End A.special →+* Module.End ℚ_[p] (Cris (base p) (A.VpRep p)),
      Cris.phi (base p) (A.VpRep p) * ρ A.special.frob = 1 ∧
      (∀ f : A.toGS ⟶ A.toGS, ∀ x,
        ρ (A.specialMap A f) x = Cris.map (base p) (f.onVpRep p) x) ∧
      ∀ f : A.special ⟶ A.special, f.IsIsogeny →
        ‖((GS.ker f).finOrder : ℚ_[p])‖ ≤ ‖LinearMap.det (ρ f)‖ := by
  obtain ⟨ρ,hρ,nat,det⟩ := good_action (base p) A h
  refine ⟨ρ,LinearMap.ext (fun x => ?_),nat,det⟩
  have d : localDeg ℚ_[p] (base p) = 1 := (base p).unr_degree.symm.trans
    (Module.finrank_self ℚ_[p])
  have := LinearMap.congr_fun hρ x
  rw [Module.End.mul_apply,Cris.phiLin_apply,d,pow_one] at this
  exact this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
