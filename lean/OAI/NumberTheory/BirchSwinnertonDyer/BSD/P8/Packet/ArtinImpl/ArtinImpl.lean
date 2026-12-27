module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Value
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

/-!
# Twist values via the Artin theorem
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.ArtinImpl

open Common BSDSpec.Abelian
open scoped TensorProduct RepNotation

theorem twistValues : TwistValues := by
  intro K _ _ A hA χ ho
  let := Places.canonical K
  obtain ⟨L,τ,h⟩ := GalAbs.exists_factor (twistLine χ) ho
  have := NumberField.of_module_finite K L
  obtain ⟨c,hc⟩ := (artin hA.av 1 .one τ L.val).1
  rw [show Representation.pull _ τ = twistLine χ from h.symm] at hc
  exact (AV.twistOk_of_center ho (HasCenter.of_lead hc)).1

theorem ne_zero {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (A : AV K)
    {π : Galois K →* Gal(L/K)} (hπ : BSDSpec.P8.Restriction π)
    {χ : Gal(L/K) →* ℂ} (hχ : χ ≠ 1)
    (hsurj : Function.Surjective (A.extend K L)) :
    A.spec.TwistOk (χ.comp π) ∧ A.spec.twistValue (χ.comp π) ≠ 0 := by
  obtain ⟨i,hi⟩ := hπ
  obtain rfl : π = (GalAbs.quotient i).toMonoidHom :=
    MonoidHom.ext fun σ => AlgEquiv.ext fun x => i.injective
      ((hi σ x).symm.trans (GalAbs.quotient_apply i σ x).symm)
  let τ : Representation ℂ Gal(L/K) ℂ :=
    (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp χ
  obtain ⟨g,hg⟩ : ∃ g, χ g ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext h)
  have htriv (x) : A.ptsRep ℂ L g x = x := by
    induction x with
    | tmul c P =>
      obtain ⟨P,rfl⟩ := hsurj P
      simp
    | add _ _ hx hy => rw [map_add,hx,hy]
  have hn (f : τ →ᵣ A.ptsRep ℂ L) (v) : f v = 0 := by
    have hh := f.isIntertwining _ _ g v
    rw [htriv, show τ g v = χ g • v from rfl, map_smul] at hh
    apply (smul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hg)
    rw [sub_smul, one_smul, hh, sub_self]
  have : Subsingleton (τ →ᵣ A.ptsRep ℂ L) :=
    ⟨fun f f' => DFunLike.ext _ _ fun v => by rw [hn,hn]⟩
  have h0 : A.twistMultiplicity 1 τ = 0 :=
    (A.twistMultiplicity_one τ).trans Module.finrank_zero_of_subsingleton
  let := Places.canonical K
  obtain ⟨c,hc⟩ := (artin A 1 .one τ i).1
  obtain ⟨ok,e⟩ := AV.twistOk_of_center (χ := χ.comp _)
    (openKer_pull_quotient τ i) (HasCenter.of_lead hc)
  rw [ite_eq_left h0] at e
  exact ⟨ok, e.symm ▸ hc.ne_zero⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.ArtinImpl
