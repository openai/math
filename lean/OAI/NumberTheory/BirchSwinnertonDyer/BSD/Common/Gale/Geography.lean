module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale.Climate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale.Deep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.AVDRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact

/-!
# Supply of concurrent special-fiber evidence

For an elliptic curve with good reduction after a finite extension.
For every positive Weil element, pass to a field where it represents
a Frobenius and where the curve has good reduction. The crystalline
calculation and prime-to-p specializations can then be conducted on
the same good special fiber.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale

open Hodge CategoryTheory Function Filter Topology
open Module (finrank)
open scoped BSD.ModuleTop

variable {p ℓ : Nat.Primes}

noncomputable def linear {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {X Y : CRep R G} (e : X ≅ Y) : X ≃ₗ[R] Y :=
  .ofLinearMap e.hom.hom e.inv.hom
    (congrArg CRep.Hom.hom e.inv_hom_id)
    (congrArg CRep.Hom.hom e.hom_inv_id)

section Local
variable (K : Base p)

private lemma neResidue (h : ℓ ≠ p) : NeZero (ℓ.val : LocalRes K) :=
  have := charP_localRes K p
  ⟨by rw [Ne, CharP.cast_eq_zero_iff _ p.val, ℓ.prop.dvd_iff_eq p.prop.ne_one]
      exact fun e => h (Subtype.ext e)⟩

private lemma good_iff (B : AV K) (V : CRep ℚ_[ℓ] (Gp p)) (h : ℓ ≠ p)
    (e : V.res K.iota ≅ B.VpRep ℓ) :
    B.Good ↔ ∀ g, K.iota g ∈ localInertia ℚ_[p] → V.ρ (K.iota g) = 1 := by
  let i : V ≃ₗ[ℚ_[ℓ]] B.Vp ℓ := linear e
  have hi (g x) : i (V.ρ (K.iota g) x) = B.ρV ℓ g (i x) := e.hom.comm g x
  simp_rw [B.good_iff ℓ (neResidue K h).out, K.iota_mem_inertia]
  constructor
  · intro hb g hg; ext x : 1
    apply i.injective
    rw [hi, show B.ρV ℓ g = 1 from hb hg]
    rfl
  · intro hb g hg
    change B.ρV ℓ g = 1
    refine LinearMap.ext fun x => ?_; obtain ⟨x,rfl⟩ := i.surjective x
    rw [← hi, hb g hg]; rfl

variable (B : AV K) (hb : B.Good)
variable {w : WeilP p} (r : Realizes K w)
variable {q : ℕ} {a : ℤ} (hl : Law q a B.special.arith)

include hb r hl

private lemma away (V : CRep ℚ_[ℓ] (Gp p)) (h : ℓ ≠ p) (hd : B.special.dim = 1)
    (e : V.res K.iota ≅ B.VpRep ℓ) : Echo q a (V.ρ w.gal) := by
  have := neResidue K h
  have := hb.isAV
  have := Module.nontrivial_of_finrank_pos
    (show 0 < finrank ℚ_[ℓ] (B.special.Vp ℓ) by rw [GS.finrank_Vp, hd]; decide)
  let i : B.Vp ℓ ≃ₗ[ℚ_[ℓ]] V := linear e.symm
  have comm (g x) : V.ρ (K.iota g) (i x) = i (B.ρV ℓ g x) := (e.inv.comm g x).symm
  refine (hl.map (GS.onVpEnd ℓ)).echo (i.toLinearMap.comp (B.spVp ℓ))
    (i.injective.comp (B.spVp_injective ℓ)) fun x => ?_
  obtain ⟨g,hg,he⟩ := r.diff
  rw [←he, map_mul, (good_iff K B V h e).mp hb g hg, mul_one]
  change V.ρ _ (i (B.spVp ℓ x)) = _
  rw [comm, ← B.spVp_arith, GS.ffArith_ρV]
  rfl

private lemma here (V : CRep ℚ_[p] (Gp p)) [Module.Finite ℚ_[p] V]
    (hd : finrank ℚ_[p] V = 2)
    (e : V.res K.iota ≅ B.VpRep p) : Echo q a (Air.weil p V w) := by
  let U := B.VpRep p
  have := Module.nontrivial_of_finrank_pos
    (show 0 < finrank K.unr (Cris K U) by
      rw [(Crystal.av_isCris K B hb).finrank_D, ← (linear e).finrank_eq]
      exact hd.symm ▸ (by decide : 0 < 2))
  obtain ⟨ρ,he,_⟩ := Crystal.good_action K B hb
  let F := ρ B.special.arith
  let f := (Air.ofCris V K).comp ((Cris.map K e.inv).restrictScalars ℚ_[p])
  refine (hl.map ρ).echo f ((Air.ofCris_injective V K).comp
    (D.map_injective .cris (linear e.symm).injective)) fun z => ?_
  have hfφ (n : ℕ) : (Air.phi p V ^ n) (f (F z)) = f ((Cris.phi K U ^ n) (F z)) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n h => rw [pow_succ', LinearEquiv.mul_apply, h, pow_succ']; rfl
  have hfw : (Air.phi p V ^ w.deg) (f (F z)) = f z := by
    rw [← r.deg, zpow_natCast, hfφ, ← Cris.phiLin_apply,
      ← Module.End.mul_apply, show Cris.phiLin K U * F = 1 from he, Module.End.one_apply]
  obtain ⟨g,hg⟩ := r.mem
  rw [← hfw, Air.weil_gal, ← hg]
  exact Air.ofCris_gal K g _

end Local

variable (V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p))
variable (A : AV ℚ_[p])

/-- Transport to the finite local base. -/
noncomputable def locally (e : ∀ ℓ, V ℓ ≅ A.VpRep ℓ) (K : Base p) (ℓ) :
    (V ℓ).res K.iota ≅ (A.bc (algebraMap ℚ_[p] K)).VpRep ℓ :=
  (CRep.resFunctor K.iota).mapIso (e ℓ) ≪≫
    (by rw [← K.restrict_prolong_base]; exact GS.resVpRep ..)

variable [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (V ℓ)]

public lemma of_good (e : ∀ ℓ, V ℓ ≅ A.VpRep ℓ) (c : Climate p V)
    (L : Base p) (hg : (A.bc (algebraMap ℚ_[p] L)).Good) : PGCase p V := by
  let u := locally V A e
  have unr (ℓ) (h : ℓ ≠ p) := (good_iff L _ (V ℓ) h (u L ℓ)).mp hg
  refine PG c ?_ ?_ ?_
  · exact ⟨L,(Crystal.av_isCris L _ hg).surj _ (linear (u L p).symm).surjective⟩
  · intro ℓ h
    have ev : ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, g.val ∈ Set.range L.iota :=
      (continuous_subtype_val.tendsto _).eventually L.near_range
    filter_upwards [ev]; rintro g ⟨g',he⟩
    rw [← he]; exact unr ℓ h g' (he.symm ▸ g.property)
  intro w hw
  obtain ⟨K,hm,hd,deep⟩ := deep w hw L.near_range
  have r : Realizes K w := ⟨hm,hd⟩
  let B := A.bc (algebraMap ℚ_[p] K)
  have hb : B.Good := by
    obtain ⟨ℓ,h⟩ := exists_ne p
    refine (good_iff K B (V ℓ) h (u K ℓ)).mpr fun g h' => ?_
    obtain ⟨g',he⟩ := deep g h'
    rw [←he]; exact unr ℓ h g' (he.symm ▸ h')
  have := hb.isAV
  have dim : B.special.dim = 1 := by
    have hv : finrank ℚ_[p] (B.Vp p) = 2 :=
      (linear (u K p)).finrank_eq.symm.trans (c.dim p)
    rw [GS.finrank_Vp] at hv
    rw [AV.dim_special]; omega
  rw [show size p w = Nat.card (LocalRes K) by
    rw [size, ← hd, Int.toNat_natCast, K.card_residue]]
  obtain ⟨ha,hl⟩ := av_law _ dim
  exact ⟨_,ha,here K B hb r hl (V p) (c.dim p) (u K p),
    fun ℓ h => away K B hb r hl (V ℓ) h dim (u K ℓ)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale
