module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Open
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.MarkAway
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Monodromy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.TateGm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Hodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Cartier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Local control

For a semi-abelian extension as in `cartier_isCris`, inertia
control away from the coefficient prime: if an inertia element
acts trivially on abelian homology, it acts trivially on
semi-abelian homology. Indeed, in the Cartier description all the
Kummer cocycles then specialize to zero, since they are rational
coboundaries.

Deduce good-prime compatibility and uniform ramification control.
Apply to effectivity of marked homology.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Hodge CategoryTheory P4 Filter
open scoped BSD.ModuleTop TensorProduct

variable {p ℓ : Nat.Primes}

namespace AV

lemma kummer_trivial_loc (A : AV ℚ_[p])
    (hn : ‖(ℓ.val : ℚ_[p])‖ = 1) {g : GalAbs ℚ_[p]} (ha : A.ρV ℓ g = 1)
    {y c} (h : A.IsKummer ℓ y c) :
    (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] c g = 0 := by
  let x : A.boundedOver ℚ_[p] := ⟨A.extend ℚ_[p] ℚ_[p] y, ?_⟩
  let i := AlgHom.id ℚ_[p] (AlgebraicClosure ℚ_[p])
  have hi : GalAbs.restrict i g = g :=
    AlgEquiv.ext fun a => GalAbs.restrict_apply i g a
  obtain ⟨t,ht⟩ := (h.loc i).split_vp (x := x) hn
  simpa only [hi,ha,Module.End.one_apply,sub_self] using ht g
  · change _ ∈ (A.toGS.bc (algebraMap ℚ_[p] ℚ_[p])).bounded
    rw [GS.bounded_eq_top_of_isAV]; trivial

end AV

namespace CRep

variable {V L : CRep ℚ_[ℓ] (GalAbs ℚ_[p])} {g : GalAbs ℚ_[p]}

lemma trivial_via_iso (e : V ≅ L) (h : L.ρ g = 1) : V.ρ g = 1 := by
  have hi : Function.Injective e.hom := Function.LeftInverse.injective
    (show Function.LeftInverse e.inv e.hom from fun x => by
      rw [← LinearMap.comp_apply, ← CRep.hom_comp, e.hom_inv_id]; rfl)
  exact LinearMap.ext fun x => hi (by rw [e.hom.comm,h]; rfl)

lemma trivial_via_dual [Module.Finite ℚ_[ℓ] V] [IsModuleTopology ℚ_[ℓ] V]
    [Module.Finite ℚ_[ℓ] L] [IsModuleTopology ℚ_[ℓ] L] [Nontrivial L]
    (hl : L.ρ g = 1) (hv : (V.linHom L).ρ g = 1) :
    V.ρ g = 1 := by
  apply LinearMap.ext
  intro x
  rw [Module.End.one_apply, ← sub_eq_zero]
  by_contra h
  obtain ⟨l,he⟩ := Module.Projective.exists_dual_eq_one ℚ_[ℓ] h
  obtain ⟨a,ha⟩ := exists_ne (0 : L)
  let f := l.smulRight a
  have h1 : L.ρ g (f (V.ρ g⁻¹ (V.ρ g x))) = f (V.ρ g x) :=
    LinearMap.congr_fun (LinearMap.congr_fun hv f) _
  rw [hl, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, Module.End.one_apply, Module.End.one_apply] at h1
  have h2 : f (V.ρ g x - x) = 0 := by rw [map_sub,← h1, sub_self]
  rw [LinearMap.smulRight_apply,he,one_smul] at h2
  exact ha h2

end CRep

variable {ι : Type} [Fintype ι]
namespace GS

section
variable {Y : GS ℚ_[p]} [Y.IsSplitSemiAV]
  {A : AV ℚ_[p]} {i : splitTorus ℚ_[p] ι ⟶ Y} {j : Y ⟶ A.toGS}

lemma cartier_inertia (h : SmoothExact i j) (hne : ℓ ≠ p)
    {g : GalAbs ℚ_[p]} (hg : g ∈ localInertia ℚ_[p]) (ha : A.ρV ℓ g = 1) :
    (Y.VpRep ℓ).ρ g = 1 := by
  classical
  have hn : ‖(ℓ.val : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes p.prop ℓ.prop).mpr fun e => hne (Subtype.ext e.symm))
  have hd : A.dual.ρV ℓ g = 1 := by
    change g ∈ (A.dual.ρV ℓ).ker
    obtain ⟨_,hf⟩ := A.isogenous_dual
    rw [← (hf.equivVp ℓ).ker_eq]
    exact ha
  let L := (Gm ℚ_[p]).VpRep ℓ
  have : Nontrivial L := Module.nontrivial_of_finrank_pos
    (Gm.finrank_Vp (K := ℚ_[p]) (p := ℓ) |>.symm ▸ Nat.zero_lt_one)
  have hl : L.ρ g = 1 := LinearMap.ext fun x => (Gm.ρV_cyc g x).trans (by
    rw [cyc_localInertia hn hg, Units.val_one,map_one,one_smul]; rfl)
  obtain ⟨f,π,he,hπ⟩ := A.cartier_vp ℓ h (.refl L)
  refine CRep.trivial_via_dual hl (Coeff.fixed_exact he.exact g hd
    (Pi.basisFun ℚ_[ℓ] ι).span_eq ?_)
  rintro _ ⟨k,rfl⟩
  obtain ⟨y,c,z,hc,e,hz⟩ := hπ k
  refine ⟨z,e.trans (Pi.basisFun_apply ..).symm,sub_eq_zero.mp ?_⟩
  rw [hz,A.dual.kummer_trivial_loc hn hd hc,map_zero]

lemma cartier_ram (h : SmoothExact i j) :
    ∃ r : ℝ, ∀ ℓ : Nat.Primes, ℓ ≠ p →
      ∀ g ∈ localUpper ℚ_[p] r, (Y.VpRep ℓ).ρ g = 1 := by
  obtain ⟨r,hr⟩ := uniform_upper (fun ℓ => A.VpRep ℓ) A.finrank_inertia_eq
  exact ⟨r,fun ℓ hne g hg => cartier_inertia h hne (localUpper_le_inertia _ _ hg)
    (hr ℓ (Coeff.away_nonzero hne) hg)⟩

lemma cartier_good (h : SmoothExact i j) (ha : A.Good) :
    IsCris (base p) (Y.VpRep p) ∧
    ∀ ℓ : Nat.Primes, ℓ ≠ p →
      ∀ g ∈ localInertia ℚ_[p], (Y.VpRep ℓ).ρ g = 1 := by
  refine ⟨cartier_isCris h (ha.isCris (base p)),fun ℓ hne g hg =>
    cartier_inertia h hne hg ?_⟩
  have ht : A.ρT ℓ g = 1 := A.localUnram_ρT ha ℓ (Coeff.away_nonzero hne) hg
  change (A.ρT ℓ g).baseChange ℚ_[ℓ] = 1
  rw [ht]; exact LinearMap.baseChange_id ..

end

variable {Y : GS ℚ} [Y.IsSplitSemiAV]

public lemma SmoothExact.cof_goodAt {A : AV ℚ} {i : splitTorus ℚ ι ⟶ Y}
    {j : Y ⟶ A.toGS} (h : SmoothExact i j) (ha : A.GoodAt (ratPlace p)) :
    Y.cof.GoodAt p := by
  obtain ⟨hc,hu⟩ := cartier_good (A := A.bc (algebraMap ℚ ℚ_[p])) (ι := ι)
    (h.bc _) ha
  exact Coeff.goodAt_iff_rational.mpr ⟨hc.iso (Y.vpCofIsoAt p p).symm,
    fun ℓ hne g hg => CRep.trivial_via_iso (Y.vpCofIsoAt p ℓ) (hu ℓ hne g hg)⟩

public lemma cof_ramBounded (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes) :
    Y.cof.RamBounded p := by
  obtain ⟨n,_,_,_,h⟩ := (Y.bc (algebraMap ℚ ℚ_[p])).exists_standard_extension
  obtain ⟨r,hr⟩ := cartier_ram h
  exact Coeff.ramBounded_iff_rational.mpr ⟨r,fun ℓ hne g hg =>
    CRep.trivial_via_iso (Y.vpCofIsoAt p ℓ) (hr ℓ hne g hg)⟩

lemma cof_eventually_goodAt (Y : GS ℚ) [Y.IsSplitSemiAV] :
    ∀ᶠ p in cofinite, Y.cof.GoodAt p := by
  obtain ⟨_,A,_,_,h⟩ := Y.exists_standard_extension
  exact A.eventually_goodAt.mono (fun _ => h.cof_goodAt)

end GS
namespace OneMotive

variable {Y : GS ℚ} {a : Shape}

public lemma cof_goodAt [Y.IsSemiAV] (M : OneMotive Y a) (h : Y.cof.GoodAt p)
    (hb : ∀ i, M.point i ∈ Y.boundedAt p) :
    M.cof.GoodAt p :=
  h.extension M.splitting (M.cof_isCris p (Coeff.goodAt_iff_rational.mp h).1 hb)
    (fun ℓ hne i => ⟨_,(M.π_atPrimeV p ℓ _).trans (M.proj_primAway p ℓ hne (hb i)),
      M.primAway_fixed p ℓ i⟩)

public lemma cof_effectiveImpl [Y.IsSplitSemiAV] (M : OneMotive Y a) : M.cof.Effective where
  drWeights := Coeff.drWeights_iff_hodge.mpr fun p => ⟨M.cof_isPotST p,M.cof_weights p⟩
  eventually_goodAt := by
    have hb : ∀ᶠ p in cofinite, ∀ i, M.point i ∈ Y.boundedAt p :=
      eventually_all.mpr fun i => Y.eventually_mem_bounded _
    filter_upwards [Y.cof_eventually_goodAt,hb] with p h using M.cof_goodAt h
  ramBounded p :=
    (Y.cof_ramBounded p).extension
      (Coeff.ramBounded_iff_rational.mpr ⟨0,fun _ _ g _ => (Coeff.v_act_one_iff g).mpr rfl⟩) M.splitting

end OneMotive
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
