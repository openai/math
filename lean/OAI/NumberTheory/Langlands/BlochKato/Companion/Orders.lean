module

public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.Operations
public import OAI.NumberTheory.Langlands.Compatibility
public import OAI.NumberTheory.Langlands.FRep.Inflate
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.WD.WDFactorsMap
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Companion invariance of orders (IX, 87–104)

This combines VIII's companion results with IX's order formalism.
As for Arith, use with canonical periods and WD, on geometric
representations (so L has the stated meaning).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Companion

open Langlands

variable {K : Type} [Field K] [NumberField K]
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι : QpBar p ≃+* ℂ} {κ : QpBar q ≃+* ℂ}

/-- Also covers mixed coefficients. -/
theorem of_wd [LocalWDData]
    {X : FRep (QpBar p) (AbsGal K)} {Y : FRep (QpBar q) (AbsGal K)}
    (T : Finset (FinPlace K))
    (h : ∀ v ∉ T, ((X.wd v).map ι.toRingHom).Iso ((Y.wd v).map κ.toRingHom)) :
    X.L ι T = Y.L κ T := by
  apply congrArg EulerData.L
  -- Explicit reflexivity terms to keep kernel check cheap
  refine EulerData.ext ?_ (Eq.refl (fun _ => 0)) (Eq.refl 1)
  funext v
  simp only [EulerData.«omit», FRep.eulerData]
  split
  · rfl
  · rename_i hv
    exact ((X.wd v).eulerRoots_map ι.toRingHom).symm.trans
      ((h v hv).eulerRoots.trans ((Y.wd v).eulerRoots_map κ.toRingHom))

-- Eigenvalues in any finite-image twist are roots of unity.
open _root_.Polynomial in
private lemma roots_lift {Γ : Type} [Group Γ] [Finite Γ] (τ : FRep ℂ Γ)
    (c : AlgClosure ℚ →+* ℂ) (g : Γ) :
    ∃ s : Multiset (AlgClosure ℚ), s.map c = τ.roots g := by
  refine ⟨(τ.roots g).map (Function.invFun c), ?_⟩
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id _)
  intro z hz
  apply Function.invFun_eq
  let n := Nat.card Γ
  have hr : z ^ n ∈ Multiset.replicate τ.dim 1 := by
    rw [← τ.roots_one_group, ← pow_card_eq_one' (x := g), τ.roots_pow]
    exact Multiset.mem_map.mpr ⟨z,hz,rfl⟩
  let P : Polynomial (AlgClosure ℚ) := X ^ n - C 1
  have hp : z ∈ (P.map c).roots := by
    rw [show P.map c = X ^ n - C 1 by simp [P]]
    exact (mem_nthRoots Nat.card_pos).mpr (Multiset.mem_replicate.mp hr).2
  rw [(IsAlgClosed.splits P).roots_map c] at hp
  obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp hp
  exact ⟨a,ha⟩

variable {D : Type} [Field D] [NumberField D]

abbrev twist (e : ClosureHom K D) (he : e.base.IsGalois) (τ : FRep ℂ e.base.Gal)
    (ι : QpBar p ≃+* ℂ) :=
  (τ.map ι.symm.toRingHom).inflateGal e he

private lemma twist_ss (e : ClosureHom K D) (he : e.base.IsGalois)
    (τ : FRep ℂ e.base.Gal) : (twist e he τ ι).Semisimple :=
  haveI := e.finite.gal
  (FRep.semisimple_comp_iff _ (e.surjective_res e.finite he)).mpr (FRep.semisimple_of_finite _)

variable [PeriodRings] [GeoAPI]
  {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}

theorem twist_companions (h : ∀ a, ι (j a) = κ (j' a))
    (e : ClosureHom K D) (he : e.base.IsGalois) (τ : FRep ℂ e.base.Gal) :
    (twist e he τ ι).Companions j (twist e he τ κ) j' where
  left := (FRep.openKer_inflateGal e he _).geometric
  right := (FRep.openKer_inflateGal e he _).geometric
  ss := twist_ss ..
  ss' := twist_ss ..
  roots := Filter.Eventually.of_forall fun v => by
    have := e.finite.gal
    obtain ⟨s,hs⟩ := roots_lift τ (ι.toRingHom.comp j) (e.res e.finite he v.aFrob)
    simp only [FRep.aFrobRoots, twist, FRep.inflateGal, FRep.roots_comp, FRep.roots_map,
      ← hs, Multiset.map_map]
    refine ⟨s, Multiset.map_congr rfl fun a _ => (ι.symm_apply_apply _).symm, ?_⟩
    refine Multiset.map_congr rfl fun a _ => ?_
    change j' a = κ.symm (ι (j a))
    rw [h, κ.symm_apply_apply]

variable [LocalWDData] [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.CompanionsOperations] [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.CompanionsCompatibility]
  {F : Type} [Field F] [NumberField F]

theorem twisted_L {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
    (hc : X.Companions j Y j') (h : ∀ a, ι (j a) = κ (j' a))
    (i : ClosureHom F K) (e : ClosureHom K D) (he : e.base.IsGalois)
    (τ : FRep ℂ e.base.Gal) (T : Finset (FinPlace K)) :
    ((X.galRes i).tensor (twist e he τ ι)).L ι T =
      ((Y.galRes i).tensor (twist e he τ κ)).L κ T :=
  of_wd T fun v _ =>
    ((hc.operations.galRes i).operations.tensor (twist_companions h e he τ)).compatible.wd
      ι κ h v

end OAI.NumberTheory.Langlands.BlochKato.Companion
