module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Fringe.Trials
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Spot


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat

namespace BSD.P3.Layers

open BSDSpec.Laurent.Layers Replay Cascade Common Raw

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {D : Type 1} [LargeCategory D] [Abelian D]

variable {r : Ref K}
  {W : ModuleCat ℤ ⥤ D} [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {pg : Side (eRes S r) D} (e : Route (art S r W) pg)

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject mappingFiber

open Fringe Opposite

variable (two : Provision.HasTwo S)

lemma singleton_suffices (x : EFin K S ℤ) (v : SPlace K S) (hv : ¬ (tableau two r).arch v) :
    e.inlet 3 x v = e.centerImage 3 x := by
  rcases v with ⟨v | v, vp⟩
  · have ep := (ModuleCat.epi_iff_surjective _).mpr
      (x.obj.surjective_toCompactAt_two x.adm r v vp)
    change e.inlet (2+1) x (SPlace.finite v vp) = _
    rw [inlet, image_eq_top_iff.mpr ep, center_top]
    rfl
  · exact (hv ((tableau_arch ..).mpr ⟨v, rfl⟩)).elim

lemma victory (d : ℤ) (hd : d = 2 ∨ d = 3) (x : EFin K S ℤ)
    (n : Level (GalS K S))
    (hn : (tableau two r).GlobalTest d ((eRack S r).globalView.obj x) n) :
    candidate r d (((eOrbit S r).unit.app (op n)).app x) = ⊤ := by
  let f := ((eOrbit S r).unit.app (op n)).app x
  let y := (EFin.raw K S).obj x
  rcases hd with rfl | rfl
  · have van : f.hom.H 2 = 0 := (tableau_claims two r).test_two y hn
    rw [candidate, ite_eq_left rfl, ← kernel_comp, kernel_eq_top_iff,
      CRep.fromCompact_naturality r f.hom, van, comp_zero]
  · rw [candidate, ite_eq_right (by decide), pull_bot, kernel_eq_top_iff]
    exact (tableau_claims two r).test_three y hn

variable {e}

/-- Extremal recovery of the last comparison images by finite tests. -/
public theorem Focus.crown {d : ℤ}
    (h : Focus e d) (two : Provision.HasTwo S) (hd : d = 2 ∨ d = 3) :
    Crown (tableau two r) (eRack S r) (eOrbit S r) (eBranch S r) e d where
  zone_le v x _ f hf := by
    obtain ⟨i, rfl⟩ : ∃ i, d = i+1 := ⟨d-1, by omega⟩
    rw [zone_trial i h v f hf, ← Fringe.zone_top]
    exact post_mono _ le_top
  zone_eq v x n hn := by
    obtain ⟨i, rfl⟩ : ∃ i, d = i+1 := ⟨d-1, by omega⟩
    let f := ((eBranch S r v).unit.app (op n)).app x
    have hf : Function.Injective f.hom := (x.obj.tableSES n.quotient).injective
    have van : f.hom.H i = 0 := by
      rw [← add_sub_cancel_right i 1]
      exact (tableau_claims two r).localTest v x hd hn
    rw [zone_trial i h v f hf, kernel_eq_top_iff.mpr van, Fringe.zone_top]
    rfl
  center_le f hf := by
    rw [center_trial h f hf, ← Fringe.center_top]
    exact post_mono _ le_top
  center_eq x n hn := by
    let f := ((eOrbit S r).unit.app (op n)).app x
    have hf : Function.Injective f.hom := (x.obj.tableSES n.quotient).injective
    rw [center_trial h f hf, victory two d hd x n hn, Fringe.center_top]
    rfl
  single eqd x v hv := by
    subst d
    exact singleton_suffices e two x v hv

end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
