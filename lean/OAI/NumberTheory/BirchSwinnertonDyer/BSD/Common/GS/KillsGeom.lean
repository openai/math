module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IdentityOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
import Mathlib.GroupTheory.Perm.Cycle.Type
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TranslateFlat

/-!
# Detecting annihilation of components on geometric points
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

namespace GS

variable {k Ω R : Type} [Field k] [Field Ω] [CommRing R] {G : GS k} {m : ℤ}

section
variable [G.LocallyFiniteType]

lemma Kills.contains (h : G.Kills m) {f : k →+* R} (x : G.pt f) :
    G.originComp.contains (m • x) := by
  obtain ⟨H, ft, c, i, p, w⟩ := h
  change G.originComp.contains ((m • 𝟙 G).app f x)
  rw [← w]
  exact H.originComp_map p (H.originComp_all _)

lemma Kills.factorComponent (h : G.Kills m) :
    ∃ v, v ≫ G.component.ι = m • 𝟙 G :=
  G.component.exists_lift _ (fun _ x => h.contains x)

lemma kills_iff [IsAlgClosed Ω] (a : k →+* Ω) :
    G.Kills m ↔ ∀ x : G.pt a, G.originComp.contains (m • x) := by
  refine ⟨fun h => h.contains, fun h => ?_⟩
  suffices ∃ v, v ≫ G.component.ι = m • 𝟙 G by
    obtain ⟨v, hv⟩ := this
    exact ⟨_, inferInstance, inferInstance, v, _, hv⟩
  apply G.component.exists_lift
  intro L _ b y
  obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback (G.space.isPullback_bc a)
    (G.space.support y) (IsLocalRing.closedPoint Ω) (Subsingleton.elim ..)
  obtain ⟨x, hx⟩ := (G.bc a).space.exists_support_specializes p
  have e : G.space.support y ⤳ G.space.support (f := a) x := by
    rw [← hp]
    exact (Sch.support_bc (X := G.space) a (RingHom.id Ω) x) ▸
      hx.map (G.space.bcProj a).continuous
  let u := (m • 𝟙 G).space
  have s := e.map u.scheme.left.continuous
  rw [← Sch.support_app, ← Sch.support_app] at s
  exact (G.originComp.contains_local _).mpr <| s.mem_open G.originComp.opens.isOpen
    ((G.originComp.contains_local _).mp (h x))

lemma Kills.geomConnected (h : G.Kills 1) : G.GeomConnected := by
  have hc : Set.univ = connectedComponent G.origin := by
    refine Set.Subset.antisymm (fun p _ => ?_) (Set.subset_univ _)
    obtain ⟨L, _, b, x, rfl⟩ := Sch.exists_support_field p
    exact (G.originComp_contains x).mp (by simpa using h.contains x)
  have : PreconnectedSpace G.space.scheme.left := preconnectedSpace_iff_univ.mpr
    (hc.symm ▸ isPreconnected_connectedComponent)
  exact ⟨_, Sch.geomConnected_of_rat (0 : G.pt _)⟩

lemma Kills.factorIdentity [IsLocalRing R] {H : GS R} [H.LocallyFiniteType]
    (h : (H.bc (IsLocalRing.residue R)).Kills m) :
    ∃ v, v ≫ H.identitySub.ι = m • 𝟙 H := by
  apply H.identitySub.exists_lift
  intro L _ f x
  by_cases hf : IsLocalHom f
  · obtain ⟨b, rfl⟩ : ∃ b : IsLocalRing.ResidueField R →+* L,
        f = b.comp (IsLocalRing.residue R) :=
      ⟨_, (IsLocalRing.ResidueField.lift_comp_residue f).symm⟩
    change (H.identityOpen.bc _).contains (a := b) _
    rw [H.identityOpen_bc]
    exact h.contains x
  · exact H.identityOpen_nonlocal hf _

end

theorem exists_kills (G : GS k) [G.FiniteType] : ∃ m : ℤ, m ≠ 0 ∧ G.Kills m := by
  let a := algebraMap k (AlgebraicClosure k)
  let N := G.component.group a
  have := G.finite_quotient_component a N (fun _ => id)
  let n := Nat.card (G.pt a ⧸ N)
  have : 0 < n := Nat.card_pos
  refine ⟨n, by positivity, (kills_iff a).mpr fun x => ?_⟩
  change (n : ℤ) • x ∈ N
  rw [natCast_zsmul, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

variable [G.FiniteType] [G.IsSmooth]

lemma Kills.factorNeutral (h : G.Kills m) :
    ∃ v, v ≫ G.neutralι = m • 𝟙 G := by
  obtain ⟨s, hs⟩ := h.factorComponent
  obtain ⟨u, hu⟩ := exists_neutralLift G.component.ι
  exact ⟨s ≫ u, by rw [Category.assoc, hu, hs]⟩

lemma Kills.not_dvd (h : G.Kills m) {p : ℕ} (hp : p.Prime) (hm : ¬ (p : ℤ) ∣ m)
    (f : k →+* Ω) :
    ¬ p ∣ Nat.card (G.pt f ⧸ (G.neutralι.app f).range) := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have := G.neutralι_finite_quotient f
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
  apply hm
  rw [← hx, addOrderOf_dvd_iff_zsmul_eq_zero]
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [← map_zsmul]
  refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
  obtain ⟨v, hv⟩ := h.factorNeutral
  exact ⟨v.app f x, congr($(hv).app f x)⟩

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
