module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.KummerMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerLocal

/-!
# Local Kummer facts away from the coefficient prime

Transport from the Selmer APIs to coefficient coordinates.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix Filter

namespace BSD.Common.GS

open P4

variable (Y : GS ℚ) [Y.IsSemiAV] (p ℓ : Nat.Primes)

private lemma iso_zero {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {V W : CRep R G} (e : V ≅ W) (h : Subsingleton W.invariants) (v : V)
    (hv : ∀ g, V.ρ g v = v) : v = 0 := by
  have h' : e.hom v = 0 := by
    refine congrArg Subtype.val (@Subsingleton.elim W.invariants h ⟨e.hom v, fun g => ?_⟩ 0)
    rw [← e.hom.comm, hv]
  have h'' := congrArg e.inv.hom h'
  rw [map_zero, ← LinearMap.comp_apply, ← CRep.hom_comp, Iso.hom_inv_id] at h''
  exact h''

section
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F)

lemma fixed_zero_at (v : (Y.cof.matRep ℓ).V)
    (hv : ∀ g, (Y.cof.matRep ℓ).V.ρ (GalAbs.restrict j g) v = v) : v = 0 :=
  iso_zero ((CRep.resFunctor (GalAbs.restrict j)).mapIso (Y.vpCofIso ℓ))
    (Y.subsingleton_vpInv_loc ℓ j) v hv

lemma fixed_mod_at {a : Shape} (M : OneMotive Y a) :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ n (v : M.shape → ZMod (ℓ.val ^ n)), M.proj v = 0 →
      (∀ g, (M.cof.act ℓ (GalAbs.restrict j g)).map (PadicInt.toZModPow n) *ᵥ v = v) → v = 0 := by
  filter_upwards [Y.eventually_subsingleton_torsInv_loc j]
    with ℓ h n v hv hfix
  let z : M.shape → ℤ := fun i => (v i).val
  have hz : (fun i => (z i : ZMod (ℓ.val ^ n))) = v := by
    funext i
    simp [z]
  have hz0 : M.proj z = 0 := by
    funext i
    change (((M.proj v i).val : ℕ) : ℤ) = 0
    rw [hv, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  have hn := pow_ne_zero n ℓ.prop.ne_zero
  have ht : ℓ.val^n • M.endpoint (ℓ.val^n) z = 0 := by
    rw [M.smul_endpoint hn, hz0, map_zero, map_zero]
  let t : (Y.torsGalP ℓ n).res (GalAbs.restrict j) := ⟨_, ht⟩
  have ht' : t ∈ ((Y.torsGalP ℓ n).res (GalAbs.restrict j)).invariants := by
    intro g
    have hm : M.Transform ((GalAbs.restrict j) g) (ℓ.val^n) z z := by
      refine (OneMotive.transform_iff ℓ).mpr ⟨rfl, fun i => ?_⟩
      erw [RingHom.map_mulVec, show PadicInt.toZModPow n ∘ (fun j => (z j : ℤ_[ℓ])) = v from
        (funext fun j => map_intCast _ (z j)).trans hz]
      exact (congrFun (hfix g) i).trans (congrFun hz i).symm
    exact Subtype.ext hm.endpoint.symm
  have he : M.endpoint (ℓ.val^n) z = M.endpoint (ℓ.val^n) 0 := by
    have hh : t = 0 := congrArg Subtype.val ((h n).allEq ⟨_, ht'⟩ 0)
    rw [M.endpoint_zero]
    exact congrArg Subtype.val hh
  rw [← hz]
  funext i
  exact ((OneMotive.endpoint_eq_iff_mod hn (hz0.trans (map_zero _).symm)).mp he i).trans
    (Int.cast_zero)

end

lemma impl_cof_fixed_zero (v : (Y.cof.atPrime p ℓ).V)
    (hv : ∀ g, (Y.cof.atPrime p ℓ).V.ρ g v = v) : v = 0 :=
  Y.fixed_zero_at ℓ (F := ℚ_[p]) (ratPlace p).prolong v hv

private lemma coboundary {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {V W : CRep R G} (e : V ≅ W) (c : G → V)
    (h : ∃ w : W, ∀ g, e.hom (c g) = W.ρ g w - w) :
    ∃ v : V, ∀ g, c g = V.ρ g v - v := by
  obtain ⟨w, h⟩ := h
  refine ⟨e.inv w, fun g => ?_⟩
  have h' := congrArg e.inv.hom (h g)
  rw [map_sub, e.inv.comm, ← LinearMap.comp_apply, ← CRep.hom_comp, Iso.hom_inv_id] at h'
  exact h'

lemma impl_cof_split (hne : ℓ ≠ p) (x : Y.boundedOver ℚ_[p])
    (c : GalAbs ℚ_[p] → (Y.cof.atPrime p ℓ).toCRep)
    (hc : Y.IsKummerLoc ℓ (L := ℚ_[p]) (ratPlace p).prolong x.val
      (fun g => Y.tateCofEquiv ℓ (c g))) :
    ∃ v : (Y.cof.atPrime p ℓ).V, ∀ g,
      (fun i => (c g i : ℚ_[ℓ])) = (Y.cof.atPrime p ℓ).V.ρ g v - v := by
  apply coboundary ((CRep.resFunctor (ratPlace p).loc).mapIso (Y.vpCofIso ℓ))
  have hnorm : ‖(ℓ.val : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.prop ℓ.prop).mpr
      (fun h => hne (Subtype.ext h.symm)))
  obtain ⟨v, hv⟩ := hc.split_vp (x := x) hnorm
  exact ⟨v, fun g => (Y.vpCofIso_apply ℓ _).trans (hv g)⟩

lemma impl_cof_split_int :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ x : Y.boundedOver ℚ_[p],
      ∀ c : GalAbs ℚ_[p] → (Y.cof.atPrime p ℓ).toCRep,
      Y.IsKummerLoc ℓ (L := ℚ_[p]) (ratPlace p).prolong x.val
        (fun g => Y.tateCofEquiv ℓ (c g)) →
      ∃ v, ∀ g, c g = (Y.cof.atPrime p ℓ).toCRep.ρ g v - v := by
  filter_upwards [Y.eventually_split_tp (F := ℚ_[p]) (ratPlace p).prolong] with ℓ h x c hc
  exact coboundary ((CRep.resFunctor (ratPlace p).loc).mapIso (Y.tpCofIso ℓ))
    c (h x _ hc)

lemma impl_cof_fixed_mod {a : Shape} (M : OneMotive Y a) :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ n (v : M.shape → ZMod (ℓ.val ^ n)), M.proj v = 0 →
      (∀ g, ((M.cof.atPrime p ℓ).act g).map (PadicInt.toZModPow n) *ᵥ v = v) → v = 0 :=
  Y.fixed_mod_at (F := ℚ_[p]) (ratPlace p).prolong M

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
