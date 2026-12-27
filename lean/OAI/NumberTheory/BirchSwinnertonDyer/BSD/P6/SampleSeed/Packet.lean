module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Input
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SampleIVWind
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Potential slots at high samples
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open Common Common.Hodge P4
open CategoryTheory Filter Topology

variable (Y : SampleSeed) (n : ℕ) (hm : 0 < n)
  {p ℓ : Nat.Primes} (hne : ℓ ≠ p)

private lemma shift_action (g : Gp p) (x) :
    ((Y.obj n).atPrime p ℓ).V.ρ g x =
      tateChar ℚ_[p] ℓ ℚ_[ℓ] n g • (Y.coeff.atPrime p ℓ).V.ρ g x :=
  Y.coeff.shift_tate n p ℓ g x

include hm hne

private lemma packet_flat
    (h : ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, (Y.coeff.atPrime p ℓ).V.ρ g = 1) :
    Fax.PacketAt (Y.obj n) p ℓ := by
  rw [nhds_subtype] at h
  obtain ⟨s,hs,he⟩ := mem_comap.mp h
  have hn : s ∈ 𝓝 (1 : Gp p) := hs
  obtain ⟨H,hH⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      isOpen_interior (mem_interior_iff_mem_nhds.mpr hn)
  refine ⟨H, H.isOpen, fun w _ d hd e => Or.inl ⟨fun g hg hi => ?_, ?_⟩⟩
  · have hi' : (Y.coeff.atPrime p ℓ).V.ρ g = 1 :=
      he (a := ⟨g,hi⟩) (show g ∈ s from interior_subset (hH hg))
    exact LinearMap.ext fun x => by
      rw [shift_action, hi', tateChar_inertia hne hi, one_smul]
      rfl
  · exact Y.wind_inverse n hm ⟨w,d,e⟩ (show 0 < d by omega) hne

private lemma packet_fold (χ : Gp p →ₜ* ℤ)
    (i : (signLine p χ ℓ).tateTwist ℓ 1 ⟶ (Y.coeff.atPrime p ℓ).V)
    (f : (Y.coeff.atPrime p ℓ).V ⟶ signLine p χ ℓ)
    (h : Function.Exact i.hom f.hom) :
    Fax.PacketAt (Y.obj n) p ℓ := by
  refine ⟨χ.ker, ?_, fun w hw d hd e => Or.inr ⟨?_⟩⟩
  · exact (isOpen_discrete ({1} : Set ℤ)).preimage χ.continuous
  have hn : n ≠ 0 := hm.ne'
  let v := (⟨w,d,e⟩ : WeilP p)⁻¹
  have hχ : χ w⁻¹ = 1 := χ.ker.inv_mem hw
  let q : ℚ := (p : ℚ)^(-d)
  have hp : 0 < q := zpow_pos (by exact_mod_cast p.prop.pos) _
  have hq : q < 1 := by
    rw [show q = ((p : ℚ)^d)⁻¹ from zpow_neg _ _]
    exact inv_lt_one_of_one_lt₀ (one_lt_zpow₀ (by exact_mod_cast p.prop.one_lt) (by omega))
  let ρ := ((Y.obj n).atPrime p ℓ).V.ρ
  have hq' : (q : ℚ_[ℓ]) = (p : ℚ_[ℓ])^v.deg := by simp [q, v]
  have low (g : Gp p) (hg : χ g = 1) (x) :
      ρ g (i.hom x) = tateChar ℚ_[p] ℓ ℚ_[ℓ] ((n:ℤ)+1) g • i.hom x := by
    dsimp only [ρ]
    rw [shift_action, ← i.comm, CRep.tateTwist_ρ, signLine_ρ,
      hg, Int.cast_one, one_mul, map_smul, smul_smul, tateChar_add]
  have high (g : Gp p) (hg : χ g = 1) (x) :
      ρ g x - tateChar ℚ_[p] ℓ ℚ_[ℓ] n g • x ∈ LinearMap.range i.hom := by
    apply (h _).mp
    dsimp only [ρ]
    rw [shift_action, map_sub, map_smul, map_smul, f.comm, signLine_ρ,
      hg, Int.cast_one, one_mul, sub_self]
  have hw' (k : ℕ) : tateChar ℚ_[p] ℓ ℚ_[ℓ] k w⁻¹ = ((q^k : ℚ) : ℚ_[ℓ]) := by
    rw [Rat.cast_pow, hq', show w⁻¹ = v.gal from rfl, tateChar_weil hne, mul_comm, zpow_mul,
      zpow_natCast]
  exact
    { U := LinearMap.range i.hom
      stable := by
        rintro g hg _ ⟨x,rfl⟩
        change ρ g _ ∈ _
        erw [low g hg x]
        exact Submodule.smul_mem _ _ ⟨_,rfl⟩
      unram₁ := by
        rintro g hg hi _ ⟨x,rfl⟩
        change ρ g _ = _
        erw [low g hg x, tateChar_inertia hne hi, one_smul]
        rfl
      unram₂ := fun g hg hi x => by
        simpa only [tateChar_inertia hne hi, one_smul] using high g hg x
      bot := q^(n+1)
      top := q^n
      bot₀ := pow_ne_zero _ hp.ne'
      bot₁ := (pow_lt_one₀ hp.le hq (by simp)).ne
      top₀ := pow_ne_zero _ hp.ne'
      top₁ := (pow_lt_one₀ hp.le hq hn).ne
      bot_act := by
        rintro _ ⟨x,rfl⟩
        rw [← hw', Int.natCast_succ]
        exact low _ hχ x
      top_act := fun x => by rw [← hw']; exact high _ hχ x }

theorem packet : Fax.PacketAt (Y.obj n) p ℓ := by
  rcases Y.signed_or_ell p with ⟨χ,H⟩ | ⟨E,rfl⟩
  · apply packet_flat Y n hm hne
    let e := H.iso ℓ
    refine (signLine_twist_smooth χ hne 1).mono fun g hg => LinearMap.ext fun x => ?_
    apply (CRep.repEquivOfIso e).injective
    change e.hom.hom _ = e.hom.hom x
    rw [e.hom.comm, hg]
    rfl
  · rcases (E.ellKit p).cases with h | ⟨χ,h⟩
    · exact packet_flat _ n hm hne (h.smooth ℓ hne)
    · obtain ⟨i,f,_,he,_⟩ := h.seq ℓ
      exact packet_fold _ n hm hne χ i f he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
