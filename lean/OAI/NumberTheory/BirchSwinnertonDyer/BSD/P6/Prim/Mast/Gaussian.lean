module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Origin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Skirl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.ArtinAPI

/-!
# Index balance for the Gaussian reference
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common NumberField Orbit Sieve
open scoped West

variable {p : Nat.Primes} {u : Gauss ℤ}

namespace Mast

open scoped Classical

/-- Only here could imprimitive Euler factors remain. -/
private def extra (p : Nat.Primes) :=
  if IsInert p then ∅ else (rayS p).filter (fun v => v.p = p)

/-- Exact MS shape in the inert case. -/
private def shape (b : GLabel p) (ξ : Ch (GLabel p)) : Prop :=
  (∀ v ∈ rayS p, v ∉ extra p → ¬v.inertia ≤ (ξ.comp (ray p)).ker) ∧
    (¬IsInert p → ξ b ≠ 1)

private lemma even_ne (hp : p.val ≠ 2) : evenPrime ≠ p :=
  fun e => hp (congrArg Subtype.val e.symm)

private lemma shape_iff (hp : p.val ≠ 2) {b : GLabel p} (hb : Anchors p b)
    (ξ : Ch (GLabel p)) : shape b ξ ↔ Pick gIU b ξ := by
  constructor
  · rintro ⟨h, hs⟩
    have ha : ξ gIU ≠ 1 := by
      intro e
      let v := sheet evenPrime 1
      have hv : v.p = evenPrime := by simp [v]
      have hn : v ∉ extra p := by
        rw [extra]; split <;> simp [hv, even_ne hp]
      apply h v ((mem_rayS _ _).mpr (.inl hv)) hn
      intro g hg
      change ξ (ray p g) = 1
      obtain ⟨n, he⟩ := ray_i_only hp hv g hg
      rw [← he, map_zpow, e, one_zpow]
    refine ⟨ha, ?_⟩
    by_cases hi : IsInert p
    · rwa [hb.hard hi]
    · exact hs hi
  · rintro ⟨ha, hb⟩
    refine ⟨fun v hv he h => ?_, fun _ => hb⟩
    have hm : ∃ g ∈ v.inertia, ray p g = gIU := by
      rcases (mem_rayS _ _).mp hv with h₂|hp'
      · exact ray_i_two hp h₂
      refine ray_i_inert ?_ hp'
      by_contra hn
      exact he (by rw [extra, _root_.ite_eq_right hn]; exact Finset.mem_filter.mpr ⟨hv, hp'⟩)
    obtain ⟨g, hg, he⟩ := hm
    exact ha (by rw [← he]; exact h hg)

private def arch : InfinitePlace (rayField p) := .mk (rayArch p)

private lemma play (hu : Quarter p u) (hp : p.val ≠ 2)
    (ξ : Ch (GLabel p)) (hξ : ξ gIU ≠ 1) :
    Skirl (rayS p) (ξ.comp (ray p)) (tone (spin hp).symm arch ξ (rayOrigin hu hp) / knot u) := by
  let χ := (Units.coeHom ℂ).comp ξ
  have hχ : χ ≠ 1 := fun e => hξ (Units.ext (DFunLike.congr_fun e gIU))
  obtain ⟨F, hd, he, -, h⟩ := rayTheta_deriv hu hp χ hχ
  refine ⟨F, hd, he, ?_⟩
  let t := ξ gIU
  have hraw : tone (spin hp).symm arch ξ (rayTheta hu) =
      (2*gNorm u - t.val - (t⁻¹).val) * deriv F 0 := by
    have : IsTotallyComplex (rayField p) := isTotallyComplex_of_algebra gField _
    rw [show (t⁻¹).val = χ gIU⁻¹ by change _ = (ξ _).val; rw [map_inv]]
    rw [show t.val = χ gIU from rfl, ← h]
    unfold tone Orbit.coeff logVec
    simp only [IsTotallyComplex.mult_eq, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rfl
  have hk : (knot u : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr fun e => p.property.ne_one (by simpa [e] using knot_coprime hu hp)
  have ht : t ^ 4 = 1 := by rw [← map_pow, gIU_fourth, map_one]
  have hm : IsUnit (t.val - 1) := isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr fun e => hξ (Units.ext e))
  rw [div_eq_iff hk, rayOrigin, tone_mul, tone_mul, tone_pow, tone_un, tone_un, map_inv, hraw,
    ← knot_mul u t ht hm]
  simp only [t, Units.val_inv_eq_inv_val, inv_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem ray_balances (hu : Quarter p u) (hp : p.val ≠ 2)
    {b : GLabel p} (hb : Anchors p b) :
    Balances p (spin hp).symm gIU b (rayOrigin hu hp) := by
  have hE : extra p ⊆ rayS p := by
    rw [extra]
    split
    · exact Finset.empty_subset _
    · exact Finset.filter_subset _ _
  refine balance_of_skirl (spin hp).symm (rayEmb p) arch
    IsTotallyComplex.isComplex (card_gLabel_tame hp)
    (rayOrigin_unit hu hp) (knot_coprime hu hp)
    gIU b (shape b) (shape_iff hp hb) hE
    (ray p) (MonoidHom.ext (spin_quotient hp)) ?_
    (fun _ h => h.1) ?_ (fun _ hv _ hg => ray_unram hv hg)
    (fun ξ h => play hu hp ξ ((shape_iff hp hb ξ).mp h).1)
  · exact ⟨sheet evenPrime 1, by simp [even_ne hp], ray_i_two hp (by simp)⟩
  · intro ξ h v hv he
    rw [extra] at hv
    split at hv
    · simp at hv
    · rename_i hi
      obtain ⟨g, hg, eg⟩ := hb.dec v (Finset.mem_filter.mp hv).2
      exact h.2 hi (by rw [← eg]; exact he hg)

end Mast
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
