module

public import OAI.NumberTheory.Langlands.ED.Code.Matching

/-!
# Reflecting theta coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code
open Torsion

variable [Phases] [Division] [TorsionData] {n : Type}
variable {R S : Type} [Ring R] [Ring S] [Algebra K0 R] [Algebra K0 S]

theorem Coordinates.reflect (f : R →ₐ[K0] S) (hi : Function.Injective f)
    {F : (n → ℤ) → P → R} {G : (n → ℤ) → P → S}
    (h : Coordinates G) (he : ∀ p, p ≠ 0 → ∀ x, f (F p x) = G p x) :
    Coordinates F := by
  have cm {p q} (hp : p ≠ 0) (hq : q ≠ 0) x y : Commute (F p x) (F q y) := by
    apply hi
    simpa only [map_mul, he _ hp, he _ hq] using (h.commute hp hq x y).eq
  exact {
    commute := cm
    pair := fun hp => {
      commute := cm hp hp
      deck := fun x _ hl => hi (by simpa only [map_smul, he _ hp] using (h.pair hp).deck x hl)
      relation := fun u L => by
        obtain ⟨l,hl⟩ := f.toLinearMap.exists_leftInverse_of_injective
          (LinearMap.ker_eq_bot.mpr hi)
        have left x : l (f x) = x := LinearMap.congr_fun hl x
        simpa only [LinearMap.comp_apply, ← he _ hp, ← map_mul, left] using
          (h.pair hp).relation u (L.comp l)
    }
    norm := fun hp => hi (by rw [map_one, he _ hp, h.norm hp])
    neg := fun hp x => hi (by rw [he _ (neg_ne_zero.mpr hp), he _ hp, h.neg hp])
    add := fun hp hq hn a b s r t => hi (by
      simpa only [fayDiff,map_mul,map_sub,map_smul,he _ hp,he _ hq,he _ hn] using
        h.add hp hq hn a b s r t)
  }

end OAI.NumberTheory.Langlands.ED.Code
