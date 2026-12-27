module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Layer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Prices from cyclic product leading terms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet

open Common BSDSpec.Conductor

variable (A : AV ℚ)

structure Data : Prop where
  bottom : HasLead A.euler.L A.rank A.B
  layer {q : Nat.Primes} {n : ℕ} [Places (K q n)] (χ : Character q n) :
    let X := A.bc (algebraMap ℚ (K q n))
    HasLead (fun s => ∏ z ∈ wheel n, spiral A χ z s) X.rank X.B
  sound {q : Nat.Primes} {n : ℕ} (χ : Character q n)
      (hg : A.GoodAt (ratPlace q)) : χ.Sound A.spec

theorem rank_le {M : Type} [Field M] (A : AV M) (N : Type)
    [Field N] [NumberField N] [Algebra M N] :
    A.rank ≤ (A.bc (algebraMap M N)).rank := by
  have := A.fg (algebraMap M N)
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (A.extend M N).toIntLinearMap) (A.extend_injective M N)

open CategoryTheory in
private theorem rise {q p : Nat.Primes} {m n : ℕ} (χ : Character q n)
    (h : Adjacent p m n)
    (M N : Type) [Field M] [NumberField M] [Places M]
    [Field N] [NumberField N] [Places N] [Algebra M N] [IsGalois M N]
    (hd : Module.finrank M N = p.val)
    (gm : A.GoodRam M) (gn : A.GoodRam N) (hs : χ.Sound A.spec) :
    let X := A.bc (algebraMap ℚ M)
    let Y := A.bc (algebraMap ℚ N)
    Layer A (χ.lower h.dvd) X.rank (reduced X) → Layer A χ Y.rank (reduced Y) →
    (χ.V A.spec ≠ 0 ↔ Y.rank = X.rank) ∧
      ((A.toGS ≅ A.dual.toGS) → A.KillsComponents 1 → IsAddTorsionFree (A.pts N) →
        χ.V A.spec ≠ 0 →
          χ.V A.spec * Nat.card X.Sha = (p.val : ℂ)^X.rank * Nat.card Y.Sha) := by
  intro X Y hm hn'
  have he : Y = X.bc (algebraMap M N) := by
    dsimp only [X, Y]
    rw [IsScalarTower.algebraMap_eq ℚ M N]
    rfl
  have hh := step A χ h hm hn' hs (by rw [he]; exact rank_le ..)
  refine ⟨hh.1, fun e cu nt hn => ?_⟩
  have hnt : IsAddTorsionFree (X.pts N) := by
    change IsAddTorsionFree ((X.bc (algebraMap M N)).pts N)
    rw [← he]
    exact nt
  obtain ⟨ex⟩ := iso_bc A M e
  rw [show χ.V A.spec = reduced Y / reduced X from hh.2 hn, he]
  apply ratio_clean _ _ _ ex (cu.bc gm) _ _ hd hnt
  · rw [← he]; exact cu.bc gn
  · rw [← he]; exact hh.1.mp hn

namespace Data
variable {A} (d : Data A) {q p : Nat.Primes} {m n : ℕ}
include d

open CategoryTheory

private theorem base [Places (K q p.val)] (χ : Character q p.val) (hg : A.GoodAt (ratPlace q)) :
    let X := A.bc (algebraMap ℚ (K q p.val))
    (χ.V A.spec ≠ 0 ↔ X.rank = A.rank) ∧
      (χ.V A.spec ≠ 0 → χ.V A.spec = reduced X / reduced A) :=
  step A χ (adjacent_one p) (layer_one A _ d.bottom)
    (layer_K A χ hg (d.layer χ)) (d.sound χ hg) (rank_le ..)

private theorem over [Places (K q m)] [Places (K q n)] (χ : Character q n)
    (h : Adjacent p m n) (hg : A.GoodAt (ratPlace q)) :
    let X := A.bc (algebraMap ℚ (K q m))
    let Y := A.bc (algebraMap ℚ (K q n))
    (χ.V A.spec ≠ 0 ↔ Y.rank = X.rank) ∧
      ((A.toGS ≅ A.dual.toGS) → A.KillsComponents 1 → IsAddTorsionFree (A.pts (K q n)) →
        χ.V A.spec ≠ 0 →
          χ.V A.spec * Nat.card X.Sha = (p.val : ℂ)^X.rank * Nat.card Y.Sha) := by
  intro X Y
  let ψ := χ.lower h.dvd
  let := (IntermediateField.inclusion (K_mono q h.dvd)).toRingHom.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ (K q m) (K q n)
  apply rise A χ h (K q m) (K q n) _ (goodRam A ψ hg) (goodRam A χ hg)
    (d.sound χ hg) (layer_K A ψ hg (d.layer ψ)) (layer_K A χ hg (d.layer χ))
  apply Nat.eq_of_mul_eq_mul_left ψ.pos
  have he := Module.finrank_mul_finrank ℚ (K q m) (K q n)
  rw [ψ.K_finrank, χ.K_finrank] at he
  exact he.trans h.eq

theorem prices : A.Prices where
  sound := d.sound
  ne p χ hg := (d.base χ hg).1
  layer p χ _ hg iso cu nt hn := by
    have h := d.base χ hg
    rw [h.2 hn]
    exact ratio_val A p _ iso cu (cu.bc (goodRam A χ hg)) (h.1.mp hn) χ.K_finrank nt
  ne_over p a _ _ hm hn χ hg := (d.over (p := p) χ ⟨a,hm,hn⟩ hg).1
  clean p a _ _ hm hn χ _ _ hg iso cu nt hn' :=
    (d.over χ ⟨a,hm,hn⟩ hg).2 iso cu nt hn'

end Data
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet
