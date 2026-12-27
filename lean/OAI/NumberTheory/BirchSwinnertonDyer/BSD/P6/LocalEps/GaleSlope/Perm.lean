module
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction

/-! # Counting fixed points -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open _root_.Representation Representation
variable {G : Type*} [Group G]

lemma perm_shows {S : Type*} (H : Subgroup G)
    (f : G → S) (hf : Function.Surjective f)
    (hi : ∀ x y, f x = f y ↔ x⁻¹ * y ∈ H)
    (g : G) (t : S → S) (ht : ∀ x, t (f x) = f (g*x)) :
    permCount H g = Nat.card {x // t x = x} := by
  let h : G ⧸ H → S := Quotient.lift f (fun x y h => (hi x y).mpr (QuotientGroup.leftRel_apply.mp h))
  have hb : Function.Bijective h := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      exact QuotientGroup.eq.mpr ((hi x y).mp h)
    · intro s
      obtain ⟨x,rfl⟩ := hf s
      exact ⟨x,rfl⟩
  refine Nat.card_congr ((Equiv.ofBijective h hb).subtypeEquiv ?_)
  rintro ⟨x⟩
  rw [← hb.1.eq_iff]
  change f (g*x) = _ ↔ t (f x) = _
  rw [ht]; rfl

lemma perm_comap {G' : Type*} [Group G'] (φ : G →* G')
    (hφ : Function.Surjective φ) (H : Subgroup G') (g : G) :
    permCount (H.comap φ) g = permCount H (φ g) := by
  apply perm_shows _ (fun x => (φ x : G' ⧸ H))
  · rintro ⟨y⟩
    obtain ⟨x,rfl⟩ := hφ y
    exact ⟨x,rfl⟩
  · intro x y
    rw [QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv]
  · intro x
    rw [map_mul]; rfl

lemma perm_tower {H J : Subgroup G} (h : J ≤ H) (g : G)
    (hg : ∀ x, x⁻¹ * (g*x) ∈ H → x⁻¹ * (g*x) ∈ J) :
    permCount J g = permCount H g * J.relIndex H := by
  let e := J.quotientEquivProdOfLE h
  have he (u : G ⧸ J) : g • u = u ↔ g • (e u).1 = (e u).1 := by
    obtain ⟨x⟩ := u
    change g • (x : G ⧸ J) = _ ↔ g • (x : G ⧸ H) = _
    rw [eq_comm, eq_comm (a := g • (x : G ⧸ H))]
    change (x : G ⧸ J) = ↑(g*x) ↔ (x : G ⧸ H) = ↑(g*x)
    rw [QuotientGroup.eq, QuotientGroup.eq]
    exact ⟨fun a => h a, hg x⟩
  unfold permCount Subgroup.relIndex Subgroup.index
  rw [← Nat.card_prod]
  exact Nat.card_congr ((e.subtypeEquiv he).trans (Equiv.prodSubtypeFstEquivSubtypeProd ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
