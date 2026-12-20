module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Weil
import Mathlib.FieldTheory.Finite.Basic

/-! # Trace and weights, all powers -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

variable {k K Ω : Type} [Field k] [Field K] [Field Ω]


/-- Power arithmetic Frobenius equals arithmetic Frobenius over
an extension. -/
lemma arith_power_lift [Finite K] [IsAlgClosed Ω]
    {X : SchFT k} {Y : SchFT Ω} {u : k →+* Ω}
    (c : SFT.Cart (Sp.map u) Y X)
    (σ : Ω →+* Ω) (hσ : ∀ x, σ x = x ^ Nat.card k)
    (f : Y.X ⟶ Y.X)
    (h₁ : f ≫ c.hom = c.hom) (h₂ : f ≫ Y.π = Y.π ≫ Sp.map σ)
    {v : k →+* K} {n : ℕ} (hc : Nat.card K = Nat.card k ^ n)
    {Z : SchFT K} (b : SFT.Cart (Sp.map v) Z X) :
    ∃ (j : K →+* Ω) (d : SFT.Cart (Sp.map j) Y Z)
      (τ : Ω →+* Ω) (g : Y.X ⟶ Y.X),
      j.comp v = u ∧ d.hom ≫ b.hom = c.hom ∧
      (∀ x, τ x = x ^ Nat.card K) ∧
      g ≫ d.hom = d.hom ∧ g ≫ Y.π = Y.π ≫ Sp.map τ ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ),
        Et.pullQ ℓ i g = (Et.pullQ ℓ i f : Module.End _ _) ^ n := by
  obtain ⟨j,w⟩ : ∃ j : K →+* Ω, j.comp v = u := by
    let := v.toAlgebra
    let := u.toAlgebra
    let j : K →ₐ[k] Ω := IsAlgClosed.lift
    exact ⟨j,RingHom.ext j.commutes⟩
  let h := b.pb.lift c.hom (Y.π ≫ Sp.map j) (by rw [Category.assoc,← Sp.map_comp,w,c.over])
  have hb : h ≫ b.hom = c.hom := b.pb.lift_fst ..
  have hπ : h ≫ Z.π = Y.π ≫ Sp.map j := b.pb.lift_snd ..
  let d : SFT.Cart (Sp.map j) Y Z :=
    ⟨h, IsPullback.of_right (by rw [hb,← Sp.map_comp,w]; exact c.pb) hπ b.pb⟩

  have pow (r : ℕ) : ∃ (τ : Ω →+* Ω) (g : Y.X ⟶ Y.X),
      (∀ x, τ x = x ^ (Nat.card k ^ r)) ∧
      g ≫ c.hom = c.hom ∧ g ≫ Y.π = Y.π ≫ Sp.map τ ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ),
        Et.pullQ ℓ i g = (Et.pullQ ℓ i f : Module.End _ _) ^ r := by
    induction r with
    | zero => exact ⟨RingHom.id Ω,𝟙 _,by simp; intros; rfl⟩
    | succ r ih =>
      obtain ⟨τ,g,t,a,b',e⟩ := ih
      refine ⟨τ.comp σ,g ≫ f,fun x => ?_,?_,?_,fun ℓ _ i => ?_⟩
      · rw [RingHom.comp_apply,t,hσ,← pow_mul,pow_succ']
      · rw [Category.assoc,h₁,a]
      · rw [Category.assoc,h₂,← Category.assoc,b',Category.assoc,Sp.map_comp]
      · rw [pow_succ,Module.End.mul_eq_comp,← e]; simp
  obtain ⟨τ,g,t,a,b',e⟩ := pow n
  rw [← hc] at t
  have tj : τ.comp j = j := by
    let := Fintype.ofFinite K
    exact RingHom.ext fun x => by
      rw [RingHom.comp_apply,t,← map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]
  refine ⟨j,d,τ,g,w,hb,t,?_,b',e⟩
  change g ≫ h = h
  apply b.pb.hom_ext
  · rw [Category.assoc,hb,a]
  · rw [Category.assoc,hπ,← Category.assoc,b',Category.assoc,← Sp.map_comp,tj]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
