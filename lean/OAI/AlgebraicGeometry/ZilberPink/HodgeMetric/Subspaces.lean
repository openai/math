module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolynomialScale

/-!
# Subspace correspondences
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

section
variable [M : World] [Arith M] {i : Ix}

abbrev Space (i : Ix) := ★ (Submodule ℂ (i → ℂ))

@[expose] def SR (R : Link) (U U' : Space i) : Prop :=
  ∀ ⦃x x' : Vc i⦄, VR R x x' → ☆(x ∈ U) → ☆(x' ∈ U')
end

lemma s_inf : ∀ᵂ M, ∀ {i : Ix} {R} {U U' V V' : Space i},
    SR R U U' → SR R V V' → SR R ☆(U ⊓ V) ☆(U' ⊓ V') := by
  eventually M =>
  intro i R U U' V V' u v x x' h
  have a := u h; have b := v h
  transfer [a,b]
  exact fun ⟨p,q⟩ => ⟨a p,b q⟩

lemma s_bot : ∀ᵂ M, ∀ {i : Ix} {R}, Strand R → SR R (☆⊥ : Space i) ☆⊥ := by
  eventually M =>
  intro i R r x x' h
  have t := ‡v_eq r h (‡v_zero r)
  transfer [t]; exact t

lemma s_sup : ∀ᵂ M, ∀ {i : Ix} {R}, Strand R →
    ∀ {U U' V V' : Space i}, SR R U U' → SR R V V' →
      (∀ a b : Vc i, ☆(a ∈ U ∧ b ∈ V) → ∀ x', VR R ☆(a+b) x' →
        (∃ a', VR R a a') ∧ (∃ b', VR R b b')) →
      SR R ☆(U ⊔ V) ☆(U' ⊔ V') := by
  eventually M =>
  intro i R r U U' V V' u v s x x' h hx
  obtain ⟨a,b,m,rfl⟩ : ∃ a b : Vc i, ☆(a ∈ U ∧ b ∈ V) ∧ ☆(a+b) = x := by
    transfer [hx]
    obtain ⟨a,p,b,q,e⟩ := Submodule.mem_sup.mp hx
    exact ⟨a,b,⟨p,q⟩,e⟩
  obtain ⟨⟨a',p⟩,⟨b',q⟩⟩ := s a b m x' h
  rw [‡v_eq r h (‡v_add r p q) rfl]
  have t := u p; have w := v q
  transfer [t,w,m]
  exact Submodule.add_mem_sup (t m.1) (w m.2)

private lemma v_neg : ∀ᵂ M, ∀ {i : Ix} {R}, EntryCorrespondence R →
    ∀ {x x' : Vc i}, VR R x x' → VR R ☆(-x) ☆(-x') := by
  eventually M =>
  intro i R r x x' h a
  exact byEnds (r.neg (h a))

open ComplexAPI

private lemma blow : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (f : HeightScale) (a : Vc i),
    (¬ ∃ a', VR f.red a a') →
    ∃ z : ★ ℂ, f.red z 0 ∧ ∃ y, VR f.red ☆(z • a) y ∧ ☆(y ≠ 0) := by
  eventually M =>
  intro i _ f a h
  obtain ⟨p,bad⟩ : ∃ p : i.E, ¬f.σ.Bnd (cnorm ☆(a p)) := by
    by_contra! good
    exact h (‡v_out fun j => f.reduce (good j))
  obtain ⟨j,g⟩ : ∃ j : i.E, ∀ l : i.E, cnorm ☆(a l) ≤ cnorm ☆(a j) :=
    let ⟨j,_,g⟩ := Set.exists_max_image Set.univ (fun l : i.E => cnorm ☆(a l))
      (Set.toFinite _) ⟨p,trivial⟩
    ⟨j,fun l => g l trivial⟩
  have nj : ¬ f.σ.Bnd (cnorm ☆(a j)) :=
    fun b => bad (b.of_nonneg (cnorm_nonneg _) (g _))
  have ne : ☆(a j) ≠ 0 := fun e => nj (by rw [e,cnorm_zero]; exact f.σ.zero)

  let z := (☆(a j))⁻¹
  have e : z * ☆(a j) = 1 := inv_mul_cancel₀ ne
  obtain ⟨y,r⟩ : ∃ y, VR f.red ☆(z • a) y := by
    refine ‡v_out (fun l => f.reduce (f.σ.one.of_nonneg (cnorm_nonneg _) ?_))
    suffices cnorm (z * ☆(a l)) ≤ 1 by transfer [this]; exact this
    rw [← cnorm_one,← e,cnorm_mul,cnorm_mul]
    exact mul_le_mul_of_nonneg_left (g l) (cnorm_nonneg _)
  have u : ☆(y j) = 1 :=
    f.cable.func (r j) (byEnds f.cable.one (by transfer [e]; exact ⟨e.symm,rfl⟩))
  refine ⟨z,f.red_zero.mpr ?_,y,r,?_⟩
  · unfold z; rw [cnorm_inv]
    exact fun t => nj (by simpa using t.inv)
  · transfer [u]; rintro rfl; simp at u

lemma s_split : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (f : HeightScale) {U U' V V' : Space i},
    SR f.red U U' → SR f.red V V' → ☆(U' ⊓ V' = ⊥) →
      ∀ a b : Vc i, ☆(a ∈ U ∧ b ∈ V) → ∀ x', VR f.red ☆(a+b) x' →
        (∃ a', VR f.red a a') ∧ (∃ b', VR f.red b b') := by
  eventually M =>
  intro i _ f U U' V V' u v d a b m x' h
  have left : ∃ a', VR f.red a a' := by
    by_contra p
    obtain ⟨z,t,y,r,ne⟩ := ‡blow f a p
    have ta := u r
    have tb := v (‡v_add f.cable.toStrand r (‡v_neg f.cable (‡v_smul f.cable t h)))
    transfer [ta,tb,d,m,ne]
    rw [zero_smul,neg_zero,add_zero,smul_add,neg_add,← add_assoc,add_neg_cancel,zero_add] at tb
    have mem : y ∈ U' ⊓ V' :=
      ⟨ta (U.smul_mem _ m.1), tb (V.neg_mem (V.smul_mem _ m.2))⟩
    rw [d] at mem; exact ne mem
  refine ⟨left,?_⟩
  obtain ⟨a',r⟩ := left
  exact ⟨☆(-a' + x'),byEnds (‡v_add f.cable.toStrand (‡v_neg f.cable r) h) (by transfer; simp)⟩

lemma s_direct : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (f : HeightScale) {U U' V V' : Space i},
    SR f.red U U' → SR f.red V V' → ☆(U' ⊓ V' = ⊥) →
      SR f.red ☆(U ⊔ V) ☆(U' ⊔ V') := by
  eventually M =>
  intro i _ f U U' V V' u v d
  exact ‡s_sup f.cable.toStrand u v (‡s_split f u v d)

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
