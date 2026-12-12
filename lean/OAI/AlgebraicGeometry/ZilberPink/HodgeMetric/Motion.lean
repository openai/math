module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolynomialScale
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Moving a point
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

open OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory
open ComplexAPI hiding star_add star_mul

section
variable [M : World] [Arith M]

namespace HeightScale

lemma outside {f : HeightScale} {x : ★ ℝ} (h : x ∉ f.L) : Transcendental f.L x := by
  intro g
  obtain ⟨y,mem,n⟩ := f.panel.snap trivial (f.panel.small.alg g)
  exact n.tiny (f.panel.small.alg_firm (g.sub
    (isAlgebraic_algebraMap (R := f.L) ⟨y,mem⟩)) (sub_ne_zero.mpr (by rintro rfl; exact h mem)))

private lemma ci_star : star cI = -cI :=
  eq_of_re_im (by simp) (by simp)

/-- Move point, fixing residue coordinates. -/
lemma move {f : HeightScale} {x y : ★ ℝ} (h : x ∉ f.L) (g : y ∉ f.L) :
    ∃ σ : ★ ℂ →+* ★ ℂ, σ x = y ∧ σ cI = cI ∧ ∀ a ∈ f.L, σ a = a := by
  have : IsScalarTower f.L (★ ℝ) (★ ℂ) := IsScalarTower.of_algebraMap_eq' rfl
  have lift {a : ★ ℝ} (t : a ∉ f.L) : Transcendental f.L (a : ★ ℂ) := fun u =>
    outside t (IsIntegral.tower_bot (algebraMap (★ ℝ) (★ ℂ)).injective u.isIntegral).isAlgebraic
  obtain ⟨p,m⟩ := Fields.exists_auto_transcendental (lift h) (lift g)
  have stay (a) (ha : a ∈ f.L) : p a = a := p.commutes ⟨a,ha⟩
  have t : p cI ^ 2 = cI ^ 2 := by rw [← map_pow,cI_sq,map_neg,map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with e|e
  · exact ⟨p.toRingHom,m,e,stay⟩
  · refine ⟨(starRingEnd (★ ℂ)).comp p.toRingHom,?_,?_, fun a ha => ?_⟩
    · change star (p _) = _; rw [m,star_real]
    · change star (p _) = _; rw [e, star_neg, ci_star, neg_neg]
    · change star (p _) = _; rw [stay a ha,star_real]

end HeightScale

variable (σ : ★ ℂ →+* ★ ℂ)

@[expose] def follows : Link :=
  fun z w => σ z = w ∧ σ (star z) = star w

lemma follows_cable : EntryCorrespondence (follows σ) where
  zero := by simp [follows]
  rat q := by simp [follows]
  add p q := by rw [follows,map_add,star_add,map_add,star_add,p.1,p.2,q.1,q.2]; exact ⟨rfl,rfl⟩
  func p q := p.1.symm.trans q.1
  conj p := by rw [follows,star_star,star_star]; exact ⟨p.2,p.1⟩
  ties := by
    intro _ _ _ _ p q
    rw [follows,map_mul,star_mul,map_mul,star_mul,p.1,p.2,q.1,q.2]
    exact ⟨rfl,rfl⟩

theorem HeightScale.ride {f : HeightScale} {x y : ★ ℝ} (h : x ∉ f.L) (g : y ∉ f.L) :
    ∃ σ : ★ ℂ →+* ★ ℂ, follows σ x y ∧ ∀ ⦃z w⦄, f.red z w → follows σ w w := by
  obtain ⟨σ,e,i,s⟩ := move h g
  have stay {z w} (r : f.red z w) : σ w = w := by
    rw [← re_add_im w,map_add,map_mul,i,s _ r.1.mem,s _ r.2.mem]
  exact ⟨σ,⟨e,by simpa⟩, fun _ _ r => ⟨stay r,stay (f.cable.conj r)⟩⟩

end

lemma follows_unit : ∀ᵂ M, ∀ (σ : ★ ℂ →+* ★ ℂ) {i : Ix} [Finite i.E] {A B : Mc i},
    MR (follows σ) A B → ☆(IsUnit B) → ☆(IsUnit A) := by
  eventually M =>
  intro σ i _ A B h u
  let S : Link := fun z w => σ z = w
  have t : Ties (follows σ) S := by
    rintro _ _ _ _ p rfl; change σ _ = _; rw [map_mul,p.1]
  have s : Strand S := {
    zero := map_zero σ
    add := by rintro _ _ _ _ rfl rfl; exact map_add σ _ _
    func := by rintro _ _ _ rfl rfl; rfl }
  have inj : ∀ (x y : Vc i), ☆(A *ᵥ x) = ☆(A *ᵥ y) → x = y := by
    intro x y e
    obtain ⟨p,hp⟩ := ‡v_out (R := S) (x := x) (fun _ => ⟨_,rfl⟩)
    obtain ⟨q,hq⟩ := ‡v_out (R := S) (x := y) (fun _ => ⟨_,rfl⟩)
    have eq := ‡v_eq s (‡m_v t s h hp) (‡m_v t s h hq) e
    obtain rfl : p = q := by transfer [u,eq]; exact mulVec_injective_iff_isUnit.mpr u eq
    have same := fun a => σ.injective ((hp a).trans (hq a).symm)
    transfer [same]; exact funext same
  transfer [inj]; exact mulVec_injective_iff_isUnit.mp inj

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
