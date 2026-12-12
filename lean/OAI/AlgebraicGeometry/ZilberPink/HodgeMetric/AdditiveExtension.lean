module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.RationalEntries
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Subspaces

/-!
# Extending additive correspondences
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

section
variable [M : World] [Arith M]

structure Stream (S : Link) : Prop extends Strand S where
  ties : Ties brass S
  total (x) : ∃ y, S x y

private lemma stretch {R : Link} (r : EntryCorrespondence R) {x y} (h : R x y) (q : ℚ) : R (q • x) (q • y) := by
  rw [Rat.smul_def,Rat.smul_def]
  exact r.ties (r.rat q) h

lemma stream {R : Link} (r : EntryCorrespondence R) :
    ∃ S : Link, Stream S ∧ ∀ ⦃x y⦄, R x y → S x y := by
  let D : Submodule ℚ (★ ℂ) := {
    carrier := {x | ∃ y, R x y}
    zero_mem' := ⟨_,r.zero⟩
    add_mem' := fun ⟨_,p⟩ ⟨_,q⟩ => ⟨_,r.add p q⟩
    smul_mem' := fun _ _ ⟨_,p⟩ => ⟨_,stretch r p _⟩ }
  choose g hg using (show ∀ x : D, ∃ y, R x y from fun x => x.property)
  let f : D →ₗ[ℚ] ★ ℂ := {
    toFun := g
    map_add' := fun _ _ => r.func (hg _) (r.add (hg _) (hg _))
    map_smul' := fun _ _ => r.func (hg _) (stretch r (hg _) _) }
  obtain ⟨π,e⟩ := f.exists_extend
  refine ⟨fun x y => π x = y, {
    zero := map_zero π
    add := by rintro _ _ _ _ rfl rfl; exact map_add π _ _
    func := by rintro _ _ _ rfl rfl; rfl
    total := fun _ => ⟨_,rfl⟩
    ties := ?_ }, ?_⟩
  · rintro _ _ _ _ ⟨q,rfl,rfl⟩ rfl
    rw [← Rat.smul_def,← Rat.smul_def,map_smul]
  · intro x y h
    let d : D := ⟨x, _,h⟩
    exact (DFunLike.congr_fun e d).trans (r.func (hg d) h)
end

lemma s_stream : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {S}, Stream S →
    ∀ {U V : Space i}, SR S U U → SR S V V → SR S ☆(U ⊔ V) ☆(U ⊔ V) := by
  eventually M =>
  intro i _ S s U V u v
  have w (x : Vc i) : ∃ y, VR S x y := ‡v_out fun _ => s.total _
  exact ‡s_sup s.toStrand u v (fun _ _ _ _ _ => ⟨w _,w _⟩)

lemma s_ker : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {S}, Stream S →
    ∀ {A : Mc i}, MR brass A A → SR S ☆(LinearMap.ker A.mulVecLin) ☆(LinearMap.ker A.mulVecLin) := by
  eventually M =>
  intro i _ S s A h x x' r
  have t := ‡v_eq s.toStrand (‡m_v s.ties s.toStrand h r) (‡v_zero s.toStrand)
  transfer [t]; exact t

lemma s_range : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {S}, Stream S →
    ∀ {A : Mc i}, MR brass A A → SR S ☆(LinearMap.range A.mulVecLin) ☆(LinearMap.range A.mulVecLin) := by
  eventually M =>
  intro i _ S s A h x x' r m
  obtain ⟨y,rfl⟩ : ∃ y : Vc i, ☆(A *ᵥ y) = x := by transfer [m]; exact m
  obtain ⟨y',p⟩ : ∃ y', VR S y y' := ‡v_out fun _ => s.total _
  rw [‡v_eq s.toStrand r (‡m_v s.ties s.toStrand h p) rfl]
  transfer; exact ⟨_,rfl⟩

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
