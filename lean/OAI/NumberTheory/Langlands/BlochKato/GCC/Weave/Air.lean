module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Fundamental
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Strike
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Tuning
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Gesture.Podium
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Solo

/-!
# Lift a fundamental character
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open Classical

variable {G : Type} [Group G] [TopologicalSpace G]
  {T : SubTor G} {C : T.Chamber}

private theorem freq (a b m x : T.h) (lab : ⟪m,T.coroot b⟫ = if b = a then 1 else 0) :
    Complex.exp (⟪m,T.refl b x⟫ * I) =
      Complex.exp (⟪m,x⟫ * I) *
        (if b = a then (Complex.exp (⟪b,x⟫ * I))⁻¹ else 1) := by
  have e : ⟪m,T.refl b x⟫ = ⟪m,x⟫ - ⟪m,T.coroot b⟫ * ⟪b,x⟫ := by
    rw [T.refl_apply,inner_sub_right,real_inner_smul_right,SubTor.coroot,
      real_inner_smul_left,real_inner_smul_right]
    ring
  rw [e, lab]
  split
  · rw [one_mul,Complex.ofReal_sub,sub_mul,Complex.exp_sub,div_eq_mul_inv]
  · rw [zero_mul,sub_zero,mul_one]

theorem air [HWTheory.{0}] : Fundamental := by
  constructor
  intro L _ _ _ _ _ hl H _ _ _ _ φ hφ S max B a _
  obtain ⟨p⟩ := Harp.nonempty max B
  obtain ⟨m,lab,V,_,_,_,d,v,sch,nz,wt⟩ := p.strike a
  obtain ⟨ρ,c,h⟩ := Gesture.pull sch hl φ hφ
  have exp (x : S.h) : d.play x.val v = Complex.exp (⟪m,x⟫ * I) • v :=
    exp_eigen (d x.val) _ (wt x)
  let U := S.S.comap φ.toMonoidHom
  have cl : IsClosed (U : Set L) := S.isClosed.preimage φ.continuous
  have : CompactSpace U := isCompact_iff_compactSpace.mp cl.isCompact
  have rep (t : U) : ∃ x : S.h, ∃ z : ℂ, S.exp x = ⟨φ t,t.property⟩ ∧
      ∀ w, ρ t w = z • d.play x.val w := by
    obtain ⟨x,hx⟩ := S.exp_surjective ⟨φ t,t.property⟩
    have play := d.play_conducts x.val
    rw [← S.coe_exp, hx] at play
    obtain ⟨z,hz⟩ := Gesture.scalar sch (h t) play
    exact ⟨x,z,hx,hz⟩
  have stable (t : U) : ∃ z : ℂ, ρ t v = z • v := by
    obtain ⟨x,z,_,hz⟩ := rep t
    exact ⟨_,(hz v).trans (by rw [exp,smul_smul])⟩
  obtain ⟨θ,k⟩ := solo (ρ.comp U.subtype) v nz ((c v).comp continuous_subtype_val) stable
  change ∀ t : U, ρ t v = (θ t : ℂ) • v at k
  have twist (g : L) (t u : U) (hu : (u : L) = g * t * g⁻¹) :
      ρ u v = ρ g (ρ t ((ρ g).symm v)) := by
    rw [hu,map_mul,map_mul,map_inv]
    rfl
  refine ⟨θ,?_,?_⟩
  · intro g t u hu ht
    have tr := h t
    rw [ht] at tr
    obtain ⟨z,hz⟩ := Gesture.scalar sch tr d.conducts_one
    change ∀ w, ρ t w = z • w at hz
    apply Circle.ext
    apply smul_left_injective ℂ nz
    dsimp only
    rw [← k,← k,twist g t u hu,hz,map_smul,LinearEquiv.apply_symm_apply,hz]
  · intro b hb g t u hu hg
    obtain ⟨x,z,hx,hz⟩ := rep t
    have val : (θ t : ℂ) = z * Complex.exp (⟪m,x⟫ * I) := by
      apply smul_left_injective ℂ nz
      dsimp only
      rw [← k,hz,exp,smul_smul]
    apply smul_left_injective ℂ nz
    dsimp only
    rw [val,← hx,S.char_exp (S.root_mem_X (B.pos_subset (B.simple_subset hb))),
      ← k,twist g t u hu,hz,map_smul,(h g).play,hg,
      LinearEquiv.apply_symm_apply,exp,freq a _ _ _ (lab b hb),smul_smul,mul_assoc]

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
