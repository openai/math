module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.High
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-!
# Bounded maps to projective space

Common multiplier trick: present homogeneous coordinates as sections of
a fixed high degree line bundle.
-/

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.PSpace

variable {k ι : Type} [Field k] {C : Scheme.{0}} [IsIntegral C]
  (p : C ⟶ Sp k)

public lemma degree_nonneg [IsProper p] (hd : Order.krullDim C ≤ 1)
    (f : C ⟶ PSpace ι) : 0 ≤ (f.lineMap (O1 ι)).degree p := by
  have g := generates_pull_X f
  obtain ⟨i,hi⟩ := g.exists_isUnit (genericPoint C)
  exact (g.reg i).degree_nonneg p hd ((g.reg i).isRegular
    (fun e => hi.ne_zero (congrFun e _)))

variable [IsProjective p]
attribute [local instance] IsProjective.isProper

public lemma _root_.AlgebraicGeometry.Scheme.Hom.exists_high_degree
    (hd : Order.krullDim C = 1) (b : ℤ) : ∃ L : C.Line, b < L.degree p := by
  obtain ⟨K,h⟩ := IsProjective.exists_isAmple p
  obtain ⟨n,hn⟩ := exists_lt_nsmul (h.degree_pos p hd) b
  exact ⟨K ^ n, by rw [LineBundle.degree_pow p hd.le]; simpa using hn⟩

public lemma finite_boundedMaps [Finite k] [Finite ι] (hd : Order.krullDim C = 1) (b : ℤ) :
    Set.Finite {f : C ⟶ PSpace ι | (f.lineMap (O1 ι)).degree p ≤ b} := by
  obtain ⟨K,hK⟩ := p.exists_high_degree hd (-(1 : C.Line).euler p + b)
  let I := {f : C ⟶ PSpace ι | (f.lineMap (O1 ι)).degree p ≤ b}
  have step (f : I) : ∃ s, (K / f.1.lineMap (O1 ι)).Reg s ∧ s ≠ 0 :=
    LineBundle.exists_section_of_degree (f := p) hd.le (by
      rw [LineBundle.degree_div p hd.le,lt_sub_iff_add_lt]
      exact lt_of_le_of_lt (add_le_add le_rfl f.property) hK)
  choose s hs ne using step
  let multiplier (f : I) : C.Raw := s f
  let coord (f : I) (i : ι) : C.Raw := f.1.rawMap (X i)
  have reg (f : I) (i : ι) : K.Reg (multiplier f * coord f i) := by
    have hr := (hs f).mul ((reg_X i).pull f.1)
    rwa [div_mul_cancel] at hr
  have : Finite K.toMod.Sections := by
    let := Module.compHom K.toMod.Sections p.spSections
    have := K.vb.fp.finite_sections p
    exact Module.finite_of_finite k
  change Finite I
  apply Finite.of_injective (fun f i => K.sectionOfReg _ (reg f i))
  intro f g h
  have e (i : ι) : multiplier f * coord f i = multiplier g * coord g i :=
    funext fun x => congrArg (fun t => t x ()) (congrFun h i)
  apply Subtype.ext
  rw [(hasCoords_pull_X _).eq_iff_cross (hasCoords_pull_X _)]
  intro i j
  have r : IsLeftRegular (multiplier f) :=
    fun _ _ eq => funext fun x => ((hs f).isRegular (ne f) x).1 (congrFun eq x)
  apply r
  change multiplier f * (coord f i * coord g j) = multiplier f * (coord f j * coord g i)
  rw [← mul_assoc, e, ← mul_assoc (multiplier f), e]
  ac_rfl

end AlgebraicGeometry.PSpace
