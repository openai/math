module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.LynMargin
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Trim
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Extension from open curves and top cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Site Function
set_option autoImplicit false

variable {K : Type} [Field K] {X U : Spc} {f : X ⟶ spec K}

lemma finite_field_points (hf : FiniteMap f) : Finite X.Pt := by
  obtain ⟨B,φ,i,sq⟩ := hf.affine.exists_sq (𝟙 (spec K))
  let g : K →+* B := φ.hom.toRingHom
  let := g.toAlgebra
  have : Module.Finite K B := (proper_spec φ).mp (hf.base sq).proper
  have := IsArtinianRing.of_finite K B
  have : Finite (Spec B).Pt := Finite.of_injective _ (ptSpec B).injective
  exact Finite.of_surjective (ptMap i) (fun x => by
    change x ∈ Set.range (ptMap i)
    rw [sq.range_ptMap]
    exact ⟨ptMap f x,by simp⟩)

namespace Sh

variable [IsAlgClosed K] [IntegralBC]

omit [IntegralBC] in
lemma margin_finiteMap (A : Sh etale X) (hf : FiniteMap f) : A.Margin f :=
  have := finite_field_points hf
  margin_all hf.finiteType.locallyFiniteType hf.proper.separated A

lemma uncut_top [IsScheme X] (hf : Separated f)
    {j : U ⟶ X} (hj : etale.Chart j) (A : Sh etale X) (h : (A.rim hj).Margin f) :
    Bijective ((A.uncut hj).H 2) := by
  have := h.absolute hf 0
  have := h.absolute hf 1
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x e
    obtain ⟨y,rfl⟩ := ((rim_ses A hj).exact_left 1 x).mp e
    rw [Subsingleton.elim y 0,map_zero]
  · exact fun x => ((rim_ses A hj).exact_middle 2 x).mp (Subsingleton.elim ..)

lemma uncut_line [Concrete] [LynFacts] {j : U ⟶ Lyn (spec K)} (hj : OpenImm j)
    (hu : Nonempty U.Pt) (A : Sh etale (Lyn (spec K))) :
    Bijective ((A.uncut (Spatial.chart hj)).H 2) :=
  have p := (Lyn.facts (spec K)).proper
  have := p.finiteType.representable.scheme
  uncut_top p.separated _ _ (margin_open hj hu (A.rim_blank _))

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
