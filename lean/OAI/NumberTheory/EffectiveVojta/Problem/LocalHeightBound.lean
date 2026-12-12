module

public import OAI.NumberTheory.EffectiveVojta.Problem
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens
import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
import OAI.NumberTheory.EffectiveVojta.UniqueLift

/-! # Correctness via lift to a patch, over number fields -/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.EffectiveVojta.Problem

attribute [local instance] FieldOfDefinition.num

/-- Criterion in terms of number-field points on the patch upstairs. -/
theorem solved_of_num (P : Problem) (α : P.K) (e : Cut) (C : ℤ)
    (p : Patch P.π) (hp : P.patches[e.1]? = some p)
    (hne : (p.outside α e.2 : Set P.X).Nonempty)
    (h : ∀ {F : Type} [Field F] [NumberField F] [Algebra P.K F],
      Module.finrank P.K F ≤ P.b →
      ∀ y : P.Y.pt F,
        P.π.pt (P.f.pt y) = Sp.pt (algebraMap P.K F) →
        (P.f.pt y).support ∈ p.U →
        e.2.eval (algebraMap P.K F α) (p.coord (P.f.pt y)) ≠ 0 →
        (P.f.pt y).support ∉ P.D.support →
        P.hKD.height y ≤
          P.contact.count (P.f.pt y) + normalizedLogDiscriminant F + (P.ε : ℝ) * P.hA.height y + C) :
    P.Solved α e C := by
  refine ⟨p, hp, (p.outside α e.2).isOpen.isClosed_compl,
    Set.compl_ne_univ.mpr hne, ?_⟩
  intro x hz hd F hb
  let i := F.F.val.toRingHom
  let xf : P.X.pt F.F := ⟨F.desc.val⟩
  let xb : P.X.pt (AlgebraicClosure P.K) := ⟨x.val⟩
  have ext : xf.map i = xb := Scheme.pt.ext F.extends_eq
  have sup : xf.support = xb.support := by
    rw [← ext, xf.support_map]
  have hz' : xb.support ∈ p.outside α e.2 := not_not.mp hz
  have hi := P.iso_over p (List.mem_of_getElem? hp)
  obtain ⟨y, hy, -⟩ := existsUnique_lift hi xf (sup ▸ hz'.1)
  have hyb : P.f.pt (y.map i) = xb := by
    rw [Scheme.pt.pt_map, hy, ext]
  have unique (z : P.Y.pt _) (hh : z.hom ≫ P.f = x.val) : z = y.map i :=
    (existsUnique_lift hi xb hz'.1).unique (Scheme.pt.ext hh) hyb
  refine ⟨⟨_, congrArg Scheme.pt.hom hyb, unique⟩, fun z hh => ?_⟩
  have := Algebra.IsAlgebraic.trans ℚ P.K (AlgebraicClosure P.K)
  rw [unique z hh, Presentation.height_map, Presentation.height_map]
  have over : P.π.pt xf = Sp.pt (algebraMap P.K F.F) := Scheme.pt.ext F.desc.property
  have ha := (p.mem_outside _ _ over).mp (sup ▸ hz')
  specialize h hb y
  rw [hy] at h
  exact h over ha.1 ha.2 (sup ▸ hd)

end OAI.NumberTheory.EffectiveVojta.Problem
