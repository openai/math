module

public import OAI.NumberTheory.Langlands.AG.ChowLemma
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Arc
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBeam
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Leray
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.LynMargin
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial

/-!
# Arc over a projective cube
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Sh
set_option autoImplicit false

namespace Arched

variable [Concrete] {X Y Z : Spc} {ℓ d e : ℕ} {abs : Prop}

theorem comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Arched f ℓ d abs) (hg : Arched g ℓ e abs) :
    Arched (f ≫ g) ℓ (d+e) abs := by
  intro n A k h
  have x := hf k h
  have y i := hg (k.image f i) (x.beam i).constructible
  constructor
  · intro t
    refine A.leray_diagonal f g t (fun B => B.Clear _) (fun _ _ _ _ _ s => s.clear) ?_
    intro i j eq
    by_cases lt : d < i
    · exact (((x.beam i).vanish lt).image g j).clear
    exact ((y i).beam j).mono (by omega)
  · intro yes t q nq
    by_contra w
    refine not_nontrivial_iff_subsingleton.mpr (A.leray_zero f g q t ?_) nq
    intro i j eq
    rw [← not_nontrivial_iff_subsingleton]
    intro n
    obtain ⟨p,np,l⟩ := (y i).rises yes j q n
    obtain ⟨r,nr,g⟩ := x.rises yes i p np
    refine w ⟨r,nr,?_⟩
    rw [← eq, add_comm i j, Nat.cast_add, ← add_assoc]
    exact le_trans (add_le_add_left l _) g

variable [ProperBC]

omit [Concrete] in
theorem identity [IsScheme X] : Arched (𝟙 X) ℓ 0 abs := by
  intro n A k h
  have c : ClosedImm (𝟙 X) := .of_isIso _
  have t : (A.image (𝟙 X) 0).Iso A :=
    ⟨A.review (𝟙 X), IntegralBC.review_closed c A⟩
  have z (i) : (A.image (𝟙 X) (i+1)).Blank :=
    IntegralBC.higher c.finiteMap.integralMap A i
  constructor
  · rintro (_|i)
    · exact ⟨h.iso t.symm,by simp⟩
    · exact (z i).clear
  · rintro _ (_|i) q nq
    · obtain ⟨a,e⟩ := t
      exact ⟨q,(e q).injective.nontrivial,by simp⟩
    · exact (not_nontrivial_iff_subsingleton.mpr (z i q) nq).elim

variable [LynFacts] [LynBeam] [Fact ℓ.Prime]

theorem line [IsScheme X] (h : InvertibleOn X ℓ) :
    Arched (Lyn.π X) ℓ 2 abs := by
  intro n A k c
  have b := LynBeam.line h k c
  refine ⟨b, fun _ => rises_line ?_ c (ProperBC.bc (Lyn.facts _).proper k h) b⟩
  intro K F U u hu ne z
  have p := (Lyn.facts (spec K)).proper
  have := p.finiteType.locallyFiniteType.representable.scheme
  rintro (_|i) l
  · omega
  · exact (margin_open hu ne z).absolute p.separated i

theorem cube [ChowLemma] [IsScheme X] (h : InvertibleOn X ℓ) (m : ℕ) :
    Arched (Cube.π m X) ℓ (2*m) abs := by
  induction m with
  | zero => exact identity (X := X)
  | succ m ih =>
    have := (ChowLemma.properCube m X).finiteType.locallyFiniteType.representable.scheme
    rw [Nat.mul_succ, Nat.add_comm _ 2]
    intro n A k hc
    exact Arched.comp (line (h.pull (Cube.π m X))) ih k hc

end Arched

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
