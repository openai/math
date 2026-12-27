module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LineImpl

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Common Module PencilBG LineBundle CategoryTheory
local notation "𝕂" => AlgebraicClosure ℚ

theorem GPencilData.exists_impl (X : Curve 𝕂) (L : LineBundle X.toSch) (x y : L.Section)
    (deg : 0 < L.degree) (h : ∀ p : X.pts 𝕂, x.app p ≠ 0 ∨ y.app p ≠ 0) :
    Nonempty (GPencilData X L x y) := by
  obtain ⟨A,_⟩ := exists_geo (X := X) (x := x) (y := y) ⟨deg,h⟩ (S := fun _ => Set.univ)
    (fun _ => Submodule.span_univ) trivial (by intros; trivial)
  exact ⟨A⟩

private theorem pencil_ext {P Q : Pencil} (e : P.toPencilData = Q.toPencilData) :
    P = Q := by
  cases P; cases Q; cases e; rfl

theorem Pencil.line_isGeom_impl : Pencil.line.IsGeom := by
  obtain ⟨A,h⟩ := line_geo
  exact ⟨A.bundle,pencil_ext h⟩

variable {F : Type} [Field F] (i : F →+* AlgebraicClosure ℚ)
  {X : Curve F} {L : LineBundle X.toSch} {x y : L.Section}

structure DefinedBasis (X : Curve F) (L : LineBundle X.toSch) (x y : L.Section) where
  G : GPencilData (X.bc i) (L.bc i) (x.bc i) (y.bc i)
  split (g : G.P.Gen) : (L ^ G.P.start g).Section
  bc (g) : (split g).bc i = G.split g
  basis (d : ℕ) : Basis (G.P.HMon d) F (L ^ d).Section
  eq (d : ℕ) (m : G.P.HMon d) :
    basis d m =
      ((split m.1.gen).gmul (x.pow m.1.x)).gmul' (y.pow m.1.y) m.2

namespace DefinedBasis

variable {i} (B : DefinedBasis i X L x y)

theorem unit :
    (B.split B.G.P.unit).regrade ((B.G.P.good.start_eq_zero _).mpr rfl) = .one := by
  apply (L^(0:ℕ)).bcSection_injective i
  simpa only [← B.bc] using! B.G.split_unit

theorem basis_bc (d : ℕ) (m : B.G.P.HMon d) :
    (B.basis d m).bc i = B.G.basis d m := by
  rw [B.eq, B.G.basis_eq, ← B.bc]
  rfl

theorem table (g h : B.G.P.Gen) (m : B.G.P.HMon (B.G.P.start g + B.G.P.start h)) :
    B.G.P.table g h m.1 = i ((B.basis _).repr ((B.split g).gmul (B.split h)) m) := by
  rw [← repr_bc]
  have bb (d : ℕ) : basisBC i (B.basis d) = B.G.basis d :=
    DFunLike.ext _ _ fun m => (basisBC_apply ..).trans (B.basis_bc ..)
  rw [bb]

  have e := B.G.sections_table g h
  rw [← B.bc, ← B.bc] at e
  exact congrFun ((B.G.sections _).eq_symm_apply.mpr e) m

end DefinedBasis

private theorem desc_basis {I : Type} [Fintype I]
    (s : I → L.Section) (b : Basis I 𝕂 (L.bc i).Section)
    (e : ∀ m, (s m).bc i = b m) :
    ∃ b' : Basis I F L.Section, ∀ m, b' m = s m := by
  have hi : LinearIndependent F s := by
    rw [linearIndependent_iff']
    intro t g h m hm
    apply i.injective
    rw [map_zero]
    refine linearIndependent_iff'.mp b.linearIndependent t (i ∘ g) ?_ m hm
    refine Eq.trans ?_ ((congrArg (L.bcSection i) h).trans (map_zero _))
    rw [map_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [LinearMap.map_smulₛₗ, ← e]
    rfl
  have hc : Fintype.card I = finrank F L.Section := by
    rw [← finrank_bc L i, finrank_eq_card_basis b]
  exact ⟨Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hc).ge,fun _ => Basis.mk_apply ..⟩

theorem exists_definedBasis
    (h : Pair (X := X.bc i) (x.bc i) (y.bc i)) :
    Nonempty (DefinedBasis i X L x y) := by
  obtain ⟨G,hG⟩ := exists_geo h (fun n => span_bc (L^n) i) ⟨.one,rfl⟩
    (by rintro n _ ⟨s,rfl⟩ m; exact ⟨_, map_zsmul ((L^n).bcSection i) m s⟩)
  choose s e using hG
  let M d (m : G.P.HMon d) :=
    ((s m.1.gen).gmul (x.pow m.1.x)).gmul' (y.pow m.1.y) m.2
  choose b hb using fun d => desc_basis i (M d) (G.basis d) (fun m => by
    have h := G.basis_eq d m; rw [← e] at h; exact h.symm)
  exact ⟨⟨G,s,e,b,hb⟩⟩

/-- Construction from a finite map over the field of definition. -/
theorem finite_definedBasis (f : X.toSch ⟶ PLine F)
    (h : AlgebraicGeometry.IsFinite f.scheme.left) :
    Nonempty (DefinedBasis i X ((PS.hyperplane F Bool).pull f)
      ((PS.coord F false).pull f) ((PS.coord F true).pull f)) := by
  apply exists_definedBasis
  constructor
  · change 0 < ((PS.hyperplane 𝕂 Bool).pull (f.bc i)).degree
    rw [degree_pull, line_degree, mul_one, f.curveDegree_bc]
    exact_mod_cast f.curveDegree_pos_iff.mpr h
  · exact fun p => line_pair.gen ((f.bc i).onPts _ p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
