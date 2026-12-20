module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.BookBasic

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Polynomial Scheme.Hom

variable {S X Y T : Scheme.{0}} {L : S.Line} {P : Polynomial S.Raw}

theorem rawMap_eval₂ (P : Polynomial S.Raw) (a : Y ⟶ X) (p : X ⟶ S) (u) :
    a.rawMap (P.eval₂ p.rawMap u) = P.eval₂ (a ≫ p).rawMap (a.rawMap u) := by
  rw [comp_rawMap]
  exact hom_eval₂ ..

namespace Casts

variable {p : X ⟶ S} {u : X.Raw} (h : Casts L P p u)
include h

theorem reg_pull (a : Y ⟶ X) :
    ((a ≫ p).lineMap L).Reg (a.rawMap u) := by
  rw [comp_lineMap]; exact h.reg.pull a

theorem root_pull (a : Y ⟶ X) :
    P.eval₂ (a ≫ p).rawMap (a.rawMap u) = 0 := by
  rw [← rawMap_eval₂, h.root, map_zero]

/-- Comparing spectral schemes under base change. -/
theorem exists_pullback {g : T ⟶ S} {q : Y ⟶ T} {v : Y.Raw}
    (h' : Casts (g.lineMap L) (P.map g.rawMap) q v) :
    ∃ a : Y ⟶ X, IsPullback a q p g ∧ a.rawMap u = v := by
  obtain ⟨a,w,rfl⟩ := h.lift (q ≫ g) (by rw [comp_lineMap]; exact h'.reg)
    (by rw [comp_rawMap, ← eval₂_map]; exact h'.root)
  refine ⟨a, .mk' w ?_ ?_, rfl⟩
  · intro Z c d e e'
    refine h'.ext e' ?_
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← comp_rawMap, ← comp_rawMap, e]
  · intro Z x t wt
    have reg := h.reg_pull x
    rw [wt, comp_lineMap] at reg
    obtain ⟨z,e,e'⟩ := h'.lift t reg
      (by rw [eval₂_map, ← comp_rawMap, ← wt]; exact h.root_pull x)
    refine ⟨z,h.ext ?_ ?_,e⟩
    · rw [Category.assoc, w, ← Category.assoc, e, wt]
    · rw [comp_rawMap]; exact e'

/-- Scaling a spectral scheme by a unit. -/
theorem scale {M : S.Line} {s : S.Rawˣ} (hs : M.Reg s.val) :
    Casts (L*M) (P.scaleRoots s.val) p (p.rawMap s.val * u) where
  reg := by
    rw [mul_comm L, map_mul]
    exact (hs.pull p).mul h.reg
  root := scaleRoots_eval₂_eq_zero _ h.root
  ext := by
    intro T a b e e'
    simp only [map_mul, ← RingHom.comp_apply, ← comp_rawMap, e] at e'
    exact h.ext e ((s.isUnit.map _).mul_right_inj.mp e')
  lift := by
    intro T q v r t
    have reg := r.mul (hs.inv.pull q)
    rw [← map_mul, mul_inv_cancel_right, mul_comm v] at reg
    have root := scaleRoots_eval₂_eq_zero q.rawMap (s := s⁻¹.val) t
    rw [← scaleRoots_mul, Units.mul_inv, scaleRoots_one] at root
    obtain ⟨a,e,e'⟩ := h.lift q reg root
    refine ⟨a,e,?_⟩
    rw [map_mul, ← RingHom.comp_apply, ← comp_rawMap, e, e', ← mul_assoc,
      ← map_mul, Units.mul_inv, map_one, one_mul]

end Casts
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
