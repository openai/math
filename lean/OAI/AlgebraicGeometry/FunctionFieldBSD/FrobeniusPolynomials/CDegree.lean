module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenySpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ASSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Theory
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Corank
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.SmallFactor
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.VecBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanOver
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Crystalline determinant divisibility

Induction on degree, allowing the models to vary. Always work with a
single test. For convenience here the test is a local lift of the
finite field and we use models over that same ring.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp Crystal

noncomputable section

variable {p : ℕ}
  {k R : Type} [Field k] [CommRing R] {π : R →+* k}
  {A B : AGp (Sp k)} {U : A.UVE} {V : B.UVE}
  (m : Model p π U) (n : Model p π V)
  {I : Type} [Fintype I] [DecidableEq I]
  (a : I ≃ m.Idx) (b : I ≃ n.Idx)
  {C : FamilyData} (c : Comparison C p π)

@[expose] public def idPt : m.Pt π :=
  ⟨RingHom.id _,RingHom.id _,rfl⟩

private def matrix (a : I ≃ m.Idx) (b : I ≃ n.Idx) (c : Comparison C p π)
    (f : A ⟶ B) : Matrix I I R :=
  (c.map (idPt m) (idPt n) (f.atOver (.id k))).submatrix b a

local notation "s₀" => Sp.pt (RingHom.id k)

public lemma field_card (C : FamilyData) :
    Fintype.card m.Idx = 2*A.dim := by
  rw [AGp.dim,(A.lieTan s₀).finrank_eq,
    ((C.package m).aBasis.coord (.id k)).finrank_eq]
  simp [Model.Idx, two_mul]

open Module

private lemma corank_ge (f : A ⟶ B) (d : A.dim = B.dim) :
    let kerr := finrank k (LinearMap.ker ((matrix m n a b c f).map π).toLin')
    finrank k (LinearMap.ker (f.tanPt s₀)) ≤ kerr ∧
    finrank k (LinearMap.ker (U.onVecOver V (f.atOver (.id k)) (.id k))) ≤ kerr := by
  let φ := f.atOver (RingHom.id k)
  let F := (U.mapOver V φ).tanPt
  let j := (C.package m).eBasis.coord (.id k)
  let i := (C.package n).eBasis.coord (.id k)
  let J := j.trans (LinearEquiv.funCongrLeft k k a)
  let L := i.trans (LinearEquiv.funCongrLeft k k b)
  have low : finrank k (LinearMap.ker F) ≤
      finrank k (LinearMap.ker ((matrix m n a b c f).map π).toLin') := by
    refine nullity_sub _ _ J.toLinearMap J.injective ?_
    intro x h
    have r : ((c.map (idPt m) (idPt n) φ).map π).mulVec (j x) = i (F x) :=
      c.reduction ..
    change (((c.map (idPt m) (idPt n) φ).map π).submatrix b a).mulVec (j x ∘ a) = _
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id,r,h,map_zero]; rfl
  have : Module.Finite k (A.Tan s₀) :=
    Module.Finite.equiv ((C.package m).aBasis.coord (.id k)).symm
  have : Module.Finite k (B.Tan s₀) :=
    Module.Finite.equiv ((C.package n).aBasis.coord (.id k)).symm
  have := Module.Finite.equiv J.symm
  have := Module.Finite.equiv L.symm
  refine ⟨le_trans ?_ low, le_trans ?_ low⟩
  · refine nullity_quot _ _ ((A.lieTan s₀).symm.finrank_eq.trans (d.trans (B.lieTan s₀).finrank_eq))
      (J.finrank_eq.trans L.symm.finrank_eq) (V.p.tanPt s₀) (V.tan_surjective s₀) ?_
    intro x
    rw [show V.p.tanPt s₀ (F x) = _ from U.tan_p_mapOver V φ x]
    unfold φ
    rw [Hom.atOver_tan]
    exact ⟨_,rfl⟩
  · refine nullity_sub _ _ (U.tanI s₀) (U.tanI_injective s₀) ?_
    intro x h
    rw [show F (U.tanI s₀ x) = _ from U.tan_mapOver_tanI V φ x,h,map_zero]

variable [Fact p.Prime] [CharP k p] [Finite k] [IsLocalHom π]
    [IsogenyTheory] [AS]

private lemma detDiv
    (ext : ∀ {D : AGp (Sp k)}, D.AbVar → ∃ W : D.UVE, Nonempty (Model p π W))
    (f : A ⟶ B) (hf : Isogeny f) :
    (f.degree : R) ∣ (matrix m n a b c f).det := by
  induction h : f.degree using Nat.strong_induction_on generalizing A with
  | h N ih =>
    subst N
    by_cases dvd : p ∣ f.degree
    · let K := AlgebraicClosure k
      let s := algebraMap k K
      have : CharP K p := charP_of_injective_algebraMap s.injective p
      obtain ⟨D,q,r,rfl,ab,iq,ir,gt,kq⟩ := smallFactor (Sp.pt s) U.abVar V.abVar hf dvd
      obtain ⟨W,⟨t⟩⟩ := ext ab
      have dim := IsogenyTheory.dim U.abVar ab iq
      let d : I ≃ t.Idx := Fintype.equivOfCardEq (by
        rw [Fintype.card_congr a,field_card m C,field_card t C,dim])
      have comp : matrix m n a b c (q ≫ r) =
          matrix t n d b c r * matrix m t a d c q := by
        rw [matrix, matrix, matrix, Matrix.submatrix_mul_equiv]
        exact congrArg (fun M : Matrix n.Idx m.Idx R => M.submatrix b a)
          (c.map_comp (idPt m) (idPt t) (idPt n)
            (q.atOver (RingHom.id k)) (r.atOver (RingHom.id k)))
      have deg := IsogenyTheory.degree_comp U.abVar ab V.abVar iq ir
      rw [comp,deg,Nat.cast_mul,Matrix.det_mul,mul_comm]
      apply mul_dvd_mul
      · refine ih r.degree ?_ t d r ir rfl
        rw [deg]
        exact lt_mul_of_one_lt_left (IsogenyTheory.degree_pos ir) gt
      · refine dvd_trans ?_ (corank m.reduction _)
        refine cast_dvd_power π (Nat.zero_lt_of_lt gt) ?_
        have pos := (Fact.out : p.Prime).pos
        obtain ⟨tan,vec⟩ := corank_ge m t a d c q dim
        rcases kq with e | ⟨e,killed⟩
        · exact e.trans (Nat.pow_le_pow_right pos tan)
        · exact e ▸ (vec_bound U W s (q.atOver (.id k)) killed).trans
            (Nat.pow_le_pow_right pos vec)
    · exact (nat_unit_of_not_dvd π dvd).dvd

@[expose] public def fieldRep : A.End →+* Matrix m.Idx m.Idx R where
  toFun f := c.map (idPt m) (idPt m) (f.atOver (.id k))
  map_one' := c.map_id _
  map_zero' := map_zero (c.map (idPt m) (idPt m))
  map_add' f g := map_add (c.map (idPt m) (idPt m)) (f.atOver (.id k)) (g.atOver (.id k))
  map_mul' f g := c.map_comp (idPt m) (idPt m) (idPt m)
    (g.atOver (.id k)) (f.atOver (.id k))

public theorem field_div
    (ext : ∀ {D : AGp (Sp k)}, D.AbVar → ∃ W : D.UVE, Nonempty (Model p π W))
    (f : A.End) (hf : Isogeny f) :
    (f.degree : R) ∣ (fieldRep m c f).det :=
  detDiv m m (.refl _) (.refl _) c ext f hf

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
