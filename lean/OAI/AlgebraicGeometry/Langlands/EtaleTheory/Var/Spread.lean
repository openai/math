module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
public import OAI.NumberTheory.Langlands.AG.SpreadProper
import OAI.NumberTheory.Langlands.AG.InvSystem.MorePB
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute

/-!
# Spreading a smooth proper variety and an endomorphism

Reduce `Spread` to the affine approximation and spreading theorems.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K : Type} [Field K]

/-! ## Spec K as a limit -/

namespace Stage

@[expose] public def system (K : Type) [Field K] : InvSystem ℤ (Stage K) where
  obj R := spec R
  map h := sp (up h)
  map_refl _ := rfl
  map_trans _ _ := rfl

private lemma pair (x y : K) :
    ∃ (R : Stage K) (x' y' : R), R.inc x' = x ∧ R.inc y' = y := by
  obtain ⟨S,h⟩ := contains x
  obtain ⟨T,k⟩ := contains y
  obtain ⟨R,a,b⟩ := exists_ge_ge S T
  exact ⟨R,⟨_,a h⟩,⟨_,b k⟩,rfl,rfl⟩

private lemma lift {A : CommAlgCat.{0} ℤ}
    (f : ∀ R : Stage K, aff R ⟶ A)
    (h : ∀ {R S : Stage K} (e : R ≤ S), (sp (up e)).app (f S) = f R) :
    ∃ g : aff K ⟶ A, ∀ R, (sp R.inc).app g = f R := by
  have a (x : K) : ∃ y : A, ∀ (R : Stage K) (z : R), R.inc z = x → f R z = y := by
    obtain ⟨S,u,_,rfl,_⟩ := pair x x
    refine ⟨f S u, ?_⟩
    intro R z ez
    obtain ⟨T,e,d⟩ := exists_ge_ge R S
    have h' {P} (p : P ≤ T) (v : P) : f T (up p v) = f P v :=
      congrArg (fun k : aff P ⟶ A => k v) (h p)
    rw [← h' e, ← h' d, show up e z = up d u from Subtype.ext ez]
  choose g hg using a
  obtain ⟨R⟩ : Nonempty (Stage K) := inferInstance
  let k : K →+* A := {
    toFun := g
    map_zero' := (hg _ R 0 rfl).symm.trans (map_zero (f R).hom)
    map_one' := (hg _ R 1 rfl).symm.trans (map_one (f R).hom)
    map_mul' x y := by
      obtain ⟨S,u,v,rfl,rfl⟩ := pair x y
      rw [← map_mul, ← hg _ S (u*v) rfl, ← hg _ S u rfl, ← hg _ S v rfl]
      exact map_mul (f S).hom _ _
    map_add' x y := by
      obtain ⟨S,u,v,rfl,rfl⟩ := pair x y
      rw [← map_add, ← hg _ S (u+v) rfl, ← hg _ S u rfl, ← hg _ S v rfl]
      exact map_add (f S).hom _ _
  }
  exact ⟨ofRingMap k,fun R =>
    CommAlgCat.hom_ext (AlgHom.ext fun x => (hg _ R x rfl).symm)⟩

private lemma qcqs {X : Space ℤ} (h : QcSepScheme X) :
    QcqsScheme X := {
  compact := h.compact
  quasiSeparated := h.separated.quasiSeparated
}

public lemma limit : (system K).IsAffineLimit (fun R => sp R.inc) where
  comm _ := rfl
  lift := lift
  uniq {A} x y h := CommAlgCat.hom_ext (AlgHom.ext fun z => by
    obtain ⟨R,hz⟩ := contains (z : K)
    exact congrArg (fun k : aff R ⟶ A => k ⟨z,hz⟩) (h R))
  stage R := qcqs (X := spec R) inferInstance
  transition _ := affine_spec _

end Stage

/-! ## Approximating the endomorphism -/

variable [AffineSpreadLaw]

lemma extend {R : Stage K} (Y : Var R) (X : Var K) (b : Y.BaseOver R.inc X)
    (g : End X.obj) :
    ∃ S, Nonempty (Model X g S) := by
  have := Stage.qcqs Y.qcSep
  obtain ⟨q,hq,e⟩ := Stage.limit.exists_baseChange b.sq.flip
  have : IsDirectedOrder (Set.Ici R) := ⟨by
    intro a b
    obtain ⟨c,u,v⟩ := exists_ge_ge a.val b.val
    exact ⟨⟨c,a.property.trans u⟩,u,v⟩⟩
  have approx := hq.law.approx_lfp Y.fp.locallyFinitePresentation
  let i : Set.Ici R := ⟨R,le_refl R⟩
  obtain ⟨j,d,f,h₁,h₂⟩ := approx.lift (g.left ≫ b.top)
    ((pb.fst ..) : ((Stage.system K).baseChange Y.obj.hom).obj i ⟶ spec R)
    (by
      rw [Category.assoc, b.sq.w, ← Category.assoc, Over.w]
      exact (e i).1.w)
  have p := Y.base_ok (pb.isPullback (sp (Stage.up j.property)) Y.obj.hom).flip
  let Z : Var j.val := ⟨.mk _,p.1,p.2⟩
  let k : End Z.obj :=
    Over.homMk (pb.lift (pb.fst ..) f h₂.symm) rfl
  refine ⟨j.val,⟨⟨Z,k,⟨q j,(e j).1.flip⟩,
    show g.left ≫ q j = q j ≫ k.left from pb.hom_ext ?_ ?_⟩⟩⟩
  · calc
      _ = g.left ≫ X.obj.hom ≫ sp j.val.inc :=
        congrArg (g.left ≫ ·) (e j).1.w.symm
      _ = _ := by
        rw [← Category.assoc, Over.w]
        exact (e j).1.w
  · exact (congrArg (g.left ≫ ·) (e j).2).trans h₁.symm

public theorem spread [SpreadProper] : Spread where
  model X g := by
    obtain ⟨R,Y,a,f,h,_,hs,hp⟩ := AffineSpreadLaw.descend Stage.limit X.fp
      (AffineSpreadLaw.smooth.and SpreadProper.proper) ⟨X.smooth,X.proper⟩
    exact extend (R := R) ⟨.mk f, hs,hp⟩ X ⟨a,h⟩ g

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
