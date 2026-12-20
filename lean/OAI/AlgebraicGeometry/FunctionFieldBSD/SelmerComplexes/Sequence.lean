module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.CospanLow
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.SecBase
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras

/-!
# Low-degree arithmetic exact sequence
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Cx _root_.AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.FunctionFieldBSD La Sel

variable {p : ℕ} [Fact p.Prime] {A B : AGp (Sp (G p))}

lemma OAI.NumberTheory.Transcendence.AbSh.Arrow.H_rg {S : Site} {T : Site}
    {F : AbSh S} {G : AbSh T} (f : F.Arrow G) (i : ℤ) :
    (f.single 0).rg.H i = f.H i := rfl

lemma OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket.H_res {S : Site} {T : Bool → Site}
    (X : Pocket S T) (v : Bool) (i : ℤ) :
    (X.bank.res v).H i = (X.res v).H i :=
  AbSh.Arrow.H_rg ..

namespace OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

attribute [local irreducible] CxSh.sectionCx CxSh.Arrow.rg AbSh.Arrow.H

def globalClass (A : AGp (Sp (G p))) : A.ratPt ≃+ A.pocket.bank.U.H 0 :=
  Sec.ofRat.trans (A.etH0 _)

lemma globalClass_res (v : Bool) (x : A.ratPt) :
    (A.pocket.bank.res v).H 0 (A.globalClass x) =
      A.endClass v (A.ratMap _ x) := by
  rw [Pocket.H_res]
  exact (A.etPull_H0 _ _ (Category.comp_id _) (Sec.ofRat x)).trans
    (congrArg (A.etH0 (tip p v).hom) (show _ = Sec.ofPt (A.ratMap (tip p v) x) from Sec.ext (by
      rw [tip, ratMap_sp]
      rfl)))

lemma globalClass_natural (f : A ⟶ B) (x : A.ratPt) :
    f.pocket.bank.U.H 0 (A.globalClass x) =
      B.globalClass (f.pt _ x) := by
  rw [Pocket.Hom.bank_U]
  exact (et_H0 _ f (Sec.ofRat x)).trans (congrArg _ (Sec.map_ofRat _ _))

lemma endClass_natural (f : A ⟶ B) (v : Bool) (x) :
    (f.pocket.bank.L v).H 0 (A.endClass v x) = B.endClass v (f.pt _ x) := by
  rw [Pocket.Hom.bank_L]
  exact A.et_H0Pt f x

lemma π_endClasses (u : ∀ v, A.pt (tip p v)) (v : Bool) :
    (pi.π _ v).H 0 (A.endClasses u) = A.endClass v (u v) := by
  rw [← pi.HEquiv_apply, endClasses, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

lemma endClasses_natural (f : A ⟶ B) (u) :
    f.pocket.bank.allL.H 0 (A.endClasses u) = B.endClasses (fun v => f.pt _ (u v)) :=
  pi.H_ext fun v => by
    rw [Bank.Hom.allL, pi.π_map_H, π_endClasses, π_endClasses, endClass_natural]

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

section
variable {S : Site} {T : Bool → Site}

lemma Pocket.isGE_allL (X : Pocket S T) : X.bank.allL.IsGE 0 := by
  intro i hi
  have aux (v) : Subsingleton ((X.bank.L v).E i) :=
    (AbSh.single.isGE (X.L v) 0).Rsections _ hi
  infer_instance

lemma Seal.negative (X : Seal S T) (i : ℤ) (hi : i < 0) :
    Subsingleton (X.diagram.tot.H i) := by
  have u : Subsingleton (X.bank.U.E i) := (AbSh.single.isGE X.U 0).Rsections _ hi
  have d (v) : Subsingleton ((X.diagram.D v).E i) := single.subsingleton hi.ne
  have l := X.isGE_allL (i-1) (by omega)
  let dmap : X.diagram.src ⟶ₖ X.bank.allL := X.diagram.diffMap
  change Subsingleton ((fiber dmap).H i)
  infer_instance

end

namespace Condition
variable (D : Condition A)

attribute [local irreducible] CxSh.sectionCx CxSh.Arrow.rg AbSh.coaugFrom AbSh.hZero

abbrev diffMap := D.sealAr.diagram.diffMap

def q (v : Bool) : (A.pocket.bank.L v).H 0 →+ A.pt (tip p v) ⧸ D.ar v :=
  (QuotientAddGroup.mk' _).comp (A.endClass v).symm.toAddMonoidHom

lemma q_endClass (v : Bool) (x) : D.q v (A.endClass v x) = QuotientAddGroup.mk' _ x := by
  rw [q, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]

lemma inc_H (v : Bool) (x : D.ar v) :
    (D.sealAr.diagram.inc v).H 0 ((single.HEquiv 0 _).symm x) = A.endClass v x :=
  AbSh.coaugFrom_H (D.sealAr.inc v) x

lemma inc_inj (v : Bool) : Function.Injective ((D.sealAr.diagram.inc v).H 0) := by
  intro x y h
  obtain ⟨x,rfl⟩ := (single.HEquiv 0 (D.ar v)).symm.surjective x
  obtain ⟨y,rfl⟩ := (single.HEquiv 0 (D.ar v)).symm.surjective y
  rw [inc_H, inc_H] at h
  exact congrArg _ (Subtype.ext ((A.endClass v).injective h))

lemma inc_exact (v : Bool) :
    Function.Exact ((D.sealAr.diagram.inc v).H 0) (D.q v) := by
  intro x
  obtain ⟨x,rfl⟩ := (A.endClass v).surjective x
  rw [q_endClass, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h
    exact ⟨_,D.inc_H v ⟨x,h⟩⟩
  · rintro ⟨y,h⟩
    obtain ⟨y,rfl⟩ := (single.HEquiv 0 (D.ar v)).symm.surjective y
    rw [inc_H] at h
    rw [← (A.endClass v).injective h]
    exact y.property

lemma q_res (u : A.pocket.bank.U.H 0) (v : Bool) :
    D.q v ((A.pocket.bank.res v).H 0 u) = D.loc (A.globalClass.symm u) v := by
  obtain ⟨x,rfl⟩ := A.globalClass.surjective u
  rw [AGp.globalClass_res, q_endClass, AddEquiv.symm_apply_apply]
  rfl

def low : Low D.diffMap D.loc :=
  D.sealAr.diagram.low D.loc A.globalClass.symm D.q
    D.inc_inj D.inc_exact
    (fun v => (QuotientAddGroup.mk'_surjective _).comp (A.endClass v).symm.surjective)
    D.q_res (by
      have := D.sealAr.isGE_allL (-1) (by decide)
      exact inferInstanceAs (Subsingleton (D.sealAr.bank.allL.H (-1))))

lemma low_left (x) :
    D.low.left x = A.globalClass.symm (D.sealAr.diagram.fst 0 x) := rfl

lemma low_right (u : ∀ v, A.pt (tip p v)) (v) :
    D.low.right (A.endClasses u) v = QuotientAddGroup.mk' _ (u v) := by
  change D.q v ((pi.π _ v).H 0 (A.endClasses u)) = _
  rw [AGp.π_endClasses, q_endClass]

end Condition
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
