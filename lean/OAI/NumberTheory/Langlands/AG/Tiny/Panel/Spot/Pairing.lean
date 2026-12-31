module

public import OAI.NumberTheory.Langlands.AG.Tiny.Panel.Spot
import OAI.NumberTheory.Langlands.AG.FpqcDesc

/-! # Pair of divided residues -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny


open QIdeal hiding pull pull_comp
variable {j : QIdeal X} {h : Y ⟶ X} {w : W ⟶ Y} {H : W ⟶ Z} {D : Stamp Y}

namespace Panel

variable {L : ι → Line Z} {s : ∀ i, (L i).sheaf.Sec}
variable (P : Panel z L s) (E : Edge I z L s) (i : ι) {S T : Space k}

namespace Spot

section Align

variable (r : (P.goal i D w H).sheaf.Sec)

def align (A : T ⟶ W) {l : T ⟶ Z} {a : T ⟶ Y} (hl : A ≫ H = l) (ha : A ≫ w = a) :
    (((L i).pull l).mul (D.L.pull a)).sheaf.Sec :=
  (r.pull A).map (tensorHom (pullEq hl (L i).sheaf).hom (pullEq ha D.L.sheaf).hom)

lemma align_pull (A : T ⟶ W) {l : T ⟶ Z} {a : T ⟶ Y} (hl : A ≫ H = l) (ha : A ≫ w = a)
    (f : S ⟶ T) :
    (align P i r A hl ha).pull f = align P i r (f ≫ A)
      (l := f ≫ l) (a := f ≫ a) (congrArg (f ≫ ·) hl) (congrArg (f ≫ ·) ha) := by
  subst l; subst a; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma align_undo (A : T ⟶ W) {l : T ⟶ Z} {a : T ⟶ Y} (hl : A ≫ H = l) (ha : A ≫ w = a) :
    (align P i r A hl ha).map
      (tensorHom (pullEq hl.symm (L i).sheaf).hom (pullEq ha.symm D.L.sheaf).hom) = r.pull A := by
  subst l; subst a
  simp [align]

private lemma chain {B C D F B' C' D' F' : QC T}
    (m : B ⟶ C) (n : C ⟶ D) (r : D ⟶ F) (m' : B' ⟶ C') (n' : C' ⟶ D') (r' : D' ⟶ F')
    (v : (B.tensor B').Sec) :
    v.map (tensorHom (m ≫ n ≫ r) (m' ≫ n' ≫ r')) =
      ((v.map (tensorHom m m')).map (tensorHom n n')).map (tensorHom r r') := by
  rw [tensorHom_comp, tensorHom_comp, Sec.map_comp, Sec.map_comp]

lemma align_target (Q : Pair E h D w H)
    (eq : (align P i r Q.A Q.AH Q.Aw).map
        (tensorHom ((pull Q.u').map (E.e i).hom) ((pull Q.i).map Q.α.hom)) =
        align P i r Q.B Q.BH Q.Bw) :
    (r.pull Q.A).map (Q.iso i).hom = r.pull Q.B := by
  change (r.pull Q.A).map (tensorHom
    ((pullEq Q.AH (L i).sheaf).hom ≫ (pull Q.u').map (E.e i).hom ≫
      (pullEq Q.BH.symm (L i).sheaf).hom)
    ((pullEq Q.Aw D.L.sheaf).hom ≫ (pull Q.i).map Q.α.hom ≫
      (pullEq Q.Bw.symm D.L.sheaf).hom)) = _
  refine (chain _ _ _ _ _ _ _).trans ?_
  exact (congrArg (Sec.map (tensorHom (pullEq Q.BH.symm (L i).sheaf).hom
    (pullEq Q.Bw.symm D.L.sheaf).hom)) eq).trans (align_undo P i r _ _ _)

end Align

variable {P i E} {R : P.Spot i h D} {sq : H ≫ z = w ≫ h} {r : (P.goal i D w H).sheaf.Sec}

set_option backward.isDefEq.respectTransparency.types false in
lemma Fits.align_eq (fit : R.Fits sq r) (A : T ⟶ W) {l : T ⟶ Z} {a : T ⟶ Y}
    (hl : A ≫ H = l) (ha : A ≫ w = a)
    {x : T ⟶ P.U} (h₁ : l ≫ z = x ≫ P.a) (h₂ : x ≫ P.a = a ≫ h) :
    align P i r A hl ha = (P.vec i h₁).tensor (R.atLift h₂) := by
  subst l; subst a
  simp [align]
  exact fit _ _ h₂


private lemma Fits.localPair (fit : R.Fits sq r) (Q : Pair E h D w H) (c : P.Compares E i j)
    (g : S ⟶ Q.S) (x y : S ⟶ P.U)
    (hx : (g ≫ Q.u) ≫ E.f = x ≫ P.a)
    (hy : (g ≫ Q.u) ≫ E.g = y ≫ P.a)
    (hd : Firm (D.pull (g ≫ Q.b)))
    (le : j.pull ((g ≫ Q.u) ≫ E.f) ≤ D.ideal.pull (g ≫ Q.b))
    (a : T ⟶ S) (d : T ⟶ Q.S) (eq : d = a ≫ g)
    (l : T ⟶ E.V) (comm : l ≫ E.v = d ≫ Q.u)
    (A B : T ⟶ W)
    (ah : A ≫ H = l ≫ E.F) (bh : B ≫ H = l ≫ E.G)
    (aw : A ≫ w = d ≫ Q.a) (bw : B ≫ w = d ≫ Q.b) :
    (align P i r A ah aw).map
        (tensorHom ((pull l).map (E.e i).hom) ((pull d).map Q.α.hom)) =
        align P i r B bh bw := by
  subst d
  have ax : x ≫ P.a = (g ≫ Q.a) ≫ h := hx.symm.trans (congrArg (g ≫ ·) Q.ah.symm)
  have by' : y ≫ P.a = (g ≫ Q.b) ≫ h := hy.symm.trans (congrArg (g ≫ ·) Q.bh.symm)
  change l ≫ E.v = a ≫ g ≫ Q.u at comm
  have fx := P.hitF E comm hx
  have fy := P.hitG E comm hy
  rw [fit.align_eq _ ah aw fx (congrArg (a ≫ ·) ax),
      fit.align_eq _ bh bw fy (congrArg (a ≫ ·) by')]
  have fac :
      (pull g).map Q.α.hom ≫ (pull (g ≫ Q.b)).map D.e = (pull (g ≫ Q.a)).map D.e :=
    congrArg (pull g).map Q.fac
  have ev :
      ((R.atLift ax).map ((pull g).map Q.α.hom)).map ((pull (g ≫ Q.b)).map D.e) =
        (P.t i).pull x := by
    erw [← Sec.map_comp, fac]
    exact R.at_eq ax
  exact c (g ≫ Q.u) x y hx hy hd le _ _ ev (R.at_eq by') a l comm

lemma Fits.pair [ChartedAPI k] (fit : R.Fits sq r) (b : Charted X)
    (Q : Pair E h D w H) (c : P.Compares E i j)
    (hd : Firm (D.pull Q.b)) (le : j.pull (Q.u ≫ E.f) ≤ D.ideal.pull Q.b) :
    (r.pull Q.A).map (Q.iso i).hom = r.pull Q.B := by
  let f := pb.snd P.a (Q.u ≫ E.f)
  let g := pb.snd P.a (f ≫ Q.u ≫ E.g)
  let o := g ≫ f
  have hf := P.cov.pb b Q.charted (Q.u ≫ E.f)
  have ho := (P.cov.pb b hf.charted (f ≫ Q.u ≫ E.g)).comp hf
  refine align_target P E i r Q ?_
  refine (ho.fpqc.base (pb.isPullback o Q.i)).joint.sec_ext fun _ => ?_
  let n := pb.snd o Q.i
  erw [Sec.pull_map, align_pull, align_pull]
  exact fit.localPair Q c o (g ≫ pb.fst ..) (pb.fst P.a (f ≫ Q.u ≫ E.g))
    (congrArg (g ≫ ·) (pb.condition P.a (Q.u ≫ E.f)).symm) (pb.condition ..).symm
    (hd.etale ho.etale ho.charted) (pull_mono o le)
    _ _ (pb.condition o Q.i).symm
    (n ≫ Q.u') (congrArg (n ≫ ·) Q.sq) (n ≫ Q.A) (n ≫ Q.B)
    (congrArg (n ≫ ·) Q.AH) (congrArg (n ≫ ·) Q.BH)
    (congrArg (n ≫ ·) Q.Aw) (congrArg (n ≫ ·) Q.Bw)

end Spot
end Panel
end Tiny
end OAI.NumberTheory.Langlands.AG
