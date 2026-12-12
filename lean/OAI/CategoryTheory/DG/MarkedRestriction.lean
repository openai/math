import OAI.CategoryTheory.DG.ColumnModule
import OAI.CategoryTheory.DG.KernelEquivalence
import OAI.CategoryTheory.DG.MarkedBimodule.QuantumShift
import OAI.CategoryTheory.DG.SegalKernel.VertexAction
import OAI.CategoryTheory.DG.Transposition
import OAI.CategoryTheory.TensorReindexing

/-!
A shifted isomorphism between restricted modules compares the associated marked bimodules.
-/

/-! ## `DG.MarkedRestriction` comparison -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DG

open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open BimoduleGraph DGModule GrassmannH MarkedBimodule

variable {S : Type*}
  {A B C : DG.DGCat}

section
variable {P Q : DGModule A}

private lemma MarkedRestriction.ev_homotopical (i : A.Obj) : Homotopical (DGModule.ev i) :=
  fun _ _ _ h => h i

def MarkedRestriction.componentH (f : DerivedHom P Q) (i : A.Obj) :
    BigradedDG.Morita.CohomologyMap (P.C i) (Q.C i) :=
  DerivedHom.homology ((ev_homotopical i).map f)

lemma MarkedRestriction.componentH_grassmann (f : DerivedHom P Q) (i : A.Obj) (x) :
    map (componentH f i) x = DerivedHom.mapModuleH f x := rfl

lemma MarkedRestriction.componentH_col (f : DerivedHom P Q) (i : A.Obj) :
    DerivedHom.fiberH (derivedColumn f) (i := i) (j := ()) = componentH f i :=
  derivedColumn_atH f i (ev_homotopical i)

lemma MarkedRestriction.componentH_bij (f : DerivedHom P Q) [IsIso f] (i : A.Obj) :
    Function.Bijective (componentH f i) := by
  have h : IsIso (derivedColumn f) := derivedColumn.functor.map_isIso f
  rw [← componentH_col]
  exact DerivedHom.fiberH_bijective ..

end

section
variable (a : S → A.Obj)

def MarkedRestriction.markedModule (P : DGModule A) (x : ∀ s, GrassmannH (P.C (a s))) :
    MarkedBimodule ⟨A, a⟩ .unitCat :=
  ofBimodule a (fun _ => ()) (col P) x

lemma MarkedRestriction.markedModule_derivedIso {P Q : DGModule A}
    (x : ∀ s, GrassmannH (P.C (a s))) (y : ∀ s, GrassmannH (Q.C (a s)))
    (e : Ho.of P ≅ Ho.of Q)
    (h : ∀ s, DerivedHom.mapModuleH e.hom (x s) = y s) :
    markedModule a P x ≈ₛ markedModule a Q y := by
  refine ofBimodule_iso a _ (derivedColumn.functor.mapIso e) x y ?_
  change ∀ s, DerivedHom.mapGrassmannH (derivedColumn e.hom) _ = _
  intro s
  rw [DerivedHom.mapGrassmannH, componentH_col, componentH_grassmann, h]

abbrev MarkedRestriction.shiftClass (P : DGModule A) (n : ℤ) (i : A.Obj) (x : GrassmannH (P.C i)) :
    GrassmannH ((P.shiftQ n).C i) :=
  shift n x

lemma MarkedRestriction.markedModule_shiftQ (P : DGModule A) (x : ∀ s, GrassmannH (P.C (a s)))
    (n : ℤ) :
    markedModule a (P.shiftQ n) (fun s => shiftClass P n _ (x s)) =
      (markedModule a P x).shiftQ n :=
  rfl

variable (b : S → B.Obj)

abbrev MarkedRestriction.restrictClass (f : A ⟶ B) (P : DGModule B) {i k} (e : f.obj i = k)
    (x : GrassmannH (P.C k)) : GrassmannH ((DGModule.restrict f P).C i) :=
  show GrassmannH (P.C (f.obj i)) from e.symm ▸ x

lemma MarkedRestriction.markedModule_res (f : A ⟶ B) (h : ∀ s, f.obj (a s) = b s)
    (P : DGModule B) (x : ∀ s, GrassmannH (P.C (b s))) :
    markedModule a (DGModule.restrict f P) (fun s => MarkedRestriction.restrictClass f P (h s)
        (x s)) ≈ₛ
      (PointedDGCat.strict f h).markedGraph ◆ₛ markedModule b P x :=
  resL_eq (X := ⟨A, a⟩) (Y := ⟨B, b⟩) f h (markedModule b P x)

end

section

variable {f : A ⟶ B} {j : A ⟶ C} {n : ℤ}
  {P : DGModule B} {N : DGModule C}

abbrev MarkedRestriction.ShiftedIso (f : A ⟶ B) (j : A ⟶ C) (n : ℤ) (P : DGModule B)
    (N : DGModule C) :=
  Ho.of (DGModule.restrict f P) ≅ Ho.of ((DGModule.restrict j N).shiftQ n)

variable (β : MarkedRestriction.ShiftedIso f j n P N)

def MarkedRestriction.shiftedComponent (i) : ShiftedHomologyMap (P.C (f.obj i)) (N.C (j.obj i)) n :=
  ShiftedHomologyMap.unshiftTarget (componentH β.hom i)

lemma MarkedRestriction.shiftedComponent_shiftTarget (i)
    (x : GrassmannH ((DGModule.restrict f P).C i)) :
    DerivedHom.mapModuleH β.hom x =
      shiftClass (DGModule.restrict j N) n i ((shiftedComponent β i).grassmann x) := by
  symm
  exact shift_unshift n _

variable (i : A.Obj) {k : B.Obj} {l : C.Obj}

def MarkedRestriction.componentAt (p : f.obj i = k) (q : j.obj i = l) :
    ShiftedHomologyMap (P.C k) (N.C l) n :=
  p ▸ q ▸ shiftedComponent β i

lemma MarkedRestriction.componentAt_bij (p : f.obj i = k) (q : j.obj i = l) :
    Function.Bijective (componentAt β i p q) := by
  subst k l
  exact componentH_bij β.hom i

lemma MarkedRestriction.componentAt_shiftTarget (p : f.obj i = k) (q : j.obj i = l) (x) :
    DerivedHom.mapModuleH β.hom (MarkedRestriction.restrictClass f P p x) =
      shiftClass (DGModule.restrict j N) n i (MarkedRestriction.restrictClass j N q
          ((componentAt β i p q).grassmann x)) := by
  subst k l
  exact shiftedComponent_shiftTarget β i x

theorem MarkedRestriction.componentAt_markedIso
    (a : S → A.Obj) (b : S → B.Obj) (c : S → C.Obj)
    (p : ∀ s, f.obj (a s) = b s) (q : ∀ s, j.obj (a s) = c s)
    (x : ∀ s, GrassmannH (P.C (b s))) :
    (PointedDGCat.strict (X := ⟨A, a⟩) f p).markedGraph ◆ₛ markedModule b P x ≈ₛ
      ((PointedDGCat.strict j q).markedGraph ◆ₛ
        markedModule c N (fun s => (componentAt β (a s) (p s) (q s)).grassmann (x s))).shiftQ n := by
  refine (markedModule_res a b f p P x).symm.trans ?_
  refine DerivedIso.trans ?_ ((markedModule_res a c j q N _).shiftQ _)
  rw [←markedModule_shiftQ]
  exact markedModule_derivedIso a _ _ β (fun _ => componentAt_shiftTarget ..)

end

open Grassmann

section

abbrev MarkedRestriction.swapped (P : Kernel A B) : DGModule (DGCat.opp.obj B ⊗ A) :=
  DGModule.restrict (β_ _ _).hom P

abbrev MarkedRestriction.opModule (P : Kernel A B) :
    BigradedDG.Morita.LeftModule ((BigradedDG.Morita.IndexedCategory.ofCategory B).op ⊠
        BigradedDG.Morita.IndexedCategory.ofCategory A) :=
  col (swapped P)

variable (P : Kernel A B) {a a' : A.Obj} {b b' : B.Obj}

abbrev MarkedRestriction.opKernel :
    BigradedDG.Morita.Bimodule (BigradedDG.Morita.IndexedCategory.ofCategory B).op
      (BigradedDG.Morita.IndexedCategory.ofCategory A).op :=
  (opModule P).split ()

lemma MarkedRestriction.opModule_act (v : GrassmannHom (DGCat.opp.obj B) b b')
    (u : GrassmannHom A a a')
    (x : Grassmann (P.C (a, b))) :
    Grassmann.leftAct (opModule P) (j := ()) (tensorHom v u) x = Grassmann.act P
      (tensorHom u v) x :=
  (act_restrict (β_ (DGCat.opp.obj B) A).hom P (tensorHom v u) x).trans (by
    rw [via_braiding])

lemma MarkedRestriction.opModule_l (v : GrassmannHom (DGCat.opp.obj B) b b')
    (x : Grassmann (P.C (a, b))) :
    @Eq (Grassmann (P.C (a, b'))) (Grassmann.leftAct (j := a) (opKernel P) v x)
      (Grassmann.leftAct (j := a) P.bimodule.transpose v x) := by
  calc
    _ = (show Grassmann (P.C (a, b')) from Grassmann.leftAct (opModule P) (j := ()) (tensorHom v (Grassmann.ident A a)) x) :=
      split_l (j := a) (opModule P) () v x
    _ = Grassmann.act P (tensorHom (Grassmann.ident A a) v) x :=
      opModule_act P v (Grassmann.ident A a) x
    _ = Grassmann.act (P.row a) v x := (act_row ..).symm
    _ = Grassmann.rightAct (i := a) P.bimodule x (unop (A := B) v) :=
      (Kernel.rightAct_bimodule (i := a) P (unop (A := B) v) x).symm
    _ = _ := (bi_transform (P.bimodule.pairRight a b b') x v).symm

lemma MarkedRestriction.opModule_r (u : GrassmannHom A a a') (x : Grassmann (P.C (a, b))) :
    @Eq (Grassmann (P.C (a', b))) (Grassmann.rightAct (i := b) (opKernel P) x (op u))
      (Grassmann.rightAct (i := b) P.bimodule.transpose x (op u)) := by
  calc
    _ = (show Grassmann (P.C (a', b)) from Grassmann.leftAct (opModule P) (j := ())
          (tensorHom (Grassmann.ident (DGCat.opp.obj B) b) u) x) :=
      split_r (i := b) (opModule P) () x u
    _ = Grassmann.act P (tensorHom u (Grassmann.ident (DGCat.opp.obj B) b)) x :=
      opModule_act P _ u x
    _ = Grassmann.act (P.column b) u x := (act_column ..).symm
    _ = Grassmann.leftAct (j := b) P.bimodule u x := (Kernel.leftAct_bimodule (j := b) P u x).symm
    _ = _ := (bi_transform (P.bimodule.pairLeft a a' b) u x).symm

def MarkedRestriction.toOpBimodule : opKernel P ⟶ P.bimodule.transpose :=
  bimoduleHom _ _ (fun b a => 𝟙 (P.C (a, b)))
    (fun {b b' a} v x => by
      change Grassmann (P.C (a, b)) at x
      calc
        _ = (show Grassmann (P.C (a, b')) from Grassmann.leftAct (j := a) (opKernel P) v x) := Grassmann.map_id _
        _ = Grassmann.leftAct (j := a) P.bimodule.transpose v x := opModule_l (a := a) P v x
        _ = _ := congrArg (Grassmann.leftAct (j := a) P.bimodule.transpose v) (Grassmann.map_id x).symm)
    (fun {b a a'} x u => by
      change Grassmann (P.C (a, b)) at x
      calc
        _ = (show Grassmann (P.C (a', b)) from Grassmann.rightAct (i := b) (opKernel P) x u) := Grassmann.map_id _
        _ = Grassmann.rightAct (i := b) P.bimodule.transpose x u := opModule_r (b := b) P (unop (A := A) u) x
        _ = _ := congrArg (Grassmann.rightAct (i := b) P.bimodule.transpose · u) (Grassmann.map_id x).symm)

variable (r : S → A.Obj) (l : S → B.Obj)
  (x : ∀ s, GrassmannH (P.C (r s, l s)))

lemma MarkedRestriction.derivedIso :
    ofBimodule l r (opKernel P) x ≈ₛ ofBimodule l r P.bimodule.transpose x :=
  ofBimodule_idIso l r (toOpBimodule P) x x
    (fun b a => arrow_id_bij (P.C (a, b))) (fun s => GrassmannH.arrow_id (x s))

end

variable {X Y : PointedDGCat S}

def MarkedRestriction.markedKernel (X Y : PointedDGCat S) (P : Kernel X.cat Y.cat)
    (x : ∀ s, GrassmannH (P.C (X.mark s, Y.mark s))) : MarkedBimodule X Y :=
  ofBimodule X.mark Y.mark P.bimodule x

def PointedDGCat.swap (X Y : PointedDGCat S) : X.tensor Y ⟶ Y.tensor X :=
  PointedDGCat.strict (β_ X.cat Y.cat).hom (fun _ => rfl)

abbrev MarkedRestriction.markedTensorModule (X Y : PointedDGCat S) (P : Kernel X.cat Y.cat)
    (x : ∀ s, GrassmannH (P.C (X.mark s, Y.mark s))) : MarkedBimodule (X.tensor Y.op) .unitCat :=
  markedModule (A := X.cat ⊗ DGCat.opp.obj Y.cat) (fun s => (X.mark s, Y.mark s)) P x

abbrev MarkedRestriction.markedOpModule (X Y : PointedDGCat S) (P : Kernel X.cat Y.cat)
    (x : ∀ s, GrassmannH (P.C (X.mark s, Y.mark s))) : MarkedBimodule (Y.op.tensor X) .unitCat :=
  markedModule (A := DGCat.opp.obj Y.cat ⊗ X.cat) (fun s => (Y.mark s, X.mark s)) (swapped P) x

lemma MarkedRestriction.exchange (X Y : PointedDGCat S) (P : Kernel X.cat Y.cat)
    (x : ∀ s, GrassmannH (P.C (X.mark s, Y.mark s))) :
    markedOpModule X Y P x ≈ₛ (Y.op.swap X).markedGraph ◆ₛ markedTensorModule X Y P x :=
  markedModule_res
    (A := DGCat.opp.obj Y.cat ⊗ X.cat) (B := X.cat ⊗ DGCat.opp.obj Y.cat)
    (fun s => (Y.mark s, X.mark s)) (fun s => (X.mark s, Y.mark s))
    (β_ _ _).hom (fun _ => rfl) P x

lemma MarkedRestriction.split_opModule (X Y : PointedDGCat S) (P : Kernel X.cat Y.cat)
    (x : ∀ s, GrassmannH (P.C (X.mark s, Y.mark s))) :
    (markedOpModule X Y P x).split ≈ₛ (markedKernel X Y P x).opBimodule :=
  derivedIso P X.mark Y.mark x

lemma MarkedRestriction.markedKernel_markedModule (X Y : PointedDGCat S) (P : Kernel X.cat Y.cat)
    (x : ∀ s, GrassmannH (P.C (X.mark s, Y.mark s))) :
    ((Y.op.swap X).markedGraph ◆ₛ markedTensorModule X Y P x).split ≈ₛ
      (markedKernel X Y P x).opBimodule :=
  (exchange ..).split.symm.trans (split_opModule ..)

end DG
end

/-! Signature of linear transposition on the bare chamber kernels. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open DG.DGModule DG.MarkedBimodule DG.GrassmannH DG.MarkedRestriction

variable {S T : Type*}
  {W E X Y : DG.PointedDGCat S}
  {n : ℤ}

def DG.ShiftedBarComparison (cost : ℤ)
    (w : DG.MarkedBimodule W X.op) (y : DG.MarkedBimodule E Y)
    (p : DG.MarkedBimodule Y X) (r : DG.MarkedBimodule W E.op) : Prop :=
  r.shiftQ cost ≈ₛ w ◆ₛ p.opBimodule ◆ₛ y.opBimodule

variable {w w' : DG.MarkedBimodule W X.op} {y y' : DG.MarkedBimodule E Y}
  {p p' : DG.MarkedBimodule Y X} {r r' : DG.MarkedBimodule W E.op}

lemma DG.ShiftedBarComparison.derivedIso (h : DG.ShiftedBarComparison n w y p r) :
    r.shiftQ n ≈ₛ w ◆ₛ p.opBimodule ◆ₛ y.opBimodule :=
  h

lemma DG.ShiftedBarComparison.congr (h : DG.ShiftedBarComparison n w y p r)
    (west : w ≈ₛ w') (east : y ≈ₛ y') (hp : p ≈ₛ p')
    (hr : r ≈ₛ r') :
    DG.ShiftedBarComparison n w' y' p' r' :=
  (hr.symm.shiftQ _).trans <| h.derivedIso.trans <| west.comp <| hp.opBimodule.comp east.opBimodule

variable {D Z F : DG.PointedDGCat S}
  {L : DG.MarkedBimodule (W.tensor E) D} {z : DG.MarkedBimodule D Z}
  {f : DG.MarkedBimodule F (Y.tensor X.op)} {j : DG.MarkedBimodule F Z}

def DG.ShiftedBarComparison.FactoredComparison
    (w : DG.MarkedBimodule W X.op) (y : DG.MarkedBimodule E Y)
    (z : DG.MarkedBimodule D Z)
    (L : DG.MarkedBimodule (W.tensor E) D)
    (f : DG.MarkedBimodule F (Y.tensor X.op)) (j : DG.MarkedBimodule F Z) : Prop :=
  ∃ k : DG.MarkedBimodule (W.tensor E) F,
    k ◆ₛ f ≈ₛ (w ⊠ₛ y) ◆ₛ (X.op.swap Y).markedGraph ∧
    L ◆ₛ z ≈ₛ k ◆ₛ j

variable {L' : DG.MarkedBimodule (W.tensor E) D} {z' : DG.MarkedBimodule D Z}
  {f' : DG.MarkedBimodule F (Y.tensor X.op)} {j' : DG.MarkedBimodule F Z}

theorem DG.ShiftedBarComparison.FactoredComparison.shadow (h : FactoredComparison w y z L f j)
    {M : DG.MarkedBimodule D .unitCat} {N : DG.MarkedBimodule Z .unitCat}
      {P : DG.MarkedBimodule (Y.tensor X.op) .unitCat}
    (parcel : ((X.op.swap Y).markedGraph ◆ₛ P).split ≈ₛ p.opBimodule)
    (receive : z ◆ₛ N ≈ₛ M)
    (payload : f ◆ₛ P ≈ₛ (j ◆ₛ N).shiftQ n) :
    DG.ShiftedBarComparison n w y p (L ◆ₛ M).split := by
  obtain ⟨k, a, b⟩ := h
  have h₁ : L ◆ₛ M ≈ₛ k ◆ₛ j ◆ₛ N :=
    (receive.symm.comp_left L).trans <|
      (DG.MarkedBimodule.assoc ..).symm.trans <| (b.comp_right N).trans <| assoc ..
  have h₂ : k ◆ₛ f ◆ₛ P ≈ₛ (w ⊠ₛ y) ◆ₛ (X.op.swap Y).markedGraph ◆ₛ P :=
    (DG.MarkedBimodule.assoc ..).symm.trans <| (a.comp_right P).trans <| assoc ..
  have h₃ : (L ◆ₛ M).shiftQ n ≈ₛ (w ⊠ₛ y) ◆ₛ (X.op.swap Y).markedGraph ◆ₛ P :=
    (h₁.shiftQ _).trans <|
      (shiftQ_right ..).symm.trans <| (payload.symm.comp_left k).trans h₂
  exact (split_shiftQ ..).symm.trans <|
    h₃.split.trans <| (split_mix ..).trans <| (parcel.comp_right _).comp_left _

section

lemma DG.ShiftedBarComparison.transport_module {z : DG.MarkedBimodule D Z}
    (o : DG.ColumnModule.DerivedEquivalence z.bimodule) (c : z.PureMarks)
    (M : BigradedDG.Morita.LeftModule D.dg)
    (x : ∀ s, DG.GrassmannH ((o.model M).C (Z.mark s))) :
    z ◆ₛ markedModule Z.mark (o.model M) x ≈ₛ
      ofBimodule D.mark (fun _ => ()) M (fun s => map (o.evalAtObject M c s) (x s)) :=
  ofBimodule_iso D.mark (fun _ => ()) (o.counitApp M)
    (fun s => z.mark s ⋈ₕ (show (DG.BimoduleGraph.col (o.model M)).grassmannH (Z.mark s)
          () from x s))
    (fun s => map (o.evalAtObject M c s) (x s)) (fun s => (o.evalAtObject_grassmann M c s
          (x s)).symm)

def DG.ShiftedBarComparison.alpha {U V : DG.DGCat} {P : DG.DGModule V}
    {φ : U ⟶ V} {ι : U ⟶ Z.cat}
    (o : DG.ColumnModule.DerivedEquivalence z.bimodule) (c : z.PureMarks)
      (M : BigradedDG.Morita.LeftModule D.dg)
    (β : ShiftedIso φ ι n P (o.model M))
    (s : S) (i : U.Obj) {k : V.Obj}
    (p : φ.obj i = k) (q : ι.obj i = Z.mark s) :
    DG.ShiftedHomologyMap (P.C k) (M.c (D.mark s) ()) n :=
  (componentAt β i p q).post (o.evalAtObject M c s)

variable {U V : DG.DGCat} {P : DG.DGModule V} {φ : U ⟶ V} {ι : U ⟶ Z.cat}
    (o : DG.ColumnModule.DerivedEquivalence z.bimodule) (c : z.PureMarks)
      (M : BigradedDG.Morita.LeftModule D.dg)
    (β : ShiftedIso φ ι n P (o.model M))
    (s : S) (i : U.Obj) {k : V.Obj}
    (p : φ.obj i = k) (q : ι.obj i = Z.mark s)

lemma DG.ShiftedBarComparison.alpha_grassmann (x) :
    (alpha o c M β s i p q).grassmann x =
      map (o.evalAtObject M c s) ((componentAt β i p q).grassmann x) :=
  (componentAt β i p q).grassmann_post ..

lemma DG.ShiftedBarComparison.alpha_bij (h : z.UniversalLeft) :
    Function.Bijective (alpha o c M β s i p q) :=
  (o.evalAtObject_bij M c h s).comp (componentAt_bij β i p q)

end

section

variable {P : DG.Kernel Y.cat X.cat} {φ : F.cat ⟶ Y.cat ⊗ DG.DGCat.opp.obj X.cat}
  {ι : F.cat ⟶ Z.cat}
  (o : DG.ColumnModule.DerivedEquivalence z.bimodule) (c : z.PureMarks)
    (M : BigradedDG.Morita.LeftModule D.dg)
  (β : ShiftedIso φ ι n P (o.model M))
  (lp : ∀ s, φ.obj (F.mark s) = (Y.mark s, X.mark s))
  (jq : ∀ s, ι.obj (F.mark s) = Z.mark s)

abbrev DG.ShiftedBarComparison.markModule (D : DG.PointedDGCat S)
    (M : BigradedDG.Morita.LeftModule D.dg) (u : ∀ s, M.grassmannH (D.mark s) ()) :
    DG.MarkedBimodule D .unitCat :=
  ofBimodule D.mark (fun _ => ()) M u

theorem DG.ShiftedBarComparison.FactoredComparison.toComparison
    (h : FactoredComparison w y z L
      (DG.PointedDGCat.strict (X := F) (Y := Y.tensor X.op) φ lp).markedGraph
      (DG.PointedDGCat.strict ι jq).markedGraph)
    (v : ∀ s, DG.GrassmannH (P.C (Y.mark s, X.mark s))) :
    DG.ShiftedBarComparison n w y (markedKernel Y X P v)
      (L ◆ₛ markModule D M
        (fun s => (alpha o c M β s _ (lp s) (jq s)).grassmann (v s))).split := by
  simp only [alpha_grassmann]
  exact h.shadow (markedKernel_markedModule Y X P v)
    (transport_module o c M (fun s => (componentAt β (F.mark s) (lp s) (jq s)).grassmann (v s)))
    (componentAt_markedIso β F.mark (fun s => (Y.mark s, X.mark s)) Z.mark lp jq v)

end

section

variable {I J K : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {C : BigradedDG.Morita.IndexedCategory K}
    {pair : I × J → K} (a : BigradedDG.Morita.QuasiFunctor (A ⊠ B) C pair)

def BigradedDG.Morita.QuasiFunctor.intoGrassmannPullback (M : BigradedDG.Morita.LeftModule C) {i j}
    (x : M.grassmannH (pair (i, j)) ()) : (a.pullbackBimodule M).grassmannH i j :=
  map (a.intoPullback M) x

def BigradedDG.Morita.QuasiFunctor.evalGrassmannPullback (M : BigradedDG.Morita.LeftModule C) {i j}
    (x : (a.pullbackBimodule M).grassmannH i j) : M.grassmannH (pair (i, j)) () :=
  map (a.evalPullback M) x

lemma BigradedDG.Morita.QuasiFunctor.evalGrassmannPullback_intoGrassmannPullback
    (M : BigradedDG.Morita.LeftModule C) {i j}
    (x : M.grassmannH (pair (i, j)) ()) :
    a.evalGrassmannPullback M (a.intoGrassmannPullback M x) = x := by
  apply DG.Grassmann.ext
  intro s
  rw [BigradedDG.Morita.QuasiFunctor.evalGrassmannPullback,
      BigradedDG.Morita.QuasiFunctor.intoGrassmannPullback, coeff_map, coeff_map,
      BigradedDG.Morita.QuasiFunctor.evalPullback_intoPullback]

lemma DG.ShiftedBarComparison.unroll_mark (M : BigradedDG.Morita.LeftModule C) {i j}
    (x : M.grassmannH (pair (i, j)) ()) :
    DG.GrassmannH.split (a.grassmannMark (i, j) ⋈ₕ x) = a.intoGrassmannPullback M x := by
  rw [BigradedDG.Morita.QuasiFunctor.grassmannMark_barPairing]
  rfl

variable (M : BigradedDG.Morita.LeftModule C) (i : S → I) (j : S → J)
  (u : ∀ s, M.grassmannH (pair (i s, j s)) ())

abbrev DG.ShiftedBarComparison.pairBimodule :
    DG.MarkedBimodule ⟨A.toCategory, i⟩ (DG.PointedDGCat.op ⟨B.toCategory, j⟩) :=
  ofBimodule i j (a.pullbackBimodule M) (fun s => a.intoGrassmannPullback M (u s))

lemma DG.ShiftedBarComparison.pairBimodule_eq :
    (DG.MarkedBimodule.split (X := ⟨A.toCategory, i⟩) (Y := ⟨B.toCategory, j⟩)
      (a.markedBimodule (fun s => (i s, j s)) ◆ₛ
        markModule ⟨C.toCategory, fun s => pair (i s, j s)⟩ M u))
      = pairBimodule a M i j u := by
  have h : (fun s => a.intoGrassmannPullback M (u s)) =
      (fun s => show (a.pullbackBimodule M).grassmannH (i s) (j s) from DG.GrassmannH.split (a.grassmannMark (i s, j s) ⋈ₕ u s)) :=
    funext fun s => (unroll_mark a M (u s)).symm
  rw [pairBimodule, h]
  have step := ofBimodule_comp (fun s => (i s, j s)) (fun s => pair (i s, j s)) (fun _ => ())
    a.bimodule M (fun s => a.grassmannMark (i s, j s)) u
  exact (congrArg (DG.MarkedBimodule.split (X := ⟨A.toCategory, i⟩) (Y := ⟨B.toCategory, j⟩))
      step).trans
    (ofBimodule_split i j (a.bimodule ⊚ M) (fun s => a.grassmannMark (i s, j s) ⋈ₕ u s))

end

lemma DG.ShiftedBarComparison.of_split
    {N P : DG.PointedDGCat S}
    (π : F ⟶ N.tensor P) (τ : N ⟶ X.op) (σ : P ⟶ Y)
    (g : IsEquivalence π.markedGraph)
    (f : F ⟶ Y.tensor X.op)
    (k : DG.MarkedBimodule W N) (l : DG.MarkedBimodule E P)
    (left : k ◆ₛ τ.markedGraph ≈ₛ w) (right : l ◆ₛ σ.markedGraph ≈ₛ y)
    (factor : f.map = π.map ≫ (τ.tensor σ).map ≫ (X.op.swap Y).map)
    (pull : L ◆ₛ z ≈ₛ (k ⊠ₛ l) ◆ₛ g.inv ◆ₛ j) :
    FactoredComparison w y z L f.markedGraph j := by
  refine ⟨(k ⊠ₛ l) ◆ₛ g.inv, ?_, pull.trans (DG.MarkedBimodule.assoc ..).symm⟩
  let swap := X.op.swap Y
  have e : f = π ≫ τ.tensor σ ≫ swap := DG.PointedDGCat.Hom.ext factor
  have h :
      f.markedGraph ≈ₛ π.markedGraph ◆ₛ (τ.markedGraph ⊠ₛ σ.markedGraph) ◆ₛ swap.markedGraph := by
    rw [e]
    exact (DG.PointedDGCat.markedGraph_comp ..).trans <|
      DerivedIso.comp_left ((DG.PointedDGCat.markedGraph_comp ..).trans
        ((DG.PointedDGCat.markedGraph_tensor ..).comp_right _)) _
  have pre : ((k ⊠ₛ l) ◆ₛ g.inv) ◆ₛ π.markedGraph ≈ₛ k ⊠ₛ l :=
    (DG.MarkedBimodule.assoc ..).trans <| (g.inv_hom.comp_left _).trans <| comp_id _
  exact (h.comp_left _).trans <| (pre.prefix _).trans <| (shuffle_to left right).prefix _

section
variable {B N A : DG.PointedDGCat S}
    {v : DG.MarkedBimodule B A} {u : DG.MarkedBimodule N A.op}
    {PL : DG.MarkedBimodule A X} {PR : DG.MarkedBimodule Y A}
    {rl : DG.MarkedBimodule W B.op} {rr : DG.MarkedBimodule N E.op}

theorem DG.ShiftedBarComparison.recover_comp (left : DG.ShiftedBarComparison n w v PL rl)
    (right : DG.ShiftedBarComparison n u y PR rr)
    (whole : DG.ShiftedBarComparison n w y (PR ◆ₛ PL) r)
    (b : DG.MarkedBimodule B.op N)
    (zig : v.opBimodule ◆ₛ b ◆ₛ u ≈ₛ DG.MarkedBimodule.id _) :
    (rl ◆ₛ b ◆ₛ rr).shiftQ n ≈ₛ r := by
  have stitch : v.opBimodule ◆ₛ b ◆ₛ rr.shiftQ n ≈ₛ PR.opBimodule ◆ₛ y.opBimodule := by
    let s := PR.opBimodule ◆ₛ y.opBimodule
    have bs : b ◆ₛ rr.shiftQ n ≈ₛ (b ◆ₛ u) ◆ₛ s :=
      (right.derivedIso.comp_left b).trans (DG.MarkedBimodule.assoc ..).symm
    exact (bs.comp_left v.opBimodule).trans <| (zig.prefix s).trans <| id_comp s
  have paste :
      rl.shiftQ n ◆ₛ b ◆ₛ rr.shiftQ n ≈ₛ w ◆ₛ PL.opBimodule ◆ₛ PR.opBimodule ◆ₛ y.opBimodule :=
    (left.derivedIso.extend _).trans <| DerivedIso.comp_left
      ((DG.MarkedBimodule.assoc ..).trans <| stitch.comp_left PL.opBimodule) w
  have pasted := paste.trans (((opBimodule_comp PR PL).symm.prefix y.opBimodule).comp_left w)
  exact of_shiftQ (n := n) <|
    ((shiftQ_left n rl _).symm.shiftQ n).trans <|
      (shiftQ_right ..).symm.trans <|
      ((shiftQ_right ..).symm.comp_left _).trans <|
      pasted.trans whole.derivedIso.symm

lemma DG.ShiftedBarComparison.cancel_op_equiv (m : PureEquiv B A)
    (F : DG.MarkedBimodule N B.op) (b : DG.MarkedBimodule B.op N)
    (cup : b ◆ₛ F ≈ₛ DG.MarkedBimodule.id _) :
    m.hom.opBimodule ◆ₛ b ◆ₛ F ◆ₛ m.inv.opBimodule ≈ₛ DG.MarkedBimodule.id _ :=
  ((cup.prefix _).trans (id_comp _)).comp_left m.hom.opBimodule |>.trans <|
    (opBimodule_comp ..).symm.trans <| m.inv_hom.opBimodule.trans <| opBimodule_id _

end

section

variable {B A : DG.PointedDGCat T}
    (a b : S → T)
    (m : PureEquiv B A) (F : DG.MarkedBimodule W (B.reindex a).op)

theorem DG.ShiftedBarComparison.recover_cap (x : ∀ s, B.grassmann (a s) (b s))
    (y : ∀ s, A.grassmann (a s) (b s))
    (g : ∀ s, m.hom.Intertwines (x s) (y s))
    (r : DG.MarkedBimodule W (B.reindex b).op)
    (unit : DG.ShiftedBarComparison n (F ◆ₛ (m.reindex a).inv.opBimodule) (m.reindex b).hom
      (changeMarks A a b y) r) :
    (F ◆ₛ (changeMarks B a b x).opBimodule).shiftQ (-n) ≈ₛ r := by
  have slide : (changeMarks A a b y).opBimodule ◆ₛ (m.reindex b).hom.opBimodule ≈ₛ
      (m.reindex a).hom.opBimodule ◆ₛ (changeMarks B a b x).opBimodule :=
    (opBimodule_comp ..).symm.trans <|
      (changeMarks_slide a b x y g).symm.opBimodule.trans <| opBimodule_comp ..
  have cup : (m.reindex a).inv.opBimodule ◆ₛ (m.reindex a).hom.opBimodule ≈ₛ DG.MarkedBimodule.id _ :=
    (opBimodule_comp ..).symm.trans <| (m.reindex a).hom_inv.opBimodule.trans <| opBimodule_id _

  have combine : r.shiftQ n ≈ₛ F ◆ₛ (changeMarks B a b x).opBimodule :=
    unit.derivedIso.trans <| (DG.MarkedBimodule.assoc ..).trans <|
      DerivedIso.comp_left ((slide.comp_left _).trans <|
        (cup.prefix _).trans <| id_comp _) F
  exact (combine.symm.shiftQ _).trans (shiftQ_neg_cancel' ..)

end

variable {I J : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {f : I → J}

abbrev DG.ShiftedBarComparison.diagonal (b c : S → J)
    (x : ∀ s, B.grassmannHom (b s) (c s)) :
    DG.MarkedBimodule ⟨B.toCategory, c⟩ ⟨B.toCategory, b⟩ :=
  ofBimodule c b B.diagonal x

private lemma DG.ShiftedBarComparison.columns (F : BigradedDG.Morita.QuasiFunctor A B f) (a : S → I)
    (b : S → J)
    (x : ∀ s, B.grassmannHom (b s) (f (a s))) :
    F.markedBimodule a ◆ₛ diagonal b (f ∘ a) x ≈ₛ
      ofBimodule a b F.bimodule (fun s => map (F.column _ _) (x s)) :=
  ofBimodule_iso a b (DG.MoritaObj.Coherence.r F.bimodule)
    (fun s => F.grassmannMark (a s) ⋈ₕ (show B.diagonal.grassmannH (f (a s)) (b s) from x s))
    (fun s => map (F.column _ _) (x s))
    (fun s => (DG.DerivedHom.mapGrassmannH_r (F.grassmannMark (a s)) (x s)).trans
        (F.grassmannMark_column (x s)))

lemma DG.ShiftedBarComparison.op_columns (F : BigradedDG.Morita.QuasiFunctor A B.op f) (a : S → I)
    (b : S → J)
    (x : ∀ s, B.grassmannHom (f (a s)) (b s)) :
    F.markedBimodule a ◆ₛ (diagonal (f ∘ a) b x).opBimodule ≈ₛ
      ofBimodule a b F.bimodule (fun s => map (F.column _ _) (opHom (x s))) :=
  columns F a b (fun s => opHom (x s))

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open DGModule hiding assoc

namespace MarkedRestriction

variable {A B C A' B' C' : DG.DGCat}

section

variable {f : A ⟶ B} {p : A.Obj} {q : B.Obj}
  {M M' : DGModule A} {N N' : DGModule B}

def mapOver (d : DerivedHom M (restrict f N)) (e : f.obj p = q)
    (x : GrassmannH (M.C p)) : GrassmannH (N.C q) :=
  e ▸ DerivedHom.mapModuleHOver d x

theorem mapOver_pre (i : DerivedHom M M') (d : DerivedHom M' (restrict f N))
    (e : f.obj p = q) (x : GrassmannH (M.C p)) :
    mapOver (i ≫ d) e x = mapOver d e (DerivedHom.mapModuleH i x) := by
  subst q
  exact DerivedHom.mapModuleH_comp i d x

lemma mapOver_post (d : DerivedHom M (restrict f N)) (i : DerivedHom N N')
    (e : f.obj p = q) (x : GrassmannH (M.C p)) :
    mapOver (d ≫ derivedRestrict f i) e x = DerivedHom.mapModuleH i (mapOver d e x) := by
  subst q
  exact (DerivedHom.mapModuleH_comp d _ x).trans (DerivedHom.mapModuleH_pull f i _)

private theorem derivedCast_componentH {g : A ⟶ B} (w : f = g)
    (e : f.obj p = q) (e' : g.obj p = q) (x : GrassmannH (N.C q)) :
    DerivedHom.mapModuleH (derivedCast w N) (restrictClass f N e x) = restrictClass g N e' x := by
  subst g
  rw [derivedCast_rfl, DerivedHom.mapModuleH_id]

lemma mapModuleH_componentH (d : DerivedHom N N') (e : f.obj p = q) (x : GrassmannH (N.C q)) :
    DerivedHom.mapModuleH (derivedRestrict f d) (restrictClass f N e x) = restrictClass f N' e
      (DerivedHom.mapModuleH d x) := by
  subst q
  exact DerivedHom.mapModuleH_pull f d x

theorem componentH_inj (f : A ⟶ B) (N : DGModule B) (e : f.obj p = q) :
    Function.Injective (restrictClass f N e) := by
  subst q
  intro _ _ h
  exact h

lemma componentH_mapOver (d : DerivedHom M (restrict f N)) (e : f.obj p = q)
    (x : GrassmannH (M.C p)) :
    restrictClass f N e (mapOver d e x) = DerivedHom.mapModuleH d x := by
  subst q
  rfl

lemma componentH_comp {B₀ : DG.DGCat} {i : B₀.Obj}
    {s : B₀ ⟶ A} (a : s.obj i = p) (e : f.obj p = q) (x : GrassmannH (N.C q)) :
    restrictClass s (restrict f N) a (restrictClass f N e x) =
      restrictClass (s ≫ f) N ((congrArg f.obj a).trans e) x := by
  subst p q
  rfl

/-- Reading a commutative square. -/
theorem mapOver_square {A₀ A₁ : DG.DGCat} {s : A₀ ⟶ A} {t : A₁ ⟶ B} {u : A₀ ⟶ A₁}
    (w : CommSq s u f t) (d : DerivedHom M (restrict f N))
    {i : A₀.Obj} {j : A₁.Obj}
    (h : u.obj i = j)
    (a : s.obj i = p) (b : t.obj j = q)
    (e : f.obj p = q)
    (x : GrassmannH (M.C p)) :
    mapOver (square w d) h (restrictClass s M a x) =
      restrictClass t N b (mapOver d e x) := by
  apply componentH_inj u (restrict t N) h
  rw [componentH_mapOver, componentH_comp, square, DerivedHom.mapModuleH_comp,
      mapModuleH_componentH, ← componentH_mapOver d e, componentH_comp]
  exact derivedCast_componentH w.w ..

private theorem shiftQ_toOpBimodule (i : M ⟶ M') (n : ℤ) (x : GrassmannH (M.C p)) :
    DerivedHom.mapModuleH (derivedShiftQ n (ho i)) (shiftClass M n p x) =
      shiftClass M' n p (DerivedHom.mapModuleH (ho i) x) := by
  rw [derivedShiftQ_ho, DerivedHom.mapModuleH_ho, DerivedHom.mapModuleH_ho]
  exact Grassmann.ext fun _ => rfl

theorem mapModuleH_shiftClass (i : DerivedHom M M') (n : ℤ) (x : GrassmannH (M.C p)) :
    DerivedHom.mapModuleH (derivedShiftQ n i) (shiftClass M n p x) =
      shiftClass M' n p (DerivedHom.mapModuleH i x) := by
  induction i using DerivedHom.induct with
  | arr j => exact shiftQ_toOpBimodule j n x
  | rev hj =>
    let e := hj.isoHo
    have fw : ∀ u,
        DerivedHom.mapModuleH (derivedShiftQ n e.hom) (shiftClass _ n p u) =
          shiftClass _ n p (DerivedHom.mapModuleH e.hom u) := fun _ => shiftQ_toOpBimodule _ _ _
    set y := DerivedHom.mapModuleH e.inv x
    have h : shiftClass _ n p x =
        DerivedHom.mapModuleH (derivedShiftQ n e.hom) (shiftClass _ n p y) := by
      rw [fw, show DerivedHom.mapModuleH e.hom y = x from DerivedHom.mapModuleH_inv_hom_eq _ _]
    rw [h, ← DerivedHom.mapModuleH_comp, ← HoAction.comp, Iso.hom_inv_id, HoAction.id,
        DerivedHom.mapModuleH_id]
  | comp i j hi hj =>
    rw [HoAction.comp, DerivedHom.mapModuleH_comp, DerivedHom.mapModuleH_comp, hi, hj]

theorem mapOver_shiftQ (d : DerivedHom M (restrict f N))
    (e : f.obj p = q) {n n' : ℤ} (g : n = n') (x : GrassmannH (M.C p)) :
    mapOver (shiftQDerivedOver g d) e (shiftClass M n p x) =
      shiftClass N n' q (mapOver d e x) := by
  subst n' q
  exact mapModuleH_shiftClass d n x

end

variable {f : A ⟶ B} {j : A ⟶ C} {n : ℤ}
    {f' : A' ⟶ B'} {j' : A' ⟶ C'} {n' : ℤ}
    {M : DGModule B} {N : DGModule C}
    {M' : DGModule B'} {N' : DGModule C'}

    (β : ShiftedIso f j n M N)

theorem componentAt_square
    (β' : ShiftedIso f' j' n' M' N')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    (g : n = n') (w : CommSq f a b f') (w' : CommSq j a c j')
    (s : DerivedHom M (restrict b M')) (t : DerivedHom N (restrict c N'))
    (h : β.hom ≫ shiftQDerivedOver g (square w' t) =
      square w s ≫ derivedRestrict a β'.hom)
    {i : A.Obj} {k : B.Obj} {l : C.Obj}
    {i' : A'.Obj} {k' : B'.Obj} {l' : C'.Obj}
    (r : a.obj i = i') (u : b.obj k = k') (v : c.obj l = l')
    (p : f.obj i = k) (q : j.obj i = l)
    (p' : f'.obj i' = k') (q' : j'.obj i' = l')
    (x : GrassmannH (M.C k)) :
    mapOver t v ((MarkedRestriction.componentAt β i p q).grassmann x) =
      (MarkedRestriction.componentAt β' i' p' q').grassmann (mapOver s u x) := by
  have hv := mapOver_pre β.hom (shiftQDerivedOver g (square w' t)) r (restrictClass f M p x)
  rw [componentAt_shiftTarget β i p q, mapOver_shiftQ, mapOver_square w' t r q q' v] at hv
  rw [h, mapOver_post, mapOver_square w s r p p' u, componentAt_shiftTarget β' i' p' q'] at hv
  exact componentH_inj _ N' q' ((GrassmannH.shift_bijective n').injective hv.symm)

theorem componentAt_vertical {M' : DGModule B} {N' : DGModule C}
    (β' : ShiftedIso f j n M' N')
    (s : DerivedHom M M') (t : DerivedHom N N')
    (h : derivedRestrict f s ≫ β'.hom = β.hom ≫ derivedShiftQ n (derivedRestrict j t))
    {i : A.Obj} {k : B.Obj} {l : C.Obj}
    (p : f.obj i = k) (q : j.obj i = l)
    (x : GrassmannH (M.C k)) :
    DerivedHom.mapModuleH t ((MarkedRestriction.componentAt β i p q).grassmann x) =
      (MarkedRestriction.componentAt β' i p q).grassmann (DerivedHom.mapModuleH s x) := by
  have hv :=
    DerivedHom.mapModuleH_comp β.hom (derivedShiftQ n (derivedRestrict j t)) (restrictClass f M p x)
  rw [componentAt_shiftTarget β i p q, mapModuleH_shiftClass, mapModuleH_componentH, ← h,
      DerivedHom.mapModuleH_comp,
    mapModuleH_componentH, componentAt_shiftTarget β' i p q] at hv
  exact componentH_inj _ N' q ((GrassmannH.shift_bijective n).injective hv.symm)

end MarkedRestriction

end

end OAI.CategoryTheory.DG
