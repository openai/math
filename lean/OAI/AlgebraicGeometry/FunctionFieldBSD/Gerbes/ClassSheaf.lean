module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Classes
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafTensor
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafUnit

/-!
# Realizing neutral twisted classes by vector bundles

Take an arbitrary representative to define the associated sheaf. Upon
neutrality this has predictable behavior up to isomorphism (no coherence
required here). We do not need a converse assigning a TC class to a vector
bundle.
-/

public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.TC

variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : X.TC}

@[expose] def sheaf (A : X.TC) : X.Mod := A.rep.tb.sheaf

lemma Charge.rep {g : X.Gerb} (ha : A.Charge g) : A.rep.tb.Charge g := by
  rw [← charge_cls, cls_rep]
  exact ha

lemma Neutral.rep (ha : A.Neutral) : A.rep.tb.Neutral := Charge.rep ha

lemma Neutral.rank (ha : A.Neutral) : A.sheaf.VBOfRank A.rank := by
  have h := ha.rep.rank
  rw [← rank_cls A.rep.tb, cls_rep] at h
  exact h

lemma Neutral.vb (ha : A.Neutral) : A.sheaf.VB := ha.rank.vb

def Neutral.as (ha : A.Neutral) {E : X.TB ι} (h : E.cls = A) :
    A.sheaf.Equiv E.sheaf :=
  (TB.isomorphic_of_cls_eq ((cls_rep A).trans h.symm)).equivSheaf ha.rep

lemma neutral_of_cls {E : X.TB ι} (h : E.cls = A) (ha : A.Neutral) : E.Neutral :=
  show E.cls.Neutral from h.symm ▸ ha

def sheafCls {E : X.TB ι} (h : E.Neutral) : E.cls.sheaf.Equiv E.sheaf :=
  Neutral.as (A := E.cls) h rfl

lemma Neutral.eq_of_equiv [Nonempty X] (ha : A.Neutral) (hb : B.Neutral)
    (e : A.sheaf.Equiv B.sheaf) : A = B := by
  rw [← cls_rep A, ← cls_rep B]
  exact ((ha.rep.isomorphic_iff hb.rep).mpr ⟨e⟩).cls_eq

def Neutral.mulSheaf (ha : A.Neutral) (hb : B.Neutral) :
    (A * B).sheaf.Equiv (A.sheaf.tensor B.sheaf) :=
  ((ha.mul hb).as (E := A.rep.tb.tensor B.rep.tb) (by simp)).trans
    (ha.rep.tensorSheaf hb.rep).symm

def Neutral.pb (ha : A.Neutral) (f : Y ⟶ X) :
    (f.tcMap A).sheaf.Equiv (A.sheaf.pb f) :=
  ((ha.pull f).as (E := A.rep.tb.pull f) (by simp)).trans (ha.rep.pb f).symm

lemma Neutral.isBC (ha : A.Neutral) (f : Y ⟶ X) :
    ∃ u : ModSh.Map f.map𝒪 A.sheaf (f.tcMap A).sheaf, u.IsBC :=
  let e := (ha.pb f).symm
  ⟨_,(A.sheaf.isBC_unit f).postcomp e.toHom (fun y => (e y).bijective)⟩

def sheafOne (X : Scheme.{0}) : (1 : X.TC).sheaf.Equiv X.𝒪.self :=
  (sheafCls (TB.rep_unit X).neutral).trans (TB.rep_unit X).equiv.symm

def sheafLine (L : X.Line) : (ofLine L).sheaf.Equiv L.toMod :=
  (sheafCls (TB.rep_line L).neutral).trans (TB.rep_line L).equiv.symm

def Neutral.twist (ha : A.Neutral) (L : X.Line) :
    (A * ofLine L).sheaf.Equiv (A.sheaf.twist L) :=
  ((ha.mul (neutral_ofLine L)).as (E := A.rep.tb.twist L) (by rw [cls_twist, cls_rep])).trans
    (ha.rep.twistSheaf L)

end AlgebraicGeometry.Scheme.TC
