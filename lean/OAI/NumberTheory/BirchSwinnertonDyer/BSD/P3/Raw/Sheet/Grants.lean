module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction

/-!
# Activating the projective wire

From the rectangle to the high poles of the scalar ribbon, compatibly
with the period functor. This yields a `Wide.Global` column of bound
zero. Its key compatibility across sheets and stars is in Spark.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw.Sheet
open P4 Ribbon

variable {C : Context}

/-- Suitable scalar ribbon for activating the spark of D.
All positive scales allowed. -/
structure Grants (D : Sheet C) (X : Ribbon) : Prop where
  valid : X.Valid C
  base : X.base = D
  coeff : X.coeff = 1

lemma grants (D : Sheet C) {a} (h : P3.Raw.Valid C a) : D.Grants (D.ribbon a) :=
  ⟨D.valid h,rfl,rfl⟩


variable {D E : Sheet C} {X Y : Ribbon}

lemma plain (D : Sheet C) : C.Plain D.box :=
  ⟨D.live,fun i => (D.pos i).le⟩

/-- Plain dress for the sheet; projective is exactly the lamp. -/
abbrev lampDress (D : Sheet C) := C.plain D.box

lemma valid_lampDress (D : Sheet C) : D.lampDress.Valid := D.plain.valid

lemma spread_refines (d : D ≤ E) :
    D.lampDress.cell.Refines E.lampDress.cell := by
  refine .of_subset rfl ?_ (fun _ h => h)
  exact OrderHomClass.monotone LegTwist.rectangle (show D.box.pole ≤ E.box.pole from d)

open Wide

section
variable {V : Type} [Nontrivial V] {A : Type*} [Category* A] [Preadditive A]

/-- Make a regular global column from compatible meromorphic columns. -/
private lemma globalize {X : Wide V A} {L : A}
    (f : ∀ a, L ⟶ X.E a)
    (h : ∀ a b (ha : X.High a), 0 ≤ a → ∀ ab : a ≤ b, f a ≫ X.inc ha ab = f b) :
    ∃ g : X.Global L, g.Bound 0 ∧ ∀ (a) (ha : X.High a), 0 ≤ a → Global.of ha (f a) = g := by
  obtain ⟨o,ho,ho'⟩ := X.exists_high_ge 0
  have e (a) (ha : X.High a) (ha' : 0 ≤ a) :
      Global.of ho (f o) = Global.of ha (f a) := by
    have u := Global.of_inc ho (le_sup_left (b := a)) (f o)
    have v := Global.of_inc ha (le_sup_right (a := o)) (f a)
    rw [h _ _ ho ho'] at u
    rw [h _ _ ha ha'] at v
    exact u.symm.trans v
  refine ⟨Global.of ho (f o), ?_, fun a ha ha' => (e a ha ha').symm⟩
  intro v
  obtain ⟨a,ha,ha',j⟩ := X.raise_away 0 v
  rw [e a ha ha', ← j]
  exact Global.of_bound ..
end

private lemma pole_mono (T : TreeWireData) : Monotone T.pole := by
  intro _ _ h
  exact OrderHomClass.monotone (LegTwist.unary _) (P2.Pole.uniform_le.mpr h)

private lemma refines_inc (T : TreeWireData) {a b} (h : a ≤ b) :
    (T.cellE a).Refines (T.cellE b) :=
  (TCell.Refines.refl T.cell).shift_mono (pole_mono T h)

namespace Grants
variable (x : D.Grants X)
include x

lemma footprint : D.box.live ⊆ X.axes C := by
  intro i h
  exact Or.inr (by rw [x.base]; exact h)

lemma refines :
    D.lampDress.cell.Refines (X.wire C).cell := by
  refine .of_subset ?_ ?_ (Multiset.zero_subset _)
  · change 1 = X.word
    rw [word,x.coeff]
    rfl
  · change LegTwist.rectangle D.box.pole ≤ X.twist
    rw [twist,x.base]

lemma refines_E {o} (ho : 0 ≤ o) :
    D.lampDress.cell.Refines ((X.wire C).dressE o).cell := by
  refine x.refines.trans (.of_subset rfl (le_add_of_nonneg_right ?_) (fun _ h => h))
  have h := pole_mono (X.wire C).toTreeWireData ho
  simpa [TreeWireData.pole] using h

lemma refines_B (v l) :
    D.lampDress.cell.Refines ((X.wire C).dressB v 0 l).cell := by
  refine x.refines.trans (.of_subset rfl (le_add_of_nonneg_right ?_) (Multiset.subset_cons ..))
  simp [TreeWireData.depth]

omit x in
private lemma inc_res {T : TreeWire C} (v : T.Valid)
    {a b} (ha : T.wide.High a) (h : a ≤ b) :
    T.wide.inc ha h = (T.dressE a).res (T.dressE b) := by
  rw [← v.res_onE v (.refl _) ha (ha.mono h) h, Hom.congr_onE v.res_id, Hom.onE_id]

private lemma exists_global :
    ∃ g : (X.wide C).Global D.lamp, g.Bound 0 ∧ ∀ o (ho : (X.wide C).High o), 0 ≤ o →
      Global.of ho (D.lampDress.res ((X.wire C).dressE o)) = g := by
  refine globalize _ fun a b ha hp hab => ?_
  have he := inc_res x.valid.wire ha hab
  change D.lampDress.res ((X.wire C).dressE a) ≫ (X.wire C).wide.inc ha hab = _
  rw [he]
  exact D.valid_lampDress.res_comp (x.valid.dressE ha) (x.valid.dressE (ha.mono hab))
    (x.refines_E hp) (refines_inc _ hab)

end Grants

open Classical in
/-- Projective wire as global column. -/
def spark (D : Sheet C) (X : Ribbon) : (X.wide C).Global D.lamp :=
  if x : D.Grants X then x.exists_global.choose else 0

lemma spark_bound (D : Sheet C) (X : Ribbon) : (D.spark X).Bound 0 := by
  unfold spark
  split
  · rename_i x
    exact x.exists_global.choose_spec.1
  · exact Global.Bound.zero

lemma spark_depth (D : Sheet C) (X : Ribbon) (v) : ((D.spark X).view v).Depth 0 := by
  simpa using D.spark_bound X v

lemma Grants.of_res (x : D.Grants X) {o} (ho : (X.wide C).High o) (h : 0 ≤ o) :
    Global.of ho (D.lampDress.res ((X.wire C).dressE o)) = D.spark X := by
  rw [spark,dite_eq_left x]
  exact x.exists_global.choose_spec.2 o ho h

@[reassoc] lemma spark_app (x : D.Grants X) {o} (ho : (X.wide C).High o) (h : 0 ≤ o) :
    (D.spark X).app ho ((D.spark_bound X).mono h) = D.lampDress.res ((X.wire C).dressE o) := by
  apply Global.of_injective ho
  rw [Global.app_of]
  exact (x.of_res ho h).symm

lemma spark_over (x : D.Grants X) {p}
    (h : (X.wide C).High p) (hp : 0 ≤ p) :
    ((D.spark X).app h ((D.spark_bound X).mono hp)).over (C.inBlock (X.axes C)) := by
  rw [spark_app x h hp]
  have e : D.lampDress.support ∪ ((X.wire C).dressE p).support = X.axes C :=
    Set.union_eq_self_of_subset_left x.footprint
  rw [← e]
  exact D.valid_lampDress.res_over (x.valid.dressE h) (x.refines_E hp)

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
