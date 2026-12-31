module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.FromCech
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Psh

/-! # Change of site for inclusions of pretopologies -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {S T U : Site} {X Y : Spc}

structure Site.Inclusion (S T : Site) : Prop where
  chart {X Y : Spc} {u : Y ⟶ X} : S.Chart u → T.Chart u
  cover {X : Spc} {P : Family X} : P.Cover S → P.Cover T

lemma Site.inclusion_refl (S : Site) : S.Inclusion S :=
  ⟨fun h => h, fun h => h⟩

lemma Site.Inclusion.trans (i : S.Inclusion T) (j : T.Inclusion U) :
    S.Inclusion U :=
  ⟨fun h => j.chart (i.chart h), fun h => j.cover (i.cover h)⟩

namespace Coeff

variable {A B C : Coeff X} (i : S.Inclusion T)

lemma Descent.mono (h : A.Descent T) (i : S.Inclusion T) : A.Descent S :=
  fun _ u _ c => h u (i.cover c)

variable (A)

@[no_expose]
def resite (i : S.Inclusion T) (n) : A.HH S n →+ A.HH T n :=
  (AddEquiv.ofBijective _ (((A.descent_derived T).mono i).enter n)).symm.toAddMonoidHom.comp
    ((A.unit T).HH S n)

lemma enter_resite (n x) :
    (A.derived T).enter S n (A.resite i n x) = (A.unit T).HH S n x :=
  (AddEquiv.ofBijective _ (((A.descent_derived T).mono i).enter n)).apply_symm_apply _

lemma resite_enter (n x) :
    A.resite i n (A.enter S n x) = A.enter T n x := by
  apply (((A.descent_derived T).mono i).enter n).1
  rw [enter_resite, Hom.HH_enter]

lemma pull_resite (u : Y ⟶ X) (n x) :
    A.pullH T u n (A.resite i n x) = (A.pull u).resite i n (A.pullH S u n x) := by
  apply ((((A.pull u).descent_derived T).mono i).enter n).1
  rw [enter_resite]
  have e := ((A.derived T).pullH_enter S u n (A.resite i n x)).symm
  rw [enter_resite, Hom.pullH] at e
  exact e

variable {A}

lemma Hom.resite (f : A.Hom B) (n x) :
    f.HH T n (A.resite i n x) = B.resite i n (f.HH S n x) := by
  apply (((B.descent_derived T).mono i).enter n).1
  rw [enter_resite]
  have e := ((f.derived T).HH_enter S n (A.resite i n x)).symm
  rw [enter_resite, ← AddMonoidHom.comp_apply ((f.derived T).HH S n), ← comp_HH,
    derived_unit, comp_HH] at e
  exact e

lemma Pair.resite (p : A.Pair B C) {m n k} (d : m+n=k) (x y) :
    p.cup T d (A.resite i m x) (B.resite i n y) = C.resite i k (p.cup S d x y) := by
  apply (((C.descent_derived T).mono i).enter k).1
  rw [enter_resite]
  have e := (p.derived T).enter S d (A.resite i m x) (B.resite i n y)
  rw [enter_resite, enter_resite, ← (p.derived_unit T).cup S d] at e
  exact e

variable (A)

lemma resite_refl (S : Site) (n x) :
    A.resite S.inclusion_refl n x = x := by
  apply ((A.local_unit S).qi n).1
  change (A.unit S).HH S n _ = _
  rw [Hom.resite]
  obtain ⟨y,hy⟩ := ((A.descent_derived S).enter n).2 ((A.unit S).HH S n x)
  change _ = (A.unit S).HH S n x
  rw [← hy, resite_enter]

lemma resite_resite (j : T.Inclusion U) (n x) :
    A.resite j n (A.resite i n x) = A.resite (i.trans j) n x := by
  apply ((A.local_unit U).qi n).1
  change (A.unit U).HH U n _ = (A.unit U).HH U n _
  rw [Hom.resite, Hom.resite, Hom.resite]
  obtain ⟨y,hy⟩ := (((A.descent_derived U).mono (i.trans j)).enter n).2
    ((A.unit U).HH S n x)
  rw [← hy, resite_enter, resite_enter, resite_enter]

lemma unit_HH (S : Site) (n x) :
    (A.unit S).HH S n x = (A.derived S).enter S n x := by
  rw [← A.enter_resite S.inclusion_refl, resite_refl]

lemma resite_fromCech {P : Family X} (h : P.Cover S) (n x) :
    A.resite i n (A.fromCech h n x) = A.fromCech (i.cover h) n x := by
  apply (((A.descent_derived T).mono i).enter n).1
  rw [enter_resite, Hom.fromCech, ← A.aug_fromCech (i.cover h), fromCech_aug]

variable {A} {f : A.Hom B} {g : B.Hom C}

lemma LocalSES.HH_naturality {A' B' C' : Coeff X} {f' : A'.Hom B'} {g' : B'.Hom C'}
    (s : LocalSES S f g) (s' : LocalSES S f' g')
    (u : A.Hom A') (v : B.Hom B') (w : C.Hom C')
    (e : f'.comp u = v.comp f) (d : g'.comp v = w.comp g) (n x) :
    s'.R.δ n (w.HH S n x) = u.HH S (n+1) (s.R.δ n x) := by
  have a := congrArg (Hom.R S) e
  have b := congrArg (Hom.R S) d
  simp only [Hom.comp_R] at a b
  exact s.R.naturality s'.R _ (v.R S) _
    (fun m y => congrArg (fun t => t.f m y) a)
    (fun m y => congrArg (fun t => t.f m y) b) x

lemma LocalSES.HH_enter (s : LocalSES S f g) (e : Cx.SES f.atX g.atX) (n x) :
    s.R.δ n (C.enter S n x) = A.enter S (n+1) (e.δ n x) :=
  e.naturality s.R _ (B.unit S).atX _ (f.R_unit S) (g.R_unit S) x

lemma LocalSES.resite (s : LocalSES S f g) (t : LocalSES T f g) (n x) :
    t.R.δ n (C.resite i n x) = A.resite i (n+1) (s.R.δ n x) := by
  apply (((A.descent_derived T).mono i).enter (n+1)).1
  rw [enter_resite]
  have e : LocalSES S (f.derived T) (g.derived T) :=
    localSES_of (fun _ _ hu => (t.pull (i.chart hu)).R)
  have c := (e.HH_enter t.R n (C.resite i n x)).symm
  rw [enter_resite, s.HH_naturality e _ _ _ (f.derived_unit T) (g.derived_unit T)] at c
  exact c

end Coeff

namespace Psh

variable (A : Psh X)

abbrev resite (i : S.Inclusion T) (n) : A.H S n →+ A.H T n := A.one.resite i n

variable (i : S.Inclusion T)

lemma pull_resite (u : Y ⟶ X) (n x) :
    A.pullH T u n (A.resite i n x) = (A.pull u).resite i n (A.pullH S u n x) :=
  A.one.pull_resite i u n x

lemma resite_enter (x) : A.resite i 0 (A.enter S x) = A.enter T x :=
  A.one.resite_enter i 0 (A.one.Ob.cls x rfl)

lemma resite_refl (S : Site) (n x) : A.resite S.inclusion_refl n x = x :=
  A.one.resite_refl S n x

lemma resite_resite (j : T.Inclusion U) (n x) :
    A.resite j n (A.resite i n x) = A.resite (i.trans j) n x :=
  A.one.resite_resite i j n x

variable {A} {B C : Psh X}

lemma Hom.resite (f : A.Hom B) (n x) :
    f.H T n (A.resite i n x) = B.resite i n (f.H S n x) :=
  f.one.resite i n x

lemma Pair.resite (p : A.Pair B C) {m n k} (d : m+n=k) (x y) :
    p.cup T d (A.resite i m x) (B.resite i n y) = C.resite i k (p.cup S d x y) :=
  p.one.resite i d x y

lemma LocalSES.resite {f : A.Hom B} {g : B.Hom C}
    (s : LocalSES S f g) (t : LocalSES T f g) (n x) :
    t.R.δ n (C.resite i n x) = A.resite i (n+1) (s.R.δ n x) :=
  s.one.resite i t.one n x

end Psh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
