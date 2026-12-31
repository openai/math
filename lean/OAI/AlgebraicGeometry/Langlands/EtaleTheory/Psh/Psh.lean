module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Derived

/-! # Cohomology of presheaves -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh

open CategoryTheory Function

variable {X Y Z : Spc} {A B C A' B' C' : Psh X}

/-! ## Concentration at degree 0 -/

lemma id_one : A.id.one = A.one.id := by
  ext U u i x; cases i <;> rfl

lemma Hom.zero_one : (0 : A.Hom B).one = 0 := by
  ext U u i x; cases i <;> rfl

lemma Hom.add_one (f g : A.Hom B) : (f+g).one = f.one + g.one := by
  ext U u i x; cases i <;> rfl

lemma Hom.comp_one (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).one = g.one.comp f.one := by
  ext U u i x; cases i <;> rfl

def Pair.Comm (p : A.Pair B C) (p' : A'.Pair B' C')
    (f : A.Hom A') (g : B.Hom B') (h : C.Hom C') : Prop :=
  p.post h = p'.pre f g

lemma Pair.Comm.one {p : A.Pair B C} {p' : A'.Pair B' C'}
    {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (c : p.Comm p' f g h) : p.one.Comm p'.one f.one g.one h.one := by
  rintro U u i j _ rfl x y
  cases j
  · cases i
    · exact congrArg (fun q => q.app u x y) c
    · rfl
  · rfl

variable (S : Site)

/-! ## Complex computing cohomology -/

variable (A)

abbrev R : Cx := A.one.R S

abbrev H (i : ℕ) : Ab := (A.R S).H i

abbrev derived : Coeff X := A.one.derived S

def pullR (u : Y ⟶ X) : (A.R S).Hom ((A.pull u).R S) :=
  A.one.pullR S u

lemma pullR_id (i x) : (A.pullR S (𝟙 X)).f i x = x :=
  A.one.pullR_id S i x

lemma pullR_pullR (u : Y ⟶ X) (v : Z ⟶ Y) (i x) :
    ((A.pull u).pullR S v).f i ((A.pullR S u).f i x) = (A.pullR S (v ≫ u)).f i x :=
  A.one.pullR_pullR S u v i x

variable {A}

abbrev Hom.R (f : A.Hom B) : (A.R S).Hom (B.R S) := f.one.R S

abbrev Hom.derived (f : A.Hom B) : (A.derived S).Hom (B.derived S) := f.one.derived S

lemma id_R : A.id.R S = (A.R S).id := by rw [Hom.R, id_one, Coeff.id_R]

lemma Hom.comp_R (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).R S = (g.R S).comp (f.R S) := by
  rw [R, comp_one, Coeff.Hom.comp_R]

lemma Hom.zero_R : (0 : A.Hom B).R S = 0 := by rw [R, zero_one, Coeff.Hom.zero_R]

lemma Hom.add_R (f g : A.Hom B) : (f+g).R S = f.R S + g.R S := by
  rw [R, add_one, Coeff.Hom.add_R]

lemma Hom.pullR (f : A.Hom B) (u : Y ⟶ X) (i x) :
    (B.pullR S u).f i ((f.R S).f i x) = ((f.pull u).R S).f i ((A.pullR S u).f i x) :=
  f.one.pullR S u i x

abbrev Pair.R (p : A.Pair B C) : (A.R S).Pair (B.R S) (C.R S) := p.one.R S

abbrev Pair.derived (p : A.Pair B C) :
    (A.derived S).Pair (B.derived S) (C.derived S) := p.one.derived S

lemma Pair.pullR (p : A.Pair B C) (u : Y ⟶ X) :
    (p.R S).Comm ((p.pull u).R S) (A.pullR S u) (B.pullR S u) (C.pullR S u) :=
  p.one.pullR S u

variable {p : A.Pair B C} {p' : A'.Pair B' C'} {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}

lemma Pair.Comm.R (c : p.Comm p' f g h) :
    (p.R S).Comm (p'.R S) (f.R S) (g.R S) (h.R S) :=
  c.one.R S

/-! ## Cohomology -/

variable (A)

abbrev pullH (u : Y ⟶ X) (i) : A.H S i →+ (A.pull u).H S i :=
  (A.pullR S u).H i

lemma pullH_id (i x) : A.pullH S (𝟙 X) i x = x := by
  induction x using Cx.induction
  rw [pullH, Cx.Hom.H_cls]
  exact (A.R S).cls_congr (A.pullR_id ..)

lemma pullH_pullH (u : Y ⟶ X) (v : Z ⟶ Y) (i x) :
    (A.pull u).pullH S v i (A.pullH S u i x) = A.pullH S (v ≫ u) i x := by
  induction x using Cx.induction
  simp only [pullH, Cx.Hom.H_cls]
  exact Cx.cls_congr _ (A.pullR_pullR ..)

variable {A}

abbrev Hom.H (f : A.Hom B) (i) : A.H S i →+ B.H S i :=
  (f.R S).H i

lemma id_H (i) : A.id.H S i = AddMonoidHom.id _ := by rw [Hom.H, id_R, Cx.Hom.id_H]

lemma Hom.comp_H (g : B.Hom C) (f : A.Hom B) (i) :
    (g.comp f).H S i = (g.H S i).comp (f.H S i) := by rw [H, comp_R, Cx.Hom.comp_H]

lemma Hom.zero_H (i) : (0 : A.Hom B).H S i = 0 := by rw [H, zero_R, Cx.Hom.zero_H]

lemma Hom.add_H (f g : A.Hom B) (i) :
    (f+g).H S i = f.H S i + g.H S i := by rw [H, add_R, Cx.Hom.add_H]

lemma Hom.pullH (f : A.Hom B) (u : Y ⟶ X) (i x) :
    B.pullH S u i (f.H S i x) = (f.pull u).H S i (A.pullH S u i x) :=
  Cx.comm_H (f.pullR S u) i x

variable {i j k : ℕ}

abbrev Pair.cup (p : A.Pair B C) (e : i+j=k) :
    A.H S i →+ B.H S j →+ C.H S k :=
  (p.R S).H e

lemma Pair.pullH (p : A.Pair B C) (u : Y ⟶ X) (e : i+j=k) (x y) :
    C.pullH S u k (p.cup S e x y) =
    (p.pull u).cup S e (A.pullH S u i x) (B.pullH S u j y) :=
  (p.pullR S u).H e x y

lemma Pair.Comm.cup (c : p.Comm p' f g h) (e : i+j=k) (x y) :
    h.H S k (p.cup S e x y) = p'.cup S e (f.H S i x) (g.H S j y) :=
  (c.R S).H e x y

/-! ## Sections in degree 0 -/

variable (A)

def includeCycles : A.Ob →+ (A.R S).cycles 0 :=
  AddMonoidHom.codRestrict ((A.one.unit S).atX.f 0) _
    (fun _ => (A.one.unit S).atX.cocycle (by rfl))

def enter : A.Ob →+ A.H S 0 :=
  ((A.R S).π 0).comp (A.includeCycles S)

lemma pullR_include (u : Y ⟶ X) (x) :
    (A.pullR S u).f 0 (A.includeCycles S x) =
    ((A.pull u).includeCycles S (A.ρ u x)).1 :=
  (A.one.unit S).natural (𝟙 _) u 0 x

lemma pullH_enter (u : Y ⟶ X) (x) :
    A.pullH S u 0 (A.enter S x) = (A.pull u).enter S (A.ρ u x) :=
  Cx.cls_congr _ (A.pullR_include ..)

variable {A}

lemma Hom.R_include (f : A.Hom B) (x) :
    (f.R S).f 0 (A.includeCycles S x) = (B.includeCycles S (f.atX x)).1 :=
  f.one.R_unit S 0 x

lemma Hom.H_enter (f : A.Hom B) (x) :
    f.H S 0 (A.enter S x) = B.enter S (f.atX x) :=
  Cx.cls_congr _ (f.R_include ..)

lemma Pair.cup_include (p : A.Pair B C) (x y) :
    (p.R S).cup (show 0+0=0 from rfl) (A.includeCycles S x) (B.includeCycles S y) =
    (C.includeCycles S (p.atX x y)).1 :=
  (p.one.derived_unit S (𝟙 _) (show 0+0=0 from rfl) x y).symm

lemma Pair.cup_enter (p : A.Pair B C) (x y) :
    p.cup S rfl (A.enter S x) (B.enter S y) = C.enter S (p.atX x y) :=
  Cx.cls_congr _ (p.cup_include ..)

/-! ## Exactness -/

lemma one_local_succ (A : Psh X) (q : S.Pt X) (i : ℕ) :
    Subsingleton ((A.one.stalk S q.x).X (i+1)) := by
  have h := A.one.colim S q.x (i+1)
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  generalize x-y = z
  obtain ⟨M,a,rfl⟩ := h.rep z
  exact map_zero ((A.one.germ M).f (i+1))

def LocalSES (f : A.Hom B) (g : B.Hom C) : Prop :=
  ∀ q : S.Pt X, ShortExact (f.stalk S q.x) (g.stalk S q.x)

def Hom.Local (f : A.Hom B) : Prop :=
  ∀ q : S.Pt X, Bijective (f.stalk S q.x)

variable {S}

lemma LocalSES.one {f : A.Hom B} {g : B.Hom C} (s : LocalSES S f g) :
    Coeff.LocalSES S f.one g.one := by
  intro q i
  cases i with
  | zero => exact s q
  | succ i =>
    exact { inj := fun _ _ _ => (one_local_succ S A q i).allEq _ _
            exact := fun _ => ⟨fun _ => ⟨0,(one_local_succ S B q i).allEq _ _⟩,
              fun _ => (one_local_succ S C q i).allEq _ _⟩
            surj := fun _ => ⟨0,(one_local_succ S C q i).allEq _ _⟩ }

lemma LocalSES.R {f : A.Hom B} {g : B.Hom C} (s : LocalSES S f g) :
    Cx.SES (f.R S) (g.R S) := s.one.R

lemma Hom.Local.one {f : A.Hom B} (h : f.Local S) : f.one.Local S := by
  intro q
  apply Cx.Hom.qi_of_bijective
  intro i
  cases i with
  | zero => exact h q
  | succ i =>
    exact ⟨fun _ _ _ => (one_local_succ S A q i).allEq _ _,
      fun _ => ⟨0,(one_local_succ S B q i).allEq _ _⟩⟩

lemma Hom.Local.H {f : A.Hom B} (h : f.Local S) (i) : Bijective (f.H S i) :=
  h.one.qi i

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh
