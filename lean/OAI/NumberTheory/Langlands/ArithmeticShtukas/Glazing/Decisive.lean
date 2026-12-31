module

public import OAI.CategoryTheory.Langlands.Form.LensCap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing.API
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing.Rack
public import OAI.NumberTheory.Langlands.TriCat.TriBiprod
import OAI.NumberTheory.Langlands.DG.Cut
import OAI.NumberTheory.Langlands.DG.Quasi
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.Induct
import OAI.NumberTheory.Langlands.DG.Weak
import OAI.NumberTheory.Langlands.Price.Tangent

/-!
# Concentration in degree zero means a sum
-/

@[expose] public section
noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open DG _root_.CategoryTheory Price

set_option backward.isDefEq.lazyProjDelta false

open Limits

/-- Closed under finite sums. -/
structure Thick {C : TriCat.{0}} (P : C → Prop) : Prop where
  zero (X : C) : IsZero X → P X
  iso {X Y : C} : P X → (X ≅ Y) → P Y
  sum {X Y : C} : P X → P Y → P (X ⊞ Y)

lemma Thick.cone {C : TriCat.{0}} {P : C → Prop} (c : Thick P) {X Y K Z : C}
    (s : C.susp X Z) (h : P Y) (k : P Z) {f : X ⟶ Y} {g : Y ⟶ K}
    (t : C.tri f g) (u : f = 0) : P K := by
  obtain ⟨a,t'⟩ := (C.biprod_tri Y Z).rot' s
  have : a = f := (t'.zero_iff.1.mpr ⟨biprod.fst, by simp⟩).trans u.symm
  subst a
  exact c.iso (c.sum h k) (t'.cone_iso t).choose

variable {R : Type} [SmallCategory R] [Preadditive R] [Linear ℚ R]
    {P : (cpx R).Obj → Prop}

/-- There are no incoming arrows from a down-shifted single. -/
lemma gone (a : (cpx R).Obj) (b : Bare a) (x : R)
    (f : (cpx R).Z (tw.sh (cpx.single _ x) (-1)) a) : f = 0 := by
  let u := tw.sh (cpx.single _ x) (-1)
  have h := (cpx.closed_iff (A := u) (B := a) f.1).mp (tw.closed f)
  apply Subtype.ext
  apply funext
  intro i
  apply funext
  intro j
  apply h.grade
  rw [b j]
  change (0 : ℤ) + -1 ≠ 0
  decide

lemma Thick.bare (c : @Thick (cpx R).triCat P)
    (cell : ∀ x, P (cpx.single _ x)) (a : (cpx R).Obj) (b : Bare a) : P a := by
  classical
  induction a using (measure (fun y : (cpx R).Obj => Fintype.card y.idx)).wf.induction with
  | h a ih =>
    rcases isEmpty_or_nonempty a.idx with h|h
    · exact c.zero _ (tw.isZero_of_empty _)
    obtain ⟨i,y,e,_,s,p⟩ := tw.peel a
    have l : Fintype.card y.idx < Fintype.card a.idx := by
      rw [Fintype.card_congr e]
      exact Fintype.card_subtype_lt (x := i) (fun q => q rfl)
    have by' : Bare y := fun j => (s j).trans (b _)
    rw [b i, zero_sub] at p
    obtain ⟨f,g,t⟩ := p
    let x := cpx.single _ (a.cell i)
    have susp : (cpx R).triCat.susp (tw.sh x (-1)) x :=
      (tw.shift x (-1)).step ((DGCat.Shift.refl x).cast (by norm_num))
    rw [← t]
    apply c.cone susp (ih y l by') (cell _) g.tri
    change (cpx R).π f = 0
    erw [gone y by' _ f,map_zero]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

/-!
## Brutal cuts
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open DG _root_.CategoryTheory Price

set_option backward.isDefEq.lazyProjDelta false

open tw

variable {R : Type} [SmallCategory R] [Preadditive R] [Linear ℚ R]

/-- Cut just below shift k; return the shifted and unshifted triangles. -/
lemma halves (X : (cpx R).Obj) (k : ℤ) :
    ∃ A B S : (cpx R).Obj, (cpx R).triCat.ext B A X ∧
      (cpx R).triCat.ext A X S ∧
      (∀ i, ∃ j, A.shift i = X.shift j ∧ X.shift j < k) ∧
      (∀ i, ∃ j, B.shift i = X.shift j - 1 ∧ k ≤ X.shift j) ∧
      (∀ i, ∃ j, S.shift i = X.shift j ∧ k ≤ X.shift j) := by
  classical
  let p := fun j => k ≤ X.shift j
  let I := Fidx.fin (Fintype.card (Subtype p))
  let J := Fidx.fin (Fintype.card {j // ¬ p j})
  let l : I ≃ Subtype p := (Fintype.equivFin _).symm
  let r : J ≃ {j // ¬ p j} := (Fintype.equivFin _).symm
  have lh i : k ≤ X.shift (l i) := (l i).2
  have rh i : X.shift (r i) < k := lt_of_not_ge (r i).2
  let c : cpx.Cut X := {
    I := I
    J := J
    l := fun i => l i
    r := fun i => r i
    bij := by
      let e := (Equiv.sumCongr l r).trans (Equiv.sumCompl p)
      have : Sum.elim (fun i => (l i).1) (fun j => (r j).1) = e := by
        funext a; cases a <;> rfl
      rw [this]
      exact e.bijective
    zero := fun i j => X.d_zero _ _ (by linarith only [lh i,rh j]) }
  have t : (cpx R).triCat.ext c.head c.tail X := c.tri
  refine ⟨_,_,_,t,t.rot (tw.shift c.head 1).susp,
    fun i => ⟨_,rfl,rh i⟩,fun i => ⟨_,rfl,lh i⟩,fun i => ⟨_,?_,lh i⟩⟩
  exact sub_add_cancel _ _

lemma seams : Seams := by
  intro _ _ _ _ K
  obtain ⟨A,_,X,_,t,a,_,x⟩ := halves K 0
  obtain ⟨Y,_,B,_,u,y,_,b⟩ := halves X 2
  obtain ⟨T,H,_,v,_,l,h,_⟩ := halves Y 1
  refine ⟨_,_,_,_,t,fun i => ?_,u,fun i => ?_,_,_,fun i => ?_, fun i => ?_,v⟩
  · obtain ⟨j,h,k⟩ := a i; omega
  · obtain ⟨j,h,k⟩ := b i; omega
  · obtain ⟨j,hj,r⟩ := h i
    obtain ⟨k,hk,s⟩ := y j
    omega
  · obtain ⟨j,hj,r⟩ := l i
    obtain ⟨k,hk,s⟩ := y j
    obtain ⟨m,hm,w⟩ := x k
    omega

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

/-!
## Every matrix is a ticket
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open DG _root_.CategoryTheory Price

set_option backward.isDefEq.lazyProjDelta false

open Form Limits

variable {C : TriCat.{0}} {G : Graph} (x : G.Rep C)

def Scripted (X : C) := ∃ a, Nonempty (Term.eval (model x) a ≅ X)

lemma thick_scripted : Thick (Scripted x) where
  zero _ z := ⟨.zero,⟨(isZero_zero _).iso z⟩⟩
  iso := by
    rintro _ _ ⟨a,⟨u⟩⟩ e
    exact ⟨a,⟨u ≪≫ e⟩⟩
  sum := by
    rintro _ _ ⟨a,⟨u⟩⟩ ⟨b,⟨v⟩⟩
    exact ⟨.sum a b,⟨biprod.mapIso u v⟩⟩

lemma spells
    (h : ∀ {i j} (f : x.obj i ⟶ x.obj j), f = 0 ∨ ∃ e, x.map e = f)
    (a b : Term (Stage G)) (f : a.eval (model x) ⟶ b.eval (model x)) :
    ∃ e : Expr a b, e.eval (model x) = f := by
  induction a with
  | zero =>
    exact ⟨.zero,(isZero_zero _).eq_of_src _ _⟩
  | sum a a' p q =>
    obtain ⟨e,he⟩ := p (biprod.inl ≫ f)
    obtain ⟨d,hd⟩ := q (biprod.inr ≫ f)
    refine ⟨.desc e d, ?_⟩
    rw [Expr.eval,he,hd]
    apply biprod.hom_ext' <;> simp
  | var i =>
    induction b with
    | zero =>
      exact ⟨.zero,(isZero_zero _).eq_of_tgt _ _⟩
    | sum b b' p q =>
      obtain ⟨e,he⟩ := p (f ≫ biprod.fst)
      obtain ⟨d,hd⟩ := q (f ≫ biprod.snd)
      refine ⟨.lift e d, ?_⟩
      rw [Expr.eval,he,hd]
      exact biprod.hom_ext _ _ (biprod.lift_fst ..) (biprod.lift_snd ..)
    | var j =>
      rcases h (i := i) (j := j) f with t | ⟨d,t⟩
      · exact ⟨.zero, t.symm⟩
      · exact ⟨.edge d,t⟩

lemma represents
    (h : ∀ {i j} (f : x.obj i ⟶ x.obj j), f = 0 ∨ ∃ e, x.map e = f)
    {X Y K : C} (u : Scripted x X) (v : Scripted x Y) (t : C.ext X Y K) :
    ∃ a : Ticket G, Nonempty (a.eval x ≅ K) := by
  obtain ⟨a,e⟩ := u
  obtain ⟨b,d⟩ := v
  obtain ⟨f,g,t'⟩ := t.of_iso e.some.symm d.some.symm (Iso.refl K)
  obtain ⟨k,rfl⟩ := spells x h a b f
  let L : Ticket G := ⟨a,b,k⟩
  exact ⟨L,(L.cone x).iso ⟨g,t'⟩⟩

open LatticeModifications Supply PIT Shuttle

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
    [Subsingleton G.Obj]

private lemma full (R : Type) [SmallCategory R] [Preadditive R] [Linear ℚ R] :
    (cpx.ι R).Full := by
  have q : (tw.ι (lin R)).QFF :=
    fun X Y => Chain.quasiIso_of_bijective _ (tw.ι_bijective X Y)
  let := q.full
  exact inferInstanceAs (lin.ι R ⋙ (tw.ι (lin R)).h).Full

lemma brace_arrow (h : Hinged H v) {i j : (H.grove.graph.box G).Obj}
    (f : (brace H v G).obj i ⟶ (brace H v G).obj j) :
    f = 0 ∨ ∃ e, (brace H v G).map e = f := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,u⟩
  obtain rfl : k = u := Subsingleton.elim _ _
  let a := (caught H v).obj i
  let b := (caught H v).obj j
  change (cpx.ι _).obj a ⟶ (cpx.ι _).obj b at f
  let := full (Raw H v)
  obtain ⟨g,rfl⟩ := (cpx.ι _).map_surjective f
  rcases h.split g with e|⟨d,rfl⟩
  · left; rw [e,Functor.map_zero]; rfl
  · exact Or.inr ⟨.horizontal d k,rfl⟩

lemma brace_rep (h : Hinged H v) (i : G.Obj) {K : (cpx (Raw H v)).Obj}
    (m : MatrixCone K) :
    ∃ a, Nonempty (@Iso (cpx (Raw H v)).Obj _
      (@Ticket.eval _ (cpx (Raw H v)).triCat a (brace H v G)) K) := by
  have s := thick_scripted (C := (cpx (Raw H v)).triCat) (brace H v G)
  have b := s.bare (fun y => ⟨.var ⟨index y,i⟩,
    ⟨Iso.refl (cpx.single _ y)⟩⟩)
  obtain ⟨X,Y,x,y,t⟩ := m
  exact represents _ (brace_arrow h) (b _ x) (b _ y) t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

/-!
## Glazing in the direct venue
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open DG _root_.CategoryTheory Price

set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply PIT Shuttle

private lemma represented {I : Type} {M : PIT.Machine I} {H : PIT.Hedge M}
    {v : Viewer M} {V : H.st.F.cone.Venue} {G : Graph}
    [Subsingleton G.Obj] {x : (H.grove.graph.box G).Rep V.C.Obj}
    {i : G.Obj} {s : ℕ → ℕ} (gift : Souvenir H v V x i s)
    {K} (m : MatrixCone K) :
    ∃ a, Nonempty (@Iso V.C.Obj _ (@Form.Ticket.eval _ V.C.triCat a x)
      ((engrave H v (x.row i)).ob K)) := by
  let j := engrave H v (x.row i)
  obtain ⟨a,e⟩ := brace_rep gift.hinged i m
  obtain ⟨b⟩ := brace_reads gift
  obtain ⟨d⟩ := a.eval_iso (C := V.C.triCat) b.symm
  obtain ⟨c⟩ := a.eval_post _ _ j.exact
  exact ⟨a,⟨d ≪≫ c.symm ≪≫ j.h.mapIso e.some⟩⟩

theorem decisive [SealLaw] [MintLaw] (noon : Noon)
    {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {T : Theme I} {x : Emission.Years K T} {U : UFrame I}
    {s F m} (gift : x.Gift U F m s)
    (plank : (studio x U F m).Plank F.cone)
    (works : (studio x U F m).Works F.cone)
    (reg : ∀ z ∈ F.cone.tube, (price x U F m z).Regular) :
    ∃ z ∈ F.cone.tube, Decisive (price x U F m z) (gen x U F m) := by
  obtain ⟨z,hz,_,t⟩ := tempered x U F m gift noon plank works
  refine ⟨z,hz,?_⟩
  intro W V w v h
  have clean := fun a => wash (reg z hz) w v (h a)
  have sub := w.sub v
  suffices s : Swatch (price x U F m z) (x.matrix U F m)
      (fun X => W X - V X) from funext fun X =>
    sub_eq_zero.mp (zero x U F m gift works seams hz t sub s X)
  constructor
  · intro a
    let i := window x U F m a
    obtain ⟨e⟩ := Form.Ticket.eval_point (C := (venue x U F m).C.triCat)
      (gen x U F m) i
    exact ((clean (.point i)).iso sub.charge
      (e ≪≫ (single_iso x U F m gift a).some.symm)).whole sub.charge
  · intro K b
    obtain ⟨a,e⟩ := represented gift b
    exact (clean a).iso sub.charge e.some

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing
