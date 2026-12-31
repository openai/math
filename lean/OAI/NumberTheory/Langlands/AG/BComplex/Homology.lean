module

public import OAI.NumberTheory.Langlands.AG.BComplex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Exact.Basic

/-!
# Cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

variable {x y : P.M}

/-- Cycles in degree n -/
def cycles (P : BComplex R) (n : ℤ) : Submodule R P.M where
  carrier := {x | P.Deg n x ∧ P.d x = 0}
  zero_mem' := ⟨deg_zero, map_zero _⟩
  add_mem' a b := ⟨a.1.add b.1, by simp [a.2,b.2]⟩
  smul_mem' c _ a := ⟨by simp [Deg,a.1.eq], by simp [a.2]⟩

abbrev Cy (P : BComplex R) (n : ℤ) (x) := x ∈ P.cycles n
lemma Cy.add (h : P.Cy n x) (g : P.Cy n y) : P.Cy n (x+y) := add_mem h g
lemma Cy.deg (h : P.Cy n x) : P.Deg n x := h.1
lemma Cy.d (h : P.Cy n x) : P.d x = 0 := h.2
lemma cy_zero : P.Cy n 0 := zero_mem _

lemma Cy.map (h : P.Cy n x) (f : Map σ P Q) : Q.Cy n (f.m x) :=
  ⟨h.deg.map f, by simp [h.d]⟩

def boundaries (P : BComplex R) (n : ℤ) : Submodule R (P.cycles n) :=
  (LinearMap.range P.d).comap (P.cycles n).subtype

def H (P : BComplex R) (n : ℤ) : ModuleCat.{0} R :=
  ModuleCat.of R ((P.cycles n) ⧸ P.boundaries n)

def cls (P : BComplex R) (n : ℤ) : P.cycles n →ₗ[R] P.H n :=
  (P.boundaries n).mkQ

/-- Class -/
def cl (x : P.M) (h : P.Cy n x) : P.H n := P.cls n ⟨x,h⟩

lemma cl_eq {h : P.Cy n x} {g : P.Cy n y} :
    cl x h = cl y g ↔ ∃ z, P.d z = x-y := by
  rw [← sub_eq_zero]
  change _ = _ ↔ (⟨x,h⟩ - ⟨y,g⟩ : P.cycles n) ∈ P.boundaries n
  rw [← Submodule.Quotient.mk_eq_zero]
  rfl

lemma cl_congr {h : P.Cy n x} {g : P.Cy n y} (e : x = y) : cl x h = cl y g := by subst y; rfl

lemma cl_zero : cl 0 (cy_zero (P := P) (n := n)) = 0 := rfl
lemma cl_eq_zero {h : P.Cy n x} : cl x h = 0 ↔ ∃ z, P.d z = x := by
  rw [← cl_zero, cl_eq, sub_zero]

lemma exists_cl (a : P.H n) : ∃ x, ∃ h : P.Cy n x, cl x h = a := by
  obtain ⟨⟨x,h⟩,e⟩ := (P.boundaries n).mkQ_surjective a
  exact ⟨x,h,e⟩

lemma cl_eq_zero' {h : P.Cy n x} (e : cl x h = 0) (m) (hm : m+1=n) :
    ∃ z, P.Deg m z ∧ P.d z = x := by
  obtain ⟨z,hz⟩ := cl_eq_zero.mp e
  exact ⟨P.p _ z, deg_p .., by rw [show m=n-1 by omega,← p_d,hz,h.deg.eq]⟩

variable {N : Type} [AddCommGroup N] [Module S N]

/-- Lift a semilinear map -/
def lift (f : P.cycles n →ₛₗ[σ] N) (h : ∀ x : P.cycles n, (∃ z, P.d z = x) → f x = 0) :
    P.H n →ₛₗ[σ] N :=
  (P.boundaries n).liftQ f h

def clMap {i : ℤ} (f : P.M →ₛₗ[σ] Q.M) (h : ∀ x, P.Cy n x → Q.Cy i (f x))
    (d : ∀ z, ∃ y, Q.d y = f (P.d z)) : P.H n →ₛₗ[σ] Q.H i :=
  lift ((Q.cls i).comp ((f.comp (P.cycles n).subtype).codRestrict _ (fun v => h v v.2))) (by
    rintro ⟨x,hx⟩ ⟨z,hz⟩
    change P.d z = x at hz
    subst x
    exact cl_eq_zero.mpr (d z))

def Map.H (f : Map σ P Q) (n : ℤ) : P.H n →ₛₗ[σ] Q.H n :=
  clMap f.m (fun _ h => h.map f) fun z => ⟨f.m z, by simp⟩

@[simp] lemma Map.H_cl (f : Map σ P Q) (h : P.Cy n x) :
    f.H n (cl x h) = cl (f.m x) (h.map f) := rfl

@[simp] lemma id_H (a : P.H n) : P.id.H n a = a := by
  obtain ⟨x,h,rfl⟩ := exists_cl a
  rfl

@[simp] lemma zero_H (a : P.H n) : (0 : Map σ P Q).H n a = 0 := by
  obtain ⟨x,h,rfl⟩ := exists_cl a
  rfl

@[simp] lemma comp_H (g : Map τ Q Z) (f : Map σ P Q) (a : P.H n) :
    (g.comp f).H n a = g.H n (f.H n a) := by
  obtain ⟨x,h,rfl⟩ := exists_cl a
  rfl

lemma Rel.H {f g : Map σ P Q} (e : f ≈ₕ g) (a : P.H n) : f.H n a = g.H n a := by
  obtain ⟨x,h,rfl⟩ := exists_cl a
  obtain ⟨j,_,d⟩ := e
  rw [Map.H_cl, Map.H_cl, cl_eq]
  exact ⟨j x, by simp [d,h.d]⟩

/-- Quasi-isomorphism -/
def Map.QI (f : Map σ P Q) := ∀ n, Function.Bijective (f.H n)

lemma Map.IsEqv.qi {f : Hom P P'} (h : f.IsEqv) : f.QI := by
  obtain ⟨g,i,j⟩ := h
  intro n
  exact Function.bijective_iff_has_inverse.mpr
    ⟨g.H n,fun x => by simpa using (i.H x).trans (id_H x),
      fun x => by simpa using (j.H x).trans (id_H x)⟩

lemma Map.QI.congr {f g : Map σ P Q} (h : f.QI) (e : f ≈ₕ g) : g.QI := by
  intro n
  rw [← LinearMap.ext (e.H (n := n))]
  exact h n

def Vanish (P : BComplex R) (n : ℤ) := ∀ a : P.H n, a = 0
def Acyclic (P : BComplex R) := ∀ n, P.Vanish n

lemma IsZero.acyclic (h : P.IsZero) : P.Acyclic := fun _ a => by simpa using Rel.H h a

lemma vanishes (h : ∀ x, P.p n x = 0) : P.Vanish n := by
  intro a
  obtain ⟨x,g,rfl⟩ := exists_cl a
  have e := g.deg.eq.symm.trans (h x)
  subst x
  rfl

lemma Cy.unshift (h : P.shift.Cy n x) : P.Cy (n+1) x :=
  ⟨h.deg, neg_eq_zero.mp h.d⟩

lemma Cy.shift (h : P.Cy (n+1) x) : P.shift.Cy n x :=
  ⟨h.deg, neg_eq_zero.mpr h.d⟩

@[simp] lemma shift_d (x) : P.shift.d x = -P.d x := rfl
@[simp] lemma shift_p (n x) : P.shift.p n x = P.p (n+1) x := rfl

def hs (P : BComplex R) (n : ℤ) : P.shift.H n ≃ₗ[R] P.H (n+1) :=
  LinearEquiv.ofLinearMap
    (clMap LinearMap.id (fun _ => Cy.unshift) fun z => ⟨-z,by simp⟩)
    (clMap LinearMap.id (fun _ => Cy.shift) fun z => ⟨-z,by simp⟩)
    (LinearMap.ext fun a => by obtain ⟨x,h,rfl⟩ := exists_cl a; rfl)
    (LinearMap.ext fun a => by obtain ⟨x,h,rfl⟩ := exists_cl a; rfl)

lemma hs_nat (f : Map σ P Q) (a) :
    f.H (n+1) (P.hs n a) = Q.hs n (f.shift.H n a) := by
  obtain ⟨x,h,rfl⟩ := exists_cl a
  rfl

end OAI.NumberTheory.Langlands.AG.BComplex
end
end

/-!
# Long exact sequence of a cone
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

open Function

@[simp] lemma cone_d (f : Hom A B) (b a) :
    (cone f).d (b,a) = (B.d b + f.m a, -A.d a) := rfl
@[simp] lemma cone_p (f : Hom A B) (i b a) :
    (cone f).p i (b,a) = (B.p i b, A.p (i+1) a) := rfl
@[simp] lemma inCone_m (f : Hom A B) (b) : (inCone f).m b = (b,0) := rfl
@[simp] lemma outCone_m (f : Hom A B) (x) : (outCone f).m x = x.2 := rfl

def Map.conn (h : Hom C A.shift) (n : ℤ) : C.H n →ₗ[R] A.H (n+1) :=
  (A.hs n).toLinearMap.comp (h.H n)

structure LES (f : Hom A B) (g : Hom B C) (h : Hom C A.shift) : Prop where
  at2 (n : ℤ) : Exact (f.H n) (g.H n)
  at3 (n : ℤ) : Exact (g.H n) (h.conn n)
  at1 (n : ℤ) : Exact (h.conn n) (f.H (n+1))

variable (f : Hom A B)

lemma les_cone : LES f (inCone f) (outCone f) where
  at2 n x := by
    constructor
    · obtain ⟨b,hb,rfl⟩ := exists_cl x
      rw [Map.H_cl]
      intro e
      obtain ⟨⟨d,a⟩,h,E⟩ := cl_eq_zero' e (n-1) (by omega)
      rw [Deg,cone_p,sub_add_cancel, Prod.mk.injEq] at h
      rw [cone_d,inCone_m,Prod.mk.injEq,neg_eq_zero] at E
      refine ⟨cl a ⟨h.2,E.2⟩, ?_⟩
      symm
      exact cl_eq.mpr ⟨d,eq_sub_of_add_eq E.1⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨a,h,rfl⟩ := exists_cl x
      rw [Map.H_cl,Map.H_cl]
      exact cl_eq_zero.mpr ⟨(0,a),by rw [inCone_m]; simp [h.d]⟩
  at3 n x := by
    constructor
    · obtain ⟨⟨b,a⟩,h,rfl⟩ := exists_cl x
      change cl a (h.map (outCone f)).unshift = 0 → _
      intro e
      obtain ⟨z,hz,rfl⟩ := cl_eq_zero' e n rfl
      have E : B.d b + f.m (A.d z) = 0 := congrArg Prod.fst h.d
      have g : B.Deg n b := congrArg Prod.fst h.deg
      refine ⟨cl (b+f.m z) ⟨g.add (hz.map f),by simp [E]⟩,?_⟩
      erw [Map.H_cl,cl_eq]
      exact ⟨(0,z),by rw [inCone_m]; exact Prod.ext (by simp) (by simp)⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨b,h,rfl⟩ := exists_cl x
      rfl
  at1 n x := by
    constructor
    · obtain ⟨a,h,rfl⟩ := exists_cl x
      rw [Map.H_cl]
      intro e
      obtain ⟨b,g,E⟩ := cl_eq_zero' e n rfl
      have i : (cone f).Cy n (-b,a) := ⟨Prod.ext g.neg h.deg, by simp [E,h.d]⟩
      exact ⟨cl _ i,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨⟨b,a⟩,h,rfl⟩ := exists_cl x
      have E : B.d b + f.m a = 0 := congrArg Prod.fst h.d
      change f.H _ (cl a (h.map (outCone f)).unshift) = 0
      erw [Map.H_cl,cl_eq_zero]
      exact ⟨-b, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right E⟩

variable {f} {g : Hom B C} {h : Hom C A.shift}

lemma Triangle.les (t : Triangle f g h) : LES f g h := by
  obtain ⟨e,d,i,j⟩ := t
  have u n x : g.H n x = e.H n ((inCone f).H n x) :=
    (i.H x).symm.trans (comp_H ..)
  have v n x : (outCone f).conn n x = h.conn n (e.H n x) :=
    congrArg (A.hs n) ((j.H x).symm.trans (comp_H ..))
  constructor
  · intro n x
    rw [u,map_eq_zero_iff _ (d.qi n).1]
    exact (les_cone f).at2 n x
  · intro n x
    obtain ⟨x,rfl⟩ := (d.qi n).2 x
    rw [← v,(les_cone f).at3 n]
    simp only [Set.mem_range, u, (d.qi n).1.eq_iff]
  · intro n x
    rw [(les_cone f).at1 n]
    simp only [Set.mem_range,v,(d.qi n).2.exists]

lemma LES.criterion (t : LES f g h) (n : ℤ) :
    C.Vanish n ↔ Surjective (f.H n) ∧ Injective (f.H (n+1)) := by
  constructor
  · intro i
    refine ⟨fun x => (t.at2 n x).mp (i _), (injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
    obtain ⟨y,rfl⟩ := (t.at1 n x).mp hx
    rw [i y,map_zero]
  · rintro ⟨s,i⟩ x
    obtain ⟨y,rfl⟩ := (t.at3 n x).mp (i (by rw [map_zero,t.at1 n]; exact ⟨_,rfl⟩))
    exact (t.at2 n y).mpr (s y)

lemma LES.acyclic (t : LES f g h) : C.Acyclic ↔ f.QI :=
  ⟨fun a n => ⟨by rw [← sub_add_cancel n 1]; exact ((t.criterion _).mp (a (n-1))).2, ((t.criterion _).mp (a n)).1⟩,
    fun q n => (t.criterion n).mpr ⟨(q _).2,(q _).1⟩⟩

lemma qi_iff : f.QI ↔ (cone f).Acyclic := (les_cone f).acyclic.symm

lemma five {M N P Q T : ModuleCat.{0} R} {M' N' P' Q' T' : ModuleCat.{0} S}
    {a : M →ₗ[R] N} {b : N →ₗ[R] P} {c : P →ₗ[R] Q} {d : Q →ₗ[R] T}
    {a' : M' →ₗ[S] N'} {b' : N' →ₗ[S] P'} {c' : P' →ₗ[S] Q'} {d' : Q' →ₗ[S] T'}
    {m : M →ₛₗ[σ] M'} {n : N →ₛₗ[σ] N'} {p : P →ₛₗ[σ] P'}
    {q : Q →ₛₗ[σ] Q'} {t : T →ₛₗ[σ] T'}
    (ab : Exact a b) (bc : Exact b c) (cd : Exact c d)
    (ab' : Exact a' b') (bc' : Exact b' c') (cd' : Exact c' d')
    (ha : ∀ x, n (a x) = a' (m x)) (hb : ∀ x, p (b x) = b' (n x))
    (hc : ∀ x, q (c x) = c' (p x)) (hd : ∀ x, t (d x) = d' (q x))
    (hm : Bijective m) (hn : Bijective n) (hq : Bijective q) (ht : Bijective t) :
    Bijective p := by
  constructor
  · refine (injective_iff_map_eq_zero p).mpr fun x hx => ?_
    obtain ⟨y,rfl⟩ := (bc x).mp (hq.1 (by simp [hc,hx]))
    obtain ⟨z,e⟩ := (ab' (n y)).mp (by rw [← hb,hx])
    obtain ⟨z,rfl⟩ := hm.2 z
    exact (ab y).mpr ⟨z,hn.1 ((ha z).trans e)⟩
  · intro x
    obtain ⟨y,hy⟩ := hq.2 (c' x)
    obtain ⟨z,rfl⟩ := (cd y).mp (ht.1 (by rw [hd,hy,map_zero]; exact (cd' _).mpr ⟨_,rfl⟩))
    obtain ⟨w,e⟩ := (bc' (x-p z)).mp (by rw [map_sub,← hc,hy,sub_self])
    obtain ⟨w,rfl⟩ := hn.2 w
    exact ⟨b w + z,by simp [hb,e]⟩

variable {A' B' C' : BComplex S} {f' : Hom A' B'} {g' : Hom B' C'} {h' : Hom C' A'.shift}

/-- Map of triangles -/
structure Ladder (f : Hom A B) (g : Hom B C) (h : Hom C A.shift)
    (f' : Hom A' B') (g' : Hom B' C') (h' : Hom C' A'.shift)
    (a : Map σ A A') (b : Map σ B B') (c : Map σ C C') : Prop where
  left : b.comp f ≈ₕ f'.comp a
  mid : c.comp g ≈ₕ g'.comp b
  last : a.shift.comp h ≈ₕ h'.comp c

variable {a : Map σ A A'} {b : Map σ B B'} {c : Map σ C C'}
variable (l : Ladder f g h f' g' h' a b c) (t : LES f g h) (s : LES f' g' h')
include l

lemma Ladder.cf (n : ℤ) (x) : b.H n (f.H n x) = f'.H n (a.H n x) :=
  (comp_H ..).symm.trans ((l.left.H x).trans (comp_H ..))

lemma Ladder.cg (n : ℤ) (x) : c.H n (g.H n x) = g'.H n (b.H n x) :=
  (comp_H ..).symm.trans ((l.mid.H x).trans (comp_H ..))

lemma Ladder.ch (n : ℤ) (x) : a.H (n+1) (h.conn n x) = h'.conn n (c.H n x) :=
  (hs_nat a _).trans (congrArg (A'.hs n)
    ((comp_H ..).symm.trans ((l.last.H x).trans (comp_H ..))))

include t s

lemma Ladder.qi_c (qa : a.QI) (qb : b.QI) : c.QI := by
  intro n
  exact five (t.at2 n) (t.at3 _) (t.at1 _) (s.at2 _) (s.at3 _) (s.at1 _)
    (l.cf _) (l.cg _) (l.ch _) (l.cf _) (qa _) (qb _) (qa _) (qb _)

lemma Ladder.qi_a (qb : b.QI) (qc : c.QI) : a.QI := by
  intro n
  rw [← sub_add_cancel n 1]
  exact five (t.at3 (n-1)) (t.at1 _) (t.at2 _) (s.at3 _) (s.at1 _) (s.at2 _)
    (l.cg _) (l.ch _) (l.cf _) (l.cg _) (qb _) (qc _) (qb _) (qc _)

lemma Ladder.qi_b (qc : c.QI) (qa : a.QI) : b.QI := by
  intro n
  rw [← sub_add_cancel n 1]
  exact five (t.at1 (n-1)) (t.at2 _) (t.at3 _) (s.at1 _) (s.at2 _) (s.at3 _)
    (l.ch _) (l.cf _) (l.cg _) (l.ch _) (qc _) (qa _) (qc _) (qa _)

end OAI.NumberTheory.Langlands.AG.BComplex
end
end

/-!
# Singles and quasi-isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {A B C D P P' : BComplex R} {Q Q' : BComplex S} {Z : BComplex T}
variable {n : ℤ}

open Function

variable {M : ModuleCat.{0} R} {N : ModuleCat.{0} S}

lemma single_vanish (M : ModuleCat.{0} R) (n i : ℤ) (h : i ≠ n) : (single M n).Vanish i :=
  vanishes (by simp [single, h])

lemma single_cy (M : ModuleCat.{0} R) (n : ℤ) (x) : (single M n).Cy n x :=
  ⟨by simp [Deg,single],rfl⟩

def singleH (M : ModuleCat.{0} R) (n : ℤ) : M ≃ₗ[R] (single M n).H n :=
  LinearEquiv.ofBijective
    (((single M n).cls n).comp (LinearMap.id.codRestrict _ (single_cy M n))) (by
      constructor
      · intro x y e
        obtain ⟨z,h⟩ := (cl_eq (h := single_cy M n x) (g := single_cy M n y)).mp e
        exact sub_eq_zero.mp h.symm
      · intro a
        obtain ⟨x,h,rfl⟩ := exists_cl a
        exact ⟨x,rfl⟩)

lemma singleH_nat (f : M →ₛₗ[σ] N) (n x) :
    (singleMap f n).H n (singleH M n x) = singleH N n (f x) := rfl

lemma h_bij_zero (f : Map σ P Q) (a : P.Vanish n) (b : Q.Vanish n) : Bijective (f.H n) :=
  ⟨fun x y _ => by rw [a x,a y],fun y => ⟨0,by rw [map_zero,b y]⟩⟩

variable {f : Map σ P Q} {g : Map τ Q Z}

lemma Map.QI.comp (hg : g.QI) (hf : f.QI) : (g.comp f).QI := by
  intro n
  have e : ⇑((g.comp f).H n) = g.H n ∘ f.H n := funext (comp_H g f)
  rw [e]
  exact (hg n).comp (hf n)

lemma Map.QI.cancel_left (hg : g.QI) (h : (g.comp f).QI) : f.QI := by
  intro n
  have e : ⇑((g.comp f).H n) = g.H n ∘ f.H n := funext (comp_H g f)
  exact ((hg n).of_comp_iff' _).mp (e ▸ h n)

lemma shift_hb_iff : Bijective (f.shift.H n) ↔ Bijective (f.H (n+1)) := by
  have e : (f.H (n+1)) ∘ (P.hs n) = Q.hs n ∘ f.shift.H n := funext (hs_nat f)
  rw [← (Q.hs n).bijective.of_comp_iff', ← e,(P.hs n).bijective.of_comp_iff]

lemma Map.QI.shift (h : f.QI) : f.shift.QI := fun _ => shift_hb_iff.mpr (h _)

end OAI.NumberTheory.Langlands.AG.BComplex
end
end
