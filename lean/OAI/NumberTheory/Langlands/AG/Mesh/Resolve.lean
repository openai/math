module

public import OAI.NumberTheory.Langlands.AG.Mesh.Basic
public import OAI.NumberTheory.Langlands.AG.BComplex.Resolve

/-!
# Diagram resolutions and triangles
-/
@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k]

namespace Mesh
open BComplex

variable {X Y Z : Mesh k} {M N : MD X} {P Q R S : CD X}

namespace CD

def shift (P : CD X) : CD X where
  obj x := (P.obj x).shift
  map a := (P.map a).shift
  comp a b := (P.comp a b).shift

def Hom.shift (f : P ⟶ Q) : P.shift ⟶ Q.shift :=
  ⟨fun x => (f.app x).shift, fun a => (f.nat a).shift⟩

def Hom.conn (f : P ⟶ Q.shift) (n : ℤ) : P.H n ⟶ Q.H (n+1) :=
  ⟨fun x => (f.app x).conn n, fun a v => (hs_nat (Q.map a) _).trans
    (congrArg _ ((f.H n).nat a v))⟩

def Triangle (P Q R : CD X) :=
  ∃ (f : P ⟶ Q) (g : Q ⟶ R) (h : R ⟶ P.shift), ∀ ⦃A⦄ (x : X.pt A),
    BComplex.Triangle (f.app x) (g.app x) (h.app x)

lemma Triangle.pull {P Q R : CD Y} (t : Triangle P Q R) (u : X.Map Y) :
    Triangle (P.pull u) (Q.pull u) (R.pull u) := by
  obtain ⟨f,g,h,t⟩ := t
  exact ⟨f.pull u,g.pull u,h.pull u,fun _ _ => t _⟩

def Resolution (P Q : CD X) := P.Perf ∧ ∃ f : P ⟶ Q, QI f

lemma resolution_self (hp : Perf P) : Resolution P P :=
  ⟨hp,𝟙 P,fun _ x => (isEqv_id (P.obj x)).qi⟩

lemma exists_resolution (p : ∀ ⦃A⦄ (x : X.pt A), (P.obj x).Res) :
    ∃ Q, Resolution Q P := by
  -- Choose entrywise
  have w : ∀ {A} (x : X.pt A), ∃ Q, ∃ i : BComplex.Hom Q (P.obj x), Q.IsPerf ∧ i.QI := by
    intro A x
    obtain ⟨Q,h,i,e⟩ := p x
    exact ⟨Q,i,h,e⟩
  choose Q i h e using @w
  have v : ∀ {A B} {φ : A ⟶ B} {x y} (a : X.arr φ x y), ∃ j : BComplex.Map (ring φ) (Q x) (Q y),
      (P.map a).comp (i x) ≈ₕ (i y).comp j :=
    fun a => (e _).lift (h _).projective _
  choose j d using @v
  refine ⟨⟨Q,j,fun a b => ?_⟩,@h,⟨i,d⟩,@e⟩
  exact (e _).cancel (h _).projective <|
    ((d b).symm.pre (j a)).trans <|
      ((d a).symm.post (P.map b)).trans <|
        ((P.comp a b).pre (i _)).trans (d _)

lemma QI.lift {i : Q ⟶ R} (e : QI i) (p : P.Perf) (f : P ⟶ R) :
    ∃ g : P ⟶ Q, ∀ ⦃A⦄ (x : X.pt A), f.app x ≈ₕ (i.app x).comp (g.app x) := by
  choose g d using fun {A} (x : X.pt A) => (e x).lift (p x).projective (f.app x)
  refine ⟨⟨g,fun a => ?_⟩,@d⟩
  exact (e _).cancel (p _).projective <|
    ((i.nat a).symm.pre (g _)).trans <|
      ((d _).symm.post (R.map a)).trans <|
        (f.nat a).trans ((d _).pre (P.map a))

lemma Resolution.shift (h : Resolution P Q) : Resolution P.shift Q.shift := by
  obtain ⟨p,i,e⟩ := h
  exact ⟨fun _ x => p x,i.shift,fun _ x => (e x).shift⟩

lemma Resolution.trans {j : Q ⟶ R} (h : Resolution P Q) (d : QI j) : Resolution P R := by
  obtain ⟨p,i,e⟩ := h
  refine ⟨p,i ≫ j,?_⟩
  intro A x
  have t := (d x).comp (e x)
  exact t

lemma Resolution.of_trans {j : Q ⟶ R} (h : Resolution P R) (d : QI j) : Resolution P Q := by
  obtain ⟨p,i,e⟩ := h
  obtain ⟨g,t⟩ := d.lift p i
  exact ⟨p,g,fun _ x => (d x).cancel_left ((e x).congr (t x))⟩

lemma Resolution.eqv (h : Resolution P R) (k : Resolution Q R) :
    ∃ f : P ⟶ Q, Eqv f := by
  obtain ⟨q,_,e⟩ := k
  obtain ⟨p,f,d⟩ := h.of_trans e
  exact ⟨f,fun _ x => (d x).eqv (p x).projective (q x).projective⟩

lemma Triangle.resolve {P' Q' R' : CD X} (t : Triangle P' Q' R')
    (rp : Resolution P P') (rq : Resolution Q Q') (rr : Resolution R R') : Triangle P Q R := by
  obtain ⟨p,a,u⟩ := rp
  obtain ⟨q,b,v⟩ := rq
  obtain ⟨r,c,w⟩ := rr
  obtain ⟨f,g,h,t⟩ := t
  obtain ⟨i,d⟩ := v.lift p (a ≫ f)
  obtain ⟨j,e⟩ := w.lift q (b ≫ g)
  have us : QI a.shift := fun _ x => (u x).shift
  obtain ⟨k,l⟩ := us.lift r (c ≫ h)
  exact ⟨i,j,k,fun _ x => Ladder.resolve ⟨(d x).symm,(e x).symm,(l x).symm⟩
    (t x) (p x) (q x) (r x) (u x) (v x) (w x)⟩

end CD

namespace MD

def single (M : MD X) (n : ℤ) : CD X where
  obj x := BComplex.single (M.obj x) n
  map a := singleMap (M.map a) n
  comp a b := rel_ext (M.comp a b)

def Hom.single (f : M ⟶ N) (n : ℤ) : M.single n ⟶ N.single n :=
  ⟨fun x => singleMap (f.app x) n, fun a => rel_ext (f.nat a)⟩

def unit (M : MD X) (n : ℤ) : M ⟶ (M.single n).H n :=
  ⟨fun x => (singleH (M.obj x) n).toLinearMap, fun _ _ => rfl⟩

lemma bij_unit (M : MD X) (n : ℤ) : Bij (M.unit n) := fun _ x => (singleH (M.obj x) n).bijective

lemma Bij.single {f : M ⟶ N} (h : Bij f) (n : ℤ) : CD.Eqv (f.single n) :=
  fun _ x => isEqv_of_bijective (h x)

def shift (M : MD X) (n : ℤ) : (M.single (n+1)).shift ⟶ M.single n :=
  ⟨fun _ => ⟨LinearMap.id,by simp [CD.shift,BComplex.shift,single,BComplex.single]; intros; rfl,
    by simp [CD.shift,BComplex.shift,single,BComplex.single]; intros; rfl⟩,fun _ => Rel.refl _⟩

lemma eqv_shift (M : MD X) (n : ℤ) : CD.Eqv (M.shift n) :=
  fun _ _ => isEqv_of_bijective Function.bijective_id

open Function

def SES (M N O : MD X) :=
  ∃ (f : M ⟶ N) (g : N ⟶ O), ∀ ⦃A⦄ (x : X.pt A), Injective (f.app x) ∧
    Exact (f.app x) (g.app x) ∧ Surjective (g.app x)

lemma SES.triangle {O : MD X} (t : SES M N O) (n : ℤ) :
    ∃ P, CD.Triangle (M.single n) (N.single n) P ∧ ∃ f : P ⟶ O.single n, CD.QI f := by
  obtain ⟨f,g,t⟩ := t
  have e {A} (x : X.pt A) : BComplex.SES ((f.single n).app x) ((g.single n).app x) :=
    ses_single (t x).1 (t x).2.1 (t x).2.2 n
  let P : CD X := {
    obj x := cone ((f.single n).app x)
    map a := coneMap (a := (M.single n).map a) (b := (N.single n).map a)
      (map_ext (f.nat a))
    comp a b := rel_ext fun _ => Prod.ext (N.comp a b _) (M.comp a b _)
  }
  refine ⟨P, ?_, ⟨fun x => (e x).q,fun a => rel_ext (fun _ => g.nat a _)⟩,fun _ x => (e x).qi⟩
  refine ⟨f.single n,⟨fun _ => inCone _,fun a => ?_⟩,⟨fun _ => outCone _,fun _ => Rel.refl _⟩,
    fun _ _ => ⟨_,isEqv_id _,Rel.refl _,Rel.refl _⟩⟩
  exact rel_ext (fun _ => Prod.ext rfl (map_zero (M.map a)))

end MD

namespace CD

def trunc (P : CD X) (n : ℤ) : CD X where
  obj x := (P.obj x).trunc n
  map a := (P.map a).trunc n
  comp a b := (P.comp a b).trunc n

def layer (P : CD X) (n : ℤ) : CD X where
  obj x := (P.obj x).layer n
  map a := (P.map a).layer n
  comp a b := (P.comp a b).layer n

def truncIn (P : CD X) (n : ℤ) : P.trunc n ⟶ P :=
  ⟨fun _ => BComplex.truncIn _ n, fun _ => Rel.refl _⟩

def layerQ (P : CD X) (n : ℤ) : P.layer n ⟶ (P.H n).single n :=
  ⟨fun _ => BComplex.layerQ _ n, fun a => Rel.of (layerQ_nat (P.map a) n).symm⟩

lemma qi_layerQ (P : CD X) (n : ℤ) : QI (P.layerQ n) := fun _ _ => layerQ_qi _ n

lemma trunc_triangle (P : CD X) (n : ℤ) :
    Triangle (P.trunc (n-1)) (P.trunc n) (P.layer n) := by
  refine ⟨⟨fun _ => step _ n,fun _ => Rel.refl _⟩,
    ⟨fun _ => inCone _,fun a => ?_⟩,⟨fun _ => outCone _,fun _ => Rel.refl _⟩,
    fun _ _ => ⟨_,isEqv_id _,Rel.refl _,Rel.refl _⟩⟩
  exact rel_ext (fun _ => Prod.ext rfl (map_zero ((P.trunc (n-1)).map a).m))

def Vanish (P : CD X) (n : ℤ) := (P.H n).Vanish
def Acyclic (P : CD X) := ∀ n, P.Vanish n
def Bounded (P : CD X) := ∃ l u : ℤ, ∀ n, n < l ∨ u < n → P.Vanish n

lemma decompose (p : CD X → Prop)
    (qi : ∀ {A B} (f : A ⟶ B), QI f → (p A ↔ p B))
    (triangle : ∀ {A B C}, Triangle A B C → p A → p C → p B)
    (acyclic : ∀ {A}, Acyclic A → p A)
    (P : CD X) (h : Bounded P) (t : ∀ n, p ((P.H n).single n)) : p P := by
  obtain ⟨l,u,b⟩ := h
  have d : QI (P.truncIn u) :=
    fun _ x => truncIn_qi (fun i h => b i (.inr h) x)
  suffices e : ∀ k : ℕ, ∀ n : ℤ, n+1 ≤ l+k → p (P.trunc n) from
    (qi _ d).mp (e (u+1-l).toNat u (by omega))
  intro k
  induction k with
  | zero =>
    intro n h
    apply acyclic
    intro i A x
    exact trunc_acyclic (fun j g => b j (.inl (by omega)) x) i
  | succ k ih =>
    intro n h
    exact triangle (P.trunc_triangle n) (ih _ (by omega)) ((qi _ (qi_layerQ _ _)).mpr (t n))

end CD
end Mesh
end OAI.NumberTheory.Langlands.AG
