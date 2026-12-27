module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Slices.Clear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTheory

/-!
Simplicial objects (with maps for all vertex functions) and their
realization in Slices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

namespace Slices
variable {S T : Slices}

class Linear (S : Slices) (R : Type) [CommRing R] [∀ n, Module R (S.X n)] : Prop where
  col (n) : (S.X n).Linear R
  map {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) : (S.map f).Linear R

attribute [instance] Linear.col

variable (S) {R : Type} [CommRing R] [∀ n, Module R (S.X n)]

instance : Module R S.total :=
  (inferInstance : Module R (Internal.Carrier S))

theorem get_smul (n) (r : R) (x) : S.get n (r • x) = r • S.get n x := rfl

theorem atCol_smul (n) (r : R) (x) : S.atCol n (r • x) = r • S.atCol n x := by
  apply S.ext
  intro i
  by_cases h : i = n
  · subst i; simp [get_smul]
  · simp [get_smul, get_atCol_ne _ h]

theorem map_smul [S.Linear R] {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (r : R) (x) :
    S.map f (r • x) = r • S.map f x :=
  Linear.map f r x

theorem δ_smul [S.Linear R] (n) (r : R) (x) :
    S.δ n (r • x) = r • S.δ n x := by
  simp [δ_apply, map_smul, Finset.smul_sum, smul_comm _ r]

instance [S.Linear R] : S.total.Linear R where
  d_smul r x := S.ext (by
    rintro (_|i)
    · simp [get_d_zero, get_smul]
    · simp [get_d_succ, get_smul, δ_smul, smul_tw])
  part_smul _ _ _ := S.ext (by simp [get_smul])

theorem Start.total_linear {S : Slices} {A : DG} [Module R A] [∀ n, Module R (S.X n)]
    (s : Start A S) (h : s.base.Linear R) : s.total.Linear R := by
  intro r x; rw [s.total_apply, h r x, atCol_smul]
  rfl

theorem Hom.total_linear {S : Slices} [∀ n, Module R (S.X n)] [∀ n, Module R (T.X n)]
    (f : S.Hom T) (h : ∀ n, (f.app n).Linear R) : f.total.Linear R :=
  fun r x => T.ext fun n => h n r (S.get n x)

end Slices

open CategoryTheory

universe v v' u u'
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]

/-- A simplicial object augmented to X, also with operators for all
vertex functions. -/
structure Fan (X : C) where
  atN : ℕ → C
  base (n) : atN n ⟶ X
  map {m n : ℕ} : (Fin (m+1) → Fin (n+1)) → (atN n ⟶ atN m)
  unit {n} : map id = 𝟙 (atN n)
  comp {i j k : ℕ} (f : Fin (j+1) → Fin (k+1)) (g : Fin (i+1) → Fin (j+1)) :
    map (f ∘ g) = map f ≫ map g
  over {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) : map f ≫ base m = base n

namespace Fan
variable {X Y : C} (P : Fan X) (Q : Fan Y)

/-- Maps of simplicial objects over a given arrow. -/
structure Lift (a : X ⟶ Y) where
  arrow (n) : P.atN n ⟶ Q.atN n
  natural {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) :
    P.map f ≫ arrow m = arrow n ≫ Q.map f
  over (n) : P.base n ≫ a = arrow n ≫ Q.base n

variable {Q} {a : X ⟶ Y}

@[instance_reducible]
def via (F : C ⥤ D) : Fan (F.obj X) where
  atN n := F.obj (P.atN n)
  map f := F.map (P.map f)
  base n := F.map (P.base n)
  unit := by intro; rw [unit, F.map_id]
  comp f g := by rw [comp,F.map_comp]
  over f := by rw [← F.map_comp,P.over]

@[instance_reducible]
def Lift.via {P} (b : Lift P Q a) (F : C ⥤ D) :
    Lift (P.via F) (Q.via F) (F.map a) where
  arrow n := F.map (b.arrow n)
  natural f := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, b.natural]
  over n := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, b.over]

/-- Evaluate by a contravariant cochain theory. -/
@[instance_reducible]
def slices (T : Theory C) : Slices where
  X n := T.obj (P.atN n)
  map f := T.pull (P.map f)
  unit x := by rw [P.unit, T.pull_id]
  comp _ _ _ := by rw [P.comp, T.pull_comp]

theorem slices_via (F : C ⥤ D) (T : Theory D) :
    (P.via F).slices T = P.slices (T.pre F) := rfl

variable (T : Theory C) {U V : Theory C}

theorem slices_X (n) : (P.slices T).X n = T.obj (P.atN n) := rfl

theorem slices_map {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) :
    (P.slices T).map f = T.pull (P.map f) := rfl

theorem positive (h : ∀ x, (T.obj x).GE 0) : (P.slices T).Positive :=
  fun _ => h _

/-- Augmentation into the total resolution. -/
@[instance_reducible]
def start : Slices.Start (T.obj X) (P.slices T) where
  base := T.pull (P.base 0)
  δ_base x := by
    simp [Slices.δ_apply, Fin.sum_univ_two, slices_map]
    apply add_neg_eq_zero.mpr
    have pull_base (f : Fin 1 → Fin 2) :
        T.pull (P.map f) (T.pull (P.base 0) x) = T.pull (P.base 1) x := by
      rw [← T.pull_comp, P.over]
    exact (pull_base Fin.succ).trans (pull_base (Fin.succAbove 1)).symm

abbrev aug := (P.start T).total

theorem aug_apply (x) : P.aug T x = (P.slices T).atCol 0 (T.pull (P.base 0) x) := rfl

theorem first_aug (x) : (P.slices T).first (P.aug T x) = T.pull (P.base 0) x :=
  Slices.get_atCol ..

theorem aug_via (F : C ⥤ D) (T : Theory D) :
    (P.via F).aug T = P.aug (T.pre F) := rfl

variable {T}

@[instance_reducible]
def switch (e : T.Hom U) : (P.slices T).Hom (P.slices U) where
  app n := e.app (P.atN n)
  natural f x := e.natural (P.map f) x

theorem switch_app (e : T.Hom U) (n) : (P.switch e).app n = e.app (P.atN n) := rfl

theorem switch_aug (e : T.Hom U) (x) :
    (P.switch e).total (P.aug T x) = P.aug U (e.app X x) := by
  rw [aug_apply, aug_apply, Slices.Hom.total_atCol, switch_app]
  exact congrArg ((P.slices U).atCol 0) (e.natural (P.base 0) x)

@[instance_reducible]
def pair (p : T.Pair U V) : (P.slices T).Pair (P.slices U) (P.slices V) where
  app n := p.app (P.atN n)
  natural f x y := p.natural (P.map f) x y

theorem pair_app (p : T.Pair U V) (n) : (P.pair p).app n = p.app (P.atN n) := rfl

theorem pair_aug (p : T.Pair U V) (x y) :
    (P.pair p).total (P.aug T x) (P.aug U y) = P.aug V (p.app X x y) := by
  rw [aug_apply,aug_apply,aug_apply,Slices.Pair.total_atCol_zero,pair_app]
  exact congrArg ((P.slices V).atCol 0) (p.natural (P.base 0) x y).symm

variable {P}

namespace Lift
variable (b : P.Lift Q a) (T : Theory C)

@[instance_reducible]
def pull : (Q.slices T).Hom (P.slices T) where
  app n := T.pull (b.arrow n)
  natural f x := by
    rw [slices_map, slices_map]
    exact (T.pull_comp _ _ x).symm.trans ((congrArg (fun g => T.pull g x)
      (b.natural f).symm).trans (T.pull_comp _ _ x))

theorem pull_app (n) : (b.pull T).app n = T.pull (b.arrow n) := rfl

theorem pull_aug (x) :
    (b.pull T).total (Q.aug T x) = P.aug T (T.pull a x) := by
  rw [aug_apply, aug_apply, Slices.Hom.total_atCol, pull_app]
  apply congrArg ((P.slices T).atCol 0)
  exact (T.pull_comp _ _ x).symm.trans ((congrArg (fun g => T.pull g x)
    (b.over 0).symm).trans (T.pull_comp _ _ x))

theorem switch_pull {T} (e : T.Hom U) (x) :
    (P.switch e).total ((b.pull T).total x) =
      (b.pull U).total ((Q.switch e).total x) :=
  Slices.ext _ (fun n => e.natural (b.arrow n) ((Q.slices T).get n x))

end Lift

section Linear
variable (P T) (R : Type) [CommRing R] [∀ x, Module R (T.obj x)]

instance (n) : Module R ((P.slices T).X n) :=
  (inferInstance : Module R (T.obj (P.atN n)))

variable [T.Linear R]

instance : (P.slices T).Linear R where
  col n := (inferInstance : (T.obj (P.atN n)).Linear R)
  map f := T.pull_linear R (P.map f)

theorem aug_linear : (P.aug T).Linear R :=
  (P.start T).total_linear (T.pull_linear R (P.base 0))

theorem Lift.pull_linear {P} (b : Lift P Q a) :
    (b.pull T).total.Linear R :=
  (b.pull T).total_linear (fun n => T.pull_linear R (b.arrow n))

end Linear

end Fan

/-! Reading through a roof of DG complexes. -/
namespace Lens
variable {A B H : DG} {f : A.Hom H} {g : B.Hom H}

/-- Go forward along f then invert g. -/
def read (f : A.Hom H) {g : B.Hom H} (h : g.QI) : A.H.Hom B.H :=
  (g.H.inverse₀ h).comp f.H

theorem test_read (f : A.Hom H) (h : g.QI) (x) :
    g.H (read f h x) = f.H x :=
  g.H.apply_inverse₀ ..

theorem read_eq (h : g.QI) {x y} : read f h x = y ↔ f.H x = g.H y := by
  rw [← h.injective.eq_iff,test_read]

theorem read_classes (h : g.QI) {x y} (hx : A.Cycle x) (hy : B.Cycle y) :
    read f h (A.cl x hx) = B.cl y hy ↔ H.Boundary (f x - g y) := by
  rw [read_eq,f.H_cl,g.H_cl,DG.cl_eq]

theorem read_linear {R : Type} [CommRing R]
    [Module R A] [A.Linear R] [Module R B] [B.Linear R]
    [Module R H] [H.Linear R]
    (h : g.QI) (hf : f.Linear R) (hg : g.Linear R) :
    (read f h).Linear R := by
  intro r x
  rw [read_eq,hf.H.map_smul,hg.H.map_smul,test_read]
  rfl

theorem read_natural {A' B' H' : DG} {f' : A'.Hom H'} {g' : B'.Hom H'} {k : ℤ}
    (h : g.QI) (h' : g'.QI)
    {a : A.Hom A' k} {b : B.Hom B' k} (m : H.Hom H' k)
    (hf : ∀ x, m (f x) = f' (a x)) (hg : ∀ y, m (g y) = g' (b y)) (x) :
    read f' h' (a.H x) = b.H (read f h x) := by
  rw [read_eq, ← DG.Hom.H_comm hf, ← DG.Hom.H_comm hg,test_read]

theorem read_via {H' : DG} {f' : A.Hom H'} {g' : B.Hom H'}
    (h : g.QI) (h' : g'.QI) (m : H.Hom H')
    (hf : ∀ x, m (f x) = f' x) (hg : ∀ y, m (g y) = g' y) (x) :
    read f' h' x = read f h x := by
  simpa using read_natural h h' (f := f) (f' := f') (a := A.id) (b := B.id) m hf hg x

private theorem pair_comm (p : A.Pair A A) (q : H.Pair H H)
    (hf : ∀ x y, q (f x) (f y) = f (p x y)) (x y) :
    q.H (f.H x) (f.H y) = f.H (p.H x y) := by
  obtain ⟨x,_,rfl⟩ := A.exists_cl x
  obtain ⟨y,_,rfl⟩ := A.exists_cl y
  simpa only [DG.Hom.H_cl, DG.Pair.H_cl] using DG.cl_congr (hf x y)

theorem read_pair (h : g.QI) {p : A.Pair A A} {q : B.Pair B B} (m : H.Pair H H)
    (hf : ∀ x y, m (f x) (f y) = f (p x y))
    (hg : ∀ x y, m (g x) (g y) = g (q x y)) (x y) :
    read f h (p.H x y) = q.H (read f h x) (read f h y) := by
  rw [read_eq,←pair_comm _ _ hf, ←pair_comm _ _ hg,test_read,test_read]

end Lens

namespace Slices

variable {S T : Slices} {A B : DG}

theorem Positive.ge (p : S.Positive) : S.total.GE 0 :=
  fun _ hk _ hx => S.ext fun _ => (p.zero hx (by omega)).trans (map_zero _).symm

theorem Positive.no_boundary (p : S.Positive) {x} {k : ℤ} (hk : k ≤ 0)
    (dx : S.total.Deg k x) (hx : S.total.Boundary x) : x = 0 := by
  obtain ⟨z,dz,rfl⟩ := hx.lift_deg dx
  rw [p.ge (by omega) dz,map_zero]

/-- A model for the vertical degree zero cycles complex. -/
structure Bottom (f : A.Hom S.total) : Prop where
  positive : S.Positive
  injective : Function.Injective f
  ground (x) : S.Ground (f x)
  onto : ∀ x, S.Ground x → ∃ a, f a = x

namespace Bottom
variable {f : A.Hom S.total} (h : Bottom f)
include h

theorem of_boundary {a} {y} (hy : S.Ground y) (e : S.total.d y = f a) : A.Boundary a := by
  obtain ⟨b,rfl⟩ := h.onto y hy
  exact ⟨b,h.injective ((f.d_apply₀ _).symm.trans e)⟩

/-- Injectivity of the edge map through degree one. -/
theorem low {x} {k : ℤ} (hk : k ≤ 1) (dg : A.H.Deg k x) (z : f.H x = 0) : x = 0 := by
  obtain ⟨x,c,d,rfl⟩ := dg.exists_cl
  rw [f.H_cl,DG.cl_eq_zero] at z
  rw [DG.cl_eq_zero]
  rcases lt_or_eq_of_le hk with l|rfl
  · have : x = 0 := h.injective
      ((h.positive.no_boundary (by omega) (f.deg₀ d) z).trans (map_zero _).symm)
    simp [this]
  · obtain ⟨y,dy,e⟩ := z.lift_deg (f.deg₀ d)
    exact h.of_boundary (h.positive.of_zero dy (e.symm ▸ h.ground x)) e

theorem vanishes {x} {k : ℤ} (hk : k ≠ 0) (dg : A.H.Deg k x) :
    S.first.H (f.H x) = 0 := by
  obtain ⟨x,c,d,rfl⟩ := dg.exists_cl
  rw [f.H_cl,S.first.H_cl,DG.cl_eq_zero,(h.ground x).first_zero (f.deg₀ d) hk]
  simp

/-- Degree one image contains kernel of restriction. -/
theorem lift {x} (dg : S.total.H.Deg 1 x) (z : S.first.H x = 0) :
    ∃ a, A.H.Deg 1 a ∧ f.H a = x := by
  obtain ⟨x,c,d,rfl⟩ := dg.exists_cl
  rw [S.first.H_cl,DG.cl_eq_zero] at z
  obtain ⟨y,hy,dy,e⟩ := h.positive.correct d (c.eq.symm ▸ S.ground_zero) z
  obtain ⟨a,rfl⟩ := h.onto y hy
  have ca : A.Cycle a := h.injective (by
    simpa [c.eq] using e.cycle.eq)
  have da : A.Deg 1 a := h.injective (by rw [← f.part_apply₀,dy.eq])
  exact ⟨_,da.cl ca,(f.H_cl ..).trans ((DG.cl_eq ..).mpr e)⟩

/-- Degree two kernel elements each vanish in every refinement killing one
given degree one class of column zero. -/
theorem refine_two {x} (dx : A.H.Deg 2 x) (z : f.H x = 0) :
    ∃ e, (S.X 0).H.Deg 1 e ∧
    ∀ {T : Slices} {B : DG} {g : B.Hom T.total}, Bottom g →
     ∀ (k : S.Hom T) (a : A.Hom B),
       (∀ i, k.total (f i) = g (a i)) →
       (k.app 0).H e = 0 → a.H x = 0 := by
  obtain ⟨x,c,d,rfl⟩ := dx.exists_cl
  rw [f.H_cl,DG.cl_eq_zero] at z
  obtain ⟨y,dy,u⟩ := z.lift_deg (f.deg₀ d)
  have hy : S.Ground (S.total.d y) := u.symm ▸ h.ground x
  have d₁ : S.total.Deg 1 y := dy
  refine ⟨_,(S.first.deg₀ d₁).cl (hy.first_cycle d₁), ?_⟩
  intro T B g hg k a comm hz
  rw [(k.app 0).H_cl,DG.cl_eq_zero] at hz
  have m : T.total.d (k.total y) = g (a x) := by rw [k.total.d_apply₀,u,comm]
  obtain ⟨v,hv,_,he⟩ := hg.positive.correct (k.total.deg₀ d₁)
    (by rw [m]; exact hg.ground _) hz
  rw [a.H_cl,DG.cl_eq_zero]
  apply hg.of_boundary hv
  exact sub_eq_zero.mp (by rw [← m, ← map_sub]; exact he.cycle)

end Bottom

open Lens

/-- In degree one a match in cohomology can be witnessed on columns zero
and one by a single primitive in column zero. -/
theorem witness {f : A.Hom S.total} (h : Bottom f)
    {g : Start B S} (hg : g.total.QI)
    {x y} (dx : A.Deg 1 x) (dy : B.Deg 1 y)
    {cx : A.Cycle x} {cy : B.Cycle y}
    (e : read f hg (A.cl x cx) = B.cl y cy) :
    ∃ b, (S.X 0).Deg 0 b ∧ g.base y = - (S.X 0).d b ∧ S.δ 0 b = S.get 1 (f x) := by
  rw [read_classes] at e
  obtain ⟨v,dv,u⟩ := e.lift_deg ((f.deg₀ dx).sub (g.total.deg₀ dy))
  refine ⟨S.get 0 v,S.deg_iff.mp dv 0,?_,?_⟩
  · rw [← S.get_d_zero, u, map_sub, (h.ground x).off (f.deg₀ dx) (by decide),
        zero_sub, neg_neg, Start.total_apply, get_atCol]
  · have w := congrArg (S.get 1) u
    rw [S.get_d_succ, h.positive.zero dv (by decide), map_zero, tw_zero,
        zero_add, map_sub, Start.total_apply, S.get_atCol_ne (by decide), sub_zero] at w
    exact w

end Slices

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
