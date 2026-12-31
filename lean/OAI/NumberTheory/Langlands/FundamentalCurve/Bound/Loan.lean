module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Inclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Unique
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffView

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
Transport of universality of the deck tag law to the small test site,
including torsors for metrizable groups. Here it is useful that we always
take coefficients in the same universes.

Given a torsor on small tests, we work on the site Loan of full tests
which borrow a frame from some small test. Comparisons between such
frames can be computed on any common refinement. This makes the loan
site a trivializing site for a transport. It presents the full site;
apply universality there to obtain a gauge, which then glues on small
tests.
-/

open TopologicalSpace

variable {k : Type} [CommRing k] {s : Size} {D : Display k}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Loan

structure Anchor (P : Sites.Torsor (small s D) G) (X : D.Test) where
  A : (small s D).Test
  a : X ⟶ val A
  p : P.obj A

variable (P : Sites.Torsor (small s D) G)
variable {X Y Z : D.Test}


/-- Full tests equipped with a borrowed frame. -/
def site : Display k where
  Obj A := Σ x : D.Obj A, Anchor P ⟨_,x⟩
  Arr x y := D.Arr x.1 y.1
  id x := D.id x.1
  comp := D.comp
  id_comp := D.id_comp
  comp_id := D.comp_id
  assoc := D.assoc
  proj := D.proj
  proj_id x := D.proj_id x.1
  proj_comp := D.proj_comp

def incl : DisplayMap (site P) D where
  data x := x.data.1
  map' f := f
  map_id' _ := rfl
  map_comp' _ _ := rfl
  base_map' _ := rfl

variable {P}

def borrow (X : D.Test) (u : Anchor P X) : (site P).Test :=
  ⟨_,X.data,u⟩

def Anchor.pull (u : Anchor P Y) (f : X ⟶ Y) : Anchor P X :=
  { u with a := f ≫ u.a }

lemma cartesian {X Y : (site P).Test} {f : X ⟶ Y} :
    Cartesian ((incl P).map f) ↔ Cartesian f :=
  ⟨fun h _ g => h ((incl P).map g),
    fun h Z g => h (show borrow Z (Y.data.2.pull g) ⟶ Y from g)⟩

instance [IsSite D] : IsSite (site P) where
  hasLift X _ p hp := by
    obtain ⟨y,g,h,e⟩ := IsSite.hasLift ((incl P).obj X) p hp
    exact ⟨⟨y,X.data.2.pull g⟩,g,cartesian.mp h,e⟩

variable [Refines s D]

instance [IsSite D] : IsDense (incl P) where
  cartesian _ := cartesian.mpr
  full f := Locally.all fun _ g => ⟨(incl P).map g ≫ f,rfl⟩
  faithful _ _ e := Locally.all fun _ g => congrArg (g ≫ ·) e
  cover X := by
    obtain ⟨_,a,h⟩ := Refines.hit (s := s) X
    have m := (CoverPreserving.of_isContinuous (send s D).functor (small s D).J D.J)
      |>.cover_preserve (P.inhabit (cut _ h))
    refine Locally.of_sieve (D.J.pullback_stable a m) ?_
    rintro Y g ⟨B,b,f,w,_⟩
    obtain ⟨p⟩ := Locally.holds w
    exact ⟨borrow Y ⟨B,f,p⟩,𝟙 Y,g, Category.id_comp _⟩

abbrev out (s : Size) (X : D.Test) := StructuredArrow X (send s D).functor

def Anchor.pt (u : Anchor P X) : out s X :=
  StructuredArrow.mk (Y := u.A) u.a

/-- Compare via any common small target. -/
def charge (u v : Anchor P X) {t : out s X} (p : t ⟶ u.pt) (q : t ⟶ v.pt) :
    C(X.base.space,G) :=
  (P.coord (P.res p.right u.p) (P.res q.right v.p)).comp (locMap t.hom)

omit [Refines s D] in
lemma refine_charge {u v : Anchor P X} {t r : out s X}
    (p : t ⟶ u.pt) (q : t ⟶ v.pt) (g : r ⟶ t) :
    charge u v p q = charge u v (g ≫ p) (g ≫ q) := by
  unfold charge
  change _ = (P.coord (P.res (g.right ≫ p.right) u.p)
    (P.res (g.right ≫ q.right) v.p)).comp _
  erw [P.res_comp, P.res_comp, P.coord_res, ← StructuredArrow.w g, locMap_comp]; rfl

lemma fair (u v : Anchor P X) :
    ∃ c, ∀ ⦃t : out s X⦄ (p : t ⟶ u.pt) (q : t ⟶ v.pt), c = charge u v p q := by
  obtain ⟨_,p,q,_⟩ := IsCofilteredOrEmpty.cone_objs u.pt v.pt
  refine ⟨charge u v p q, fun _ a b => ?_⟩
  obtain ⟨_,g,h,e,f⟩ := IsCofiltered.bowtie p a q b
  rw [refine_charge p q g, e, f, ← refine_charge]

def diff (u v : Anchor P X) : C(X.base.space,G) :=
  (fair u v).choose

lemma diff_eq (u v : Anchor P X)
    {B : (small s D).Test} (b : X ⟶ val B) (p : B ⟶ u.A) (q : B ⟶ v.A)
    (h : b ≫ valMap p = u.a) (g : b ≫ valMap q = v.a) :
    diff u v = (P.coord (P.res p u.p) (P.res q v.p)).comp (locMap (D := D) b) :=
  (fair u v).choose_spec (t := .mk (Y := B) b)
    (StructuredArrow.homMk p h) (StructuredArrow.homMk q g)

lemma pull_diff (u v : Anchor P Y) (f : X ⟶ Y) :
    diff (u.pull f) (v.pull f) = (diff u v).comp (locMap f) := by
  obtain ⟨t,p,q,_⟩ := IsCofilteredOrEmpty.cone_objs u.pt v.pt
  rw [diff_eq u v t.hom p.right q.right (StructuredArrow.w p) (StructuredArrow.w q)]
  erw [diff_eq _ _ (f ≫ t.hom) p.right q.right ?_ ?_,locMap_comp]
  · rfl
  · erw [Category.assoc]; exact congrArg (f ≫ ·) (StructuredArrow.w p)
  · erw [Category.assoc]; exact congrArg (f ≫ ·) (StructuredArrow.w q)

lemma triangle (u v w : Anchor P X) : diff u w = diff u v * diff v w := by
  obtain ⟨t,p,q,_⟩ := IsCofilteredOrEmpty.cone_objs u.pt v.pt
  obtain ⟨_,a,b,_⟩ := IsCofilteredOrEmpty.cone_objs t w.pt
  unfold diff
  rw [(fair u w).choose_spec (a ≫ p) b, (fair u v).choose_spec (a ≫ p) (a ≫ q),
    (fair v w).choose_spec (a ≫ q) b]
  unfold charge
  exact (congrArg (fun c => ContinuousMap.comp c _) (P.coord_mul _ _ _)).symm

set_option backward.isDefEq.respectTransparency false in
def law (P : Sites.Torsor (small s D) G) : TransLaw (site P) G where
  trans {X Y} f := diff (X := (incl P).obj X) X.data.2 (Y.data.2.pull ((incl P).map f))
  trans_id X x := by
    have e : X.data.2.pull ((incl P).map (𝟙 X)) = X.data.2 := by
      simp [Anchor.pull]; rfl
    rw [e]
    rw [diff_eq _ _ X.data.2.a (𝟙 _) (𝟙 _) (Category.comp_id _) (Category.comp_id _)]
    simp
  trans_comp {X Y Z} f g x := by
    let v := Y.data.2.pull ((incl P).map f)
    have e : Z.data.2.pull ((incl P).map (f ≫ g)) =
        (Z.data.2.pull ((incl P).map g)).pull ((incl P).map f) := by
      simp [Anchor.pull]
    rw [e,triangle _ v]
    unfold v
    erw [pull_diff]
    rfl

def token {A} (p : P.obj A) : (site P).Test :=
  borrow (val A) ⟨A,𝟙 _,p⟩

lemma token_law {A B} (p : P.obj A) (q : P.obj B) (f : A ⟶ B) :
    (law P).trans (show token p ⟶ token q from f) = P.coord p (P.res f q) := by
  let u : Anchor P (val A) := ⟨A,𝟙 _,p⟩
  let v : Anchor P (val B) := ⟨B,𝟙 _,q⟩
  change diff u (v.pull (valMap f)) = _
  rw [diff_eq u (v.pull (valMap f)) (𝟙 _) (𝟙 _) f (Category.id_comp _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)]
  simp [Anchor.pull,u,v]

end Loan

lemma glueFrame (P : Sites.Torsor D G) (T : TransLaw D G)
    (z : ∀ X, P.obj X → P.obj X)
    (e : ∀ ⦃X Y⦄ (f : X ⟶ Y) p q,
      P.res f (z Y q) = P.act (z X p) (T.trans f)) : Nonempty (P.Frame T) := by
  have one (X) : T.trans (𝟙 X) = 1 := by ext; simp
  have eq (X) (p q) : z X p = z X q := by
    simpa [one] using e (𝟙 X) q p
  have ex (X) : Nonempty (P.obj X) := by
    let R {Y} (f : Y ⟶ X) (t) := ∃ p, t = P.act (z Y p) (T.trans f)
    have h := existsUnique_glue P.isSheaf (@R)
      (Locally.mono (P.inhabit X) (by rintro _ _ ⟨p⟩; exact ⟨_,p,rfl⟩))
      (by
        rintro Y f _ ⟨q,rfl⟩ W g
        refine ⟨P.res g q,?_⟩
        change P.res g _ = _
        rw [P.res_act,e g (P.res g q), ← P.act_mul]
        congr 1
        ext; simp)
      (by rintro Y g _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; rw [eq Y p q])
    exact ⟨h.exists.choose⟩
  exact ⟨⟨fun X => z X (ex X).some, fun _ => e _ _ _⟩⟩

open Loan

set_option backward.isDefEq.respectTransparency false in
lemma viaLoan [Refines s D] (T : TransLaw D G) (P : Sites.Torsor (small s D) G)
    (h : (T.pull (incl P)).Hom (law P)) :
    Nonempty (P.Frame (T.pull (send s D))) := by
  let z {A} (p : P.obj A) : C(A.base.space,G) := h.val (token p)
  refine glueFrame _ _ (fun A p => P.act p (z p)) ?_
  intro A B f p q
  let u : token p ⟶ token q := f
  have w : z p * (T.pull (send s D)).trans f =
      P.coord p (P.res f q) * (z q).comp (locMap f) := by
    rw [← token_law]; ext x; exact h.natural u x
  rw [P.res_act, ← P.act_mul, w,P.act_mul,P.act_coord]

set_option backward.isDefEq.respectTransparency.types false in
omit [IsTopologicalGroup G] in
lemma section_extend [Refines s D] (T : TransLaw D G)
    {M : Type} [TopologicalSpace M] (A : ActOn G M)
    (t : (T.pull (send s D)).Section A) :
    ∃ z : T.Section A, ∀ X, z.val (val X) = t.val X := by
  have via {X : D.Test} {B B' : (small s D).Test}
      (a : X ⟶ val B) (p : B ⟶ B') x :
      A.ap (T.trans (a ≫ valMap p) x) (t.val B' (locMap (a ≫ valMap p) x)) =
        A.ap (T.trans a x) (t.val B (locMap a x)) := by
    rw [T.trans_comp,locMap_comp,A.ap_mul, ← t.natural p]
    rfl
  have ex (X : D.Test) :
      ∃ f : C(X.base.space,M), ∀ ⦃B⦄ (a : X ⟶ val B) x,
        f x = A.ap (T.trans a x) (t.val B (locMap a x)) := by
    obtain ⟨_,a,h⟩ := Refines.hit (s := s) X
    refine ⟨T.twist A a (t.val (cut _ h)), fun B b x => ?_⟩
    obtain ⟨_,g,p,q,h',u,v⟩ := Refines.pair a b h B.data.property
    rw [T.twist_apply,← u,← v]
    exact (via (B := cut _ h') (B' := cut _ h) g p x).trans (via (B := cut _ h') (B' := B) g q x).symm
  choose z hz using ex
  refine ⟨⟨z, ?_⟩, ?_⟩
  · intro X Y f x
    obtain ⟨_,b,h⟩ := Refines.hit (s := s) Y
    rw [hz Y (B := cut _ h) b, hz X (B := cut _ h) (f ≫ b)]
    simp
  · intro B
    change z _ = _
    ext x
    rw [hz _ (B := B) (𝟙 _)]
    simp

/-- A universal transport restricts to a universal transport. -/
theorem universal [Refines s D] [IsSite D] (T : TransLaw D G)
    (u : Universal T) : Universal (T.pull (send s D)) where
  fixed A t := by
    obtain ⟨z,hz⟩ := section_extend T A t
    obtain ⟨m,⟨f,v⟩,r⟩ := u.fixed A z
    refine ⟨m,⟨f,fun B x => by rw [← hz]; exact v _ _⟩,?_⟩
    rintro m' ⟨f',v'⟩
    refine r _ ⟨f',fun X x => ?_⟩
    obtain ⟨_,a,h⟩ := Refines.hit (s := s) X
    have e := z.natural (Y := val (cut _ h)) a x
    rw [hz,v',f'] at e
    exact e.symm
  versal P := by
    obtain ⟨w⟩ := (u.view (incl P).view).hasMap (T := law P)
    exact ⟨w.phi, viaLoan (T.push w.phi) P w.hom⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
