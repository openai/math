module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic

/-!
# A Dieudonné module via additive functions on crystalline tests

We use a contravariant convention. In our applications G is a finite commutative
group scheme or semiabelian variety over a perfect field of characteristic p.
Heuristically D detects G[p^∞] by all coherent functions on the reductions; it
receives characters via logarithm, and is small by dévissage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.Crystal

def primary (p : Nat.Primes) (G : Type) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | ∃ n : ℕ, p.val ^ n • x = 0}
  zero_mem' := ⟨0,smul_zero _⟩
  neg_mem' := fun ⟨n,h⟩ => ⟨n,by rw [smul_neg,h,neg_zero]⟩
  add_mem' := fun ⟨m,h⟩ ⟨n,k⟩ => ⟨m+n,by
    rw [smul_add,pow_add]
    rw [mul_comm,mul_smul,h,smul_zero,zero_add,mul_comm,mul_smul,k,smul_zero]⟩

def primaryMap (p : Nat.Primes) {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    primary p G →+ primary p H :=
  (f.domRestrict (primary p G)).codRestrict (primary p H) (fun x =>
    let ⟨n,h⟩ := x.property
    ⟨n,(map_nsmul f _ x.val).symm.trans (by rw [h,map_zero])⟩)

variable {p : Nat.Primes} {A B X Y : Test p}

abbrev Pt (G : GS A.S) (a : A.Hom X) := primary p (G.pt a.s)

variable {G H K : GS A.S} {a : A.Hom X} {b : A.Hom Y}

/-- Extension of points to another test. -/
@[instance_reducible]
def pt (G : GS A.S) (i : X.Hom Y) (h : a.trans i = b) : Pt G a →+ Pt G b :=
  primaryMap p (G.map i.s (congrArg Test.Hom.s h))

@[instance_reducible]
def ap (f : G ⟶ H) (a : A.Hom X) : Pt G a →+ Pt H a :=
  primaryMap p (f.app _)

lemma ap_pt (f : G ⟶ H) (i : X.Hom Y) (h : a.trans i = b) (x : Pt G a) :
    ap f b (pt G i h x) = pt H i h (ap f a x) :=
  Subtype.ext (f.naturality i.s (congrArg Test.Hom.s h) x.val)

lemma pt_id (x : Pt G a) : pt G X.id (b := a) rfl x = x :=
  Subtype.ext (G.map_id ..)

lemma pt_pt {Z : Test p} {c : A.Hom Z}
    (i : X.Hom Y) (j : Y.Hom Z) (h : a.trans i = b) (k : b.trans j = c) (x : Pt G a) :
    pt G j k (pt G i h x) = pt G (i.trans j) (by subst b; exact k) x :=
  Subtype.ext (G.map_map ..)

/-- Contravariant Dieudonné module, using only p-power torsion. -/
structure D (A : Test p) (G : GS A.S) where
  app {X : Test p} (a : A.Hom X) : Pt G a →+ Val p X.R
  natural {X Y : Test p} (a : A.Hom X) (i : X.Hom Y) (x : Pt G a) :
    app (a.trans i) (pt G i rfl x) = Val.map p i.r (app a x)

namespace D

lemma naturality (d : D A G) (i : X.Hom Y) (h : a.trans i = b) (x : Pt G a) :
    d.app b (pt G i h x) = Val.map p i.r (d.app a x) := by
  subst b; exact d.natural a i x

@[ext (iff := false)]
lemma ext {d e : D A G}
    (h : ∀ {X} (a : A.Hom X) (x : Pt G a), d.app a x = e.app a x) : d = e := by
  cases d; cases e
  congr
  ext
  apply h

instance : Zero (D A G) := ⟨⟨fun _ => 0,fun _ _ _ => (map_zero _).symm⟩⟩

instance : Add (D A G) where
  add d e := ⟨fun a => d.app a + e.app a, fun a i x => by simp [natural]⟩

instance : Neg (D A G) where
  neg d := ⟨fun a => -d.app a, fun a i x => by simp [natural]⟩

instance : AddCommGroup (D A G) where
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _
  add_comm _ _ := ext fun _ _ => add_comm _ _
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul A.R (D A G) where
  smul r d := ⟨fun a => a.r r • d.app a, fun a i x => by
    change (a.trans i).r r • d.app _ _ = Val.map p i.r (a.r r • d.app a x)
    rw [Val.map_ring_smul, natural]
    rfl⟩

@[simp] lemma zero_app (a : A.Hom X) (x : Pt G a) : (0 : D A G).app a x = 0 := rfl
@[simp] lemma add_app (d e : D A G) (a : A.Hom X) (x : Pt G a) :
    (d+e).app a x = d.app a x + e.app a x := rfl
@[simp] lemma neg_app (d : D A G) (a : A.Hom X) (x : Pt G a) :
    (-d).app a x = -d.app a x := rfl
@[simp] lemma smul_app (r : A.R) (d : D A G) (a : A.Hom X) (x : Pt G a) :
    (r • d).app a x = a.r r • d.app a x := rfl

instance : Module A.R (D A G) where
  one_smul _ := ext fun _ _ => by simp
  mul_smul _ _ _ := ext fun _ _ => by simp [mul_smul]
  smul_zero _ := ext fun _ _ => by simp
  smul_add _ _ _ := ext fun _ _ => by simp
  add_smul _ _ _ := ext fun _ _ => by simp [add_smul]
  zero_smul _ := ext fun _ _ => by simp

def eval (a : A.Hom X) (x : Pt G a) : D A G →ₛₗ[a.r] Val p X.R where
  toFun d := d.app a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma sub_app (d e : D A G) (a : A.Hom X) (x : Pt G a) :
    (d-e).app a x = d.app a x - e.app a x := map_sub (eval a x) _ _

@[simp] lemma sum_app {ι : Type*} (d : ι → D A G) (s : Finset ι)
    (a : A.Hom X) (x : Pt G a) :
    (∑ i ∈ s, d i).app a x = ∑ i ∈ s, (d i).app a x := map_sum (eval a x) _ _

@[simp] lemma nsmul_app (n : ℕ) (d : D A G) (a : A.Hom X) (x : Pt G a) :
    (n • d).app a x = n • d.app a x := map_nsmul (eval a x) _ _

def bc (i : A.Hom B) : D A G →ₛₗ[i.r] D B (G.bc i.s) where
  toFun d := ⟨fun b => d.app (i.trans b), fun b j x => d.natural (i.trans b) j x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pull (f : G ⟶ H) : D A H →ₗ[A.R] D A G where
  toFun d := ⟨fun a => (d.app a).comp (ap f a),fun a i x => by
    simp only [AddMonoidHom.coe_comp,Function.comp_apply,ap_pt,natural]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma bc_app (i : A.Hom B) (d : D A G)
    (b : B.Hom X) (x : Pt (G.bc i.s) b) :
    (bc i d).app b x = d.app (i.trans b) x := rfl

@[simp] lemma pull_app (f : G ⟶ H) (d : D A H) (a : A.Hom X) (x : Pt G a) :
    (pull f d).app a x = d.app a (ap f a x) := rfl

@[simp] lemma pull_id (d : D A G) : pull (𝟙 G) d = d := rfl

lemma pull_comp (f : G ⟶ H) (g : H ⟶ K) (d : D A K) :
    pull (f ≫ g) d = pull f (pull g d) := rfl

lemma bc_pull (i : A.Hom B) (f : G ⟶ H) (d : D A H) :
    bc i (pull f d) = pull (f.bc i.s) (bc i d) := rfl

lemma pull_add (f g : G ⟶ H) (d : D A H) :
    pull (f+g) d = pull f d + pull g d :=
  ext fun a x => map_add (d.app a) (ap f a x) (ap g a x)

@[simp] lemma pull_zero (G : GS A.S) (d : D A H) :
    pull (0 : G ⟶ H) d = 0 :=
  ext fun a _ => map_zero (d.app a)

lemma pull_nsmul (n : ℕ) (f : G ⟶ H) (d : D A H) :
    pull (n • f) d = n • pull f d :=
  ext fun a x => by
    rw [nsmul_app]
    exact map_nsmul (d.app a) n (ap f a x)

lemma nsmul_eq_zero {n : ℕ} (h : n • 𝟙 G = 0) (d : D A G) : n • d = 0 := by
  rw [← pull_id d, ← pull_nsmul,h,pull_zero]

end D

/-- Local surjectivity on p-primary points of tests. -/
def Surj (f : G ⟶ H) : Prop :=
  ∀ {X} (a : A.Hom X) (y : Pt H a), ∃ (Y : Test p) (i : X.Hom Y),
    Test.Cover i ∧ ∃ x : Pt G (a.trans i), ap f _ x = pt H i rfl y

lemma Surj.bc {f : G ⟶ H} (h : Surj f) (j : A.Hom B) : Surj (f.bc j.s) :=
  fun a => h (j.trans a)

namespace D

lemma injective {f : G ⟶ H} (h : Surj f) : Function.Injective (pull f) := by
  intro d e hde
  ext X a y
  obtain ⟨Y,i,hi,x,hx⟩ := h a y
  apply hi.inj
  rw [← natural, ← natural, ← hx, ← pull_app, ← pull_app, hde]

lemma descend {f : G ⟶ H} (hf : Surj f) (d : D A G)
    (hd : ∀ {X} (a : A.Hom X) (x : Pt G a), ap f a x = 0 → d.app a x = 0) :
    ∃ e, pull f e = d := by
  have hex {X} (a : A.Hom X) (y : Pt H a) :
      ∃ z, ∀ {Y} (i : X.Hom Y) (x : Pt G (a.trans i)),
        ap f _ x = pt H i rfl y → Val.map p i.r z = d.app _ x := by
    obtain ⟨Z,j,hj,w,hw⟩ := hf a y
    obtain ⟨l,hl,h1⟩ := hj.split
    refine ⟨Val.map p l (d.app _ w), ?_⟩
    intro Y i x hx
    let q := Test.square i j hj.flat
    let b := (a.trans i).trans q.left
    have e : (a.trans j).trans q.right = b := congrArg a.trans q.comm.symm
    refine q.val_descend _ _ ?_ hl h1
    rw [← d.naturality q.left (show _ = b from rfl) x, ← d.naturality _ e w,
      ← sub_eq_zero, ← map_sub]
    apply hd
    rw [map_sub, ap_pt, ap_pt, hx, hw, pt_pt, pt_pt, sub_eq_zero]
    congr 2
    exact q.comm
  choose g hg using @hex
  have nat {X Y} (a : A.Hom X) (i : X.Hom Y) (y : Pt H a) :
      g (a.trans i) (pt H i rfl y) = Val.map p i.r (g a y) := by
    obtain ⟨Z,j,hj,x,hx⟩ := hf (a.trans i) (pt H i rfl y)
    apply hj.inj
    rw [hg _ _ _ x hx]
    rw [pt_pt] at hx
    refine (hg a y (i.trans j) x hx).symm.trans ?_
    obtain ⟨n,v,h⟩ := Val.exists_cls p (g a y)
    rw [← h,Val.map_cls,Val.map_cls,Val.map_cls]
    rfl
  have inv {X} (a : A.Hom X) (x : Pt G a) :
      g a (ap f a x) = d.app a x :=
    (Val.map_ring_id p _).symm.trans (hg _ _ X.id x (pt_id _).symm)
  have add {X} (a : A.Hom X) (y z : Pt H a) : g a (y+z) = g a y + g a z := by
    obtain ⟨Y,i,hi,x,hx⟩ := hf a y
    obtain ⟨Z,j,hj,w,hw⟩ := hf (a.trans i) (pt H i rfl z)
    apply hi.inj
    rw [map_add, ← nat, ← nat, ← nat,map_add,← hx]
    apply hj.inj
    rw [map_add, ← nat, ← nat, ← nat,map_add, ← hw, ← ap_pt, ← map_add,inv,inv,inv,map_add]
  exact ⟨⟨fun a => ⟨⟨g a,by simpa using inv a 0⟩,add a⟩,nat⟩,ext inv⟩

lemma exact_of {i : G ⟶ H} {f : H ⟶ K} (hf : Surj f)
    (h : ∀ {X} (a : A.Hom X), Function.Exact (ap i a) (ap f a)) :
    Function.Exact (pull f) (pull i) := by
  intro d
  constructor
  · intro hd
    apply descend hf d
    intro X a x hx
    obtain ⟨y,rfl⟩ := (h a x).mp hx
    rw [← pull_app,hd,zero_app]
  · rintro ⟨e,rfl⟩
    exact ext fun a x => by rw [pull_app,pull_app,(h a _).mpr ⟨x,rfl⟩,map_zero,zero_app]

instance : IsHausdorff (pIdeal p A.R) (D A G) := by
  constructor
  intro d hd
  ext X a x
  obtain ⟨n,hn⟩ := x.property
  specialize hd n
  rw [SModEq.sub_mem,sub_zero,pIdeal,Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists] at hd
  obtain ⟨e,_,rfl⟩ := hd
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    nsmul_app, ← map_nsmul, show _ • x = 0 from Subtype.ext hn,map_zero,zero_app]

section Coeff
variable {j : A.Hom B} (hj : Test.Flat j) {l : B.R →+ A.R} (hl : Test.Linear j l)

/-- In a test square X⊗B we evaluate on x coming from X and view it as a test under B. -/
def fromLeft (q : Test.Square a j) :
    Pt G a →+ Pt (G.bc j.s) q.right :=
  pt G q.left q.comm

variable (d : D B (G.bc j.s))

def along (q : Test.Square a j) : Pt G a →+ Val p q.out.R :=
  (d.app q.right).comp (fromLeft q)

def coeffAlong (q : Test.Square a j) (hl : Test.Linear j l) : Pt G a →+ Val p X.R :=
  (Val.map p (q.π hl)).comp (d.along q)

lemma coeffAlong_map (i : X.Hom Y) (q : Test.Square a j)
    (q' : Test.Square (a.trans i) j) (x : Pt G a) :
    d.coeffAlong q' hl (pt G i rfl x) = Val.map p i.r (d.coeffAlong q hl x) := by
  obtain ⟨k,kl,kr⟩ := q.descend (i.trans q'.left) q'.right q'.comm
  have h : d.along q' (pt G i rfl x) = Val.map p k.r (d.along q x) := by
    have ht : fromLeft q' (pt G i rfl x) = pt (G.bc j.s) k kr (fromLeft q x) := by
      change pt G _ _ (pt G _ _ _) =
        pt G k (show (j.trans q.right).trans k = j.trans q'.right from congrArg j.trans kr)
          (pt G _ _ x)
      rw [pt_pt,pt_pt]
      congr 2
      exact kl.symm
    exact (congrArg (d.app _) ht).trans (d.naturality k kr _)
  have hm (v : q.out.R) : q'.π hl (k.r v) = i.r (q.π hl v) := by
    induction v using q.ind with
    | pure y z =>
      rw [map_mul]
      change q'.π hl ((q.left.trans k).r y * (q.right.trans k).r z) = _
      rw [kl,kr,Test.Square.π_mul]
      change q'.π hl (q'.left.r (i.r y) * _) = _
      rw [Test.Square.π_mul,map_mul]
      rfl
    | add => simp [*]
  change Val.map p _ (d.along q' _) = Val.map p _ (Val.map p _ (d.along q _))
  rw [h]
  obtain ⟨n,v,h⟩ := Val.exists_cls p (d.along q x)
  simp [← h,hm]

/-- Extract a coefficient of a test-base-changed function by testing on tensors. -/
def coeff (hj : Test.Flat j) (hl : Test.Linear j l) :
    D B (G.bc j.s) →+ D A G where
  toFun d :=
    ⟨fun a => d.coeffAlong (Test.square a j hj) hl,
      fun _ i x => d.coeffAlong_map hl i _ _ x⟩
  map_zero' := ext fun a _ => map_zero (Val.map p ((Test.square a j hj).π hl))
  map_add' _ _ := ext fun a _ => map_add (Val.map p ((Test.square a j hj).π hl)) _ _

lemma coeff_app (x : Pt G a) :
    (coeff hj hl d).app a x =
      Val.map p ((Test.square a j hj).π hl) (d.along (Test.square a j hj) x) := rfl

lemma coeff_smul_bc (z : B.R) (e : D A G) :
    coeff hj hl (z • bc j e) = l z • e := by
  ext X a x
  let q := Test.square a j hj
  rw [coeff_app,smul_app]
  change Val.map p (q.π hl)
    (q.right.r z • e.app _ (pt G q.left q.comm x)) = _
  rw [naturality]
  obtain ⟨_,_,he⟩ := Val.exists_cls p (e.app a x)
  rw [← he, Val.map_cls, ← Val.cls_mul,Val.map_cls,mul_comm,
    Test.Square.π_mul,mul_comm,Val.cls_mul]

lemma along_ext {b' : B.Hom Y} {y : Pt (G.bc j.s) b'}
    (h : d.along (Test.square (j.trans b') j hj) y = 0) :
    d.app b' y = 0 := by
  let q := Test.square (j.trans b') j hj
  obtain ⟨u,hu,hv⟩ := q.descend Y.id b' rfl
  have he : pt (G.bc j.s) u hv (fromLeft q y) = y := by
    change pt G u (show (j.trans q.right).trans u = j.trans b' from congrArg j.trans hv)
      (pt G q.left q.comm y) = y
    rw [pt_pt]
    refine Eq.trans ?_ (pt_id (G := G) (a := j.trans b') y)
    congr 2
  rw [← he,naturality,show d.app _ _ = 0 from h,map_zero]

end Coeff
end D

end BSD.Common.Crystal

end OAI.NumberTheory.BirchSwinnertonDyer
