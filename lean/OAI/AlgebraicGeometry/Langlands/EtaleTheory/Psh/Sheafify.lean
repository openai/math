module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cart
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pre

/-! # Sheafification -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

variable {S : Site} {X U V : Spc} {u : U ⟶ X}

namespace Psh

variable (A : Psh X) (S)

@[instance_reducible]
def shPre : Sh.Pre S X where
  pt p := (A.cart S).val p.x
  rule := fun _ u s => ∃ a, ∀ p, (A.cart S).r u p.x a = s p
  stable := by
    rintro _ _ _ _ ⟨a,h⟩ f
    exact ⟨_, fun p => ((A.cart S).r_r _ f p.x a).trans (h (p.map f))⟩
  zero _ := ⟨0, fun _ => map_zero _⟩
  sub := by
    rintro _ _ _ _ ⟨a,h⟩ ⟨b,k⟩
    exact ⟨a-b, fun p => (map_sub _ a b).trans (congrArg₂ (· - ·) (h p) (k p))⟩
  detect := by
    rintro _ u s ⟨a,h⟩ ⟨p,x⟩ e
    obtain ⟨⟨V,f,hf,t,rfl⟩,k⟩ := A.cart_zero (f := x) a ((h _).trans e)
    refine ⟨_, f, hf, ?_, ⟨p,t⟩, rfl⟩
    intro q
    exact (h (q.map f)).symm.trans <|
      ((A.cart S).r_r u f q.x a).symm.trans
        ((congrArg ((A.cart S).r _ q.x) k).trans (map_zero _))
  gen p a := by
    obtain ⟨probe,x⟩ := p
    obtain ⟨⟨_,u,hu,t,rfl⟩, b,rfl⟩ := A.exists_germ (x := x) a
    rw [show A.germ ⟨_,u,hu,t,rfl⟩ b =
      (A.cart S).r u t (A.germ (.last hu) b) from (A.cart_res (.last hu) b t).symm]
    refine Sh.Rule.Reach.mk (A := fun p => (A.cart S).val p.x)
      (s := fun p => (A.cart S).r u p.x (A.germ (.last hu) b)) hu ?_ ⟨probe,t⟩
    exact ⟨A.germ (.last hu) b,fun _ => rfl⟩

/-- The sheaf associated to the restriction of A to the small site. -/
@[instance_reducible]
def sh : Sh S X := (A.shPre S).sheaf

variable {S}

lemma cart_mem (a : (A.cart S).val u) :
    (A.sh S).Mem u (fun p => (A.cart S).r u p.x a) :=
  (A.shPre S).mem ⟨a, fun _ => rfl⟩

lemma cart_near {s} (h : (A.sh S).Mem u s) (p : S.Pt U) :
    p.Near (fun f => ∃ a, ∀ q : S.Pt _, (A.cart S).r (f ≫ u) q.x a = s (q.map f)) := h p

/-- Comparison to the sheafification. -/
def ι (S : Site) : (A.cart S).Hom (A.sh S).psh where
  app v := {
    toFun := fun a => ⟨fun p => (A.cart S).r v p.x a, A.cart_mem a⟩
    map_zero' := Subtype.ext (funext fun _ => map_zero _)
    map_add' := fun a b => Subtype.ext (funext fun _ => map_add _ a b) }
  natural v f a := Subtype.ext (funext fun p => ((A.cart S).r_r v f p.x a).symm)

/-- Evaluate a presheaf section on a chart at a point of the chart. -/
def eval (h : S.Chart u) (p : S.Pt U) : A.val u →+ (A.sh S).pt (p.map u) :=
  A.germ ((Nhd.last h).pre p.x)

lemma eval_germ (h : S.Chart u) (p : S.Pt U) (a : A.val u) :
    A.eval h p a = (A.cart S).r u p.x (A.germ (.last h) a) :=
  (A.cart_res (.last h) a _).symm

lemma eval_mem (h : S.Chart u) (a : A.val u) :
    (A.sh S).Mem u (fun p => A.eval h p a) := by
  simp_rw [eval_germ]
  exact A.cart_mem _

lemma eval_specialize (h : S.Chart u) (p : S.Pt U) (a : (A.cart S).val u) :
    A.eval h p (A.specialize S u a) = (A.cart S).r u p.x a := by
  rw [eval_germ]
  congr 1
  apply (A.specialize_bijective h).1
  erw [specialize_germ]
  exact A.res_id _

lemma eval_induction (P : ∀ p, (A.sh S).pt p → Prop)
    (hp : ∀ {V} (v : V ⟶ X) (h : S.Chart v) (q : S.Pt V) a,
      P (q.map v) (A.eval h q a)) :
    ∀ p x, P p x := by
  rintro ⟨probe,x⟩ b
  obtain ⟨⟨V,v,h,t,rfl⟩,a,rfl⟩ := A.exists_germ (x := x) b
  exact hp v h ⟨probe,t⟩ a

lemma eval_near (hu : S.Chart u) {s} (h : (A.sh S).Mem u s) (p : S.Pt U) :
    p.Near (fun f => ∃ hf : S.Chart (f ≫ u), ∃ a, ∀ q, A.eval hf q a = s (q.map f)) := by
  obtain ⟨_, f,hf,⟨a,e⟩,q⟩ := A.cart_near h p
  exact ⟨_, f,hf,⟨S.comp hf hu, _, fun q => (A.eval_specialize _ q a).trans (e q)⟩, q⟩

lemma eval_pull (hu : S.Chart u) {f : V ⟶ U} (hf : S.Chart (f ≫ u)) (q : S.Pt V)
    (a : A.val u) :
    A.eval hf q (A.r u f a) = A.eval hu (q.map f) a :=
  A.germ_res (show (Nhd.last hu).pre (q.x ≫ f) ⟶ (Nhd.last hf).pre q.x from
    ⟨f,rfl,rfl⟩) a

lemma res_eq_zero (f : V ⟶ U) {v} (e : f ≫ u = v) (a) :
    A.res f e a = 0 ↔ A.r u f a = 0 := by subst v; rfl

lemma eval_zero (hu : S.Chart u) (q : S.Pt U) (a : A.val u)
    (h : A.eval hu q a = 0) :
    q.Near (fun f => A.r u f a = 0) := by
  let M := (Nhd.last hu).pre q.x
  obtain ⟨N,g,e⟩ := (A.germ_eq_zero M a).mp h
  have e' : A.r u g.map a = 0 := by
    exact (A.res_eq_zero g.map g.over a).mp e
  refine ⟨_, _, Nhd.Hom.chart g, e', ⟨q.probe,N.t⟩, ?_⟩
  exact congrArg (Pt.mk q.probe) g.under

/-- Out of sheafification, test on chart sections. -/
def shDesc {G : Sh S X} (m : ∀ p, (A.sh S).pt p →+ G.pt p)
    (h : ∀ {U} (u : U ⟶ X) (hu : S.Chart u) a, G.Mem u (fun p => m _ (A.eval hu p a))) :
    (A.sh S).Hom G :=
  (A.shPre S).hom m (by
    rintro U u hu s ⟨a,e⟩
    have k := h u hu (A.specialize S u a)
    simp_rw [eval_specialize, e] at k
    exact k)

variable {A} {B C : Psh X}

def Hom.sh (f : A.Hom B) (S : Site) : (A.sh S).Hom (B.sh S) :=
  A.shDesc (fun p => f.stalk S p.x) (by
    intro U u hu a
    exact (congrArg ((B.sh S).Mem u)
      (funext fun p => f.stalk_germ ((Nhd.last hu).pre p.x) a)).mpr (B.eval_mem hu (f.app u a)))

lemma Hom.sh_eval (f : A.Hom B) (hu : S.Chart u) (p : S.Pt U) (a) :
    (f.sh S).pt (p.map u) (A.eval hu p a) = B.eval hu p (f.app u a) :=
  f.stalk_germ _ _

def Pair.sh (m : A.Pair B C) (S : Site) : (A.sh S).Pair (B.sh S) (C.sh S) where
  pt p := m.stalk S p.x
  mem {U u s t} hs ht := by
    apply (C.sh S).mem_local
    intro p
    have la := A.cart_near hs p
    have lb := B.cart_near ht p
    refine (la.and lb ?_ ?_).mono ?_
    · exact fun f h g => (A.shPre S).stable (f ≫ u) h g
    · exact fun f h g => (B.shPre S).stable (f ≫ u) h g

    · rintro _ f ⟨⟨a,h⟩,b,k⟩
      refine (C.shPre S).mem ⟨(m.cart S).app _ a b, fun q => ?_⟩
      exact ((m.cart S).natural _ q.x a b).trans
        (congrArg₂ (fun x y => m.stalk S _ x y) (h q) (k q))


lemma Pair.sh_eval (m : A.Pair B C) (hu : S.Chart u) (p : S.Pt U) (a b) :
    (m.sh S).pt (p.map u) (A.eval hu p a) (B.eval hu p b) =
      C.eval hu p (m.app u a b) :=
  m.stalk_germ _ _ _

variable (A)

def shBase (S : Site) (u : U ⟶ X) :
    ((A.sh S).pull u).Hom ((A.pull u).sh S) where
  pt p := A.base S u (y := p.x) rfl
  mem {V v s} hs := by
    apply ((A.pull u).sh S).mem_local
    intro p
    refine (A.cart_near (u := v ≫ u) hs p).mono ?_
    rintro _ f ⟨a,h⟩
    refine ((A.pull u).shPre S).mem ⟨(A.cartBase S u).app _ a, fun q => ?_⟩
    exact ((A.cartBase S u).natural (f ≫ v) q.x a).trans
      (congrArg (A.base S u (y := q.x ≫ f ≫ v) rfl) (h q))

lemma bijective_shBase (hu : S.Chart u) :
    (A.shBase S u).Bijective :=
  fun _ => A.base_bijective hu rfl

end Psh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
