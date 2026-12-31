module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Node
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxColim

/-! # Stalks (germ groups) -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

variable {X Y Z P : Spc}

namespace Psh

variable (A : Psh X) (S : Site) (x : P ⟶ X)

abbrev germTransitions : Ab.Transitions (fun M : S.Nhd x => A.val M.u) :=
  fun f => A.res f.map f.over

lemma germSystem : System (A.germTransitions S x) where
  id _ _ := A.res_id _
  comp f g _ := (A.res_res _ _ f.over g.over _).symm

def stalk := System.obj (A.germSystem S x)

variable {S x}

def germ (M : S.Nhd x) : A.val M.u →+ A.stalk S x :=
  System.ι (A.germSystem S x) M

variable (S x)

lemma colim : Colim (A.germTransitions S x) A.germ :=
  System.colim (A.germSystem S x)

abbrev η : A.Ob →+ A.stalk S x :=
  A.germ (Nhd.self S x)

variable {S x}

lemma germ_res {M N : S.Nhd x} (f : M ⟶ N) (a) :
    A.germ N (A.res f.map f.over a) = A.germ M a :=
  (A.colim S x).w f a

lemma germ_ρ (M : S.Nhd x) (a) : A.germ M (A.ρ M.u a) = A.η S x a :=
  A.germ_res M.fromSelf a

lemma exists_germ (s : A.stalk S x) : ∃ M a, A.germ M a = s :=
  (A.colim S x).rep s

lemma germ_eq_zero (M : S.Nhd x) (a) :
    A.germ M a = 0 ↔ ∃ (N : S.Nhd x) (f : M ⟶ N), A.res f.map f.over a = 0 := by
  refine ⟨(A.colim S x).kill a, ?_⟩
  rintro ⟨N,f,h⟩
  rw [← A.germ_res f, h, map_zero]

lemma η_eq_zero (S : Site) (x : P ⟶ X) (a) :
    A.η S x a = 0 ↔ ∃ M : S.Nhd x, A.ρ M.u a = 0 := by
  constructor
  · intro h
    obtain ⟨M,f,hf⟩ := (A.germ_eq_zero (Nhd.self S x) a).mp h
    refine ⟨M, ?_⟩
    have h : f = M.fromSelf := Nhd.Hom.ext f.over
    subst f
    exact hf
  · rintro ⟨M,h⟩
    rw [← A.germ_ρ M, h, map_zero]

variable {A} {B C : Psh X} (S x)

def Hom.stalk (f : A.Hom B) : A.stalk S x →+ B.stalk S x :=
  (A.colim S x).lift (fun M => (B.germ M).comp (f.app M.u)) (by
    intro M N g a
    change B.germ N (f.app _ (A.res g.map g.over a)) = _
    rw [← f.res, B.germ_res]; rfl)

def Pair.stalk (p : A.Pair B C) : A.stalk S x →+ B.stalk S x →+ C.stalk S x :=
  (A.colim S x).pair (B.colim S x)
    (fun M => bi (fun a b => C.germ M (p.app M.u a b)) (by simp) (by simp))
    (by
      intro M N g a b
      change C.germ N (p.app _ (A.res g.map g.over a) (B.res g.map g.over b)) = _
      rw [← p.res, C.germ_res]; rfl)

variable {S x}

@[simp] lemma Hom.stalk_germ (f : A.Hom B) (M : S.Nhd x) (a) :
    f.stalk S x (A.germ M a) = B.germ M (f.app M.u a) := by
  rw [Hom.stalk, Colim.lift_apply]; rfl

@[simp] lemma Pair.stalk_germ (p : A.Pair B C) (M : S.Nhd x) (a b) :
    p.stalk S x (A.germ M a) (B.germ M b) = C.germ M (p.app M.u a b) := by
  rw [Pair.stalk, Colim.pair_apply]; rfl

end Psh

namespace Site

variable (S : Site) (x : P ⟶ X)

@[instance_reducible]
def stalk : Node X where
  obj A := A.stalk S x
  map {A B} := .mk' (Psh.Hom.stalk S x) fun f g => by
    ext s
    obtain ⟨_,_,rfl⟩ := A.exists_germ s
    simp
  pair {A B C} := .mk' (Psh.Pair.stalk S x) fun p q => by
    ext s t
    obtain ⟨_,_,_,rfl,rfl⟩ := (A.colim S x).rep₂ (B.colim S x) s t
    simp
  map_id A s := by
    obtain ⟨_,_,rfl⟩ := A.exists_germ s
    simp
  map_comp {A _ _} _ _ s := by
    obtain ⟨_,_,rfl⟩ := A.exists_germ s
    simp
  pre {A B _ _ _} _ _ _ s t := by
    obtain ⟨_,_,_,rfl,rfl⟩ := (A.colim S x).rep₂ (B.colim S x) s t
    simp
  post {A B _ _} _ _ s t := by
    obtain ⟨_,_,_,rfl,rfl⟩ := (A.colim S x).rep₂ (B.colim S x) s t
    simp

variable {S x}

def germ (M : S.Nhd x) :
    ((Node.sections M.U).along M.u).Hom (S.stalk x) where
  app A := A.germ M
  natural f a := f.stalk_germ M a
  pair p a b := (p.stalk_germ M a b).symm

end Site

namespace Psh

variable (A : Psh X) {S : Site} {x : P ⟶ X} {y : P ⟶ Y}

open NumberTheory.Langlands.AG.Space

def baseGerm (f : Y ⟶ X) (e : y ≫ f = x) (M : S.Nhd x) :
    A.val M.u →+ (A.pull f).stalk S y :=
  ((A.pull f).germ (M.pull f y e)).comp
    (A.res (pb.snd ..) (pb.condition ..).symm)

lemma baseGerm_eq (f : Y ⟶ X) (e : y ≫ f = x)
    (M : S.Nhd x) (N : S.Nhd y) (g : N.U ⟶ M.U)
    (w : g ≫ M.u = N.u ≫ f) (h : N.t ≫ g = M.t) (a) :
    A.baseGerm f e M a = (A.pull f).germ N (A.res g w a) := by
  rw [baseGerm, AddMonoidHom.comp_apply, ← (A.pull f).germ_res (M.fromPull e N g w h)]
  congr 1
  exact A.res_res (pb.snd ..) (pb.lift N.u g w.symm) (pb.condition ..).symm rfl a

variable (S) in
/-- Map on germs at y along a morphism to x. -/
def base (f : Y ⟶ X) (e : y ≫ f = x) :
    A.stalk S x →+ (A.pull f).stalk S y :=
  (A.colim S x).lift (A.baseGerm f e) fun M N g a =>
    let N' := N.pull f y e
    let p : N'.U ⟶ N.U := pb.snd f N.u
    have w : p ≫ N.u = N'.u ≫ f := (pb.condition ..).symm
    (congrArg ((A.pull f).germ N') (A.res_res _ p g.over w a)).trans
      (A.baseGerm_eq f e M N' (p ≫ g.map)
        (by rw [Category.assoc, g.over, w]) g.under _).symm

lemma base_germ (f : Y ⟶ X) (e : y ≫ f = x) (M : S.Nhd x)
    (N : S.Nhd y) (g : N.U ⟶ M.U)
    (w : g ≫ M.u = N.u ≫ f) (h : N.t ≫ g = M.t) (a) :
    A.base S f e (A.germ M a) = (A.pull f).germ N (A.res g w a) := by
  erw [base, Colim.lift_apply, A.baseGerm_eq f e M N g w h]

lemma base_germ_pull (f : Y ⟶ X) (e : y ≫ f = x) (M : S.Nhd x) (a) :
    A.base S f e (A.germ M a) = (A.pull f).germ (M.pull f y e)
      (A.res (pb.snd ..) (pb.condition ..).symm a) :=
  A.base_germ f e M _ _ _ rfl a

lemma base_η (f : Y ⟶ X) (e : y ≫ f = x) (a) :
    A.base S f e (A.η S x a) = (A.pull f).η S y (A.ρ f a) :=
  A.base_germ f e (Nhd.self _ _) (Nhd.self _ _) f rfl e a

lemma base_id (s : A.stalk S x) : A.base S (𝟙 X) (y := x) rfl s = s := by
  obtain ⟨M,a,rfl⟩ := A.exists_germ s
  exact (A.base_germ (𝟙 X) rfl M M (𝟙 _) rfl rfl a).trans
    (congrArg (A.germ M) (A.res_id a))

lemma base_base {z : P ⟶ Z} (f : Y ⟶ X) (g : Z ⟶ Y)
    (e : y ≫ f = x) (d : z ≫ g = y) (s : A.stalk S x) :
    (A.pull f).base S g d (A.base S f e s) =
    A.base S (g ≫ f) (by rw [← Category.assoc, d, e]) s := by
  obtain ⟨M,a,rfl⟩ := A.exists_germ s
  let N := M.pull f y e
  let L := N.pull g z d
  let p : N.U ⟶ M.U := pb.snd ..
  let q : L.U ⟶ N.U := pb.snd ..
  have wp : p ≫ M.u = N.u ≫ f := (pb.condition ..).symm
  have wq : q ≫ N.u = L.u ≫ g := (pb.condition ..).symm
  rw [A.base_germ _ e _ N p wp rfl,
    (A.pull f).base_germ _ d _ L q wq rfl]
  have w : (q ≫ p) ≫ M.u = L.u ≫ g ≫ f := by
    rw [Category.assoc, wp, ← Category.assoc, wq, Category.assoc]
  rw [A.base_germ _ _ M L (q ≫ p) w rfl]
  exact congrArg ((A.pull (g ≫ f)).germ L)
    (A.res_res p q wp (show q ≫ N.u ≫ f = L.u ≫ g ≫ f by
      rw [← Category.assoc, wq, Category.assoc]) a)

/-- Neighborhood base change is bijective along a chart. -/
lemma base_bijective {f : Y ⟶ X} (hf : S.Chart f) (e : y ≫ f = x) :
    Function.Bijective (A.base S f e) := by
  subst x
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro s h
    obtain ⟨M,a,rfl⟩ := A.exists_germ s
    rw [base_germ_pull] at h
    let N := M.pull f y rfl
    let p : N.U ⟶ M.U := pb.snd ..
    have w : p ≫ M.u = N.u ≫ f := (pb.condition ..).symm
    obtain ⟨L,g,hg⟩ := ((A.pull f).germ_eq_zero N _).mp h
    have w' : g.map ≫ N.u ≫ f = L.u ≫ f :=
      congrArg (· ≫ f) g.over
    let d : M ⟶ L.post hf := ⟨g.map ≫ p, by erw [Category.assoc, w]; exact w',
      congrArg (· ≫ p) g.under⟩
    exact (A.germ_eq_zero M a).mpr
      ⟨_, d, (A.res_res p g.map w w' a).symm.trans hg⟩
  · intro s
    obtain ⟨M,b,rfl⟩ := (A.pull f).exists_germ s
    refine ⟨A.germ (M.post hf) b, ?_⟩
    erw [A.base_germ _ _ _ M (𝟙 _) rfl rfl]
    exact congrArg _ (A.res_id b)

end Psh

def Site.stalkBase (S : Site) {x : P ⟶ X} {y : P ⟶ Y}
    (f : Y ⟶ X) (e : y ≫ f = x) :
    (S.stalk x).Hom ((S.stalk y).along f) where
  app A := A.base S f e
  natural {A B} g s := by
    obtain ⟨M,a,rfl⟩ := A.exists_germ s
    change (g.pull f).stalk S y _ = B.base S f e (g.stalk S x (A.germ M a))
    erw [Psh.Hom.stalk_germ, A.base_germ_pull, B.base_germ_pull, Psh.Hom.stalk_germ, g.res]
    rfl
  pair {A B C} p s t := by
    obtain ⟨M,a,b,rfl,rfl⟩ := (A.colim S x).rep₂ (B.colim S x) s t
    change C.base S f e (p.stalk S x (A.germ M a) (B.germ M b)) =
      (p.pull f).stalk S y (A.base S f e (A.germ M a)) (B.base S f e (B.germ M b))
    erw [Psh.Pair.stalk_germ, A.base_germ_pull, B.base_germ_pull, C.base_germ_pull,
      Psh.Pair.stalk_germ, p.res]
    rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
