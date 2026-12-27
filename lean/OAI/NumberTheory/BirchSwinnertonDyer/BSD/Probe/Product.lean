module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheaf
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Pointwise products

Explicit binary and family products. For `pi`, the probe's universe
is written `max u v` with `v` the indexing level. If universe inference
needs help, specify `pi.{u,v}`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe

universe u v

variable {P : Probe.{u}} {Q : Probe.{max u v}} {ι : Type v}

namespace Pre

variable {X Y : P.Pre} {U : P.C}

theorem IsSheaf.glue_map (h : Y.IsSheaf) (m : Hom X Y)
    (p : ∀ {V}, (V ⟶ U) → X V → Prop)
    (stable : ∀ {V} (f : V ⟶ U) (x : X V), p f x →
      ∀ {W} (g : W ⟶ V), p (g ≫ f) (X.res g x))
    (uniq : ∀ {V} (f : V ⟶ U) (x y : X V), p f x → p f y → x = y)
    (loc : Loc (fun {V} (f : V ⟶ U) => ∃ x, p f x)) :
    ∃ y : Y U, ∀ {V} (f : V ⟶ U) x, p f x → Y.res f y = m x := by
  obtain ⟨y,hy⟩ := h.glue (fun f y => ∃ x, p f x ∧ m x = y)
    (by rintro V f y ⟨x,hx,rfl⟩ W g; exact ⟨_,stable _ _ hx _,(m.natural ..).symm⟩)
    (by rintro V f _ _ ⟨x,hx,rfl⟩ ⟨x',hx',rfl⟩; rw [uniq _ _ _ hx hx'])
    (loc.mono (by rintro V f ⟨x,hx⟩; exact ⟨_,x,hx,rfl⟩))
  exact ⟨y,fun f x hx => hy _ _ ⟨x,hx,rfl⟩⟩

@[instance_reducible] def prod (X Y : P.Pre) : P.Pre where
  val U := X U × Y U
  res f x := (X.res f x.1, Y.res f x.2)
  res_id := by simp
  res_comp := by simp

def fst (X Y : P.Pre) : Hom (X.prod Y) X := ⟨Prod.fst, fun _ _ => rfl⟩

def snd (X Y : P.Pre) : Hom (X.prod Y) Y := ⟨Prod.snd, fun _ _ => rfl⟩

theorem IsSheaf.prod (hx : X.IsSheaf) (hy : Y.IsSheaf) : (X.prod Y).IsSheaf where
  sep h := Prod.ext (hx.sep (h.mono fun _ => congrArg Prod.fst))
    (hy.sep (h.mono fun _ => congrArg Prod.snd))
  glue p s u l := by
    obtain ⟨x,ex⟩ := hx.glue_map (fst X Y) p s u l
    obtain ⟨y,ey⟩ := hy.glue_map (snd X Y) p s u l
    exact ⟨(x,y),fun _ _ hz => Prod.ext (ex _ _ hz) (ey _ _ hz)⟩

@[instance_reducible] def pi (F : ι → Q.Pre) : Q.Pre where
  val U := ∀ i, F i U
  res f x i := (F i).res f (x i)
  res_id := by simp
  res_comp := by simp

def proj (F : ι → Q.Pre) (i : ι) : Hom (pi F) (F i) := ⟨fun x => x i, fun _ _ => rfl⟩

theorem IsSheaf.pi {F : ι → Q.Pre} (h : ∀ i, (F i).IsSheaf) : (pi F).IsSheaf where
  sep e := funext fun i => (h i).sep (e.mono fun _ he => congrFun he i)
  glue p s u l := by
    choose x ex using fun i => (h i).glue_map (proj F i) p s u l
    exact ⟨x,fun _ _ hz => funext fun i => ex i _ _ hz⟩

end Pre

namespace PreAb

@[instance_reducible] def prod (X Y : P.PreAb) : P.PreAb where
  toPre := X.toPre.prod Y.toPre
  addGroup U := (inferInstance : AddCommGroup (X U × Y U))
  res_add _ _ _ := Prod.ext (X.res_add ..) (Y.res_add ..)

theorem Reduced.prod {X Y : P.PreAb} (hx : X.Reduced) (hy : Y.Reduced) : (X.prod Y).Reduced :=
  fun h => ⟨fun _ _ => Prod.ext ((hx h).allEq ..) ((hy h).allEq ..)⟩

@[instance_reducible] def pi (F : ι → Q.PreAb) : Q.PreAb where
  toPre := Pre.pi (fun i => (F i).toPre)
  addGroup U := (inferInstance : AddCommGroup (∀ i, F i U))
  res_add _ _ _ := funext fun i => (F i).res_add ..

theorem Reduced.pi {F : ι → Q.PreAb} (h : ∀ i, (F i).Reduced) : (pi F).Reduced :=
  fun e => ⟨fun _ _ => funext fun i => (h i e).allEq ..⟩

end PreAb

namespace RAb

section Prod

variable {X Y Z X' Y' : P.RAb} {U V : P.C}

@[instance_reducible] def prod (X Y : P.RAb) : P.RAb :=
  ⟨X.toPreAb.prod Y.toPreAb, X.sheaf.prod Y.sheaf, PreAb.Reduced.prod X.reduced Y.reduced⟩

def fst (X Y : P.RAb) : X.prod Y ⟶ X :=
  ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl⟩

def snd (X Y : P.RAb) : X.prod Y ⟶ Y :=
  ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl⟩

def pair (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ X.prod Y :=
  ⟨fun z => (f z, g z),
    fun _ _ => Prod.ext (f.natural ..) (g.natural ..),
    fun _ _ => Prod.ext (f.app_add ..) (g.app_add ..)⟩

@[simp] theorem fst_apply (z : X.prod Y U) : fst X Y z = z.1 := rfl

@[simp] theorem snd_apply (z : X.prod Y U) : snd X Y z = z.2 := rfl

@[simp] theorem pair_apply (f : Z ⟶ X) (g : Z ⟶ Y) (z : Z U) :
    pair f g z = (f z, g z) := rfl

theorem prod_res (f : V ⟶ U) (z : X.prod Y U) :
    (X.prod Y).res f z = (X.res f z.1, Y.res f z.2) := rfl
@[simp] theorem prod_fst_zero :
    (0 : X.prod Y U).1 = 0 := rfl

@[simp] theorem prod_fst_add (x y : X.prod Y U) :
    (x + y).1 = x.1 + y.1 := rfl

@[simp] theorem prod_fst_neg (x : X.prod Y U) :
    (-x).1 = -x.1 := rfl

@[simp] theorem prod_fst_sub (x y : X.prod Y U) :
    (x - y).1 = x.1 - y.1 := rfl

@[simp] theorem prod_fst_nsmul (n : ℕ) (x : X.prod Y U) :
    (n • x).1 = n • x.1 := rfl

@[simp] theorem prod_fst_zsmul (n : ℤ) (x : X.prod Y U) :
    (n • x).1 = n • x.1 := rfl

@[simp] theorem prod_fst_res (f : V ⟶ U) (x : X.prod Y U) :
    ((X.prod Y).res f x).1 = X.res f x.1 := rfl

@[simp] theorem prod_snd_zero :
    (0 : X.prod Y U).2 = 0 := rfl

@[simp] theorem prod_snd_add (x y : X.prod Y U) :
    (x + y).2 = x.2 + y.2 := rfl

@[simp] theorem prod_snd_neg (x : X.prod Y U) :
    (-x).2 = -x.2 := rfl

@[simp] theorem prod_snd_sub (x y : X.prod Y U) :
    (x - y).2 = x.2 - y.2 := rfl

@[simp] theorem prod_snd_nsmul (n : ℕ) (x : X.prod Y U) :
    (n • x).2 = n • x.2 := rfl

@[simp] theorem prod_snd_zsmul (n : ℤ) (x : X.prod Y U) :
    (n • x).2 = n • x.2 := rfl

@[simp] theorem prod_snd_res (f : V ⟶ U) (x : X.prod Y U) :
    ((X.prod Y).res f x).2 = Y.res f x.2 := rfl

@[simp] theorem prod_res_mk (f : V ⟶ U) (x : X U) (y : Y U) :
    (X.prod Y).res f (x,y) = (X.res f x, Y.res f y) := rfl

@[reassoc (attr := simp)] theorem pair_fst (f : Z ⟶ X) (g : Z ⟶ Y) :
    pair f g ≫ fst X Y = f := rfl

@[reassoc (attr := simp)] theorem pair_snd (f : Z ⟶ X) (g : Z ⟶ Y) :
    pair f g ≫ snd X Y = g := rfl

theorem prod_ext {f g : Z ⟶ X.prod Y}
    (h : f ≫ fst X Y = g ≫ fst X Y) (k : f ≫ snd X Y = g ≫ snd X Y) : f = g := by
  change pair (f ≫ fst X Y) (f ≫ snd X Y) = g
  rw [h,k]
  rfl

def prodMap (f : X ⟶ X') (g : Y ⟶ Y') : X.prod Y ⟶ X'.prod Y' :=
  pair (fst _ _ ≫ f) (snd _ _ ≫ g)

@[simp] theorem prodMap_apply (f : X ⟶ X') (g : Y ⟶ Y') (z : X.prod Y U) :
    prodMap f g z = (f z.1, g z.2) := rfl

open Limits in
def prodFan (X Y : P.RAb) : BinaryFan X Y :=
  BinaryFan.mk (fst X Y) (snd X Y)

open Limits

def prodIsLimit (X Y : P.RAb) : IsLimit (prodFan X Y) :=
  BinaryFan.isLimitMk (fun s => pair s.fst s.snd) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h k => prod_ext h k)

end Prod

section Pi

@[instance_reducible] def pi (F : ι → Q.RAb) : Q.RAb :=
  ⟨PreAb.pi (fun i => (F i).toPreAb), Pre.IsSheaf.pi (fun i => (F i).sheaf),
    PreAb.Reduced.pi (fun i => (F i).reduced)⟩

def proj (F : ι → Q.RAb) (i : ι) : pi F ⟶ F i :=
  ⟨fun x => x i, fun _ _ => rfl, fun _ _ => rfl⟩

variable {F G : ι → Q.RAb} {X : Q.RAb} {U V : Q.C}

def piLift (f : ∀ i, X ⟶ F i) : X ⟶ pi F :=
  ⟨fun x i => f i x,
    fun _ _ => funext fun i => (f i).natural ..,
    fun _ _ => funext fun i => (f i).app_add ..⟩

@[simp] theorem proj_apply (i : ι) (x : pi F U) : proj F i x = x i := rfl

@[simp] theorem piLift_apply (f : ∀ i, X ⟶ F i) (x : X U) :
    piLift f x = fun i => f i x := rfl

@[simp] theorem pi_res (f : V ⟶ U) (x : pi F U) (i : ι) :
    (pi F).res f x i = (F i).res f (x i) := rfl

@[simp] theorem pi_zero (i : ι) : (0 : pi F U) i = 0 := rfl

@[simp] theorem pi_add (x y : pi F U) (i : ι) : (x + y) i = x i + y i := rfl

@[simp] theorem pi_neg (x : pi F U) (i : ι) : (-x) i = -x i := rfl

@[simp] theorem pi_sub (x y : pi F U) (i : ι) : (x - y) i = x i - y i := rfl

@[simp] theorem pi_nsmul (n : ℕ) (x : pi F U) (i : ι) : (n • x) i = n • x i := rfl

@[simp] theorem pi_zsmul (n : ℤ) (x : pi F U) (i : ι) : (n • x) i = n • x i := rfl

@[reassoc (attr := simp)] theorem piLift_proj (f : ∀ i, X ⟶ F i) (i : ι) :
    piLift f ≫ proj F i = f i := rfl

theorem pi_ext {f g : X ⟶ pi F} (h : ∀ i, f ≫ proj F i = g ≫ proj F i) : f = g :=
  congrArg piLift (funext h)

def piMap (f : ∀ i, F i ⟶ G i) : pi F ⟶ pi G :=
  piLift fun i => proj F i ≫ f i

@[simp] theorem piMap_apply (f : ∀ i, F i ⟶ G i) (x : pi F U) (i : ι) :
    piMap f x i = f i (x i) := rfl

open Limits

def piFan (F : ι → Q.RAb) : Fan F := Fan.mk _ (proj F)

def piIsLimit (F : ι → Q.RAb) : IsLimit (piFan F) :=
  Fan.IsLimit.mk _ (fun s => piLift s.proj) (fun _ _ => rfl) (fun _ _ h => pi_ext h)

end Pi

end RAb
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
