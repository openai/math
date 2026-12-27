module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.SES

/-!
# Finite binary direct sums
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf X} {C D : Sheaf Y} {f : CMap Y X}

@[instance_reducible]
def prod (A B : Sheaf X) : Sheaf X where
  stalk x := (A.stalk x).prod (B.stalk x)
  Good x w := A.Good x (fun z => (w z).1) ∧ B.Good x (fun z => (w z).2)
  good_congr h e :=
    ⟨h.1.congr (e.mono fun _ => congrArg Prod.fst),h.2.congr (e.mono fun _ => congrArg Prod.snd)⟩
  good_eventually h := h.1.eventually.and h.2.eventually
  good_zero x := ⟨A.good_zero x,B.good_zero x⟩
  good_add h k := ⟨h.1.add k.1,h.2.add k.2⟩
  good_neg h := ⟨h.1.neg,h.2.neg⟩
  good_part h i := ⟨h.1.part i,h.2.part i⟩
  good_d h := ⟨h.1.d,h.2.d⟩
  separated h e := by
    filter_upwards [h.1.eq_zero (congrArg Prod.fst e),h.2.eq_zero (congrArg Prod.snd e)]
      with z a b using Prod.ext a b
  realize p := by
    obtain ⟨s,g,e⟩ := A.realize p.1
    obtain ⟨t,h,m⟩ := B.realize p.2
    exact ⟨fun z => (s z,t z),⟨g,h⟩,Prod.ext e m⟩
  bdd := by
    obtain ⟨i,h⟩ := A.bdd
    obtain ⟨j,k⟩ := B.bdd
    exact ⟨min i j,fun x => ((h x).mono (min_le_left ..)).prod ((k x).mono (min_le_right ..))⟩

theorem prod_good {w} :
    (A.prod B).Good x w ↔ A.Good x (fun z => (w z).1) ∧ B.Good x (fun z => (w z).2) :=
  Iff.rfl

section
variable [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)]

instance : Module K ((A.prod B).stalk x) :=
  (inferInstance : Module K ((A.stalk x).prod (B.stalk x)))

instance [A.Linear K] [B.Linear K] : (A.prod B).Linear K where
  stalk x := (inferInstance : ((A.stalk x).prod (B.stalk x)).Linear K)
  smul h r := ⟨h.1.smul r,h.2.smul r⟩

end

namespace prod

@[ext] theorem ext {p y : (A.prod B).stalk x} (h : p.1 = y.1) (k : p.2 = y.2) : p = y := Prod.ext h k

@[simp] theorem fst_zero : (0 : (A.prod B).stalk x).1 = 0 := rfl
@[simp] theorem fst_add (p y : (A.prod B).stalk x) : (p+y).1 = p.1+y.1 := rfl
@[simp] theorem fst_neg (p : (A.prod B).stalk x) : (-p).1 = -p.1 := rfl
@[simp] theorem fst_sub (p y : (A.prod B).stalk x) : (p-y).1 = p.1-y.1 := rfl
@[simp] theorem fst_smul [∀ z, Module K (A.stalk z)] [∀ z, Module K (B.stalk z)]
    (r : K) (p : (A.prod B).stalk x) :
    (r • p).1 = r • p.1 := rfl
@[simp] theorem fst_nsmul (n : ℕ) (p : (A.prod B).stalk x) : (n • p).1 = n • p.1 := rfl
@[simp] theorem fst_tw (i) (p : (A.prod B).stalk x) : (tw i p).1 = tw i p.1 := map_tw (AddMonoidHom.fst (A.stalk x) (B.stalk x)) i p
theorem fst_sum {I : Type*} (s : Finset I) (u : I → (A.prod B).stalk x) :
    (∑ i ∈ s, u i).1 = ∑ i ∈ s, (u i).1 := map_sum (AddMonoidHom.fst (A.stalk x) (B.stalk x)) u s

@[simp] theorem snd_zero : (0 : (A.prod B).stalk x).2 = 0 := rfl
@[simp] theorem snd_add (p y : (A.prod B).stalk x) : (p+y).2 = p.2+y.2 := rfl
@[simp] theorem snd_neg (p : (A.prod B).stalk x) : (-p).2 = -p.2 := rfl
@[simp] theorem snd_sub (p y : (A.prod B).stalk x) : (p-y).2 = p.2-y.2 := rfl
@[simp] theorem snd_smul [∀ z, Module K (A.stalk z)] [∀ z, Module K (B.stalk z)]
    (r : K) (p : (A.prod B).stalk x) :
    (r • p).2 = r • p.2 := rfl
@[simp] theorem snd_nsmul (n : ℕ) (p : (A.prod B).stalk x) : (n • p).2 = n • p.2 := rfl
@[simp] theorem snd_tw (i) (p : (A.prod B).stalk x) : (tw i p).2 = tw i p.2 := map_tw (AddMonoidHom.snd (A.stalk x) (B.stalk x)) i p
theorem snd_sum {I : Type*} (s : Finset I) (u : I → (A.prod B).stalk x) :
    (∑ i ∈ s, u i).2 = ∑ i ∈ s, (u i).2 := map_sum (AddMonoidHom.snd (A.stalk x) (B.stalk x)) u s

end prod

theorem GE.prod (a : A.GE i) (b : B.GE i) : (A.prod B).GE i :=
  fun x => (a x).prod (b x)
theorem LE.prod (a : A.LE i) (b : B.LE i) : (A.prod B).LE i :=
  fun x => (a x).prod (b x)

@[simp] theorem acyclic_prod : (A.prod B).Acyclic ↔ A.Acyclic ∧ B.Acyclic :=
  (forall_congr' fun _ => DG.acyclic_prod).trans forall_and

section

variable (A B)

@[simp] theorem prod.fst_d (p) : (((A.prod B).stalk x).d p).1 = (A.stalk x).d p.1 := rfl
@[simp] theorem prod.fst_part (n p) :
    (((A.prod B).stalk x).part n p).1 = (A.stalk x).part n p.1 := rfl
@[simp] theorem prod.fst_odd (p) :
    (((A.prod B).stalk x).odd p).1 = (A.stalk x).odd p.1 :=
  DG.prod.fst_odd p

def fst : (A.prod B).Hom A :=
  ⟨fun _ => DG.fst ..,fun h => h.1⟩

def inl : A.Hom (A.prod B) :=
  ⟨fun _ => DG.inl ..,fun h => ⟨h,B.good_zero _⟩⟩

@[simp] theorem fst_apply (z p) : (fst A B).here z p = p.1 := rfl
@[simp] theorem inl_apply (z a) : (inl A B).here z a = (a,0) := rfl

@[simp] theorem prod.snd_d (p) : (((A.prod B).stalk x).d p).2 = (B.stalk x).d p.2 := rfl
@[simp] theorem prod.snd_part (n p) :
    (((A.prod B).stalk x).part n p).2 = (B.stalk x).part n p.2 := rfl
@[simp] theorem prod.snd_odd (p) :
    (((A.prod B).stalk x).odd p).2 = (B.stalk x).odd p.2 :=
  DG.prod.snd_odd p

def snd : (A.prod B).Hom B :=
  ⟨fun _ => DG.snd ..,fun h => h.2⟩

def inr : B.Hom (A.prod B) :=
  ⟨fun _ => DG.inr ..,fun h => ⟨A.good_zero _,h⟩⟩

@[simp] theorem snd_apply (z p) : (snd A B).here z p = p.2 := rfl
@[simp] theorem inr_apply (z a) : (inr A B).here z a = (0,a) := rfl

theorem ses_inl : SES (inl A B) (snd A B) :=
  SES.of_stalk fun _ => DG.ses_inl ..
theorem ses_inr : SES (inr A B) (fst A B) :=
  SES.of_stalk fun _ => DG.ses_inr ..

variable (K) [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)]

theorem fst_linear : (fst A B).Linear K := fun _ _ _ => rfl
theorem snd_linear : (snd A B).Linear K := fun _ _ _ => rfl
theorem inl_linear : (inl A B).Linear K := fun _ => DG.inl_linear _ _ K
theorem inr_linear : (inr A B).Linear K := fun _ => DG.inr_linear _ _ K

end

namespace Map

def prod (u : A.Map f C i) (v : A.Map f D i) : A.Map f (C.prod D) i :=
  ⟨fun y => (u y).prod (v y),fun h => ⟨u.good h,v.good h⟩⟩

def coprod (u : A.Map f C i) (v : B.Map f C i) : (A.prod B).Map f C i :=
  ⟨fun y => (u y).coprod (v y),fun h => (u.good h.1).add (v.good h.2)⟩

def prodMap (u : A.Map f C i) (v : B.Map f D i) : (A.prod B).Map f (C.prod D) i :=
  ⟨fun y => (u y).prodMap (v y),fun h => ⟨u.good h.1,v.good h.2⟩⟩

@[simp] theorem prod_apply (u : A.Map f C i) (v : A.Map f D i) (y a) :
    (u.prod v).getHere y a = (u y a,v y a) := rfl

@[simp] theorem coprod_apply (u : A.Map f C i) (v : B.Map f C i) (y p) :
    (u.coprod v).getHere y p = u y p.1 + v y p.2 := rfl

@[simp] theorem prodMap_apply (u : A.Map f C i) (v : B.Map f D i) (y p) :
    (u.prodMap v).getHere y p = (u y p.1,v y p.2) := rfl

@[simp] theorem qi_prodMap (u : A.Map f C i) (v : B.Map f D i) :
    (u.prodMap v).QI ↔ u.QI ∧ v.QI :=
  (forall_congr' fun y => DG.Hom.qi_prodMap (u y) (v y)).trans forall_and

namespace Semilinear

variable [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)]
  [∀ y, Module L (C.stalk y)] [∀ y, Module L (D.stalk y)]
  {σ : K →+* L} {u : A.Map f C i}

theorem prod {v : A.Map f D i} (hu : u.Semilinear σ) (hv : v.Semilinear σ) :
    (u.prod v).Semilinear σ :=
  fun y => (hu y).prod (hv y)

theorem coprod {v : B.Map f C i} (hu : u.Semilinear σ) (hv : v.Semilinear σ) :
    (u.coprod v).Semilinear σ :=
  fun y => (hu y).coprod (hv y)

theorem prodMap {v : B.Map f D i} (hu : u.Semilinear σ) (hv : v.Semilinear σ) :
    (u.prodMap v).Semilinear σ :=
  fun y => (hu y).prodMap (hv y)

end Semilinear
end Map

variable (A B)

def pullProd (f : CMap Y X) : ((A.prod B).pull f).Hom ((A.pull f).prod (B.pull f)) :=
  ((fst A B).pull f).prod ((snd A B).pull f)

theorem pullProd_apply (y p) : pullProd A B f y p = p := rfl

theorem pullProd_bijective (f : CMap Y X) : (pullProd A B f).Bijective :=
  fun _ => Function.bijective_id

theorem pullProd_linear (K : Type) [CommRing K]
    [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)] (f : CMap Y X) :
    (pullProd A B f).Linear K :=
  fun _ _ _ => rfl

section

def ΓProd : ((A.prod B).Γ).Hom ((A.Γ).prod (B.Γ)) :=
  ((fst A B).Γ).prod ((snd A B).Γ)

def prodΓ : ((A.Γ).prod (B.Γ)).Hom ((A.prod B).Γ) :=
  ((inl A B).Γ).coprod ((inr A B).Γ)

@[simp] theorem ΓProd_fst (w z) : (ΓProd A B w).1 z = (w z).1 := rfl
@[simp] theorem ΓProd_snd (w z) : (ΓProd A B w).2 z = (w z).2 := rfl

@[simp] theorem prodΓ_apply (p z) :
    prodΓ A B p z = (p.1 z,p.2 z) :=
  Prod.ext (add_zero _) (zero_add _)

@[simp] theorem prodΓ_ΓProd (w) : prodΓ A B (ΓProd A B w) = w := by
  ext <;> simp

@[simp] theorem ΓProd_prodΓ (p) : ΓProd A B (prodΓ A B p) = p := by
  ext <;> simp

theorem ΓProd_bijective : Function.Bijective (ΓProd A B) :=
  Function.bijective_iff_has_inverse.mpr ⟨_,prodΓ_ΓProd A B,ΓProd_prodΓ A B⟩

theorem prodΓ_bijective : Function.Bijective (prodΓ A B) :=
  Function.bijective_iff_has_inverse.mpr ⟨_,ΓProd_prodΓ A B,prodΓ_ΓProd A B⟩

variable (K) [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)] [A.Linear K] [B.Linear K]

theorem ΓProd_linear : (ΓProd A B).Linear K := fun _ _ => rfl

theorem prodΓ_linear : (prodΓ A B).Linear K :=
  ((inl_linear K A B).Γ).coprod ((inr_linear K A B).Γ)

end

section
variable (U : Set X)

def ΓOnProd : ((A.prod B).ΓOn U).Hom ((A.ΓOn U).prod (B.ΓOn U)) :=
  ((fst A B).on U).prod ((snd A B).on U)

def prodΓOn : ((A.ΓOn U).prod (B.ΓOn U)).Hom ((A.prod B).ΓOn U) :=
  ((inl A B).on U).coprod ((inr A B).on U)

@[simp] theorem ΓOnProd_fst (w z) : (ΓOnProd A B U w).1 z = (w z).1 := rfl
@[simp] theorem ΓOnProd_snd (w z) : (ΓOnProd A B U w).2 z = (w z).2 := rfl

@[simp] theorem prodΓOn_apply (p z) :
    prodΓOn A B U p z = (p.1 z,p.2 z) :=
  Prod.ext (add_zero _) (zero_add _)

@[simp] theorem prodΓOn_ΓOnProd (w) : prodΓOn A B U (ΓOnProd A B U w) = w := by
  ext; simp

@[simp] theorem ΓOnProd_prodΓOn (p) : ΓOnProd A B U (prodΓOn A B U p) = p := by
  ext <;> simp

theorem ΓOnProd_bijective : Function.Bijective (ΓOnProd A B U) :=
  Function.bijective_iff_has_inverse.mpr ⟨_,prodΓOn_ΓOnProd A B U,ΓOnProd_prodΓOn A B U⟩

theorem prodΓOn_bijective : Function.Bijective (prodΓOn A B U) :=
  Function.bijective_iff_has_inverse.mpr ⟨_,ΓOnProd_prodΓOn A B U,prodΓOn_ΓOnProd A B U⟩

variable (K) [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)] [A.Linear K] [B.Linear K]

theorem ΓOnProd_linear : (ΓOnProd A B U).Linear K := fun _ _ => rfl

theorem prodΓOn_linear : (prodΓOn A B U).Linear K :=
  ((inl_linear K A B).on U).coprod ((inr_linear K A B).on U)

end

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
