module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Quotient complexes and layers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

variable {A B C : DG} {i : ℤ}

namespace Sub

variable (s : A.Sub)

def QuotBase : DG where
  carrier := A ⧸ s.toAddSubgroup
  d := QuotientAddGroup.map _ _ A.d (fun _ h => s.d_mem h)
  part i := QuotientAddGroup.map _ _ (A.part i) (fun _ h => s.part_mem h i)
  d_d x := by
    induction x using QuotientAddGroup.induction_on
    simp
  part_d i x := by
    induction x using QuotientAddGroup.induction_on
    simp
  part_part i j x := by
    induction x using QuotientAddGroup.induction_on
    by_cases h : i = j <;> simp [h]
  sum_part x := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective s.toAddSubgroup x
    obtain ⟨t,h⟩ := A.sum_part x
    exact ⟨t,(map_sum (QuotientAddGroup.mk' s.toAddSubgroup) (fun i => A.part i x) t).symm.trans
      (congrArg _ h)⟩

/-- Auxiliary choice of scalar action; for the ℤ-module instance diamond. -/
def quotScale {R : Type} [CommRing R] [Module R A] [s.Linear R]
    (r : R) : s.QuotBase → s.QuotBase :=
  QuotientAddGroup.map _ _ (DistribSMul.toAddMonoidHom A r)
    (fun _ h => s.smul_mem r h)

/-- Quotient complex by a subcomplex. -/
@[instance_reducible]
def Quot : DG :=
  s.QuotBase.rez s.quotScale (by
    intro n x
    let q : A →+ s.QuotBase := QuotientAddGroup.mk' _
    obtain ⟨x,rfl⟩ := (show Function.Surjective q from QuotientAddGroup.mk'_surjective _) x
    exact map_zsmul q n x)


def mkQ : A.Hom s.Quot :=
  .mkZero (QuotientAddGroup.mk' _) (.of_part (fun _ _ => rfl)) (fun _ => rfl)

theorem surjective_mkQ : Function.Surjective s.mkQ :=
  QuotientAddGroup.mk'_surjective s.toAddSubgroup

@[elab_as_elim]
theorem quot_induction {P : s.Quot → Prop} (x) (h : ∀ x, P (s.mkQ x)) : P x := by
  obtain ⟨x,rfl⟩ := s.surjective_mkQ x
  exact h x

@[simp] theorem mkQ_eq_zero {x} : s.mkQ x = 0 ↔ x ∈ s :=
  QuotientAddGroup.eq_zero_iff x

theorem mkQ_eq {x y} : s.mkQ x = s.mkQ y ↔ x-y ∈ s :=
  QuotientAddGroup.eq_iff_sub_mem

@[simp] theorem ker_mkQ : s.mkQ.ker = s :=
  ext fun _ => s.mkQ_eq_zero

theorem ge_quot (h : A.GE i) : s.Quot.GE i := h.of_surjective s.mkQ s.surjective_mkQ
theorem le_quot (h : A.LE i) : s.Quot.LE i := h.of_surjective s.mkQ s.surjective_mkQ

section

variable {R : Type} [CommRing R] [Module R A] [s.Linear R]

instance instSMulQuot : SMul R s.Quot :=
  ⟨s.quotScale⟩

instance : Module R s.Quot :=
  Function.Surjective.module R s.mkQ.toAddMonoidHom s.surjective_mkQ (fun _ _ => rfl)

variable (R)

theorem mkQ_linear : s.mkQ.Linear R := fun _ _ => rfl

instance [A.Linear R] : s.Quot.Linear R :=
  .of_surjective s.mkQ s.surjective_mkQ (s.mkQ_linear R)

end

section

variable (f : A.Hom B i)

/-- Descend a map vanishing on the subcomplex. -/
def liftQ (h : ∀ x ∈ s, f x = 0) : s.Quot.Hom B i :=
  s.mkQ.desc f s.surjective_mkQ fun x e => h x (s.mkQ_eq_zero.mp e)

@[simp] theorem liftQ_mkQ (h x) : s.liftQ f h (s.mkQ x) = f x :=
  s.mkQ.desc_apply ..

theorem liftQ_injective {h} :
    Function.Injective (s.liftQ f h) ↔ f.ker ≤ s := by
  rw [injective_iff_map_eq_zero (s.liftQ f h)]
  constructor
  · intro inj x hx
    rw [← s.mkQ_eq_zero]
    apply inj
    rwa [liftQ_mkQ]
  · intro k x e
    obtain ⟨x,rfl⟩ := s.surjective_mkQ x
    rw [liftQ_mkQ] at e
    exact s.mkQ_eq_zero.mpr (k e)

theorem liftQ_surjective {h} :
    Function.Surjective (s.liftQ f h) ↔ Function.Surjective f := by
  constructor
  · intro p y
    obtain ⟨x,rfl⟩ := p y
    obtain ⟨x,rfl⟩ := s.surjective_mkQ x
    exact ⟨x,(s.liftQ_mkQ ..).symm⟩
  · intro p y
    obtain ⟨x,rfl⟩ := p y
    exact ⟨_,s.liftQ_mkQ f h x⟩

end

/-- Projection to a larger quotienting subcomplex. -/
def factor {s t : A.Sub} (h : s ≤ t) : s.Quot.Hom t.Quot :=
  s.liftQ t.mkQ fun _ hx => t.mkQ_eq_zero.mpr (h hx)

@[simp] theorem factor_mkQ {s t : A.Sub} (h : s ≤ t) (x) :
    factor h (s.mkQ x) = t.mkQ x :=
  s.liftQ_mkQ ..

theorem surjective_factor {s t : A.Sub} (h : s ≤ t) :
    Function.Surjective (factor h) :=
  (s.liftQ_surjective t.mkQ).mpr t.surjective_mkQ

theorem factor_linear {s t : A.Sub} (R : Type) [CommRing R] [Module R A]
    [s.Linear R] [t.Linear R] (h : s ≤ t) :
    (factor h).Linear R := by
  intro r x
  obtain ⟨x,rfl⟩ := s.surjective_mkQ x
  rw [← (s.mkQ_linear R).map_smul,factor_mkQ,factor_mkQ]
  exact t.mkQ_linear R r x

instance linear_map_mkQ {t : A.Sub} {R : Type} [CommRing R] [Module R A]
    [s.Linear R] [t.Linear R] :
    (t.map s.mkQ).Linear R :=
  linear_map (s.mkQ_linear R)

instance linear_comap_mkQ {R : Type} [CommRing R] [Module R A] [s.Linear R]
    {u : s.Quot.Sub} [u.Linear R] : (u.comap s.mkQ).Linear R :=
  linear_comap (s.mkQ_linear R)

end Sub

namespace Hom

def mapQ (f : A.Hom B i) (s : A.Sub) (t : B.Sub) (h : ∀ x ∈ s, f x ∈ t) :
    s.Quot.Hom t.Quot i :=
  s.liftQ (t.mkQ.composeLeft f) fun x hx => t.mkQ_eq_zero.mpr (h x hx)

@[simp] theorem mapQ_mkQ (f : A.Hom B i) (s : A.Sub) (t : B.Sub) (h x) :
    f.mapQ s t h (s.mkQ x) = t.mkQ (f x) :=
  s.liftQ_mkQ ..

theorem mapQ_injective (f : A.Hom B i) (s : A.Sub) (t : B.Sub) (h) :
    Function.Injective (f.mapQ s t h) ↔ t.comap f ≤ s := by
  rw [mapQ, s.liftQ_injective]
  have e : (t.mkQ.composeLeft f).ker = t.comap f := Sub.ext fun _ => t.mkQ_eq_zero
  rw [e]

theorem mapQ_surjective (f : A.Hom B i) (s : A.Sub) (t : B.Sub) (h) :
    Function.Surjective (f.mapQ s t h) ↔ f.range ⊔ t = ⊤ := by
  rw [mapQ, s.liftQ_surjective, eq_top_iff]
  constructor
  · intro p y _
    obtain ⟨x,e⟩ := p (t.mkQ y)
    exact Sub.mem_sup.mpr ⟨f x,apply_mem_range ..,y-f x,t.mkQ_eq.mp e.symm,add_sub_cancel ..⟩
  · intro p y
    obtain ⟨y,rfl⟩ := t.surjective_mkQ y
    obtain ⟨_,⟨x,rfl⟩,z,hz,rfl⟩ := Sub.mem_sup.mp (p (show y ∈ (⊤ : B.Sub) from trivial))
    exact ⟨x,by simp [t.mkQ_eq_zero.mpr hz]⟩

variable {R S : Type} [CommRing R] [CommRing S] [Module R A] [Module S B]
  {σ : R →+* S} {f : A.Hom B i}

theorem Semilinear.liftQ (hf : f.Semilinear σ) (s : A.Sub) [s.Linear R] (h) :
    (s.liftQ f h).Semilinear σ := by
  apply Semilinear.of_surjective s.mkQ s.surjective_mkQ (s.mkQ_linear R)
  simp [hf.map_smul]

theorem Semilinear.mapQ (hf : f.Semilinear σ) (s : A.Sub) (t : B.Sub)
    [s.Linear R] [t.Linear S] (h) :
    (f.mapQ s t h).Semilinear σ := by
  apply Semilinear.of_surjective s.mkQ s.surjective_mkQ (s.mkQ_linear R)
  simp [hf.map_smul, (t.mkQ_linear S).map_smul]

end Hom

namespace Pair

/-- Descend a pairing to quotient complexes. -/
def liftQ (p : A.Pair B C) (s : A.Sub) (t : B.Sub)
    (l : ∀ x ∈ s, ∀ y, p x y = 0)
    (r : ∀ x y, y ∈ t → p x y = 0) :
    s.Quot.Pair t.Quot C :=
  p.desc s.mkQ t.mkQ s.surjective_mkQ t.surjective_mkQ
    (fun x y hx => l x (s.mkQ_eq_zero.mp hx) y)
    (fun x y hy => r x y (t.mkQ_eq_zero.mp hy))

@[simp] theorem liftQ_mkQ (p : A.Pair B C) (s : A.Sub) (t : B.Sub) (l r x y) :
    p.liftQ s t l r (s.mkQ x) (t.mkQ y) = p x y :=
  p.desc_apply ..

def mapQ (p : A.Pair B C) (s : A.Sub) (t : B.Sub) (u : C.Sub)
    (l : ∀ x ∈ s, ∀ y, p x y ∈ u)
    (r : ∀ x y, y ∈ t → p x y ∈ u) :
    s.Quot.Pair t.Quot u.Quot :=
  (p.post u.mkQ).liftQ s t
    (fun x hx y => u.mkQ_eq_zero.mpr (l x hx y))
    (fun x y hy => u.mkQ_eq_zero.mpr (r x y hy))

@[simp] theorem mapQ_mkQ (p : A.Pair B C) (s : A.Sub) (t : B.Sub) (u : C.Sub) (l r x y) :
    p.mapQ s t u l r (s.mkQ x) (t.mkQ y) = u.mkQ (p x y) :=
  (p.post u.mkQ).liftQ_mkQ ..

variable {R : Type} [CommRing R] [Module R A] [Module R B] [Module R C]
  {p : A.Pair B C}

theorem Bilinear.liftQ (hp : p.Bilinear R) (s : A.Sub) (t : B.Sub)
    [s.Linear R] [t.Linear R] (l r) :
    (p.liftQ s t l r).Bilinear R where
  smul_left _ x y := by
    obtain ⟨x,rfl⟩ := s.surjective_mkQ x
    obtain ⟨y,rfl⟩ := t.surjective_mkQ y
    rw [← (s.mkQ_linear R).map_smul, liftQ_mkQ, liftQ_mkQ, hp.smul_left]
  smul_right _ x y := by
    obtain ⟨x,rfl⟩ := s.surjective_mkQ x
    obtain ⟨y,rfl⟩ := t.surjective_mkQ y
    rw [← (t.mkQ_linear R).map_smul, liftQ_mkQ, liftQ_mkQ, hp.smul_right]

theorem Bilinear.mapQ (hp : p.Bilinear R) (s : A.Sub) (t : B.Sub) (u : C.Sub)
    [s.Linear R] [t.Linear R] [u.Linear R] (l r) :
    (p.mapQ s t u l r).Bilinear R :=
  (hp.post (u.mkQ_linear R)).liftQ ..

end Pair

namespace Sub

variable (s t : A.Sub)

/-- The subquotient `s / (s ⊓ t)`. -/
abbrev layer : DG := (t.comap s.ι).Quot

def π : s.dg.Hom (s.layer t) := (t.comap s.ι).mkQ

theorem surjective_π : Function.Surjective (s.π t) := surjective_mkQ _

@[elab_as_elim]
theorem layer_induction {P : s.layer t → Prop} (x) (h : ∀ x, P (s.π t x)) :
    P x :=
  quot_induction (t.comap s.ι) (P := P) x h

@[simp] theorem π_eq_zero {x} : s.π t x = 0 ↔ (x : A) ∈ t :=
  mkQ_eq_zero _

theorem π_eq {x y} : s.π t x = s.π t y ↔ (x : A)-(y : A) ∈ t :=
  mkQ_eq _

@[simp] theorem ker_π : (s.π t).ker = t.comap s.ι :=
  ker_mkQ _

def layerι : (s.layer t).Hom t.Quot :=
  s.ι.mapQ (t.comap s.ι) t (fun _ h => h)

@[simp] theorem layerι_π (x) : s.layerι t (s.π t x) = t.mkQ x :=
  s.ι.mapQ_mkQ ..

theorem injective_layerι : Function.Injective (s.layerι t) :=
  (s.ι.mapQ_injective ..).mpr le_rfl

@[simp] theorem range_layerι : (s.layerι t).range = s.map t.mkQ := by
  apply ext
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := s.surjective_π t x
    exact ⟨_,x.prop,(s.layerι_π t x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,s.layerι_π t ⟨x,hx⟩⟩

variable (R : Type) [CommRing R] [Module R A] [s.Linear R] [t.Linear R]

theorem π_linear : (s.π t).Linear R := (t.comap s.ι).mkQ_linear R

theorem layerι_linear : (s.layerι t).Linear R :=
  (s.ι_linear R).mapQ _ _ _

end Sub

namespace Hom

variable (f : A.Hom B i) (s s₀ : A.Sub) (t t₀ : B.Sub)

def layer (h : ∀ x ∈ s, f x ∈ t) (h₀ : ∀ x ∈ s, x ∈ s₀ → f x ∈ t₀) :
    (s.layer s₀).Hom (t.layer t₀) i :=
  (f.restrict s t h).mapQ _ _ (fun x hx => h₀ x x.prop hx)

@[simp] theorem layer_π (h h₀ x) : f.layer s s₀ t t₀ h h₀ (s.π s₀ x) =
    t.π t₀ (f.restrict s t h x) :=
  (f.restrict s t h).mapQ_mkQ ..

theorem layer_injective (h h₀) :
    Function.Injective (f.layer s s₀ t t₀ h h₀) ↔ ∀ x ∈ s, f x ∈ t₀ → x ∈ s₀ := by
  rw [layer, mapQ_injective]
  exact ⟨fun k x hx e => k (x:=⟨x,hx⟩) e, fun k x e => k x x.prop e⟩

theorem layer_surjective (h h₀) :
    Function.Surjective (f.layer s s₀ t t₀ h h₀) ↔ t ≤ s.map f ⊔ t₀ := by
  constructor
  · intro k y hy
    obtain ⟨x,e⟩ := k (t.π t₀ ⟨y,hy⟩)
    obtain ⟨x,rfl⟩ := s.surjective_π s₀ x
    rw [layer_π] at e
    exact Sub.mem_sup.mpr ⟨f x,⟨x,x.prop,rfl⟩,y-f x,(t.π_eq t₀).mp e.symm, add_sub_cancel ..⟩
  · intro k y
    obtain ⟨y,rfl⟩ := t.surjective_π t₀ y
    obtain ⟨_,⟨x,hx,rfl⟩,z,hz,e⟩ := Sub.mem_sup.mp (k y.prop)
    refine ⟨s.π s₀ ⟨x,hx⟩,?_⟩
    rw [layer_π,eq_comm,t.π_eq,coe_restrict,← e,add_sub_cancel_left]
    exact hz

variable {f} {R S : Type} [CommRing R] [CommRing S] [Module R A] [Module S B]
  {σ : R →+* S} [s.Linear R] [s₀.Linear R] [t.Linear S] [t₀.Linear S]

theorem Semilinear.layer (hf : f.Semilinear σ) (h h₀) :
    (f.layer s s₀ t t₀ h h₀).Semilinear σ :=
  (hf.restrict s t h).mapQ _ _ _

end Hom

namespace Pair

variable (p : A.Pair B C) (s s₀ : A.Sub) (t t₀ : B.Sub) (u u₀ : C.Sub)

def layer
    (h : ∀ x ∈ s, ∀ y ∈ t, p x y ∈ u)
    (l : ∀ x ∈ s, ∀ y ∈ t, x ∈ s₀ → p x y ∈ u₀)
    (r : ∀ x ∈ s, ∀ y ∈ t, y ∈ t₀ → p x y ∈ u₀) :
    (s.layer s₀).Pair (t.layer t₀) (u.layer u₀) :=
  (p.restrict s t u h).mapQ _ _ _
    (fun x hx y => l x x.prop y y.prop hx)
    (fun x y hy => r x x.prop y y.prop hy)

@[simp] theorem layer_π (h l r x y) :
    p.layer s s₀ t t₀ u u₀ h l r (s.π s₀ x) (t.π t₀ y) =
      u.π u₀ (p.restrict s t u h x y) :=
  (p.restrict s t u h).mapQ_mkQ ..

variable {p} {R : Type} [CommRing R] [Module R A] [Module R B] [Module R C]
  [s.Linear R] [s₀.Linear R] [t.Linear R] [t₀.Linear R] [u.Linear R] [u₀.Linear R]

theorem Bilinear.layer (hp : p.Bilinear R) (h l r) :
    (p.layer s s₀ t t₀ u u₀ h l r).Bilinear R :=
  (hp.restrict s t u h).mapQ ..

end Pair
end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
