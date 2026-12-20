module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Exact.Basic

/-!
# Elementary Čech cohomology: complex API

Nonnegative cochain complexes and their cohomology. We need semilinear maps
between complexes over *different* rings. Keep cohomology representation
irrelevant for clients via an API of cocycle representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open Function

universe u

structure Cx (R : Type) [CommRing R] where
  obj : ℕ → Type u
  [add : ∀ n, AddCommGroup (obj n)]
  [mod : ∀ n, Module R (obj n)]
  d : ∀ n, obj n →ₗ[R] obj (n+1)
  dd : ∀ {n} (x : obj n), d _ (d _ x) = 0

attribute [instance] Cx.add Cx.mod
attribute [simp] Cx.dd

namespace Cx

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (A : Cx.{u} R)

abbrev Z (n : ℕ) := (A.d n).ker

def cob (n : ℕ) : Submodule R (A.Z n) :=
  match n with
  | 0 => ⊥
  | m+1 => (LinearMap.range (A.d m)).comap (A.Z _).subtype

/-- Cohomology group. -/
def H (n : ℕ) := A.Z n ⧸ A.cob n

instance (n : ℕ) : AddCommGroup (A.H n) := by unfold H; infer_instance
instance (n : ℕ) : Module R (A.H n) := Submodule.Quotient.module _

def cl (n : ℕ) : A.Z n →ₗ[R] A.H n :=
  (A.cob n).mkQ

lemma cl_surj (n : ℕ) : Surjective (A.cl n) :=
  (A.cob n).mkQ_surjective

lemma cl_zero_iff (x : A.Z 0) : A.cl 0 x = 0 ↔ x.1 = 0 := by
  change Submodule.Quotient.mk (p := A.cob 0) x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change x = 0 ↔ _
  exact Subtype.ext_iff

lemma cl_succ_zero_iff {n : ℕ} (x : A.Z (n+1)) :
    A.cl _ x = 0 ↔ ∃ y, A.d n y = x.1 :=
  Submodule.Quotient.mk_eq_zero (A.cob _)

lemma cl_zero_inj : Injective (A.cl 0) :=
  (injective_iff_map_eq_zero _).2 fun _ h ↦ Subtype.ext ((A.cl_zero_iff _).mp h)

lemma vanish_iff_succ (n : ℕ) :
    Subsingleton (A.H (n+1)) ↔ Function.Exact (A.d n) (A.d (n+1)) := by
  constructor
  · intro h x
    refine ⟨fun hx ↦ (A.cl_succ_zero_iff ⟨x,hx⟩).mp (Subsingleton.elim _ _), ?_⟩
    rintro ⟨y,rfl⟩
    exact A.dd y
  · intro h
    have hz (x : A.H (n+1)) : x = 0 := by
      obtain ⟨y,rfl⟩ := A.cl_surj _ x
      exact (A.cl_succ_zero_iff y).mpr ((h y).mp y.2)
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

@[ext] structure Map (A : Cx.{u} R) (φ : R →+* S) (B : Cx.{u} S) where
  f : ∀ n, A.obj n →ₛₗ[φ] B.obj n
  commute : ∀ {n} (x : A.obj n), B.d n (f n x) = f _ (A.d n x)

abbrev Hom (A B : Cx.{u} R) := A.Map (RingHom.id R) B

namespace Map

variable {A}
variable {B : Cx.{u} S} {C : Cx.{u} T} {φ : R →+* S} {ψ : S →+* T}

def id (A : Cx.{u} R) : A.Hom A where
  f _ := LinearMap.id
  commute _ := rfl

def seq (a : A.Map φ B) (b : B.Map ψ C) : A.Map (ψ.comp φ) C where
  f n :=
    { toFun := fun x ↦ b.f n (a.f n x)
      map_add' := by simp
      map_smul' := by simp }
  commute x := by
    change C.d _ (b.f _ (a.f _ x)) = _
    rw [b.commute, a.commute]
    rfl

@[simp] lemma id_f (n) (x : A.obj n) : (id A).f n x = x := rfl
@[simp] lemma seq_f (a : A.Map φ B) (b : B.Map ψ C) (n) (x : A.obj n) :
    (a.seq b).f n x = b.f n (a.f n x) := rfl

variable (a : A.Map φ B)

lemma cocycle {n} {x : A.obj n} (h : A.d n x = 0) : B.d n (a.f n x) = 0 := by
  rw [a.commute,h,map_zero]

def z (n : ℕ) : A.Z n →ₛₗ[φ] B.Z n :=
  (((a.f n).comp (A.Z n).subtype)).codRestrict (B.Z n) fun x ↦ a.cocycle x.2

@[simp] lemma z_val {n} (x : A.Z n) : (a.z n x).val = a.f n x := rfl

def h (n : ℕ) : A.H n →ₛₗ[φ] B.H n :=
  (A.cob n).mapQ (B.cob n) (a.z n) (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      intro x hx
      change ∃ y, A.d n y = x.1 at hx
      obtain ⟨y,hy⟩ := hx
      exact show ∃ y', B.d n y' = a.f _ x from ⟨_,(a.commute y).trans (by rw [hy])⟩)

lemma h_cl {n} (x : A.Z n) :
    a.h n (A.cl n x) = B.cl n (a.z n x) := rfl

@[simp] lemma id_h (n) (x : A.H n) : (id A).h n x = x := by
  obtain ⟨y,rfl⟩ := A.cl_surj _ x
  rfl

@[simp] lemma seq_h (b : B.Map ψ C) (n) (x : A.H n) :
    (a.seq b).h n x = b.h n (a.h n x) := by
  obtain ⟨y,rfl⟩ := A.cl_surj _ x
  rfl

variable {a} {b c : A.Map φ B}

lemma h_add {n}
    (he : ∀ x, a.f n x = b.f n x + c.f n x) (x : A.H n) :
    a.h n x = b.h n x + c.h n x := by
  obtain ⟨y,rfl⟩ := A.cl_surj _ x
  rw [h_cl,h_cl,h_cl,←map_add]
  exact congrArg _ (Subtype.ext (he y))

lemma h_smul {n} {r : S}
    (he : ∀ x, a.f n x = r • b.f n x) (x : A.H n) :
    a.h n x = r • b.h n x := by
  obtain ⟨y,rfl⟩ := A.cl_surj _ x
  rw [h_cl,h_cl,←map_smul]
  exact congrArg _ (Subtype.ext (he y))

lemma h_zero {n}
    (he : ∀ x, a.f n x = 0) (x : A.H n) : a.h n x = 0 := by
  obtain ⟨y,rfl⟩ := A.cl_surj _ x
  rw [h_cl,show a.z n y = 0 from Subtype.ext (he y),map_zero]

lemma h_bijective (ha : ∀ n, Bijective (a.f n)) (n) : Bijective (a.h n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := A.cl_surj _ x
    rw [h_cl] at hx
    cases n with
    | zero =>
      rw [cl_zero_iff, z_val] at hx
      rw [cl_zero_iff]
      apply (ha _).1
      rw [hx,map_zero]
    | succ n =>
      rw [cl_succ_zero_iff,z_val] at hx
      rw [cl_succ_zero_iff]
      obtain ⟨z,hz⟩ := hx
      obtain ⟨z,rfl⟩ := (ha _).2 z
      refine ⟨z,(ha _).1 ?_⟩
      rwa [←a.commute]
  · intro y
    obtain ⟨z,rfl⟩ := B.cl_surj _ y
    obtain ⟨x,h⟩ := (ha _).2 z.val
    have hz : B.d _ z.val = 0 := z.2
    have hx : A.d _ x = 0 := (ha _).1 (by rw [←a.commute,h,map_zero,hz])
    exact ⟨A.cl _ ⟨x,hx⟩,by rw [h_cl,show a.z _ ⟨x,hx⟩ = z from Subtype.ext h]⟩

end Map

variable {A}
variable {B C : Cx.{u} R} {i : A.Hom B} {p : B.Hom C}

/-- Termwise short exact. -/
structure SES (i : A.Hom B) (p : B.Hom C) : Prop where
  inj : ∀ n, Injective (i.f n)
  ex : ∀ n, Function.Exact (i.f n) (p.f n)
  surj : ∀ n, Surjective (p.f n)

namespace SES

variable (E : SES i p) {n : ℕ}
include E

lemma comp (x : A.obj n) : p.f n (i.f n x) = 0 :=
  (E.ex n _).mpr ⟨_,rfl⟩

lemma liftZ (y : B.Z n) (h : p.f _ y.val = 0) : ∃ x : A.Z n, i.z _ x = y := by
  obtain ⟨x,hx⟩ := (E.ex _ _).mp h
  have : A.d n x = 0 := E.inj _ (by rw [←i.commute,hx,map_zero]; exact y.2)
  exact ⟨⟨x,this⟩,Subtype.ext hx⟩

omit E in
def Steps (i : A.Hom B) (p : B.Hom C) (z : C.H n) (x : A.H (n+1)) : Prop :=
  ∃ c : C.Z n, ∃ b : B.obj n, ∃ a : A.Z (n+1),
    C.cl _ c = z ∧ p.f n b = c ∧ i.f _ a = B.d _ b ∧ A.cl _ a = x

lemma exStepZ (c : C.Z n) :
    ∃ b : B.obj n, ∃ a : A.Z (n+1), p.f n b = c ∧ i.f _ a = B.d _ b := by
  obtain ⟨b,hb⟩ := E.surj n c
  have hb' : p.f _ (B.d n b) = 0 := by rw [←p.commute,hb]; exact c.2
  obtain ⟨a,ha⟩ := E.liftZ (n:=n+1) ⟨B.d _ b,B.dd _⟩ hb'
  exact ⟨b,a,hb,congrArg Subtype.val ha⟩

lemma exSteps (z : C.H n) : ∃ x, Steps i p z x := by
  obtain ⟨c,rfl⟩ := C.cl_surj _ z
  obtain ⟨b,a,hb,ha⟩ := E.exStepZ c
  exact ⟨_,c,b,a,rfl,hb,ha,rfl⟩

/-- When `p b` is a coboundary we can alter `b` by a coboundary to lift to A. -/
lemma adjust (c : C.Z n) (b : B.obj n)
    (hc : C.cl _ c = 0) (hb : p.f _ b = c) :
    ∃ a, ∃ s : B.Z n, i.f _ a + s.val = b ∧ B.cl _ s = 0 := by
  suffices ∃ s : B.Z n, p.f _ s.val = c.val ∧ B.cl _ s = 0 by
    obtain ⟨s,hs,hs0⟩ := this
    obtain ⟨a,ha⟩ := (E.ex _ (b-s.val)).mp (by rw [map_sub,hb,hs,sub_self])
    exact ⟨a,s,by rw [ha,sub_add_cancel],hs0⟩
  cases n with
  | zero =>
    rw [cl_zero_iff] at hc
    exact ⟨0,by rw [hc]; exact map_zero _,map_zero _⟩
  | succ n =>
    obtain ⟨z,hz⟩ := (C.cl_succ_zero_iff _).mp hc
    obtain ⟨y,rfl⟩ := E.surj _ z
    exact ⟨⟨B.d _ y,B.dd _⟩,(p.commute y).symm.trans hz,
      (B.cl_succ_zero_iff _).mpr ⟨_,rfl⟩⟩

lemma uniqueSteps {z : C.H n} {x x'}
    (h : Steps i p z x) (h' : Steps i p z x') : x = x' := by
  obtain ⟨c,b,a,hc,hb,ha,rfl⟩ := h
  obtain ⟨c',b',a',hc',hb',ha',rfl⟩ := h'
  obtain ⟨t,s,ht,-⟩ := E.adjust (c-c') (b-b') (by rw [map_sub,hc,hc',sub_self])
    (by rw [map_sub,hb,hb']; rfl)
  rw [←sub_eq_zero,←map_sub,cl_succ_zero_iff]
  refine ⟨t,E.inj _ ?_⟩
  have hs : B.d _ s.val = 0 := s.2
  change i.f _ (A.d _ t) = i.f _ (a.val-a'.val)
  rw [map_sub,ha,ha',←map_sub,←ht,map_add,hs,add_zero,i.commute]

def dd (z : C.H n) : A.H (n+1) := (E.exSteps z).choose

lemma step_dd (z : C.H n) : Steps i p z (E.dd z) := (E.exSteps z).choose_spec

/-- Connecting map. -/
def delta (n : ℕ) : C.H n →ₗ[R] A.H (n+1) where
  toFun := E.dd
  map_add' z z' := by
    apply E.uniqueSteps (E.step_dd _)
    obtain ⟨c,b,a,hc,hb,ha,h⟩ := E.step_dd z
    obtain ⟨c',b',a',hc',hb',ha',h'⟩ := E.step_dd z'
    exact ⟨c+c',b+b',a+a',by rw [map_add,hc,hc'], by rw [map_add,hb,hb']; rfl,
      by rw [Submodule.coe_add,map_add,map_add,ha,ha'],by rw [map_add,h,h']⟩
  map_smul' r z := by
    apply E.uniqueSteps (E.step_dd _)
    obtain ⟨c,b,a,hc,hb,ha,h⟩ := E.step_dd z
    exact ⟨r • c,r • b,r • a, by rw [map_smul,hc], by rw [map_smul,hb]; rfl,
      by rw [Submodule.coe_smul_of_tower,map_smul,map_smul,ha], by rw [map_smul,h]; rfl⟩

lemma delta_cl (c : C.Z n) (b : B.obj n) (a : A.Z (n+1))
    (hb : p.f _ b = c) (ha : i.f _ a = B.d _ b) :
    E.delta n (C.cl _ c) = A.cl _ a :=
  E.uniqueSteps (E.step_dd _) ⟨c,b,a,rfl,hb,ha,rfl⟩

lemma exact_b (n : ℕ) : Function.Exact (i.h n) (p.h n) := by
  intro y
  constructor
  · intro hy
    obtain ⟨b,rfl⟩ := B.cl_surj _ y
    rw [Map.h_cl] at hy
    obtain ⟨a,s,h,hs⟩ := E.adjust (p.z _ b) b hy rfl
    have hx : A.d _ a = 0 := by
      have hb0 : B.d _ b.val = 0 := b.2
      have hs0 : B.d _ s.val = 0 := s.2
      rw [←h,map_add,hs0,add_zero,i.commute] at hb0
      exact E.inj _ (hb0.trans (map_zero _).symm)
    refine ⟨A.cl _ ⟨a,hx⟩,?_⟩
    rw [Map.h_cl,←show i.z _ ⟨a,hx⟩ + s = b from Subtype.ext h,map_add,hs,add_zero]
  · rintro ⟨x,rfl⟩
    rw [←Map.seq_h]
    exact Map.h_zero (E.comp) x

lemma exact_c (n : ℕ) : Function.Exact (p.h n) (E.delta n) := by
  intro z
  constructor
  · intro hz
    obtain ⟨c,rfl⟩ := C.cl_surj _ z
    obtain ⟨b,a,hb,ha⟩ := E.exStepZ c
    rw [E.delta_cl c b a hb ha,cl_succ_zero_iff] at hz
    obtain ⟨t,ht⟩ := hz
    have h : B.d _ (b-i.f _ t) = 0 := by rw [map_sub,i.commute,ht,ha,sub_self]
    refine ⟨B.cl _ ⟨_,h⟩,?_⟩
    rw [Map.h_cl]
    congr 1
    exact Subtype.ext (show p.f _ (b-i.f _ t) = _ by rw [map_sub,hb,E.comp,sub_zero])
  · rintro ⟨y,rfl⟩
    obtain ⟨b,rfl⟩ := B.cl_surj _ y
    rw [Map.h_cl,E.delta_cl _ b 0 rfl ((map_zero _).trans b.2.symm),map_zero]

lemma exact_a (n : ℕ) : Function.Exact (E.delta n) (i.h (n+1)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,rfl⟩ := A.cl_surj _ x
    rw [Map.h_cl,cl_succ_zero_iff] at hx
    obtain ⟨b,hb⟩ := hx
    change B.d _ b = i.f _ a at hb
    have h : C.d _ (p.f _ b) = 0 := by rw [p.commute,hb,E.comp]
    exact ⟨C.cl _ ⟨_,h⟩,E.delta_cl _ b a rfl hb.symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨c,rfl⟩ := C.cl_surj _ z
    obtain ⟨b,a,hb,ha⟩ := E.exStepZ c
    rw [E.delta_cl c b a hb ha,Map.h_cl,cl_succ_zero_iff]
    exact ⟨b,ha.symm⟩

lemma inj_zero : Injective (i.h 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a,rfl⟩ := A.cl_surj _ x
  rw [Map.h_cl,cl_zero_iff,Map.z_val] at hx
  rw [cl_zero_iff]
  exact E.inj _ (hx.trans (map_zero _).symm)

lemma natural {A' B' C' : Cx.{u} S} {i' : A'.Hom B'} {p' : B'.Hom C'} (E' : SES i' p')
    {φ : R →+* S} (f : A.Map φ A') (g : B.Map φ B') (h : C.Map φ C')
    (hi : ∀ n a, g.f n (i.f _ a) = i'.f _ (f.f _ a))
    (hp : ∀ n b, h.f n (p.f _ b) = p'.f _ (g.f _ b))
    (z : C.H n) :
    E'.delta n (h.h n z) = f.h _ (E.delta n z) := by
  obtain ⟨c,rfl⟩ := C.cl_surj _ z
  obtain ⟨b,a,hb,ha⟩ := E.exStepZ c
  rw [E.delta_cl c b a hb ha,Map.h_cl,Map.h_cl]
  apply E'.delta_cl _ (g.f _ b)
  · rw [Map.z_val,←hb,hp]
  · rw [Map.z_val,g.commute,←ha,hi]

end SES


/-! ## Mayer-Vietoris squares -/

def prod (A B : Cx.{u} R) : Cx.{u} R where
  obj n := A.obj n × B.obj n
  d n := (A.d n).prodMap (B.d n)
  dd x := Prod.ext (A.dd x.1) (B.dd x.2)

def fst (A B : Cx.{u} R) : (prod A B).Hom A where
  f _ := LinearMap.fst R _ _
  commute _ := rfl

def snd (A B : Cx.{u} R) : (prod A B).Hom B where
  f _ := LinearMap.snd R _ _
  commute _ := rfl

lemma prod_h_bijective (A B : Cx.{u} R) (n) :
    Bijective (((fst A B).h n).prod ((snd A B).h n)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x,rfl⟩ := (A.prod B).cl_surj _ x
    rw [LinearMap.prod_apply,Function.prod,Map.h_cl,Map.h_cl] at hx
    have h₁ : A.cl _ ((fst A B).z _ x) = 0 := congrArg Prod.fst hx
    have h₂ : B.cl _ ((snd A B).z _ x) = 0 := congrArg Prod.snd hx
    cases n with
    | zero =>
      rw [cl_zero_iff] at h₁ h₂ ⊢
      exact Prod.ext h₁ h₂
    | succ n =>
      rw [cl_succ_zero_iff] at h₁ h₂ ⊢
      obtain ⟨a,ha⟩ := h₁
      obtain ⟨b,hb⟩ := h₂
      exact ⟨(a,b),Prod.ext ha hb⟩
  · rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := A.cl_surj _ x
    obtain ⟨y,rfl⟩ := B.cl_surj _ y
    exact ⟨(A.prod B).cl _ ⟨(x.1,y.1), Prod.ext x.2 y.2⟩,rfl⟩

def Map.pair (f : A.Hom B) (g : A.Hom C) : A.Hom (B.prod C) where
  f n := (f.f n).prod (g.f n)
  commute x := Prod.ext (f.commute x) (g.commute x)

lemma Map.pair_fst (f : A.Hom B) (g : A.Hom C) (n) (x : A.H n) :
    (fst B C).h n ((f.pair g).h n x) = f.h n x := by
  obtain ⟨x,rfl⟩ := A.cl_surj _ x
  rfl

lemma Map.pair_snd (f : A.Hom B) (g : A.Hom C) (n) (x : A.H n) :
    (snd B C).h n ((f.pair g).h n x) = g.h n x := by
  obtain ⟨x,rfl⟩ := A.cl_surj _ x
  rfl

def Map.diff (f : A.Hom C) (g : B.Hom C) : (A.prod B).Hom C where
  f n := (f.f n).comp (LinearMap.fst _ _ _) - (g.f n).comp (LinearMap.snd _ _ _)
  commute {n} x := by
    change C.d n (f.f n x.1 - g.f n x.2) = _
    rw [map_sub,f.commute,g.commute]
    rfl

lemma Map.diff_h (f : A.Hom C) (g : B.Hom C) (n) (x : (A.prod B).H n) :
    (f.diff g).h n x = f.h n ((fst A B).h n x) - g.h n ((snd A B).h n x) := by
  obtain ⟨x,rfl⟩ := (A.prod B).cl_surj _ x
  rw [Map.h_cl,Map.h_cl,Map.h_cl,Map.h_cl,Map.h_cl,←map_sub]
  rfl

variable {D : Cx.{u} R}

structure MV (f : A.Hom B) (g : A.Hom C) (h : B.Hom D) (k : C.Hom D) : Prop where
  comm : ∀ {n} (a : A.obj n), h.f n (f.f n a) = k.f n (g.f n a)
  uniq : ∀ {n} {a a' : A.obj n}, f.f n a = f.f n a' → g.f n a = g.f n a' → a = a'
  glue : ∀ {n} (b : B.obj n) (c : C.obj n), h.f n b = k.f n c →
    ∃ a, f.f n a = b ∧ g.f n a = c
  surj : ∀ n, Surjective (k.f n)

namespace MV

variable {f : A.Hom B} {g : A.Hom C} {h : B.Hom D} {k : C.Hom D}
variable (m : MV f g h k)
include m

theorem ses : SES (f.pair g) (h.diff k) where
  inj _ _ _ e := m.uniq (congrArg Prod.fst e) (congrArg Prod.snd e)
  ex n x := by
    change h.f n x.1 - k.f n x.2 = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro e
      obtain ⟨a,hf,hg⟩ := m.glue _ _ e
      exact ⟨a,Prod.ext hf hg⟩
    · rintro ⟨a,rfl⟩
      exact m.comm _
  surj n y := by
    obtain ⟨x,hx⟩ := m.surj n (-y)
    refine ⟨(0,x),?_⟩
    change h.f _ 0 - k.f _ x = _
    rw [map_zero,hx,zero_sub,neg_neg]

lemma glue_h {n} (b : B.H n) (c : C.H n) (e : h.h n b = k.h n c) :
    ∃ a, f.h n a = b ∧ g.h n a = c := by
  obtain ⟨x,hx⟩ := (prod_h_bijective B C n).2 (b,c)
  rw [LinearMap.prod_apply,Function.prod, Prod.mk.injEq] at hx
  obtain ⟨rfl,rfl⟩ := hx
  obtain ⟨a,rfl⟩ := (m.ses.exact_b n x).mp (by rw [Map.diff_h,e,sub_self])
  exact ⟨a,(Map.pair_fst ..).symm,(Map.pair_snd ..).symm⟩

lemma comm_h {n} (a : A.H n) : h.h n (f.h n a) = k.h n (g.h n a) := by
  obtain ⟨a,rfl⟩ := A.cl_surj _ a
  simp only [Map.h_cl]
  exact congrArg _ (Subtype.ext (m.comm a.val))

theorem delta_eq_zero {n} (x : D.H n) :
    m.ses.delta n x = 0 ↔ ∃ b c, h.h n b - k.h n c = x := by
  rw [m.ses.exact_c n x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,_,(Map.diff_h ..).symm⟩
  · rintro ⟨b,c,rfl⟩
    obtain ⟨y,hy⟩ := (prod_h_bijective B C n).2 (b,c)
    rw [LinearMap.prod_apply,Function.prod, Prod.mk.injEq] at hy
    obtain ⟨rfl,rfl⟩ := hy
    exact ⟨y,Map.diff_h ..⟩

lemma of_zero {n} (x : A.H (n+1)) (hb : f.h _ x = 0) (hc : g.h _ x = 0) :
    ∃ y, m.ses.delta n y = x := by
  apply (m.ses.exact_a n x).mp
  apply (prod_h_bijective B C _).1
  rw [map_zero,LinearMap.prod_apply,Function.prod,Map.pair_fst,Map.pair_snd,hb,hc]
  rfl

lemma vanish_succ (n) [Subsingleton (D.H n)] [Subsingleton (B.H (n+1))]
    [Subsingleton (C.H (n+1))] : Subsingleton (A.H (n+1)) := by
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := m.of_zero x (Subsingleton.elim ..) (Subsingleton.elim ..)
  obtain ⟨y,rfl⟩ := m.of_zero y (Subsingleton.elim ..) (Subsingleton.elim ..)
  rw [Subsingleton.elim x y]

lemma bijective_of_right (hk : ∀ n, Bijective (k.h n)) (n) : Bijective (f.h n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hc : g.h _ x = 0 := (hk _).1 (by rw [←m.comm_h,hx,map_zero,map_zero])
    cases n with
    | zero =>
      apply m.ses.inj_zero
      apply (prod_h_bijective B C _).1
      rw [map_zero,map_zero,LinearMap.prod_apply,Function.prod,Map.pair_fst,Map.pair_snd,hx,hc]
      rfl
    | succ n =>
      obtain ⟨y,rfl⟩ := m.of_zero x hx hc
      obtain ⟨z,hz⟩ := (hk _).2 (-y)
      exact (m.delta_eq_zero y).mpr ⟨0,z,by rw [map_zero,hz,zero_sub,neg_neg]⟩
  · intro y
    obtain ⟨c,hc⟩ := (hk _).2 (h.h n y)
    obtain ⟨a,ha,-⟩ := m.glue_h y c hc.symm
    exact ⟨a,ha⟩

end MV

end Cx

end OAI.NumberTheory.BSD.RADCOM.AG
