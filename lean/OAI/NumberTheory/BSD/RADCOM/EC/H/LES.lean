module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Cx

/-! # Long exact sequences and products of complexes -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG
open Function

universe u

variable {R : Type} [CommRing R]

section

variable {A B C A' B' C' : ℕ → Type*}
variable [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
variable [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
variable [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
variable [∀ n, AddCommGroup (A' n)] [∀ n, Module R (A' n)]
variable [∀ n, AddCommGroup (B' n)] [∀ n, Module R (B' n)]
variable [∀ n, AddCommGroup (C' n)] [∀ n, Module R (C' n)]

/-- The long sequence
`0 → A 0 → B 0 → C 0 → A 1 → ⋯`
is exact. -/
structure LES (i : ∀ n, A n →ₗ[R] B n) (p : ∀ n, B n →ₗ[R] C n)
    (δ : ∀ n, C n →ₗ[R] A (n+1)) : Prop where
  inj_zero : Injective (i 0)
  exact_b n : Exact (i n) (p n)
  exact_c n : Exact (p n) (δ n)
  exact_a n : Exact (δ n) (i (n+1))

variable {i : ∀ n, A n →ₗ[R] B n} {p : ∀ n, B n →ₗ[R] C n} {δ : ∀ n, C n →ₗ[R] A (n+1)}
variable {i' : ∀ n, A' n →ₗ[R] B' n} {p' : ∀ n, B' n →ₗ[R] C' n}
variable {δ' : ∀ n, C' n →ₗ[R] A' (n+1)}

lemma exact_transport {M N P M' N' P' : Type*} [Zero P] [Zero P']
    {f : M → N} {g : N → P} {f' : M' → N'} {g' : N' → P'} (h : Exact f g)
    {a : M → M'} {b : N → N'} {c : P → P'}
    (ha : Surjective a) (hb : Surjective b) (hc : Injective c)
    (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ y, g' (b y) = c (g y))
    (hz : c 0 = 0) : Exact f' g' := by
  intro y'
  constructor
  · obtain ⟨y,rfl⟩ := hb y'
    rw [hg, ← hz, hc.eq_iff, h]
    rintro ⟨x,rfl⟩
    exact ⟨_,hf x⟩
  · rintro ⟨x',rfl⟩
    obtain ⟨x,rfl⟩ := ha x'
    rw [hf,hg,(h _).mpr ⟨x,rfl⟩,hz]

lemma inj_transport {M N M' N' : Type*} {f : M → N} {f' : M' → N'} (h : Injective f)
    {a : M → M'} {b : N → N'} (ha : Surjective a) (hb : Injective b)
    (hf : ∀ x, f' (a x) = b (f x)) : Injective f' := by
  intro x' y' he
  obtain ⟨x,rfl⟩ := ha x'
  obtain ⟨y,rfl⟩ := ha y'
  rw [hf,hf] at he
  exact congrArg a (h (hb he))

lemma LES.transport (h : LES i p δ)
    (a : ∀ n, A n →ₗ[R] A' n) (b : ∀ n, B n →ₗ[R] B' n) (c : ∀ n, C n →ₗ[R] C' n)
    (ha : ∀ n, Bijective (a n)) (hb : ∀ n, Bijective (b n)) (hc : ∀ n, Bijective (c n))
    (hi : ∀ n x, i' n (a n x) = b n (i n x))
    (hp : ∀ n x, p' n (b n x) = c n (p n x))
    (hd : ∀ n x, δ' n (c n x) = a (n+1) (δ n x)) :
    LES i' p' δ' where
  inj_zero := inj_transport h.inj_zero (ha _).2 (hb _).1 (hi _)
  exact_b n := exact_transport (h.exact_b n) (ha _).2 (hb _).2 (hc _).1 (hi n) (hp n) (map_zero _)
  exact_c n := exact_transport (h.exact_c n) (hb _).2 (hc _).2 (ha _).1 (hp n) (hd n) (map_zero _)
  exact_a n := exact_transport (h.exact_a n) (hc _).2 (ha _).2 (hb _).1 (hd n) (hi _) (map_zero _)

end

namespace Cx

lemma SES.les {A B C : Cx.{u} R} {i : A.Hom B} {p : B.Hom C} (e : SES i p) :
    LES i.h p.h e.delta :=
  ⟨e.inj_zero,e.exact_b,e.exact_c,e.exact_a⟩

variable {ι : Type} {A B : Cx.{u} R}

section

variable (C : ι → Cx.{u} R)

/-- Product of cochain complexes. -/
def pi : Cx.{u} R where
  obj n := ∀ i, (C i).obj n
  d n := LinearMap.pi fun i => ((C i).d n).comp (LinearMap.proj i)
  dd x := funext fun i => (C i).dd (x i)

def proj (i) : (pi C).Hom (C i) where
  f _ := LinearMap.proj i
  commute _ := rfl

variable {C} {n : ℕ}

def piMap (g : ∀ i, B.Hom (C i)) : B.Hom (pi C) where
  f n := LinearMap.pi fun i => (g i).f n
  commute x := funext fun i => (g i).commute x

def piCycle (z : ∀ i, (C i).Z n) : (pi C).Z n :=
  ⟨fun i => (z i).val,funext fun i => (z i).property⟩

variable (C)

lemma h_pi_bijective (n : ℕ) :
    Bijective (LinearMap.pi (fun i => (proj C i).h n)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x e
    obtain ⟨z,rfl⟩ := (pi C).cl_surj n x
    have hz (i) : (C i).cl n ((proj C i).z n z) = 0 := by
      rw [←Map.h_cl]
      exact congrFun e i
    cases n with
    | zero =>
      rw [cl_zero_iff]
      exact funext fun i => ((C i).cl_zero_iff _).mp (hz i)
    | succ n =>
      rw [cl_succ_zero_iff]
      choose d hd using fun i => ((C i).cl_succ_zero_iff _).mp (hz i)
      exact ⟨d,funext hd⟩
  · intro x
    choose z hz using fun i => (C i).cl_surj n (x i)
    exact ⟨(pi C).cl n (piCycle z),funext fun i =>
      ((proj C i).h_cl _).trans (hz i)⟩

lemma proj_piMap (g : ∀ i, B.Hom (C i)) (i) (x : B.H n) :
    (proj C i).h n ((piMap g).h n x) = (g i).h n x := by
  obtain ⟨z,rfl⟩ := B.cl_surj n x
  rw [Map.h_cl,Map.h_cl,Map.h_cl]
  rfl

end

variable {C : ι → Cx.{u} R} {f : A.Hom B} {g : ∀ i, B.Hom (C i)}
variable {M N : ℕ → Type*} {P : ι → ℕ → Type*}
variable [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
variable [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
variable [∀ i n, AddCommGroup (P i n)] [∀ i n, Module R (P i n)]

lemma SES.pi_les (e : SES f (piMap g))
    (v : ∀ n, M n →ₗ[R] N n)
    (w : ∀ n, N n →ₗ[R] (∀ i, P i n))
    (a : ∀ n, A.H n →ₗ[R] M n)
    (b : ∀ n, B.H n →ₗ[R] N n)
    (c : ∀ i n, (C i).H n →ₗ[R] P i n)
    (ha : ∀ n, Bijective (a n))
    (hb : ∀ n, Bijective (b n))
    (hc : ∀ i n, Bijective (c i n))
    (hf : ∀ n x, v n (a n x) = b n (f.h n x))
    (hg : ∀ i n y, w n (b n y) i = c i n ((g i).h n y))
    (ca : ∀ n, A.Z n → M n) (cc : ∀ i n, (C i).Z n → P i n)
    (hca : ∀ n z, a n (A.cl n z) = ca n z)
    (hcc : ∀ i n z, c i n ((C i).cl n z) = cc i n z) :
    ∃ δ, LES v w δ ∧ ∀ n (x : ∀ i, P i n) y, (
      ∃ (r : A.Z (n+1)) (d : B.obj n) (z : ∀ i, (C i).Z n),
        (∀ i, (g i).f n d = (z i).val) ∧
        f.f (n+1) r.val = B.d n d ∧
        (∀ i, cc i n (z i) = x i) ∧
        ca (n+1) r = y
    ) ↔ δ n x = y := by
  let k n : (pi C).H n →ₗ[R] (∀ i, P i n) :=
    LinearMap.pi fun i => (c i n).comp ((proj C i).h n)
  have hk (n) : Bijective (k n) :=
    (Equiv.piCongrRight (fun i => Equiv.ofBijective _ (hc i n))).bijective.comp (h_pi_bijective C n)
  let δ n := (a (n+1)).comp ((e.delta n).comp (LinearEquiv.ofBijective _ (hk n)).symm.toLinearMap)
  have hd (n x) : δ n (k n x) = a (n+1) (e.delta n x) :=
    congrArg (a _ ∘ e.delta n) ((LinearEquiv.ofBijective _ (hk n)).symm_apply_apply x)
  have hcl (n z i) : k n ((pi C).cl n z) i = cc i n ((proj C i).z n z) := by
    change c i n ((proj C i).h n _) = _
    rw [Map.h_cl,hcc]
  refine ⟨δ,e.les.transport a b k ha hb hk hf ?_ hd,?_⟩
  · intro n x
    funext i
    rw [hg, ← proj_piMap]
    rfl
  · intro n x y
    constructor
    · rintro ⟨r,d,z,h1,h2,h3,rfl⟩
      have hx : k n ((pi C).cl n (piCycle z)) = x :=
        funext fun i => (hcl ..).trans (h3 i)
      rw [←hx,hd,e.delta_cl (piCycle z) d r (funext h1) h2,hca]
    · rintro rfl
      obtain ⟨x',rfl⟩ := (hk n).2 x
      obtain ⟨z,rfl⟩ := (pi C).cl_surj n x'
      obtain ⟨d,r,h1,h2⟩ := e.exStepZ z
      rw [hd,e.delta_cl _ d r h1 h2,hca]
      exact ⟨r,d,fun i => (proj C i).z n z,fun i => congrFun h1 i,
        h2,fun _ => (hcl ..).symm,rfl⟩

end Cx
end OAI.NumberTheory.BSD.RADCOM.AG
