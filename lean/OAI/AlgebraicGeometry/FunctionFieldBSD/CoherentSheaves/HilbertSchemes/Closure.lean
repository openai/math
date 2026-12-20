module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Passes

/-!
# Henselian lifting via schematic closure

A good condition on points, stable under base change. A test point is an
Artin local point satisfying a possibly looser condition.

* Step lifting: good to test.
* Detect goodness for the schematic closure of the test points.

Then taking this closure promotes the lifting property to a genuine
smoothness statement; we lift to a good point.

We include the prescribed special point itself in the closure.
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {R S P : Type} [CommRing R] [CommRing S] [CommRing P]

structure ClosureProblem (f : R →+* P) (v : P →+* S) where
  good : ∀ {B : Type} [CommRing B], (P →+* B) → Prop
  stable : ∀ {A B : Type} [CommRing A] [CommRing B] {x : P →+* A},
    good x → ∀ (a : A →+* B), good (a.comp x)
  test : ∀ {B k : Type} [CommRing B] [Field k], (P →+* B) → (B →+* k) → (S →+* k) → Prop
  lift : ∀ {B A k : Type} [CommRing B] [CommRing A] [Field k]
    [IsLocalRing B] [IsArtinianRing B] [IsLocalRing A] [IsArtinianRing A]
    (s : Step B A k) (x : P →+* A) (_ : good x)
    (a : S →+* k) (_ : s.r.comp x = a.comp v)
    (b : R →+* B) (_ : s.q.comp b = x.comp f),
    ∃ y : P →+* B, s.q.comp y = x ∧ y.comp f = b ∧ test y s.ρ a
  detect : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (x : P →+* T)
    (p : T →+* S) (_ : p.comp x = v) (_ : Surjective p)
    (_ : RingHom.ker p ≤ Ideal.jacobson ⊥)
    (_ : ∀ z, p z = 0 →
      (∀ {B k : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B] [Field k]
        (r : B →+* k) (a : S →+* k) (u : T →+* B) (_ : Surjective r)
        (_ : r.comp u = a.comp p) (_ : test (u.comp x) r a), u z = 0) →
      z = 0),
    good x

namespace ClosureProblem

variable {f : R →+* P} {v : P →+* S}

def ideal (C : ClosureProblem f v) : Ideal P where
  carrier := {z | v z = 0 ∧ ∀ {B k : Type} [CommRing B] [IsLocalRing B]
    [IsArtinianRing B] [Field k]
    (r : B →+* k) (a : S →+* k) (x : P →+* B) (_ : Surjective r)
    (_ : r.comp x = a.comp v) (_ : C.test x r a), x z = 0}
  zero_mem' := by simp
  add_mem' := fun hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero],
    fun r a x s e t => by rw [map_add, hx.2 r a x s e t, hy.2 r a x s e t, add_zero]⟩
  smul_mem' := fun y z hz => ⟨by rw [smul_eq_mul, map_mul, hz.1, mul_zero],
    fun r a x s e t => by rw [smul_eq_mul, map_mul, hz.2 r a x s e t, mul_zero]⟩

theorem solution [IsNoetherianRing R] (C : ClosureProblem f v)
    (hp : Hensel (v.comp f)) (ft : f.FiniteType) :
    ∃ y : P →+* R, y.comp f = .id R ∧ (v.comp f).comp y = v ∧ C.good y := by
  let Q := P ⧸ C.ideal
  let q : P →+* Q := Ideal.Quotient.mk _
  have sq : Surjective q := Ideal.Quotient.mk_surjective
  let w : Q →+* S := Ideal.Quotient.lift _ v (fun _ hx => hx.1)
  let M : Submonoid Q := (⊥ : Submonoid S).comap w
  have one (x : M) : w x = 1 := x.property
  let T := Localization M
  let loc := algebraMap Q T
  let := f.toAlgebra
  have : Algebra.FiniteType R P := ft
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing R _
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing M T inferInstance
  let p : T →+* S := IsLocalization.lift (g := w) (M := M)
    (fun x => (one x).symm ▸ isUnit_one)
  have pl : p.comp loc = w := IsLocalization.lift_comp _
  have e : p.comp (loc.comp q) = v := by rw [← RingHom.comp_assoc, pl]; rfl

  have isUnit_lift (t : T) (ht : p t = 1) : IsUnit t := by
    obtain ⟨⟨x,m⟩,hx⟩ := IsLocalization.surj M t
    change t * loc m = loc x at hx
    have : x ∈ M := by
      change w x = 1
      rw [← pl, RingHom.comp_apply, ← hx, map_mul, ht, one_mul,
        ← RingHom.comp_apply, pl, one]
    exact isUnit_of_mul_isUnit_left (show IsUnit (t * loc m) by
      rw [hx]; exact IsLocalization.map_units T (⟨x,this⟩ : M))

  have good : C.good (loc.comp q) := by
    apply C.detect _ p e
    · intro s
      obtain ⟨x,rfl⟩ := hp.surj s
      exact ⟨_, RingHom.congr_fun e (f x)⟩
    · intro z hz
      rw [Ideal.mem_jacobson_bot]
      exact fun y => isUnit_lift _ (by
        rw [map_add, map_one, map_mul, RingHom.mem_ker.mp hz, zero_mul, zero_add])
    intro z hz h
    obtain ⟨⟨x,m⟩,hx⟩ := IsLocalization.surj M z
    obtain ⟨x,rfl⟩ := sq x
    change z * loc m = loc (q x) at hx
    suffices x ∈ C.ideal by
      refine (IsLocalization.map_units T m).mul_left_eq_zero.mp ?_
      change z * loc m = 0
      rw [hx, show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr this, map_zero]
    refine ⟨?_, ?_⟩
    · rw [← e, RingHom.comp_apply, RingHom.comp_apply, ← hx, map_mul, hz, zero_mul]
    intro B k _ _ _ _ r a y surj ey ty
    let u₀ : Q →+* B := Ideal.Quotient.lift _ y (fun _ h => h.2 r a y surj ey ty)
    have eu : r.comp u₀ = a.comp w := (RingHom.cancel_right sq).mp ey
    have := IsLocalHom.of_surjective _ surj
    have un (m : M) : IsUnit (u₀ m) := by
      rw [← isUnit_map_iff r, ← RingHom.comp_apply, eu,
        RingHom.comp_apply, one, map_one]
      exact isUnit_one
    let u : T →+* B := IsLocalization.lift un
    have ul : u.comp loc = u₀ := IsLocalization.lift_comp _
    have uy : u.comp (loc.comp q) = y := by rw [← RingHom.comp_assoc, ul]; rfl
    have ru : r.comp u = a.comp p := by
      apply IsLocalization.ringHom_ext M
      change (r.comp u).comp loc = (a.comp p).comp loc
      rw [RingHom.comp_assoc, ul, eu, RingHom.comp_assoc, pl]
    have uz := h r a u surj ru (uy.symm ▸ ty)
    rw [← uy, RingHom.comp_apply, RingHom.comp_apply, ← hx, map_mul, uz, zero_mul]

  have stable {A : Type} [CommRing A] (x : Q →+* A)
      (un : ∀ m : M, IsUnit (x m)) : C.good (x.comp q) := by
    have eq : (IsLocalization.lift un).comp loc = x := IsLocalization.lift_comp _
    rw [← eq, RingHom.comp_assoc]
    exact C.stable good _

  have passes {k : Type} [Field k] (a : S →+* k) : Passes (q.comp f) (a.comp w) := by
    intro B A _ _ _ _ _ _ s x ex b eb
    have := IsLocalHom.of_surjective _ s.residue
    have un (m : M) : IsUnit (x m) := by
      rw [← isUnit_map_iff s.r, ← RingHom.comp_apply, ex,
        RingHom.comp_apply, one, map_one]
      exact isUnit_one
    have ev : s.r.comp (x.comp q) = a.comp v := by rw [← RingHom.comp_assoc, ex]; rfl
    obtain ⟨y,ey,yf,test⟩ := C.lift s _ (stable x un) a ev b eb
    have eρ : s.ρ.comp y = a.comp v := by rw [Step.ρ, RingHom.comp_assoc, ey, ev]
    let c : Q →+* B := Ideal.Quotient.lift _ y
      (fun _ h => h.2 s.ρ a y s.ρ_surj eρ test)
    exact ⟨c, (RingHom.cancel_right sq).mp ey, yf⟩

  obtain ⟨x,xf,ex⟩ := hp.steps _
    ((RingHom.FiniteType.of_surjective q sq).comp ft) w rfl passes
  refine ⟨x.comp q, xf, ?_, stable x ?_⟩
  · rw [← RingHom.comp_assoc, ex]; rfl
  · intro m
    apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
    apply hp.jac
    rw [RingHom.mem_ker, map_sub, map_one, ← RingHom.comp_apply, ex, one, sub_self]

end ClosureProblem
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
