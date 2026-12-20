module

public import OAI.NumberTheory.Transcendence.Shared.ModPower
public import Mathlib.Algebra.Exact.Basic

/-!
# Reducing coordinates modulo a power

Auxiliary additive operations on vectors, and identities.
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.ModPower

variable {I A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (p n : ℕ)

lemma pow_nsmul (x : ModPower p A n) : p ^ n • x = 0 := by
  rw [nsmul_eq_mul, Nat.cast_pow, pow_eq_zero, zero_mul]

lemma exact_mk : Exact (fun x : A => p ^ n • x) (mk p n) := by
  intro x
  simp only [mk_eq_zero, dvd_def, Set.mem_range, nsmul_eq_mul, Nat.cast_pow]
  exact exists_congr fun _ => eq_comm

def vmk : (I → A) →+ (I → ModPower p A n) := (mk p n).toAddMonoidHom.compLeft I

def vmap (f : A →+* B) : (I → ModPower p A n) →+ (I → ModPower p B n) :=
  (map p n f).toAddMonoidHom.compLeft I

variable {n} {m : ℕ} in
def vdown (h : m ≤ n) : (I → ModPower p A n) →+ (I → ModPower p A m) :=
  (down p h).toAddMonoidHom.compLeft I

lemma vpow_nsmul (x : I → ModPower p A n) : p ^ n • x = 0 := funext fun _ => pow_nsmul ..

@[simp] lemma vmk_apply (x : I → A) (i : I) : vmk p n x i = mk p n (x i) := rfl

lemma vmk_surjective : Surjective (vmk (I := I) (A := A) p n) :=
  (mk_surjective p n).comp_left

lemma exact_vmk : Exact (fun x : I → A => p ^ n • x) (vmk p n) := by
  intro x
  constructor
  · intro h
    choose y hy using fun i => (exact_mk p n (x i)).mp (congrFun h i)
    exact ⟨y, funext hy⟩
  · rintro ⟨_, rfl⟩
    rw [map_nsmul, vpow_nsmul]

@[simp] lemma vmap_apply (f : A →+* B) (x : I → ModPower p A n) (i : I) :
    vmap p n f x i = map p n f (x i) := rfl

@[simp] lemma vmap_vmk (f : A →+* B) (x : I → A) :
    vmap p n f (vmk p n x) = vmk p n (f ∘ x) := rfl

@[simp] lemma vmap_id (x : I → ModPower p A n) : vmap p n (.id A) x = x := by
  funext i
  rw [vmap_apply, map_id, RingHom.id_apply]

lemma vmap_comp (g : B →+* C) (f : A →+* B) (x : I → ModPower p A n) :
    vmap p n (g.comp f) x = vmap p n g (vmap p n f x) := by
  funext i
  rw [vmap_apply, map_comp]
  rfl

variable {n} {m : ℕ}

@[simp] lemma vdown_apply (h : m ≤ n) (x : I → ModPower p A n) (i : I) :
    vdown p h x i = down p h (x i) := rfl

@[simp] lemma vdown_vmk (h : m ≤ n) (x : I → A) :
    vdown p h (vmk p n x) = vmk p m x := rfl

variable (n) {G : Type*} [AddCommGroup G]

def vdesc (f : (I → A) →+ G) (h : ∀ x, p ^ n • f x = 0) :
    (I → ModPower p A n) →+ G :=
  (vmk p n).liftOfSurjective (vmk_surjective p n) ⟨f, by
    rintro x hx
    obtain ⟨y, rfl⟩ := (exact_vmk p n x).mp hx
    rw [AddMonoidHom.mem_ker, map_nsmul, h]⟩

@[simp] lemma vdesc_vmk (f : (I → A) →+ G) (h : ∀ x, p ^ n • f x = 0) (x : I → A) :
    vdesc p n f h (vmk p n x) = f x := by simp [vdesc]

end OAI.NumberTheory.Transcendence.ModPower
