module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Tower
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness of Tate modules
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate

noncomputable section

open Function

variable {p : Nat.Primes} {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Transition map in the inverse system. -/
def drop (n : ℕ) : ntors A ((p : ℕ)^(n+1)) →+ ntors A ((p : ℕ)^n) :=
  ((nsmulAddMonoidHom (p : ℕ)).domRestrict _).codRestrict _ fun x => ntors.mem_iff.mpr <|
    show (p : ℕ)^n • ((p : ℕ) • (x : A)) = 0 from by
      rw [← mul_smul, ← pow_succ]
      exact ntors.smul_val x

@[simp] theorem drop_proj (n : ℕ) (x : Tate p A) :
    drop n (proj (n+1) x) = proj n x := Subtype.ext (x.step n)

/-- Assemble a compatible family in the inverse limit. -/
def ofLayers (x : ∀ n, ntors A ((p : ℕ)^n)) (h : ∀ n, drop n (x (n+1)) = x n) :
    Tate p A :=
  ⟨fun n => x n, by simpa using ntors.smul_val (x 0), fun n => Subtype.ext_iff.mp (h n)⟩

variable
  (f : ∀ n : ℕ, ntors A ((p : ℕ)^n) →+ ntors B ((p : ℕ)^n))
  (hf : ∀ n x, drop n (f (n+1) x) = f n (drop n x))

/-- Compatible layer maps induce a linear map. -/
def lift : Tate p A →ₗ[ℤ_[p]] Tate p B where
  toFun x := ofLayers (fun n => f n (proj n x)) fun n =>
    by rw [hf, drop_proj]
  map_add' x y := ext fun n => Subtype.ext_iff.mp (map_add (f n) (proj n x) (proj n y))
  map_smul' z x := ext fun n =>
    Subtype.ext_iff.mp (map_nsmul (f n) (PadicInt.toZModPow n z).val (proj n x))

@[simp] theorem proj_lift (x : Tate p A) (n : ℕ) :
    proj n (lift f hf x) = f n (proj n x) := rfl

theorem lift_bijective (h : ∀ n, Bijective (f n)) : Bijective (lift f hf) := by
  constructor
  · intro x y hxy
    ext n
    have := congrArg (proj n) hxy
    rw [proj_lift, proj_lift] at this
    exact Subtype.ext_iff.mp ((h n).1 this)
  · intro y
    choose x hx using fun n => (h n).2 (proj n y)
    refine ⟨ofLayers x (fun n => (h n).1 ?_), ext (fun n => Subtype.ext_iff.mp (hx n))⟩
    rw [← hf, hx, hx, drop_proj]

theorem map_bijective (u : A →+ B) (h : ∀ n, Bijective (ntors.map ((p : ℕ)^n) u)) :
    Bijective (map (p := p) u) :=
  lift_bijective _ (fun _ x => Subtype.ext (map_nsmul u (p : ℕ) (x : A)).symm) h

theorem map_injective (u : A →+ B) (h : Injective u) : Injective (map (p := p) u) :=
  fun _ _ hxy => ext fun n => h (DFunLike.congr_fun hxy n)

theorem map_exact (u : A →+ B) (v : B →+ C) (hu : Injective u) (e : Exact u v) :
    Exact (map (p := p) u) (map v) := by
  intro y
  constructor
  · intro hy
    choose x hx using fun n => (e (y n)).mp (DFunLike.congr_fun hy n)
    exact ⟨⟨x, hu (by rw [hx, apply_zero, map_zero]), fun n =>
      hu (by rw [map_nsmul, hx, hx, step])⟩, ext hx⟩
  · rintro ⟨x,rfl⟩
    ext n; exact (e _).mpr ⟨x n, rfl⟩

theorem map_surjective (u : A →+ B) (v : B →+ C) (hv : Surjective v) (e : Exact u v)
    (hp : Surjective (fun x : A => (p : ℕ) • x)) : Surjective (map (p := p) v) := by
  intro z
  let S (n : ℕ) := {y : B // v y = z n}
  have step' (n : ℕ) (y : S n) : ∃ t : S (n+1), (p : ℕ) • (t : B) = y := by
    obtain ⟨b,hb⟩ := hv (z (n+1))

    obtain ⟨a,ha⟩ := (e ((p : ℕ) • b - y)).mp (by
      rw [map_sub, map_nsmul, hb, step, y.prop, sub_self])
    obtain ⟨x,rfl⟩ := hp a
    have hx : v (u x) = 0 := (e _).mpr ⟨x,rfl⟩
    refine ⟨⟨b - u x, by rw [map_sub, hb, hx, sub_zero]⟩, ?_⟩
    change (p : ℕ) • (b - u x) = _
    rw [smul_sub, ← map_nsmul, ha, sub_sub_cancel]
  choose s hs using step'
  let y : ∀ n, S n := Nat.rec ⟨0,by simp⟩ s
  exact ⟨⟨fun n => (y n).val, rfl, fun n => hs n (y n)⟩, ext fun n => (y n).prop⟩

theorem subsingleton_of_exponent (n : ℕ) (hn : n ≠ 0) (h : ∀ a : A, n • a = 0) :
    Subsingleton (Tate p A) := by
  have z (x : Tate p A) : x = 0 := by
    have : (n : ℤ_[p]) • x = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact ext fun i => h (x i)
    exact (smul_eq_zero.mp this).resolve_left (by exact_mod_cast hn)
  exact ⟨fun x y => (z x).trans (z y).symm⟩

instance [Finite A] : Subsingleton (Tate p A) :=
  letI := Fintype.ofFinite A
  subsingleton_of_exponent _ Fintype.card_pos.ne' (fun _ => card_nsmul_eq_zero)

/-- Commuting with dependent products. -/
def pi {ι : Type*} (X : ι → Type*) [∀ i, AddCommGroup (X i)] :
    Tate p (Π i, X i) ≃ₗ[ℤ_[p]] Π i, Tate p (X i) where
  toLinearMap := LinearMap.pi fun i => map (Pi.evalAddMonoidHom X i)
  invFun x := ⟨fun n i => x i n, funext fun i => (x i).apply_zero,
    fun n => funext fun i => (x i).step n⟩
  left_inv _ := rfl
  right_inv _ := rfl

def mapAdd : (A →+ B) →+ (Tate p A →ₗ[ℤ_[p]] Tate p B) where
  toFun := map
  map_zero' := rfl
  map_add' _ _ := rfl

theorem map_comp (u : A →+ B) (v : B →+ C) :
    map (p := p) (v.comp u) = (map v).comp (map u) := rfl

theorem map_id : map (p := p) (AddMonoidHom.id A) = LinearMap.id := rfl

theorem continuous_map (u : A →+ B) : Continuous (map (p := p) u) := by
  let : TopologicalSpace A := ⊥
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : DiscreteTopology B := ⟨rfl⟩
  rw [continuous_iff]
  exact fun n => (continuous_of_discreteTopology (f := u)).comp (continuous_iff.mp continuous_id n)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate
