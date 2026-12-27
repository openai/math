module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rill.Residue
public import Mathlib.Algebra.Module.ZMod

/-!
# Groups for a sieve of orbit characters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]

/-- Classes modulo q-th powers in additive notation. -/
def M (L : Type) [Field L] (q : ℕ) := Additive (Rill.Modulus L q)

variable (q : ℕ)

instance : AddCommGroup (M L q) := inferInstanceAs (AddCommGroup (Additive (Rill.Modulus L q)))

def cl (x : Lˣ) : M L q := Additive.ofMul (x : Rill.Modulus L q)

lemma surj_cl : Surjective (cl q (L := L)) :=
  Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _)

@[simp] lemma cl_one : cl q (1 : Lˣ) = 0 := rfl
lemma cl_mul (x y : Lˣ) : cl q (x * y) = cl q x + cl q y := rfl
lemma cl_inv (x : Lˣ) : cl q x⁻¹ = -(cl q x) := rfl

lemma cl_pow (x : Lˣ) (k : ℕ) : cl q (x ^ k) = k • cl q x := by
  rw [cl, cl, QuotientGroup.mk_pow]
  rfl

lemma cl_prod {ι : Type*} (s : Finset ι) (x : ι → Lˣ) :
    cl q (∏ i ∈ s, x i) = ∑ i ∈ s, cl q (x i) := by
  classical
  induction s using Finset.induction_on <;> simp [*, cl_mul]

lemma cl_eq_zero {x : Lˣ} : cl q x = 0 ↔ ∃ y : Lˣ, y ^ q = x :=
  QuotientGroup.eq_one_iff _

instance : Module (ZMod q) (M L q) :=
  AddCommGroup.zmodModule (G := M L q) (n := q) fun x => by
    obtain ⟨x, rfl⟩ := surj_cl q x
    rw [← cl_pow, cl_eq_zero]
    exact ⟨_, rfl⟩

def carries (f : Kˣ →* Lˣ) : M K q →+ M L q :=
  (QuotientGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x q).symm⟩)).toAdditive

lemma carries_cl (f : Kˣ →* Lˣ) (x : Kˣ) :
    carries q f (cl q x) = cl q (f x) := rfl

def un (f : K →+* L) : Kˣ →* Lˣ := Units.map (f : K →* L)

@[simp] lemma un_val (f : K →+* L) (x : Kˣ) : (un f x : L) = f x := rfl

def via (f : K →+* L) : M K q →+ M L q := carries q (un f)

lemma via_cl (f : K →+* L) (x : Kˣ) :
    via q f (cl q x) = cl q (un f x) := rfl

/-- Induced action on classes via `σ`. -/
def ride [Algebra K L] (σ : G ≃* Gal(L/K)) : G →* AddMonoid.End (M L q) where
  toFun g := via q (σ g).toRingHom
  map_one' := by
    rw [map_one]
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x, rfl⟩ := surj_cl q x
    exact congrArg (cl q) (Units.ext rfl)
  map_mul' g h := by
    rw [map_mul]
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x, rfl⟩ := surj_cl q x
    exact congrArg (cl q) (Units.ext rfl)

lemma ride_cl [Algebra K L] (σ : G ≃* Gal(L/K)) (g : G) (x : Lˣ) :
    ride q σ g (cl q x) = cl q (un (σ g).toRingHom x) := rfl

/-- Singular classes. -/
def V (L : Type) [Field L] [NumberField L] (q : ℕ) : AddSubgroup (M L q) :=
  (Rill.V L q).toAddSubgroup

lemma mem_V [NumberField L] {x : Lˣ} :
    cl q x ∈ V L q ↔ (x : Rill.Modulus L q) ∈ Rill.V L q := Iff.rfl

instance [NumberField L] [NeZero q] : Finite (V L q) :=
  inferInstanceAs (Finite (Rill.V L q))

section
variable {X : Type} [AddCommGroup X]
variable (r : G →* AddMonoid.End X)

def delta (g : G) : AddMonoid.End X := r g - 1

/-- `(a-1)(b-1)` as endomorphism. -/
def mask (a b : G) : AddMonoid.End X := delta r a * delta r b

lemma delta_apply (g : G) (x : X) : delta r g x = r g x - x := rfl

lemma mask_apply (a b : G) (x : X) :
    mask r a b x = delta r a (delta r b x) := rfl

def Stable (H : AddSubgroup X) : Prop := ∀ g, ∀ x ∈ H, r g x ∈ H

lemma Stable.delta_mem {H : AddSubgroup X} (h : Stable r H) (g : G) {x : X}
    (hx : x ∈ H) : delta r g x ∈ H := H.sub_mem (h _ _ hx) hx

lemma Stable.mask_mem {H : AddSubgroup X} (h : Stable r H) (a b : G) {x : X}
    (hx : x ∈ H) : mask r a b x ∈ H :=
  h.delta_mem r a (h.delta_mem r b hx)

end

lemma finite_map {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (H : AddSubgroup X)
    [Finite H] (f : X →+ Y) : Finite (H.map f) := by
  apply Finite.of_surjective (α := H) (fun x => ⟨f x, H.mem_map_of_mem _ x.property⟩)
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

section
variable [Algebra K L] (σ : G ≃* Gal(L/K)) (a b : G) (y : Lˣ)

def PV [NumberField L] : AddSubgroup (M L q) := (V L q).map (mask (ride q σ) a b)

lemma mem_PV [NumberField L] {x : M L q} :
    x ∈ PV q σ a b ↔ ∃ y ∈ V L q, mask (ride q σ) a b y = x := Iff.rfl

instance [NumberField L] [NeZero q] : Finite (PV q σ a b) := by
  unfold PV
  apply finite_map

end

section Action
variable {X : Type} [AddCommGroup X] (r : G →* AddMonoid.End X)

lemma acts_mul (a b : G) (x : X) : r (a * b) x = r a (r b x) := by rw [map_mul]; rfl
lemma acts_one (x : X) : r 1 x = x := by rw [map_one]; rfl

lemma delta_acts (a b : G) (x : X) : delta r a (r b x) = r b (delta r a x) := by
  rw [delta_apply, delta_apply, map_sub, ← acts_mul, ← acts_mul, mul_comm]

lemma mask_acts (a b g : G) (x : X) :
    mask r a b (r g x) = r g (mask r a b x) := by
  rw [mask_apply, delta_acts, delta_acts, mask_apply]

lemma delta_delta (a b : G) (x : X) :
    delta r a (delta r b x) = delta r b (delta r a x) := by
  rw [delta_apply r b, map_sub, delta_acts]
  rfl

lemma mask_delta (a b g : G) (x : X) :
    mask r a b (delta r g x) = delta r g (mask r a b x) := by
  rw [delta_apply, map_sub, mask_acts, delta_apply]

end Action

def U (L : Type) [Field L] (q : ℕ) : AddSubgroup (M L q) :=
  (Rill.ray L q).range.toAddSubgroup

lemma mem_U {x : M L q} :
    x ∈ U L q ↔ ∃ u : (𝓞 L)ˣ, cl q (Rill.rise L u) = x := Iff.rfl

lemma cl_mem_U {y} (hy : y ∈ (Rill.rise L).range) : cl q y ∈ U L q := by
  obtain ⟨u, rfl⟩ := hy
  exact (mem_U q).mpr ⟨_, rfl⟩

lemma U_le [NumberField L] : U L q ≤ V L q := Rill.ray_le L q

instance [NumberField L] [NeZero q] : Finite (U L q) :=
  Finite.of_injective _ (AddSubgroup.inclusion_injective (U_le q))

section Orbit
variable [Algebra K L] (σ : G ≃* Gal(L/K)) (y : Lˣ)

def orbitY : AddSubgroup (M L q) :=
  .closure (Set.range (fun g => ride q σ g (cl q y)))

lemma orbitY_le {H : AddSubgroup (M L q)} (h : ∀ g, ride q σ g (cl q y) ∈ H) :
    orbitY q σ y ≤ H :=
  (H.closure_le).mpr (by rintro _ ⟨g, rfl⟩; exact h g)

lemma orbitY_mem (g : G) : ride q σ g (cl q y) ∈ orbitY q σ y :=
  AddSubgroup.subset_closure ⟨g, rfl⟩

lemma orbitY_self : cl q y ∈ orbitY q σ y := by
  simpa only [acts_one] using orbitY_mem q σ y 1

lemma stable_orbitY : Stable (ride q σ) (orbitY q σ y) := by
  intro g
  suffices orbitY q σ y ≤ (orbitY q σ y).comap (ride q σ g) from fun _ hx => this hx
  refine orbitY_le q σ y (fun h => ?_)
  change ride q σ g (ride q σ h _) ∈ orbitY q σ y
  rw [← acts_mul]
  exact orbitY_mem q σ y (g*h)

end Orbit

/-- Stable equality of indices on masking all three groups. -/
def Balances [NumberField L] [Algebra K L]
    (p : Nat.Primes) (σ : G ≃* Gal(L/K)) (a b : G) (y : Lˣ) : Prop :=
  ∃ c : ℕ, ∀ᶠ n : ℕ in atTop,
    let q := p.val ^ n
    let P := mask (ride q σ) a b
    ((orbitY q σ y).map P).relIndex ((U L q).map P) = c ∧
      ((U L q).map P).relIndex ((V L q).map P) = c

def lower {q r : ℕ} (h : q ∣ r) : M L r →+ M L q :=
  (QuotientGroup.map _ _ (MonoidHom.id _) (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := h
    exact ⟨x^k, by change (x^k)^q = x^(q*k); rw [mul_comm, pow_mul]⟩)).toAdditive

lemma lower_cl {q r : ℕ} (h : q ∣ r) (x : Lˣ) : lower h (cl r x) = cl q x := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
