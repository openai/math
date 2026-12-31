module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Leg

/-!
# Uniform powers for coprime-away gluing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open ENV

section Action

variable {A R M : Type*} [CommMonoid A] [Ring R] [AddCommGroup M] [Module R M]
variable (φ : A →* Module.End R M)

lemma commute_apply (x y : A) (z : M) :
    φ x (φ y z) = φ y (φ x z) := by
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

lemma range_anti {x y : A} (h : x ∣ y) :
    LinearMap.range (φ y) ≤ LinearMap.range (φ x) := by
  obtain ⟨c,rfl⟩ := h
  rintro _ ⟨z,rfl⟩
  rw [map_mul]
  exact ⟨_,Module.End.mul_apply .. |>.symm⟩

end Action

section Comm

variable {p : ℕ} {A : Type*} [CommRing A]

def stable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (φ : A →+* Module.End R M) (N : Submodule R M) : Prop :=
  ∀ a, ∀ x ∈ N, φ a x ∈ N

lemma glue {x y : A} (h : Coaway p x y) :
    ∃ k : ℕ, ∀ {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
      (φ : A →+* Module.End R M) (N) (_ : stable φ N) (z),
      z ∈ LinearMap.range (φ x) ⊔ N → z ∈ LinearMap.range (φ y) ⊔ N →
      p^k • z ∈ LinearMap.range (φ (x*y)) ⊔ N := by
  obtain ⟨k,u,v,e⟩ := h
  use k
  intro R M _ _ _ φ N hn z hx hy
  have unit : p^k • z = φ (p^k) z := by
    rw [← Nat.cast_pow, map_natCast, Module.End.natCast_apply]
  have side (a b c : A) (h : z ∈ LinearMap.range (φ b) ⊔ N) :
      φ (a*c) z ∈ LinearMap.range (φ (a*b)) ⊔ N := by
    obtain ⟨_,⟨w,rfl⟩,t,ht,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add, ← Module.End.mul_apply, ← map_mul, mul_right_comm, map_mul φ (a*b),
      Module.End.mul_apply]
    exact Submodule.add_mem_sup ⟨_,rfl⟩ (hn _ _ ht)
  rw [unit,e,map_add,LinearMap.add_apply]
  refine Submodule.add_mem _ (side _ _ _ hy) ?_
  rw [mul_comm x y]
  exact side _ _ _ hx

lemma remove {x y : A} (h : Coaway p x y) :
    ∃ k : ℕ, ∀ {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
      (φ : A →+* Module.End R M) (N) (_ : stable φ N) (z),
      φ y z ∈ N → p^k • z ∈ LinearMap.range (φ x) ⊔ N := by
  obtain ⟨k,u,v,e⟩ := h
  use k
  intro R M _ _ _ φ N hn z hy
  have unit : p^k • z = φ (p^k) z := by
    rw [← Nat.cast_pow, map_natCast, Module.End.natCast_apply]
  rw [unit,e,map_add,LinearMap.add_apply, map_mul, mul_comm y, map_mul,
    Module.End.mul_apply, Module.End.mul_apply]
  exact Submodule.add_mem_sup ⟨_,rfl⟩ (hn _ _ hy)

end Comm

variable {p : ℕ} [Fact p.Prime]

lemma factorLeg {a b c : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) :
    ∃ r : Light p, leg p 0 c = leg p a b * r ∧ Coaway p (leg p a b) r := by
  refine ⟨leg p 0 a * leg p b c, ?_,
    Coaway.symm (Coaway.mul (leg_apart p ha le_rfl ab)
      (Coaway.symm (leg_apart p ab le_rfl bc)))⟩
  rw [mul_left_comm, leg_mul_leg p ab bc, leg_mul_leg p ha (ab.trans bc)]

lemma chain (p : ℕ) [Fact p.Prime] (n : ℕ)
    (f : ℕ → ℝ) (m : ℕ)
    (h : ∀ i < m, 0 ≤ f i ∧ f i ≤ f (i+1)) :
    ∃ k : ℕ, ∀ {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
      (φ : Light p →+* Module.End R M) (z)
      (_ : z ∈ LinearMap.range (φ (leg p 0 (f 0)^n)))
      (_ : ∀ i < m, z ∈ LinearMap.range (φ (leg p (f i) (f (i+1))^n))),
      p^k • z ∈ LinearMap.range (φ (leg p 0 (f m)^n)) := by
  induction m with
  | zero => exact ⟨0, fun _ _ v _ => by simpa using v⟩
  | succ m ih =>
    obtain ⟨k,u⟩ := ih fun i hi => h i (by omega)
    obtain ⟨nm,a⟩ := h m (by omega)
    obtain ⟨j,v⟩ := glue (Coaway.pow (leg_apart p nm le_rfl a) n n)
    use j+k
    intro R M _ _ _ φ z b c
    specialize v φ ⊥ (by simp [stable])
    simp only [sup_bot_eq] at v
    rw [pow_add, mul_smul, ← leg_mul_leg p nm a, mul_pow]
    exact v _ (u _ _ b fun i hi => c i (by omega))
      (Submodule.smul_of_tower_mem _ _ (c m (by omega)))

/-- Subdivide a positive band into short bands. -/
lemma bisect {r t : ℝ} (rpos : 0 < r) (P : ℝ → ℝ → Prop)
    (short : ∀ a b : ℝ, r ≤ a → a ≤ b → b ≤ t → b ≤ 2*a → P a b)
    (concat : ∀ a b c, r ≤ a → a ≤ b → b ≤ c → c ≤ t →
      P a b → P b c → P a c) (rt : r ≤ t) : P r t := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt ((t-r)/r) (by norm_num : (1:ℝ)<2)
  suffices ∀ a b, r ≤ a → a ≤ b → b ≤ t → b-a < 2^n*r → P a b from
    this r t le_rfl rt le_rfl ((div_lt_iff₀ rpos).mp h)
  clear h
  induction n with
  | zero =>
    intro a b ra ab bt d
    rw [pow_zero] at d
    exact short a b ra ab bt (by linarith)
  | succ n ih =>
    intro a b ra ab bt d
    have s : a ≤ (a+b)/2 := by linarith
    have u : (a+b)/2 ≤ b := by linarith
    rw [pow_succ] at d
    exact concat _ _ _ ra s u bt (ih _ _ ra s (u.trans bt) (by linarith))
      (ih _ _ (ra.trans s) u bt (by linarith))

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
