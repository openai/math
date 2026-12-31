module

public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField

/-! # Lifting homomorphisms to perfect algebras -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF.FunctionField

variable {k : Type} [Field k] [IsAlgClosed k] (D : FunctionField k)

variable (p : ℕ) [ExpChar k p] {R : Type*} [CommRing R] [Algebra k R] [PerfectRing R p]

private theorem injective_power (n : ℕ) : Function.Injective (fun x : R => x ^ (p ^ n)) := by
  induction n with
  | zero => simp [Function.Injective]
  | succ n ih =>
    simp only [pow_succ, pow_mul]
    exact (PerfectRing.bijective_frobenius (p := p)).injective.comp ih

omit [IsAlgClosed k] in
private theorem lift_aux {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Nontrivial B] (i : A →ₐ[k] B) (hi : Function.Injective i)
    (hd : ∀ x : B, ∃ (n : ℕ) (y : A), i y = x ^ (p ^ n))
    (f : A →ₐ[k] R) :
    ∃ g : B →ₐ[k] R, ∀ y, g (i y) = f y := by
  cases subsingleton_or_nontrivial R
  · exact ⟨default, fun _ => Subsingleton.elim ..⟩
  have := expChar_of_injective_algebraMap (algebraMap k R).injective p
  have := expChar_of_injective_algebraMap (algebraMap k B).injective p
  let Good (x : B) (z : R) := ∀ᶠ n : ℕ in atTop, ∃ y : A,
    i y = x ^ (p ^ n) ∧ f y = z ^ (p ^ n)
  have hex (x : B) : ∃ z, Good x z := by
    obtain ⟨n, y, hy⟩ := hd x
    obtain ⟨z, hz⟩ := (iterateFrobeniusEquiv R p n).surjective (f y)
    rw [iterateFrobeniusEquiv_def] at hz
    refine ⟨z, ?_⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add]
    exact ⟨y ^ (p ^ d), by rw [map_pow, hy, pow_mul], by rw [map_pow, ← hz, pow_mul]⟩
  choose g hg using hex
  have eq (x : B) (z : R) (h : Good x z) : g x = z := by
    obtain ⟨n, ⟨y, hy, he⟩, y', hy', he'⟩ := ((hg x).and h).exists
    obtain rfl := hi (hy.trans hy'.symm)
    exact injective_power p n (he.symm.trans he')
  have ext (y : A) : g (i y) = f y :=
    eq _ _ (.of_forall fun n => ⟨y ^ (p ^ n), map_pow .., map_pow ..⟩)
  refine ⟨{ toFun := g
            map_zero' := by simpa using ext 0
            map_one' := by simpa using ext 1
            map_add' := ?_
            map_mul' := ?_
            commutes' := fun c => by simpa using ext (algebraMap k A c) }, ext⟩
  · intro x x'
    refine eq _ _ ?_
    filter_upwards [hg x, hg x'] with n hx hx'
    obtain ⟨y, a, b⟩ := hx; obtain ⟨y', a', b'⟩ := hx'
    exact ⟨y * y', by rw [map_mul, a, a', mul_pow], by rw [map_mul, b, b', mul_pow]⟩
  · intro x x'
    refine eq _ _ ?_
    filter_upwards [hg x, hg x'] with n hx hx'
    obtain ⟨y, a, b⟩ := hx; obtain ⟨y', a', b'⟩ := hx'
    exact ⟨y + y', by rw [map_add, a, a', add_pow_expChar_pow],
      by rw [map_add, b, b', add_pow_expChar_pow]⟩

variable {S : Set D.Places} {w : D.Places}

theorem incl_injective : Function.Injective D.incl := D.incl.injective

theorem inclReg_injective : Function.Injective (D.inclReg S) :=
  fun _ _ h => Subtype.ext (D.incl_injective (congrArg Subtype.val h))

theorem inclLocal_injective : Function.Injective (D.inclLocal w) :=
  fun _ _ h => Subtype.ext (D.incl_injective (congrArg Subtype.val h))

theorem downReg (x : D.reg S) : ∃ (n : ℕ) (y : affine S), D.inclReg S y = x ^ (p ^ n) := by
  obtain ⟨n, y, h⟩ := D.down p x
  exact ⟨n, ⟨y, D.incl_mem_reg.mp (h.symm ▸ pow_mem x.property _)⟩, Subtype.ext h⟩

theorem downLocal (x : D.localRing w) :
    ∃ (n : ℕ) (y : w.ring), D.inclLocal w y = x ^ (p ^ n) := by
  obtain ⟨n, y, h⟩ := D.down p x
  exact ⟨n, ⟨y, (D.incl_mem_localRing w).mp (h.symm ▸ pow_mem x.property _)⟩, Subtype.ext h⟩

include p in
theorem exists_liftReg (f : affine S →ₐ[k] R) :
    ∃ g : D.reg S →ₐ[k] R, ∀ y, g (D.inclReg S y) = f y :=
  lift_aux p _ D.inclReg_injective (D.downReg p) f

/-- Extension to a perfect target. -/
def liftReg (f : affine S →ₐ[k] R) : D.reg S →ₐ[k] R :=
  (D.exists_liftReg p f).choose

@[simp] theorem liftReg_incl (f : affine S →ₐ[k] R) (y) :
    D.liftReg p f (D.inclReg S y) = f y :=
  (D.exists_liftReg p f).choose_spec y

include p in
theorem homReg_ext {g g' : D.reg S →ₐ[k] R}
    (h : ∀ y, g (D.inclReg S y) = g' (D.inclReg S y)) : g = g' := by
  apply AlgHom.ext
  intro x
  obtain ⟨n, y, hy⟩ := D.downReg p x
  exact injective_power p n (by simpa [hy] using h y)

include p in
theorem exists_liftLocal (f : w.ring →ₐ[k] R) :
    ∃ g : D.localRing w →ₐ[k] R, ∀ y, g (D.inclLocal w y) = f y :=
  lift_aux p _ D.inclLocal_injective (D.downLocal p) f

/-- Extension to a perfect target. -/
def liftLocal (f : w.ring →ₐ[k] R) : D.localRing w →ₐ[k] R :=
  (D.exists_liftLocal p f).choose

@[simp] theorem liftLocal_incl (f : w.ring →ₐ[k] R) (y) :
    D.liftLocal p f (D.inclLocal w y) = f y :=
  (D.exists_liftLocal p f).choose_spec y

include p in
theorem homLocal_ext {g g' : D.localRing w →ₐ[k] R}
    (h : ∀ y, g (D.inclLocal w y) = g' (D.inclLocal w y)) : g = g' := by
  apply AlgHom.ext
  intro x
  obtain ⟨n, y, hy⟩ := D.downLocal p x
  exact injective_power p n (by simpa [hy] using h y)

include p in
theorem exists_lift (f : D.F →ₐ[k] R) :
    ∃ g : D.Generic →ₐ[k] R, ∀ y, g (D.incl y) = f y :=
  lift_aux p _ D.incl_injective (D.down p) f

/-- Extension to a perfect target. -/
def lift (f : D.F →ₐ[k] R) : D.Generic →ₐ[k] R :=
  (D.exists_lift p f).choose

@[simp] theorem lift_incl (f : D.F →ₐ[k] R) (y) :
    D.lift p f (D.incl y) = f y :=
  (D.exists_lift p f).choose_spec y

include p in
theorem hom_ext {g g' : D.Generic →ₐ[k] R}
    (h : ∀ y, g (D.incl y) = g' (D.incl y)) : g = g' := by
  apply AlgHom.ext
  intro x
  obtain ⟨n, y, hy⟩ := D.down p x
  exact injective_power p n (by simpa [hy] using h y)

end OAI.AlgebraicGeometry.Langlands.CFF.FunctionField
