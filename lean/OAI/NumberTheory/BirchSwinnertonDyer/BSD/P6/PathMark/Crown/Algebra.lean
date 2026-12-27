module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Grade

/-!
# Bigraded DG algebras

We work in bigraded vector spaces with a fixed homogeneous basis, see `Grade`.

* `D`: chain complex in each rank
* `D.QI`: single-rank quasi-isomorphism condition (to use in conjunction with `D.Maps`)
* `Alg`: associative DG algebra with central stabilization element
* `Action`: right action of an `Alg`
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

variable {α β γ : Type}

/-! ## Chain complexes -/

/-- Chain complex in each rank. -/
structure D (α : Type) extends Grade α where
  δ : Free α →ₗ[ℚ] Free α
  δδ (x) : δ (δ x) = 0
  δ_pure : ∀ {x r d}, toGrade.Pure x r d → toGrade.Pure (δ x) r (d - 1)

attribute [simp] D.δδ

namespace D

variable (A : D α) (B : D β)

theorem δ_sign (x) : A.δ (A.sign x) = -A.sign (A.δ x) := by
  induction x using Free.ind with
  | atom a =>
    rw [A.sign_dot, map_smul, (A.δ_pure (A.pure_dot a)).sign_eq]
    simp
  | zero => simp
  | add _ _ hv hw => simp [hv, hw, neg_add_rev, add_comm]
  | smul _ _ hv => simp [hv]

/-- Chain map, shifting rank by `s`. -/
structure Maps (f : Free α →ₗ[ℚ] Free β) (s : ℤ := 0) : Prop where
  map_pure : ∀ {x r d}, A.Pure x r d → B.Pure (f x) (r + s) d
  map_δ (x) : f (A.δ x) = B.δ (f x)

/--
Single-rank quasi-isomorphism test via the cone, *not* including the chain map condition.
Use together with `A.Maps B f s`: it says that the component from rank `r` to rank `r+s`
is a quasi-isomorphism.
-/
def QI (f : Free α →ₗ[ℚ] Free β) (s r : ℤ) : Prop :=
  ∀ {y x d}, A.Pure y r (d - 1) → B.Pure x (r + s) d →
    B.δ x = f y → A.δ y = 0 →
    ∃ w z, A.Pure w r d ∧ B.Pure z (r + s) (d + 1) ∧
      A.δ w = y ∧ f w + B.δ z = x

variable {A B} {C : D γ} {f : Free α →ₗ[ℚ] Free β} {g : Free β →ₗ[ℚ] Free γ} {s t r : ℤ}

theorem Maps.pure (hf : A.Maps B f) {x r d} (hx : A.Pure x r d) : B.Pure (f x) r d :=
  (hf.map_pure hx).change (add_zero _) rfl

theorem Maps.map_sign (hf : A.Maps B f s) (x) :
    f (A.sign x) = B.sign (f x) :=
  (A.sign_map B.toGrade f (fun a =>
    (hf.map_pure (A.pure_dot a)).mono fun _ => And.right) x).symm

theorem Maps.comp (hg : B.Maps C g t) (hf : A.Maps B f s) :
    A.Maps C (g.comp f) (s + t) where
  map_pure hx := (hg.map_pure (hf.map_pure hx)).change (add_assoc ..) rfl
  map_δ x := by simp [hf.map_δ, hg.map_δ]

namespace QI

theorem surj (qi : A.QI B f s r)
    {x d} (hx : B.Pure x (r + s) d) (hx' : B.δ x = 0) :
    ∃ w z, A.Pure w r d ∧ B.Pure z (r + s) (d + 1) ∧
      A.δ w = 0 ∧ f w + B.δ z = x :=
  qi .zero hx (by simp [hx']) (map_zero _)

theorem inj (qi : A.QI B f s r)
    {y x d} (hy : A.Pure y r d) (hx : B.Pure x (r + s) (d + 1))
    (hx' : B.δ x = f y) (hy' : A.δ y = 0) :
    ∃ w, A.Pure w r (d + 1) ∧ A.δ w = y := by
  obtain ⟨w, _, hw, _, hw', _⟩ := qi (hy.change rfl (by omega)) hx hx' hy'
  exact ⟨w, hw, hw'⟩

theorem surj₀ (qi : A.QI B f 0 r)
    {x d} (hx : B.Pure x r d) (hx' : B.δ x = 0) :
    ∃ w z, A.Pure w r d ∧ B.Pure z r (d + 1) ∧
      A.δ w = 0 ∧ f w + B.δ z = x := by
  simpa only [add_zero] using qi.surj (hx.change (add_zero _).symm rfl) hx'

theorem criterion (hf : A.Maps B f s)
    (surjective : ∀ {x d}, B.Pure x (r + s) d → B.δ x = 0 →
      ∃ w z, A.Pure w r d ∧ B.Pure z (r + s) (d + 1) ∧
        A.δ w = 0 ∧ f w + B.δ z = x)
    (injective : ∀ {y x d}, A.Pure y r d → B.Pure x (r + s) (d + 1) →
      B.δ x = f y → A.δ y = 0 → ∃ w, A.Pure w r (d + 1) ∧ A.δ w = y) :
    A.QI B f s r := by
  intro y x d hy hx hx' hy'
  obtain ⟨w, hw, hw'⟩ := injective hy (hx.change rfl (by omega)) hx' hy'
  rw [sub_add_cancel] at hw
  obtain ⟨v, z, hv, hz, hv', hz'⟩ := surjective (hx.sub (hf.map_pure hw))
    (by rw [map_sub, hx', ← hf.map_δ, hw', sub_self])
  exact ⟨w + v, z, hw.add hv, hz, by rw [map_add, hw', hv', add_zero],
    by rw [map_add, add_assoc, hz', add_sub_cancel]⟩

theorem comp (qg : B.QI C g t (r + s)) (qf : A.QI B f s r)
    (hg : B.Maps C g t) (hf : A.Maps B f s) :
    A.QI C (g.comp f) (s + t) r := by
  intro y x d hy hx hx' hy'
  obtain ⟨v, z, hv, hz, hv', hz'⟩ := qg (hf.map_pure hy)
    (hx.change (add_assoc ..).symm rfl) hx' (by rw [← hf.map_δ, hy', map_zero])
  obtain ⟨w, u, hw, hu, hw', hu'⟩ := qf hy hv hv' hy'
  refine ⟨w, g u + z, hw, ((hg.map_pure hu).add hz).change (add_assoc ..) rfl, hw', ?_⟩
  rw [LinearMap.comp_apply, map_add, ← hg.map_δ, ← add_assoc, ← map_add, hu', hz']

end QI
end D

/-! ## Algebras -/

/-- Associative DG algebra with a central stabilization element in rank 1, degree 0.
`u n` is its `n`-th power. -/
structure Alg (α : Type) extends D α where
  mul : Free α →ₗ[ℚ] Free α →ₗ[ℚ] Free α
  u : ℕ → Free α
  assoc (x y z) : mul (mul x y) z = mul x (mul y z)
  δ_mul (x y) : δ (mul x y) = mul (δ x) y + mul (toGrade.sign x) (δ y)
  mul_pure : ∀ {x y r d s e}, toGrade.Pure x r d → toGrade.Pure y s e →
    toGrade.Pure (mul x y) (r + s) (d + e)
  u_pure (n) : toGrade.Pure (u n) n 0
  u_mul_u (m n) : mul (u m) (u n) = u (m + n)
  mul_u_zero (x) : mul x (u 0) = x
  mul_u_comm (x n) : mul x (u n) = mul (u n) x
  δ_u (n) : δ (u n) = 0

attribute [simp] Alg.mul_u_zero Alg.δ_u

namespace Alg

variable (A : Alg α) (B : Alg β)

/-- Graded DG algebra map preserving stabilization. -/
structure Maps (f : Free α →ₗ[ℚ] Free β) : Prop extends A.toD.Maps B.toD f where
  map_mul (x y) : f (A.mul x y) = B.mul (f x) (f y)
  map_u (n) : f (A.u n) = B.u n

/-- Concentrated in the first quadrant, rank zero has only the unit, each nonnegative rank's
degree-zero piece spanned by stabilization (nonzero also in homology). -/
structure Tip : Prop where
  rk_nonneg (a) : 0 ≤ A.rk a
  deg_nonneg (a) : 0 ≤ A.deg a
  deg_eq_zero : ∀ {a}, A.rk a = 0 → A.deg a = 0
  span : ∀ {n : ℕ} {x}, A.Pure x n 0 → ∃ c : ℚ, x = c • A.u n
  nonboundary : ∀ {n : ℕ} {x}, A.Pure x n 1 → A.δ x ≠ A.u n

@[simp] theorem u_zero_mul (x) : A.mul (A.u 0) x = x := by
  rw [← A.mul_u_comm, A.mul_u_zero]

theorem one_pure : A.Pure (A.u 0) 0 0 :=
  (A.u_pure 0).change (Nat.cast_zero) rfl

@[simp] theorem sign_u (n) : A.sign (A.u n) = A.u n := by
  rw [(A.u_pure n).sign_eq, phase_zero, one_smul]

theorem sign_mul (x y) : A.sign (A.mul x y) = A.mul (A.sign x) (A.sign y) :=
  A.sign_map₂ _ _ _ (fun a b =>
    (A.mul_pure (A.pure_dot a) (A.pure_dot b)).mono fun _ => And.right) x y

namespace Tip

variable {A}

theorem u_ne_zero (h : A.Tip) (n : ℕ) : A.u n ≠ 0 :=
  fun e => h.nonboundary .zero ((map_zero _).trans e.symm)

theorem rk_zero (h : A.Tip) {x} (hx : Over (fun a => A.rk a = 0) x) :
    ∃ c : ℚ, x = c • A.u 0 :=
  h.span (hx.mono fun _ ha => ⟨ha.trans Nat.cast_zero.symm, h.deg_eq_zero ha⟩)

theorem δ_one (h : A.Tip) {x r} (hx : A.Pure x r 1) : A.δ x = 0 := by
  by_cases hr : r < 0
  · have : x = 0 := hx.eq_zero fun a ha => hr.not_ge (ha.1 ▸ h.rk_nonneg a)
    rw [this, map_zero]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n := ⟨r.toNat, by omega⟩
  obtain ⟨c, e⟩ := h.span (A.δ_pure hx)
  by_cases hc : c = 0
  · rw [e, hc, zero_smul]
  · exfalso
    apply h.nonboundary (hx.smul c⁻¹)
    rw [map_smul, e, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Tip
end Alg

/-! ## Right modules -/

/-- Right action on `S` making it a rank-graded DG module. -/
structure Action (S : D α) (P : Alg β) where
  act : Free α →ₗ[ℚ] Free β →ₗ[ℚ] Free α
  assoc (x y z) : act (act x y) z = act x (P.mul y z)
  act_u_zero (x) : act x (P.u 0) = x
  act_pure : ∀ {x y r d s e}, S.Pure x r d → P.Pure y s e →
    S.Pure (act x y) (r + s) (d + e)
  δ_act (x y) : S.δ (act x y) = act (S.δ x) y + act (S.sign x) (P.δ y)

attribute [simp] Action.act_u_zero

/-- Regular module. -/
def Alg.reg (A : Alg α) : Action A.toD A where
  act := A.mul
  assoc := A.assoc
  act_u_zero := A.mul_u_zero
  act_pure := A.mul_pure
  δ_act := A.δ_mul

@[simp] theorem Alg.reg_act (A : Alg α) : A.reg.act = A.mul := rfl

namespace Action

variable {S : D α} {P : Alg β} {T : D γ} (A : Action S P)

theorem sign_act (x y) : S.sign (A.act x y) = A.act (S.sign x) (P.sign y) :=
  S.sign_map₂ _ _ _ (fun a b =>
    (A.act_pure (S.pure_dot a) (P.pure_dot b)).mono fun _ => And.right) x y

/-- Chain map respecting right action, shifting rank by `s`. -/
structure Maps (B : Action T P) (f : Free α →ₗ[ℚ] Free γ)
    (s : ℤ := 0) : Prop extends S.Maps T f s where
  map_act (x y) : f (A.act x y) = B.act (f x) y

theorem maps_act {x s} (hx : S.Pure x s 0) (hx' : S.δ x = 0) :
    P.reg.Maps A (A.act x) s where
  map_pure hy := (A.act_pure hx hy).change (add_comm ..) (zero_add _)
  map_δ y := by rw [A.δ_act, hx', hx.sign_eq]; simp
  map_act y z := (A.assoc x y z).symm

variable {ι : Type} {Q : Alg ι} {φ : Free ι →ₗ[ℚ] Free β}

/-- Restriction of scalars. -/
def restrict (hf : Q.Maps P φ) : Action S Q where
  act := LinearMap.mk₂ ℚ (fun x y => A.act x (φ y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  assoc x y z := by
    change A.act (A.act x (φ y)) (φ z) = A.act x (φ _)
    rw [hf.map_mul, A.assoc]
  act_u_zero x := by
    change A.act _ (φ _) = x
    rw [hf.map_u, A.act_u_zero]
  act_pure hx hy := A.act_pure hx (hf.pure hy)
  δ_act x y := by
    change S.δ (A.act x (φ y)) = A.act _ (φ _) + A.act _ (φ _)
    rw [hf.map_δ, A.δ_act]

theorem restrict_act (hf : Q.Maps P φ) (x y) :
    (A.restrict hf).act x y = A.act x (φ y) := rfl

variable {A} {B : Action T P} {f : Free α →ₗ[ℚ] Free γ} {s : ℤ}

theorem Maps.restrict (hf : A.Maps B f s) (hg : Q.Maps P φ) :
    (A.restrict hg).Maps (B.restrict hg) f s where
  toMaps := hf.toMaps
  map_act x y := hf.map_act x (φ y)

end Action

theorem Alg.Maps.reg {Q : Alg α} {P : Alg β} {φ} (hf : Q.Maps P φ) :
    Q.reg.Maps (P.reg.restrict hf) φ where
  toMaps := hf.toMaps
  map_act x y := hf.map_mul x y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
