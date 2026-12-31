module

public import OAI.NumberTheory.Langlands.SmRep.Defs

/-!
# Induction rules and composition

A (multiplicative) correspondence `G ← H → M × ℂˣ` defines a way to
induce representations of `M` to `G`, namely by smooth functions on
`G` with left transformation constraints from `H`. For instance,
`H` parabolic, `M` Levi, projection paired with half-modulus.

To recognize that a representation is induced in this sense,
we use an explicit evaluation map giving it as such a space of
functions. We show transitivity, under a submersion condition on
`H → M` for the first correspondence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Filter Topology

/-- Subgroup of G × M × ℂˣ encoding an induction rule. -/
structure IndRule (G M : Type) [Group G] [Group M] where
  rel : G → M → ℂˣ → Prop
  one : rel 1 1 1
  mul {g₁ g₂ m₁ m₂ a₁ a₂} :
    rel g₁ m₁ a₁ → rel g₂ m₂ a₂ → rel (g₁ * g₂) (m₁ * m₂) (a₁ * a₂)
  inv {g m a} : rel g m a → rel g⁻¹ m⁻¹ a⁻¹

namespace IndRule

variable {G M N : Type} [Group G] [Group M] [Group N]

def id (G : Type) [Group G] : IndRule G G where
  rel g m a := g = m ∧ a = 1
  one := ⟨rfl, rfl⟩
  mul := by rintro _ _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; simp
  inv := by rintro _ _ _ ⟨rfl, rfl⟩; simp

def chain (r : IndRule G M) (s : IndRule M N) : IndRule G N where
  rel g n a := ∃ m b c, r.rel g m b ∧ s.rel m n c ∧ b * c = a
  one := ⟨1, 1, 1, r.one, s.one, one_mul 1⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨_, _, _, h, h', rfl⟩ ⟨_, _, _, k, k', rfl⟩
    exact ⟨_, _, _, r.mul h k, s.mul h' k', mul_mul_mul_comm ..⟩
  inv := by
    rintro _ _ _ ⟨_, _, _, h, h', rfl⟩
    exact ⟨_, _, _, r.inv h, s.inv h', (mul_inv ..).symm⟩

variable [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace N]

/-- Right projection admits lifts (including near one, with trivial weight). -/
structure Lifts (r : IndRule G M) : Prop where
  lift (m) : ∃ g a, r.rel g m a
  near {p : G → Prop} : (∀ᶠ g in 𝓝 1, p g) → ∀ᶠ m in 𝓝 1, ∃ g, r.rel g m 1 ∧ p g

/-- Representation `π` is induced from `σ`, with evaluation maps `E`. -/
structure Induces (r : IndRule G M) (π : SmRep G) (σ : SmRep M) (E : G → π →ₗ[ℂ] σ) :
    Prop where
  left {g m a} : r.rel g m a → ∀ x v, E (g * x) v = (a : ℂ) • σ.ρ m (E x v)
  right (x k v) : E x (π.ρ k v) = E (x * k) v
  ext {v w} : (∀ x, E x v = E x w) → v = w
  full (f : G → σ) :
    (∀ ⦃g m a⦄, r.rel g m a → ∀ x, f (g * x) = (a : ℂ) • σ.ρ m (f x)) →
    (∀ᶠ k in 𝓝 1, ∀ x, f (x * k) = f x) →
    ∃ v, ∀ x, E x v = f x

lemma induces_id (π : SmRep G) :
    (id G).Induces π π π.ρ where
  left := by
    rintro g m a ⟨rfl, rfl⟩
    simp
  right := by simp
  ext h := by simpa using h 1
  full f h _ := ⟨f 1, fun x => by simpa using (h (g := x) ⟨rfl, rfl⟩ 1).symm⟩

variable {r : IndRule G M} {s : IndRule M N} {π : SmRep G} {σ : SmRep M} {τ : SmRep N}
variable {E : G → π →ₗ[ℂ] σ} {F : M → σ →ₗ[ℂ] τ}

lemma Induces.smooth (hr : r.Induces π σ E) (v : π) :
    ∀ᶠ k in 𝓝 1, ∀ x, E (x * k) v = E x v :=
  (π.smooth v).mono fun k hk x => by rw [← hr.right, hk]

lemma Induces.unique {π' : SmRep G} {E' : G → π' →ₗ[ℂ] σ}
    (h : r.Induces π σ E) (h' : r.Induces π' σ E') :
    ∃ f : π.Iso π', ∀ g v, E' g (f v) = E g v := by
  choose e he using fun v => h'.full (fun g => E g v) (fun _ _ _ hr x => h.left hr x v)
    (h.smooth v)
  choose e' he' using fun v => h.full (fun g => E' g v) (fun _ _ _ hr x => h'.left hr x v)
    (h'.smooth v)
  let f : π.Iso π' :=
    { toFun := e
      invFun := e'
      left_inv v := h.ext fun x => (he' _ x).trans (he v x)
      right_inv v := h'.ext fun x => (he _ x).trans (he' v x)
      map_add' v w := h'.ext fun x => by rw [map_add, he, he, he, map_add]
      map_smul' a v := h'.ext fun x => by rw [map_smul, he, he, map_smul]; rfl
      comm' k v := h'.ext fun x => by
        change E' x (e _) = E' x (π'.ρ k (e v))
        rw [he, h'.right, he, h.right] }
  exact ⟨f, fun x v => he v x⟩

private lemma chain_lift [IsTopologicalGroup G] (hl : r.Lifts)
    (hs : s.Induces σ τ F) (f : G → τ)
    (hf : ∀ ⦃g n c⦄, (r.chain s).rel g n c → ∀ x, f (g * x) = (c : ℂ) • τ.ρ n (f x))
    (hsm : ∀ᶠ k in 𝓝 1, ∀ x, f (x * k) = f x) (x : G) :
    ∃ v, ∀ ⦃g m a⦄, r.rel g m a → F m v = (a : ℂ)⁻¹ • f (g * x) := by
  choose j b hj using hl.lift
  let f' (m) := (b m : ℂ)⁻¹ • f (j m * x)
  have hval {g m a} (h : r.rel g m a) : f' m = (a : ℂ)⁻¹ • f (g * x) := by
    have h₀ : (r.chain s).rel (j m * g⁻¹) 1 (b m * a⁻¹) :=
      ⟨1, _, 1, by simpa using r.mul (hj m) (r.inv h), s.one, mul_one _⟩
    have e := hf h₀ (g * x)
    rw [mul_assoc, inv_mul_cancel_left, τ.ρ_one] at e
    dsimp only [f']
    rw [e, Units.val_mul, Units.val_inv_eq_inv_val, mul_smul,
      inv_smul_smul₀ (Units.ne_zero _)]
  refine Exists.imp ?_ (hs.full f' ?_ ?_)
  · exact fun v hv _ _ _ h => (hv _).trans (hval h)
  · intro m n c hm y
    have h₀ : (r.chain s).rel (j m) n (b m * c) := ⟨m, _, _, hj _, hm, rfl⟩
    rw [hval (r.mul (hj m) (hj y)), mul_assoc, hf h₀, hval (hj y), map_smul,
      Units.val_mul, Units.val_mul, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul₀ (Units.ne_zero _)]
    exact smul_comm ..
  · have ht : Tendsto (fun g => x⁻¹ * g * x) (𝓝 1) (𝓝 1) := by
      simpa using (show Continuous (fun g => x⁻¹ * g * x) from by fun_prop).tendsto 1
    filter_upwards [hl.near (ht.eventually hsm)] with k ⟨g, hg, hg'⟩ y
    specialize hg' (j y * x)
    rw [mul_assoc, ← mul_assoc x, mul_inv_cancel_left] at hg'
    rw [hval (r.mul (hj y) hg), mul_assoc, mul_one, hg']

/-- Induction in stages. -/
lemma Induces.chain [IsTopologicalGroup G] (hr : r.Induces π σ E)
    (hs : s.Induces σ τ F) (hl : r.Lifts) :
    (r.chain s).Induces π τ (fun x => F 1 ∘ₗ E x) where
  left := by
    rintro g n c ⟨m, a, b, hg, hm, rfl⟩ x v
    simp only [LinearMap.comp_apply]
    rw [hr.left hg, map_smul, hs.right, one_mul, ← mul_one m, hs.left hm,
      Units.val_mul, mul_smul]
  right x k v := congrArg (F 1) (hr.right x k v)
  ext {v w} h := hr.ext fun x => hs.ext fun m => by
    obtain ⟨g, a, hg⟩ := hl.lift m
    specialize h (g * x)
    simp only [LinearMap.comp_apply, hr.left hg, map_smul, hs.right, one_mul] at h
    exact smul_right_injective _ (Units.ne_zero _) h
  full f hf hsm := by
    choose u hu using chain_lift hl hs f hf hsm
    refine Exists.imp ?_ (hr.full u ?_ ?_)
    · intro v hv x
      simp [hv, hu x r.one]
    · intro g m a hg x
      apply hs.ext
      intro y
      obtain ⟨k, b, hk⟩ := hl.lift y
      rw [map_smul, hs.right, hu _ hk, hu _ (r.mul hk hg),
        Units.val_mul, mul_inv_rev, mul_smul, smul_inv_smul₀ (Units.ne_zero _), mul_assoc]
    · filter_upwards [hsm] with k hk x
      apply hs.ext
      intro m
      obtain ⟨g, a, hg⟩ := hl.lift m
      rw [hu _ hg, hu _ hg, ← mul_assoc, hk]

lemma Induces.congr_target {t : IndRule G N} (hr : r.Induces π σ E)
    (p : M → N) (hp : Function.Surjective p)
    (ht : ∀ g m a, t.rel g (p m) a ↔ r.rel g m a)
    (e : σ ≃ₗ[ℂ] τ) (he : ∀ m v, e (σ.ρ m v) = τ.ρ (p m) (e v)) :
    t.Induces π τ (fun x => e.toLinearMap ∘ₗ E x) where
  left := by
    intro g n a h x v
    obtain ⟨m, rfl⟩ := hp n
    change e (E _ v) = _ • τ.ρ (p m) (e _)
    rw [hr.left ((ht ..).mp h), map_smul, he]
  right x k v := congrArg e (hr.right x k v)
  ext h := hr.ext fun x => e.injective (h x)
  full f hf hsm := by
    refine Exists.imp ?_ (hr.full (fun x => e.symm (f x)) ?_ ?_)
    · exact fun v hv x => e.eq_symm_apply.mp (hv x)
    · intro g m a h x
      apply e.injective
      rw [map_smul, he, e.apply_symm_apply, e.apply_symm_apply, hf ((ht ..).mpr h)]
    · exact hsm.mono fun _ hk x => congrArg e.symm (hk x)

end IndRule

end OAI.NumberTheory.Langlands.BZ
