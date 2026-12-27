module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Passage.Discrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Line

/-!
# Rationalization of coinvariants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

namespace Passage

open Function Common

section Additive

variable {p : Nat.Primes} {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-!
Let `W` be a candidate subspace of the rational Tate module.
To show that `W` is the whole space it suffices if, up to a bounded
`p`-power, all elements of the group arise as coordinates of Tate vectors
in `W`.
-/

variable (W : Submodule ℚ_[p] (Vrat p M))

private abbrev grade : Submodule ℤ_[p] (Tate p M) :=
  (W.restrictScalars ℤ_[p]).comap (Vrat.incl p M)

private def reach : AddSubgroup M where
  carrier := {x | ∃ y ∈ grade W, ∃ n : ℕ, (y : Tate p M) (1+n) = x}
  zero_mem' := ⟨0, zero_mem _, 0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨y,hy,n,rfl⟩ ⟨z,hz,m,rfl⟩
    refine ⟨p.val ^ m • y + p.val ^ n • z,
      add_mem (nsmul_mem hy _) (nsmul_mem hz _), n+m, ?_⟩
    rw [Tate.add_apply, Tate.nsmul_apply, Tate.nsmul_apply, ← Nat.add_assoc,
      Tate.pow_step, Nat.add_right_comm, Tate.pow_step]
  neg_mem' := by
    rintro _ ⟨y,hy,n,rfl⟩
    exact ⟨-y, neg_mem hy, n, rfl⟩

private theorem reach_top (c : Cofin p M) (n : ℕ)
    (h : ∀ x : M, p.val ^ n • x ∈ reach W) :
    W = ⊤ := by
  have := c.tate_finite
  suffices e : grade W = ⊤ by
    refine top_unique fun x _ => ?_
    obtain ⟨r,y,-,rfl⟩ := Vrat.exists_incl p x
    exact W.smul_mem r (show y ∈ grade W from e.symm ▸ Submodule.mem_top)
  refine Tate.top_of_apply_one _ (IsNoetherian.noetherian _) (fun x => ?_)
  have hr := h (x (1+n))
  rw [Tate.pow_step] at hr
  obtain ⟨y,hy,m,hm⟩ := hr
  have : y m = 0 := by
    rw [← y.step m, Nat.add_comm, hm]
    simp
  obtain ⟨z, rfl⟩ := (y.apply_eq_zero_iff m).mp this
  rw [Tate.nsmul_apply, Tate.pow_step] at hm
  refine ⟨z, ?_,hm⟩
  change Vrat.incl p M (p.val ^ m • z) ∈ W at hy
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at hy
  have nz : (↑(p.val ^ m) : ℚ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero _ p.prop.ne_zero
  exact (W.smul_mem_iff nz).mp hy

private theorem uniform (c : Cofin p M) :
    ∃ n : ℕ, ∀ x : M, ∃ (y : Tate p M) (m : ℕ), y (1+m) = p.val ^ n • x := by
  obtain ⟨n,hn⟩ := c.divisible_image
  let D := (nsmulAddMonoidHom (α := M) (p.val ^ n)).range
  refine ⟨n, fun x => ?_⟩
  let d : D := ⟨_, x, rfl⟩
  obtain ⟨y,m,hm⟩ := Tracelet.exists_eval (c.subgroup D).primary hn d
  refine ⟨p.val • Tate.map D.subtype y,m, ?_⟩
  rw [Tate.nsmul_apply, Nat.add_comm, Tate.step, Tate.map_apply, hm]
  rfl

variable {G H : Type} [Group G] [Group H] {r : G →* H}
  {a : G →* AddMonoid.End M} {b : H →* AddMonoid.End N} {u : M →+ N}

/-- Rational kernel containment in any subspace containing the
differences for the kernel action. In particular, in their linear span.

The central idea: work in `u.ker` itself, with `R` the pullback of
`W`. Coordinates of Tate vectors landing in `R` contain all
differences scaled by a bounded power, hence the same holds for
the whole kernel by the original, additive coinvariants property. -/
theorem Projects.vrat_ker (h : Projects r a b u) (c : Cofin p M)
    (g : ∀ σ, r σ = 1 → ∀ x, Vrat.map p (a σ) x - x ∈ W) :
    LinearMap.ker (Vrat.map p u) ≤ W := by
  let i := u.ker.subtype
  let R := W.comap (Vrat.map p i)
  suffices e : R = ⊤ by
    have ex : Function.Exact i u :=
      fun x => ⟨fun k => ⟨⟨x,k⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
    intro x k
    obtain ⟨y,rfl⟩ := (Vrat.map_exact_of_injective p i u Subtype.val_injective ex x).mp k
    exact (show y ∈ R from e.symm ▸ Submodule.mem_top)
  obtain ⟨n,hn⟩ := uniform c
  have sub : relations r a ≤ ((reach R).map i).comap (nsmulAddMonoidHom (p.val ^ n)) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨σ,hσ,x,rfl⟩
    let a' : M →+ M := a σ
    let f : M →+ u.ker := (a' - AddMonoidHom.id M).codRestrict u.ker (by
      intro z
      change u (a σ z - z) = 0
      rw [map_sub, h.equiv, hσ, map_one]; exact sub_self _)
    obtain ⟨y,m,hm⟩ := hn x
    refine ⟨p.val ^ n • f x, ⟨Tate.map f y, ?_,m,?_⟩, rfl⟩
    · change Vrat.map p i (Vrat.incl p _ _) ∈ W
      rw [← Vrat.map_incl, Vrat.map_map,
        show i.comp f = a' - AddMonoidHom.id M from rfl,
        map_sub, Vrat.map_id]
      exact g σ hσ _
    · rw [Tate.map_apply, hm, map_nsmul]
  refine reach_top R (c.subgroup _) n (fun x => ?_)
  obtain ⟨y,hy,he⟩ := sub (h.rel x.property)
  have : y = p.val ^ n • x := Subtype.ext he
  exact this ▸ hy

/-- Linear-level version, using kernel containment in any subspace as above.
Here we keep the actions as mere families. -/
structure Displays {k A B : Type} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (r : G →* H) (a : G → A →ₗ[k] A) (b : H → B →ₗ[k] B) (u : A →ₗ[k] B) : Prop where
  equiv : ∀ σ x, u (a σ x) = b (r σ) (u x)
  onto : Surjective u
  ker : ∀ L : Submodule k A,
    (∀ σ, r σ = 1 → ∀ x, a σ x - x ∈ L) → u.ker ≤ L

theorem Projects.vrat (h : Projects r a b u) (c : Cofin p M) :
    Displays r (fun σ => Vrat.map p (a σ)) (fun τ => Vrat.map p (b τ)) (Vrat.map p u) :=
  ⟨fun σ x => by
    rw [Vrat.map_map, Vrat.map_map, show u.comp (a σ) = (b (r σ)).comp u from
      DFunLike.ext _ _ (h.equiv σ)],
    Vrat.map_surjective p u h.onto (c.subgroup _), fun L => h.vrat_ker L c⟩

end Additive

namespace Displays

variable {k G H A B A' B' : Type} [Field k] [Group G] [Group H]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup A'] [Module k A'] [AddCommGroup B'] [Module k B']
  {r : G →* H} {a : G → A →ₗ[k] A} {b : H → B →ₗ[k] B} {u : A →ₗ[k] B}

theorem restrict (h : Displays r a b u)
    {a' : G → A' →ₗ[k] A'} {b' : H → B' →ₗ[k] B'} {u' : A' →ₗ[k] B'}
    (i : A' ≃ₗ[k] A) (j : B' ≃ₗ[k] B)
    (ia : ∀ σ x, i (a' σ x) = a σ (i x))
    (jb : ∀ τ y, j (b' τ y) = b τ (j y))
    (sq : ∀ x, j (u' x) = u (i x)) :
    Displays r a' b' u' where
  equiv σ x := j.injective (by rw [sq, ia, h.equiv, jb, sq])
  onto y := by
    obtain ⟨x,hx⟩ := h.onto (j y)
    obtain ⟨x,rfl⟩ := i.surjective x
    exact ⟨x,j.injective ((sq x).trans hx)⟩
  ker L g x hx := by
    have k : i x ∈ u.ker := LinearMap.mem_ker.mpr (by
      rw [← sq, LinearMap.mem_ker.mp hx, map_zero])
    rw [← i.symm_apply_apply x]
    apply h.ker (L.comap i.symm.toLinearMap) _ k
    intro σ hσ z
    obtain ⟨z,rfl⟩ := i.surjective z
    rw [← ia, ← map_sub]
    exact Submodule.mem_comap.mpr (by simpa using g σ hσ z)

theorem post (h : Displays r a b u) {b' : H → B' →ₗ[k] B'}
    (j : B →ₗ[k] B') (bj : Bijective j)
    (jb : ∀ τ y, j (b τ y) = b' τ (j y)) :
    Displays r a b' (j ∘ₗ u) where
  equiv σ x := by rw [LinearMap.comp_apply, h.equiv, jb]; rfl
  onto := bj.surjective.comp h.onto
  ker L g x hx := h.ker L g (LinearMap.mem_ker.mpr
    (bj.injective ((LinearMap.mem_ker.mp hx).trans (map_zero j).symm)))

open scoped TensorProduct

theorem baseChange (h : Displays r a b u)
    (K : Type) [Field K] [Algebra k K] :
    Displays r (fun σ => (a σ).baseChange K)
      (fun τ => (b τ).baseChange K) (u.baseChange K) where
  equiv σ x := DFunLike.congr_fun
    (f := u.baseChange K ∘ₗ (a σ).baseChange K)
    (g := (b (r σ)).baseChange K ∘ₗ u.baseChange K) (by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      show u ∘ₗ a σ = b (r σ) ∘ₗ u from LinearMap.ext (h.equiv σ)]) x
  onto := LinearMap.baseChange_surjective K h.onto
  ker L g := by
    have ex : Function.Exact (u.ker.subtype.baseChange K) (u.baseChange K) :=
      lTensor_exact K u.exact_subtype_ker_map h.onto
    rintro x hx
    obtain ⟨x,rfl⟩ := (ex x).mp hx
    clear hx
    induction x with
    | add x y a b => rw [map_add]; exact add_mem a b
    | tmul z x =>
      rw [LinearMap.baseChange_tmul]
      apply h.ker ((L.restrictScalars k).comap (TensorProduct.mk k K A z)) _ x.property
      intro σ hσ y
      change z ⊗ₜ[k] _ ∈ L
      rw [TensorProduct.tmul_sub, ← LinearMap.baseChange_tmul]
      exact g σ hσ _

end Displays
end Passage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
