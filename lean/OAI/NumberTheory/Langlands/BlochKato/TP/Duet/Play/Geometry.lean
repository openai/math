module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Panel

/-! Locating pivot rows on a real atom. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Duet

open Matrix Module
open scoped InnerProductSpace
variable {K V : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Complex-irreducible coefficients with preferred complex structure. -/
structure Play (K V : Type) [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  ρ : K → V →ₗ[ℝ] V
  one : ρ 1 = LinearMap.id
  unit (g x) : ‖ρ g x‖ = ‖x‖
  J : V →ₗ[ℝ] V
  comm (g x) : ρ g (J x) = J (ρ g x)
  sq (x) : J (J x) = -x
  iso (x) : ‖J x‖ = ‖x‖
  full (P : Submodule ℝ V) : Panel.Stable ρ P → (∀ x ∈ P, J x ∈ P) → P ≠ ⊥ → P = ⊤

namespace Play

variable (A : Play K V)

theorem skew (x y) : ⟪x, A.J y⟫_ℝ = ⟪-(A.J x), y⟫_ℝ := by
  let f : V →ₗᵢ[ℝ] V := ⟨A.J,A.iso⟩
  have e : A.J (-(A.J x)) = x := by rw [map_neg, A.sq, neg_neg]
  calc
    _ = ⟪A.J (-(A.J x)), A.J y⟫_ℝ := by rw [e]
    _ = _ := f.inner_map_map ..

theorem perp (x) : ⟪x, -(A.J x)⟫_ℝ = 0 := by
  have h := A.skew x x
  rw [real_inner_comm x, inner_neg_right] at h
  rw [inner_neg_right]
  linarith

variable {P : Submodule ℝ V}

def ins (P : Submodule ℝ V) : Bool → (P →ₗ[ℝ] V)
  | false => P.subtype
  | true => A.J ∘ₗ P.subtype

theorem test (P : Submodule ℝ V) (c : Bool) :
    ∃ t, t ∘ₗ A.ins P c = LinearMap.id := by
  refine LinearMap.exists_leftInverse_of_injective _ ?_
  rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
  have h (x : P) : ‖A.ins P c x‖ = ‖x‖ := by
    cases c
    · rfl
    · exact A.iso x
  intro x hx
  rw [← norm_eq_zero, ← h, hx, norm_zero]

/-- A choice of pivot indices in an orthonormal basis of the real atom,
for the two insertion options `ins`. -/
structure Focus (P : Submodule ℝ V) where
  wide : ℕ
  b : OrthonormalBasis (Fin wide) ℝ P
  pivot : Bool → Fin wide
  link (d) : b (pivot d) = b (pivot false) ∨
    (b (pivot d) : V) = -(A.J (b (pivot false)))
  row (c : Bool) : ∃ (T : Finset Bool) (l : V →ₗ[ℝ] ℝ), c ∈ T ∧ Set.InjOn pivot T ∧
    ∀ d i, l (A.ins P d (b i)) = if d ∈ T ∧ i = pivot d then 1 else 0

private theorem projections (a : Panel.Atom A.ρ P) (v : P) (h : -(A.J v) ∉ P) :
    ∃ f : V →ₗ[ℝ] P × P, (∀ x : P, f x = (x,0)) ∧
      ∀ x : P, f (A.J x) = (0,x) := by
  let S := P ⊓ P.comap A.J
  have hz : S = ⊥ := by
    by_contra bad
    have hs : Panel.Stable A.ρ S := by
      rintro g x ⟨hp,hj⟩
      refine ⟨a.stable _ _ hp, ?_⟩
      change A.J _ ∈ P
      rw [← A.comm]
      exact a.stable _ _ hj
    have : (v : V) ∈ S := (a.minimal _ bad hs inf_le_left).symm ▸ v.property
    exact h (P.neg_mem this.2)
  let i := P.subtype.coprod (A.J ∘ₗ P.subtype)
  have hi : i.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    rintro ⟨x,y⟩ (he : (x : V) + A.J y = 0)
    have : (y : V) ∈ S := by
      refine ⟨y.property, ?_⟩
      change A.J y ∈ P
      rw [eq_neg_of_add_eq_zero_right he]
      exact P.neg_mem x.property
    rw [hz] at this
    have : y = 0 := Subtype.ext this
    subst y
    exact Prod.ext (Subtype.ext (by simpa using he)) rfl
  obtain ⟨f,hf⟩ := i.exists_leftInverse_of_injective hi
  have hxy (x y : P) : f ((x : V) + A.J y) = (x,y) := LinearMap.congr_fun hf (x,y)
  exact ⟨f, fun x => by simpa using hxy x 0, fun x => by simpa using hxy 0 x⟩

private theorem apart (a : Panel.Atom A.ρ P) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ P) (i : Fin n) (h : -(A.J (b i)) ∉ P) :
    Nonempty (A.Focus P) := by
  obtain ⟨f,h₁,h₂⟩ := A.projections a (b i) h
  refine ⟨n,b,fun _ => i, fun _ => .inl rfl, fun c => ?_⟩
  let l := if c then LinearMap.snd ℝ P P else LinearMap.fst ℝ P P
  refine ⟨{c}, innerₗ P (b i) ∘ₗ l ∘ₗ f, by simp, ?_, fun d j => ?_⟩
  · simp
  change ⟪b i, l (f _)⟫_ℝ = _
  rw [real_inner_comm]
  cases c <;> cases d <;>
    simp [l, ins, h₁, h₂, orthonormal_iff_ite.mp b.orthonormal]

private theorem extend [FiniteDimensional ℝ V] (x : Bool → V) (h : Orthonormal ℝ x) :
    ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℝ V) (i : Bool → Fin n),
      Function.Injective i ∧ ∀ c, b (i c) = x c := by
  have hs : Orthonormal ℝ (Subtype.val : Set.range x → V) := by
    constructor
    · rintro ⟨_, c, rfl⟩; exact h.1 c
    · rintro ⟨_, c, rfl⟩ ⟨_, d, rfl⟩ ne; exact h.2 (fun e => ne (by subst d; rfl))
  obtain ⟨u,b,hu,hb⟩ := hs.exists_orthonormalBasis_extension
  let f (c) : u := ⟨x c, hu ⟨c,rfl⟩⟩
  let e := Fintype.equivFin u
  refine ⟨_,b.reindex e, e ∘ f, e.injective.comp ?_, ?_⟩
  · intro c d eq
    exact h.linearIndependent.injective (congrArg Subtype.val eq)
  · intro c
    rw [OrthonormalBasis.reindex_apply, Function.comp_apply, e.symm_apply_apply, hb]

variable [FiniteDimensional ℝ V]

private theorem together (v : P) (hv : ‖v‖ = 1) (h : -(A.J v) ∈ P) :
    Nonempty (A.Focus P) := by
  let x : Bool → P
    | false => v
    | true => ⟨_,h⟩
  have hx : Orthonormal ℝ x := by
    constructor
    · rintro (_|_)
      · exact hv
      · change ‖-(A.J v)‖ = 1
        rw [norm_neg, A.iso]
        exact hv
    · rintro (_|_) (_|_) ne
      · exact (ne rfl).elim
      · exact A.perp v
      · rw [real_inner_comm]; exact A.perp v
      · exact (ne rfl).elim
  obtain ⟨n,b,i,inj,hb⟩ := extend x hx
  refine ⟨n,b,i, fun d => ?_, fun c =>
    ⟨Finset.univ, innerₗ V v, Finset.mem_univ _, inj.injOn, fun d j => ?_⟩⟩
  · rw [hb,hb]
    cases d
    · left; rfl
    · right; rfl
  · simp only [Finset.mem_univ, true_and]
    rw [← orthonormal_iff_ite.mp b.orthonormal, hb, real_inner_comm]
    cases d
    · rfl
    · exact A.skew _ _

theorem focus (a : Panel.Atom A.ρ P) : Nonempty (A.Focus P) := by
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr a.ne
  let b := stdOrthonormalBasis ℝ P
  let i : Fin (finrank ℝ P) := ⟨0, finrank_pos⟩
  by_cases h : -(A.J (b i)) ∈ P
  · exact A.together _ (b.orthonormal.1 i) h
  · exact A.apart a b i h

end Play

end Duet

end OAI.NumberTheory.Langlands.BlochKato.TP
