module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.TierScales
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Algebraicity
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ScalarCost

/-!
# Cost fields

Closure under (external) algebraicity.
Classification of small and tiny costs.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

/-- Scalar costs, jointly budgeted on an internal finite set. -/
theorem paid_uniform : ∀ᵂ M, ∀ {l : Tier}, Sound l → ∀ (s : ★(Set ℂ)), ☆(s.Finite) →
    (∀ x : ★ ℂ, ☆(x ∈ s) → Paid l x) →
    ∃ d h, l.wide d ∧ l.high h ∧ 0 ≤ d ∧ 0 ≤ h ∧
      ∀ x : ★ ℂ, ☆(x ∈ s) → FitsCost d h x := by
  eventually M =>
  have := ‡book
  intro l g s hs hs'
  by_cases h : ☆(s.Nonempty)
  · obtain ⟨a,b,ha,hb,hle⟩ : ∃ a b : ★ ℂ, ☆(a ∈ s) ∧ ☆(b ∈ s) ∧
        ∀ x : ★ ℂ, ☆(x ∈ s) → deg x ≤ deg a ∧ height x ≤ height b := by
      transfer [hs,h]
      obtain ⟨a,ha,ha'⟩ := s.exists_max_image (fun x ↦ ((minpoly ℚ x).natDegree : ℝ)) hs h
      obtain ⟨b,hb,hb'⟩ := s.exists_max_image OAI.NumberTheory.Transcendence.Arith.height hs h
      exact ⟨a,b,ha,hb,fun x hx => ⟨ha' x hx,hb' x hx⟩⟩
    exact ⟨_,_,(hs' _ ha).deg,(hs' _ hb).height,deg_nonneg _,height_nonneg _,
      fun x hx => fits_iff.mpr ⟨(hs' x hx).alg, hle x hx⟩⟩
  · refine ⟨0,0,g.wide.zero,g.high.zero,le_rfl,le_rfl,fun x hx => ?_⟩
    exfalso; transfer [h,hx]; exact h ⟨_,hx⟩

theorem paid_algebraic : ∀ᵂ M, ∀ {l : Tier}, Sound l →
    ∀ (K : IntermediateField ℚ (★ ℂ)), (∀ y ∈ K, Paid l y) →
      ∀ {x : ★ ℂ}, IsAlgebraic K x → Paid l x := by
  eventually M =>
  have := ‡book
  intro l g K hK x hx
  obtain ⟨q,hq,n,coeff⟩ := (‡algebraic_test K x).mp hx
  obtain ⟨d,h,hd,hh,hd0,_,fit⟩ :=
    ‡paid_uniform g ☆(Set.range q.coeff) (by transfer; exact q.finite_range_coeff)
      (by
        intro y hy
        obtain ⟨i,rfl⟩ : ∃ i : ★ ℕ, ☆(q.coeff i) = y := by transfer [hy]; exact hy
        exact hK _ (coeff i))
  obtain ⟨m,hm⟩ := n
  refine Paid.of_fits ?_ (g.mul (g.pow hd hd0 (m+1)) (g.wide.natCast m) (pow_nonneg hd0 _))
    (g.high.add g.high.one (g.high.natCast_mul hh (m+1))) g
  rw [pow_succ, Nat.cast_add]
  transfer [hq,hm,fit]
  rw [Nat.cast_id] at hm
  rw [hm, ← pow_succ, Nat.cast_one]
  exact Cost.of_root (fun i => fit _ ⟨i,rfl⟩) hq.1 hq.2

theorem paid_acl : ∀ᵂ M, ∀ {l : Tier}, Sound l → ∀ (s : Set (★ ℂ)),
    (∀ y ∈ s, Paid l y) → ∀ x ∈ acl s, Paid l x := by
  eventually M =>
  have := ‡book
  intro l g s hs x hx
  refine ‡paid_algebraic g (IntermediateField.adjoin ℚ s) ?_
    (mem_algebraicClosure_iff.mp hx)
  exact show IntermediateField.adjoin ℚ s ≤ g.field from IntermediateField.adjoin_le_iff.mpr hs

/-- Internal algebraic numbers of height O(H) absorb external algebraic closure. -/
theorem heightClosure : ∀ᵂ M, ∀ {H : ★ ℝ}, 1 ≤ H → ∀ s : Set (★ ℂ),
    (∀ y ∈ s, isAlg y ∧ Band H (height y)) →
    ∀ x ∈ acl s, isAlg x ∧ Band H (height x) := by
  eventually M =>
  intro H hH s hs x hx
  let l : Tier := ⟨fun _ => True, Band H⟩
  have g : Sound l := ⟨⟨trivial,by intros; trivial,by intros; trivial⟩,
    grantBand hH, by intros; trivial⟩
  have p := ‡paid_acl g s (fun y hy => ⟨(hs y hy).1,trivial,(hs y hy).2⟩) x hx
  exact ⟨p.alg,p.height⟩

open Polynomial in
private theorem paid_recover : ∀ᵂ M, ∀ (K : IntermediateField ℚ (★ ℂ))
    {x : ★ ℂ} {d h : ★ ℝ}, FitsCost d h x → Limited d →
      (∀ z : ★ ℤ, |(z : ★ ℝ)| ≤ sExp (d * (1 + h)) → (z : ★ ℂ) ∈ K) →
      IsAlgebraic K x := by
  eventually M =>
  intro K x d h hx hd hK
  obtain ⟨q,hq,hdeg,hcoeff⟩ :
      ∃ q : ★(ℂ[X]), ☆(q ≠ 0 ∧ q.IsRoot x) ∧ ((☆(q.natDegree) : ★ ℕ) : ★ ℝ) ≤ d ∧
        ∀ i : ★ ℕ, ∃ s t : ★ ℤ, |(s : ★ ℝ)| ≤ sExp (d * (1 + h)) ∧
          |(t : ★ ℝ)| ≤ sExp (d * (1 + h)) ∧ ☆(q.coeff i) = (s : ★ ℂ) / t := by
    transfer [hx]
    obtain ⟨q,hq,hq',hh⟩ := Cost.witness hx
    exact ⟨q,⟨hq,hq'⟩,hh⟩
  refine (‡algebraic_test K x).mpr ⟨q,hq,standard_iff_limited.mpr (hd.of_le ?_ hdeg),
    fun i => ?_⟩
  · transfer
    exact Nat.cast_nonneg _
  · obtain ⟨s,t,hs,ht,he⟩ := hcoeff i
    exact he.symm ▸ K.div_mem (hK _ hs) (hK _ ht)

theorem small_iff : ∀ᵂ M, ∀ {x : ★ ℂ}, SmallCost x ↔ IsAlgebraic ℚ x := by
  eventually M =>
  have := ‡book
  intro x
  constructor
  · intro hx
    refine IsAlgebraic.restrictScalars ℚ (‡paid_recover ⊥ hx.fits hx.deg ?_)
    intro z hz
    obtain ⟨k,rfl⟩ := limited_int.mp ((hx.deg.mul
      (Limited.one.add hx.height)).exp.of_abs_le hz)
    have e : (((k : ★ ℤ)) : ★ ℂ) = (k : ★ ℂ) := by transfer; simp
    rw [e]
    exact intCast_mem _ _
  · intro hx
    exact ‡paid_algebraic soundSmall soundSmall.field (fun _ => id) (hx.tower_top _)

theorem tinyField_mem : ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u →
    ∀ {x : ★ ℂ}, x ∈ tinyField u ↔ TinyCost u x := by
  eventually M =>
  have := ‡book
  intro u hu x
  constructor
  · apply ‡paid_acl (soundTiny hu) (tinyInts u)
    rintro _ ⟨z,hz,rfl⟩
    exact tinyCost_int hz hu
  · intro hx
    refine mem_algebraicClosure_iff.mpr (‡paid_recover _ hx.fits hx.deg ?_)
    intro z hz
    have g := strongTiny hu
    exact IntermediateField.subset_adjoin ℚ _ ⟨z,
      (poly_exp (g.mix hx.deg (g.high.add g.high.one hx.height) (deg_nonneg _)) hu).of_le hz, rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
