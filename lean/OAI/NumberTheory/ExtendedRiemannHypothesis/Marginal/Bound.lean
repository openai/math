module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.LinearView
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Kernel
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Interpolation
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Specialization
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice

/-!
# Pricing the marginal degeneration

The inequality associated to Eq. t:margdeg follows by polynomial
specialization in views over an infinite extension (`Kernel.step`).
The amplification limit gives t:marginal (`bound`).
-/

public section

/-! ## Polynomial specialization -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K X Y : Type}

/-- Variant of `View.ires_kernel` over the ambient ring. -/
theorem View.res_kernel {Z : Type} [CommRing K] [Finite X] [Fintype Y] [Finite Z]
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → K}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).Res T (V.prod L.view) U := by
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ires_kernel (hk.hom i) h

/-- Price inequality for degeneration after extension of scalars,
formulated on views. -/
theorem Price.cost_specialize [Field K] [Finite X] [Finite Y] {W : Finset S → ℝ}
    (p : Price W (trivAV K)) {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    (V : View S X) (T : X → K)
    (V' : View S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → V.Res (σ ∘ T) V' (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.cost V' U ≤ p.cost V T := by
  apply p.val_specialize σ _ _ _ _ (V'.expand f)
  · intro t ht
    change V.layout.Res _ _ (Polynomial.evalRingHom t ∘ V'.expand f)
    rw [← View.expand_hom, ← View.expand_hom]
    exact Layout.ires_top.mp (hf t ht)
  · suffices Polynomial.evalRingHom 0 ∘ V'.expand f = σ ∘ V'.expand U from congrFun this
    rw [← View.expand_hom, ← View.expand_hom]
    exact congrArg _ (funext hz)

end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Pricing a single degeneration -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

open OAI.NumberTheory.Transcendence.Tensor

variable {S E X G I J K F : Type} [Zero S] [Field K] [Field F] [Infinite F]
variable [Finite E] [Finite G] [Fintype X] [Fintype I] [Fintype J]
variable {L : I → X → G} {M : J → X → G}
variable {n m : ℕ} {W : Finset S → ℝ}

/-- Cost comparison for a single degeneration, using m fresh inputs
for n originals. -/
theorem Kernel.step (k : Kernel F L M n m) (p : Price W (trivAV K)) (σ : K →+* F)
    (s : I → S) (r : J → S) (V : View S E) (T : E → K) (x : E → X)
    (hx : V.Has 0 x) (hold : (observe s L).comap x ≤ V) :
    n • p.cost (V ⊔ (observe r M).comap x) T + n • p.cost (observe s L).center 1 ≤
      n • p.cost V T + m • p.cost (observe s L ⊔ observe r M).center 1 := by
  classical
  simp only [← Price.cost_tpow, ← Price.cost_tmul]
  -- Reindex the target in the format:
  -- original n-tuple e; replacement n-tuple u; L outputs; M outputs.
  let out := (Layout.atom 0 (Fin n → X)).prod
    ((Layout.shared s (Fin n → G)).prod (Layout.shared r (Fin n → G)))
  let graph (z : (Fin n → E) × (Fin n → X)) :=
    (z.1, z.2, (fun i => L i ∘ z.2), (fun j => M j ∘ x ∘ z.1))
  have hgraph : ((V ⊔ (observe r M).comap x).pow n).prod ((observe s L).center.pow n) =
      ((V.pow n).prod out.view).comap graph := by
    ext
    constructor
    · rintro ⟨h, g⟩
      exact ⟨fun l => (h l).1, fun h0 => funext fun l => (g l).2 h0,
        fun i hi => funext fun l => (g l).1 i hi,
        fun j hj => funext fun l => (h l).2 j hj⟩
    · rintro ⟨h, h0, hL, hM⟩
      exact ⟨fun l => ⟨h l, fun j hj => congrFun (hM j hj) l⟩,
        fun l => ⟨fun i hi => congrFun (hL i hi) l, fun h => congrFun (h0 h) l⟩⟩
  rw [hgraph, Price.cost_comap]
  -- Degenerate in this format.
  apply p.cost_specialize σ _ _ _ _ (fun ⟨e, u, a, b⟩ =>
    Polynomial.C (σ (tpow T n e)) * k.poly (x ∘ e) u a b)
  · -- Nonzero parameter: restriction keeping e; kernel factors locally.
    intro t ht
    apply View.res_kernel (k := fun ⟨e, y, u, a, b⟩ =>
      k.center t (x ∘ e) y u *
        ((∏ i, k.old t (L i ∘ x ∘ e) (L i ∘ y) (a i)) *
          (∏ j, k.added t (M j ∘ y) (b j))))
    · refine View.Pure.mul ?_ (View.Pure.mul (View.pure_prod ?_) (View.pure_prod ?_))
      · apply View.Has.pure (s := 0)
        rintro a b ⟨h, g, h0, _⟩
        exact congr (congrArg₂ (k.center t) (funext fun l => hx (h l))
          (funext fun l => (g l).2 rfl)) (h0 rfl)
      · intro i _
        apply View.Has.pure (s := s i)
        rintro a b ⟨h, g, _, hL, _⟩
        exact congr (congrArg₂ (k.old t) (funext fun l => hold (h l) i rfl)
          (funext fun l => (g l).1.1 i rfl)) (hL i rfl)
      · intro j _
        apply View.Has.pure (s := r j)
        rintro a b ⟨_, g, _, _, hM⟩
        exact congrArg₂ (k.added t) (funext fun l => (g l).1.2 j rfl) (hM j rfl)
    · intro e z
      rw [Polynomial.eval_mul, Polynomial.eval_C, k.eval _ _ _ _ ht, Finset.mul_sum]
      simp [tpow]
  · -- At zero: supported on the graph, retaining the coefficients from T.
    let := Fintype.ofFinite E
    rintro ⟨e, u, a, b⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, k.at_zero]
    rw [View.push_apply, Finset.sum_eq_single (e, u)]
    · simp [graph, apply_ite σ, funext_iff, tpow]
    · intro z _ hz
      exact ite_eq_right fun h => hz (congrArg (fun z => (z.1, z.2.1)) h)
    · simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

/-! ## The marginal bound -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

private lemma amplifying {x y : WithBot ℝ} {u v : ℝ} (c : ℕ)
    (h : ∀ (n : ℕ), n ≠ 0 → n • y + n • (u : WithBot ℝ) ≤ n • x + (n + c) • (v : WithBot ℝ)) :
    y ≤ x + ↑(v - u) := by
  induction y
  · exact bot_le
  rename_i y
  induction x
  · simpa [← WithBot.coe_add] using h 1 one_ne_zero
  rename_i x
  simp only [← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe] at h ⊢
  by_contra! hx
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (c • v)
  specialize h (n + 1) (by simp)
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hn h
  linarith

variable {S K : Type} [Zero S] [Field K] {W : Finset S → ℝ}

/-- Marginal bound (t:marginal), with scalar field of characteristic q.
Also allows e = 0, arbitrary site systems, and arbitrary views in which
the tuple x is readable at zero; costs may even be negative infinity. -/
theorem bound (p : Price W (trivAV K)) (q e : ℕ) [Fact q.Prime] [CharP K q] :
    Bound p (ZMod (q ^ e)) := by
  classical
  rintro E A _ _ V T x _ _ ⟨I, _, s, L, hL, rfl⟩ ⟨J, _, r, M, hM, rfl⟩ hx hold
  obtain ⟨c, hc⟩ := kernels (AlgebraicClosure K) L M hL hM
  apply amplifying c
  intro n hn
  obtain ⟨k⟩ := hc n hn
  rw [p.coe_center, p.coe_center]
  exact k.step p (algebraMap K _) s r V T x hx hold

/-- In particular the bound at the level of centered views and real costs. -/
theorem Bound.center {p : Price W (trivAV K)}
    {G E A : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E] [Fintype A]
    (hb : Bound p G) (V : View S E) (x : E → A → G) (U U' : View S (A → G))
    (hU : LinearView U) (hU' : LinearView U') (hold : U.comap x ≤ V.center) :
    p.center (V ⊔ U'.comap x) - p.center V ≤ p.center (U ⊔ U') - p.center U := by
  rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, p.coe_center, p.coe_center,
    View.center_sup_left]
  exact hb V.center 1 x U U' hU hU' (V.has_center_zero x) hold

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
