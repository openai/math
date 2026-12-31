module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.EqualRanks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Resonance

/-!
# Zooming thin towers to the p-density scale

Some elementary transfer facts. We use a transfer under
the hypotheses here called `Optic`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Filter Function Tower
open scoped ENNReal Topology

variable {E : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
  (P : Point.Transfer (fun _ => E) U α μ)

section
variable {X Y Z : Ω → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module E.R (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module E.R (Z i)]

lemma lin_zero :
    P.lin (fun i => (0 : X i →ₗ[E.R] Y i)) = 0 := by
  refine LinearMap.ext fun x => P.eq_of_eventually ?_
  filter_upwards [P.rep_lin (fun i => (0 : X i →ₗ[E.R] Y i)) x, P.rep_zero (X := Y)]
    with _ h k
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply, k]

lemma lin_id :
    P.lin (fun i => (LinearMap.id : X i →ₗ[E.R] X i)) = LinearMap.id :=
  LinearMap.ext fun x => P.eq_of_eventually (P.rep_lin _ x)

lemma lin_comp (g : ∀ i, Y i →ₗ[E.R] Z i) (f : ∀ i, X i →ₗ[E.R] Y i) :
    P.lin (fun i => g i ∘ₗ f i) = P.lin g ∘ₗ P.lin f := by
  refine LinearMap.ext fun x => P.eq_of_eventually ?_
  filter_upwards [P.rep_lin (fun i => g i ∘ₗ f i) x, P.rep_lin g (P.lin f x), P.rep_lin f x]
    with _ a b c
  rw [LinearMap.comp_apply, a, b, c]; rfl

lemma lin_add (f g : ∀ i, X i →ₗ[E.R] Y i) :
    P.lin (fun i => f i + g i) = P.lin f + P.lin g := by
  refine LinearMap.ext fun x => P.eq_of_eventually ?_
  filter_upwards [P.rep_lin (fun i => f i + g i) x, P.rep_add (P.lin f x) (P.lin g x),
    P.rep_lin f x, P.rep_lin g x] with _ a b c d
  rw [LinearMap.add_apply, a,b,c,d]; rfl

lemma lin_nsmul (f : ∀ i, X i →ₗ[E.R] Y i) (n : ℕ) :
    P.lin (fun i => n • f i) = n • P.lin f := by
  induction n with
  | zero => simp only [zero_smul, lin_zero]
  | succ n ih => simp only [succ_nsmul, lin_add, ih]

private lemma rep_lin_sum {I : Type} (f : I → ∀ i, X i →ₗ[E.R] Y i)
    (x : I → P.Obj X) (s : Finset I) :
    ∀ᶠ w in P.env, P.rep (∑ j ∈ s, P.lin (f j) (x j)) w =
      ∑ j ∈ s, f j (P.idx w) (P.rep (x j) w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact P.rep_zero
  | @insert j s hj ih =>
    filter_upwards [ih, P.rep_lin (f j) (x j),
      P.rep_add (P.lin (f j) (x j)) (∑ b ∈ s, P.lin (f b) (x b))] with _ a b c
    rw [Finset.sum_insert hj, Finset.sum_insert hj, c, a, b]

lemma read_transfer {I : Type} [Fintype I]
    (f : I → ∀ i, X i →ₗ[E.R] Y i) (g : I → ∀ i, X i →ₗ[E.R] Z i)
    (h : ∀ i (x : I → X i),
      (∑ j, f j i (x j)) = 0 → (∑ j, g j i (x j)) = 0)
    (x : I → P.Obj X)
    (hx : (∑ j, P.lin (f j) (x j)) = 0) : (∑ j, P.lin (g j) (x j)) = 0 := by
  refine P.eq_of_eventually ?_
  filter_upwards [rep_lin_sum P f x Finset.univ, rep_lin_sum P g x Finset.univ,
    P.rep_zero (X := Y), P.rep_zero (X := Z)] with w a b c d
  rw [hx,c] at a
  rw [b,d]
  exact h _ (fun j => P.rep (x j) w) a.symm

end

variable {p : ℕ}

abbrev scan (k : Ω → ℕ) (X : Tower E.R) := P.Obj (fun i => X.X (k i))
abbrev scanned (k : Ω → ℕ) {X Y : Tower E.R} (f : X ⟶t Y) :
    scan P k X →ₗ[P.target.R] scan P k Y := P.lin (fun i => f.f (k i))

structure Optic (p : ℕ) (P : Point.Transfer (fun _ => E) U α μ) (k : Ω → ℕ) : Prop where
  high : Tendsto k U atTop
  rate : Tendsto (fun i => α i * ENNReal.ofReal (k i * Real.log p)) U (𝓝 1)
  stone {X : Tower E.R} : X.Thin p → P.target.Stone (scan P k X)

namespace Optic
variable {P} {k : Ω → ℕ} {X : Tower E.R} [Fact p.Prime]
  (d : Optic p P k) (hx : X.Thin p)
include d hx

lemma length : P.target.length (scan P k X) = ENNReal.ofReal (X.slope p) :=
  Thermal.cost P d.high d.rate hx

lemma finite : P.target.length (scan P k X) ≠ ⊤ := by simp [d.length hx]

lemma surjective : Surjective (P.lin fun i => X.π (k i)) := by
  simpa using Thermal.leaf P d.high d.rate hx 0

lemma free : Resonance.Free p (scan P k X) := by
  intro n
  let f := p^n • (LinearMap.id : Module.End P.target.R (scan P k X))
  have s : Surjective f := by
    have l := Thermal.leaf P d.high d.rate hx n
    rw [lin_nsmul] at l
    intro y
    obtain ⟨z, hz⟩ := l y
    exact ⟨(P.lin fun i => X.π (k i)) z, hz⟩
  have inj := injective_of_surjective (d.stone hx) f (d.finite hx) le_rfl s
  exact ⟨inj,s⟩

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
