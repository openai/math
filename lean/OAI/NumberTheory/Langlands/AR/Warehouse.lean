module

public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.AR.Ladder

/-!
# Fixed-window realization of restriction maps

This interface is the core realization step used for assembling restriction
diagrams (P7 r1-2, r12, cf. also Wave "tests-sections"). Fix a finite set
of places and a possibly large but finite window `[-T,T]`. Realize
rows and their windows in one category, with maps reading from windows to rows.

The rank of reading from any bundle of cuts of the windows (its "value")
has a formula in terms of generic-marker estimates, allowing the marker to
depend on arbitrarily many passive letters. The realization also interacts
with passive transitions by a compatible Gaussian panel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

structure Tariff {I : Type} (_n : I → ℝ) (V : Type) where
  e : V → I
  injective : Function.Injective e
  T : ℝ
  T_nonneg : 0 ≤ T

namespace Tariff

variable {I V : Type} {n : I → ℝ} (p : Tariff n V) (R : AR n)

def sum [Fintype V] (u : V → ℝ) : ℝ := ∑ v, n (p.e v) * u v

def fee [Fintype V] : ℝ := p.sum (fun _ => p.T)

abbrev W (v : V) := R.winAt (p.e v) (-p.T) p.T

abbrev Bundle (X : R.C) := ∀ v, Sb (p.W R v X)

def prolong {R S : AR n} (F : Hom R S) {X} (D : p.Bundle R X) :
    p.Bundle S (F.row X) :=
  fun v => F.winSub (p.e v) (D v)

/-- Row/window realization data. -/
structure Depot where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  base (v : V) : AF (R.L (p.e v)) C
  showRow : AF R.C C
  read (v : V) : AT ((p.W R v).seq (base v)) showRow

attribute [instance] Depot.abel Depot.measured

variable [Fintype V] {Ω : Type}

include R in
theorem sum_mono {a b : V → ℝ} (h : ∀ v, a v ≤ b v) :
    p.sum a ≤ p.sum b :=
  Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (R.n_pos _).le

include R in
theorem sum_nonneg {a : V → ℝ} (h : ∀ v, 0 ≤ a v) :
    0 ≤ p.sum a :=
  Finset.sum_nonneg fun v _ => mul_nonneg (R.n_pos _).le (h v)

include R in
theorem fee_nonneg : 0 ≤ p.fee := p.sum_nonneg R (fun _ => p.T_nonneg)

theorem sum_add (a b : V → ℝ) :
    p.sum (fun v => a v + b v) = p.sum a + p.sum b := by
  simp only [sum, mul_add, Finset.sum_add_distrib]

def Depot.span {p : Tariff n V} {R : AR n} (M : p.Depot R) {X} (D : p.Bundle R X) :
    Sb (M.showRow X) :=
  Finset.univ.sup fun v => ((M.read v).app X).push ((M.base v).sub (D v))

/-- Estimate from marker U: generic cost and charge for local images
not covered by specialization. -/
def estimate {X} (D : p.Bundle R X) (U : Sb (R.gen X)) : EReal :=
  -R.d X U +
    ((p.fee * rk U +
      p.sum (fun v => gap (D v) (R.sp (p.e v) U (-p.T) p.T)) : ℝ) : EReal)

variable (Z : Ladder n Ω)

def bound : ℕ → ∀ i, ∀ X, p.Bundle (Z.R i) X → EReal
  | 0, i, _, D => ⨅ U, p.estimate (Z.R i) D U
  | N+1, i, _, D => bound N (i+1) _ (p.prolong (Z.step i).toHom D)

def value (i) {X} (D : p.Bundle (Z.R i) X) : EReal :=
  ⨅ N, p.bound Z N i X D

structure Realizes (i) (M : p.Depot (Z.R i)) : Prop where
  scales v : (M.base v).Scales (n (p.e v))
  span_top X : M.span (⊤ : p.Bundle (Z.R i) X) = ⊤
  value {X} (D : p.Bundle (Z.R i) X) : (rk (M.span D) : EReal) = p.value Z i D

structure Bridge {p : Tariff n V} {R S : AR n}
    (P : Passive Ω R S) (M : p.Depot R) (N : p.Depot S) where
  J : AF M.C N.C
  action : Panel.Action Ω J
  iso v : AI ((P.loc (p.e v)).seq (N.base v)) ((M.base v).seq J)

structure Bridge.Links {p : Tariff n V} {R S : AR n} {P : Passive Ω R S}
    {M : p.Depot R} {N : p.Depot S} (B : Bridge P M N) (L : Panel.Law Ω) : Prop where
  scales : B.J.Scales 1
  algebraic : B.action.Algebraic
  prices : B.action.Prices L
  intertwine v g X :
    (N.base v).map ((P.locOp (p.e v) g).app X) ≫ₐ ((B.iso v).app X).hom =
      ((B.iso v).app X).hom ≫ₐ (B.action g).app (M.base v X)

end Tariff

def WarehouseThm : Prop :=
  ∀ {I V Ω : Type} {n : I → ℝ} [Fintype V] (p : Tariff n V) (Z : Ladder n Ω) (L : Panel.Law Ω),
    Z.Good L →
    ∃ M : ∀ i, p.Depot (Z.R i),
      (∀ i, p.Realizes Z i (M i)) ∧
      ∀ i, ∃ B : Tariff.Bridge (Z.step i) (M i) (M (i+1)), B.Links L

end OAI.NumberTheory.Langlands.AR
