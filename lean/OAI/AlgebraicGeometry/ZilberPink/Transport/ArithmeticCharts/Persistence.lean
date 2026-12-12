module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.ExpressionDepth
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost

/-!
Persistence: given an enclosure of scalar stitches including both
values and inverses (totalized), bound evaluation errors by induction
on stitches. For the triangle bound cf. PuiseuxBounds.port_add
(same method, now strict estimates and no nonnegativity).

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

open OAI.NumberTheory.Transcendence Arith VolumeComparison.Puiseux Real

variable {v : Option Nat.Primes} {a b : ℝ}

private lemma plus {x y : completedAt v} (hx : ‖x‖ < exp b) (hy : ‖y‖ < exp b)
    (w : infinity v ≤ a) : ‖x+y‖ < exp (b+a) := by
  apply lt_of_lt_of_le _ (exp_le_exp.mpr (add_le_add le_rfl w))
  unfold infinity
  split
  · rw [exp_add]
    refine (norm_add_le ..).trans_lt ((add_lt_add hx hy).trans_le ?_)
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le
  · rw [add_zero]
    have := completedAt.isUltrametricDist ‹_›
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy)

private lemma times {x y : completedAt v}
    (hx : ‖x‖ < exp b) (hy : ‖y‖ ≤ exp a) : ‖x*y‖ < exp (b+a) := by
  rw [norm_mul,exp_add]
  exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hx (exp_pos _))

private lemma error {R : Type} [CommRing R] {P : Set R} (g : ContainsGenerators P)
    (f h : R →+* completedAt v)
    (w : infinity v ≤ a)
    {n : ℕ} (paid : ∀ x, ExpressionDepth P n x → ‖f x‖ ≤ exp a)
    (hb : b ≤ 0)
    (peg : ∀ x ∈ P, ‖h x - f x‖ < exp (b - 3*n*a)) :
    ∀ x, ExpressionDepth P n x → ‖h x - f x‖ < exp b := by
  have nn := (infinity_nonneg _).trans w
  induction n generalizing b with
  | zero =>
    intro x hx
    simpa using peg x hx
  | succ n ih =>
    have p x (hx : ExpressionDepth P n x) := paid _ (g.up hx (Nat.le_succ _))
    specialize ih (b := b-3*a) p (by linarith) (by
      rw [show b-3*a-3*n*a = b-3*(n+1 : ℕ)*a by push_cast; ring]
      exact peg)
    rintro _ ⟨x,y,z,hx,hy,hz,rfl⟩
    rw [show h (x*y+z)-f (x*y+z) =
      ((h x-f x) * f y + (h y-f y) * f x) +
      ((h x-f x) * (h y-f y) + (h z-f z)) by simp only [map_add,map_mul]; ring,
      show b = b-3*a+a+a+a by ring]
    refine plus (plus (times (ih x hx) (p y hy)) (times (ih y hy) (p x hx)) w) ?_ w
    exact plus (times (ih x hx) ((ih y hy).le.trans (exp_le_exp.mpr (by linarith))))
      ((ih z hz).trans_le (exp_le_exp.mpr (by linarith))) w

open MvPolynomial

def stitchRate (n : ℕ) := 2 + 3*n

theorem persist {E I : Type} [Field E]
    {P : Set E} (g : ContainsGenerators P) (σ : E →+* completedAt v)
    (w : infinity v ≤ a)
    {n : ℕ} (paid : ∀ x, ExpressionDepth P n x → ‖σ x‖ ≤ exp a ∧ ‖σ (x⁻¹)‖ ≤ exp a)
    {r : ℝ} (slack : stitchRate n * a ≤ r)
    {p : MvPolynomial I E} (cost : ExpressionDepth (fabric P I) n p)
    (u : I → E) (base : ∀ i, u i ∈ P) (ne : eval u p ≠ 0)
    (z : I → completedAt v) (close : ∀ i, ‖z i - σ (u i)‖ < exp (-r)) :
    exp (-r) ≤ ‖eval₂Hom σ z p‖ := by
  have nn := (infinity_nonneg _).trans w
  unfold stitchRate at slack
  push_cast at slack
  have ok q (hq : ExpressionDepth (fabric P I) n q) := paid _ (hq.map (eval u) (by
    rintro _ (⟨x,hx,rfl⟩|⟨i,rfl⟩)
    · simpa using hx
    · simpa using base i))
  have err := error g.fabric (σ.comp (eval u)) (eval₂Hom σ z) w (n := n)
    (fun q hq => (ok q hq).1) (b := -(2*a)) (by linarith)
    (by
      rintro _ (⟨x,hx,rfl⟩|⟨i,rfl⟩)
      · simp [exp_pos]
      · simpa using (close i).trans_le (exp_le_exp.mpr
          (show -r ≤ -(2*a) - 3*n*a by linarith))) p cost

  by_contra! h
  rw [norm_sub_rev] at err
  have bad := plus err (h.trans_le (exp_le_exp.mpr (by
    have : 0 ≤ 3*n*a := by positivity
    linarith))) w
  rw [sub_add_cancel,RingHom.comp_apply] at bad
  have := times bad (ok p cost).2
  rw [← map_mul,mul_inv_cancel₀ ne,map_one,norm_one,show -(2*a)+a+a=0 by ring,exp_zero] at this
  exact lt_irrefl _ this

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
