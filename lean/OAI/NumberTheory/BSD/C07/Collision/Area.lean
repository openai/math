module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Area estimate for collisions

Scalar calculation at one point. The "envelope" thickness S at duration d
is `max (t - d/g) 0`. We are given thickness c in the high row and thickness
`r d = b + max (a - p*d/g) 0` in the mid row. Integrate
`min c S + min (r d) S - S` in d. Choosing
`t = b + a/p + (1-1/p)*c`, this saves at least
`g*b*c + (g/p)*a*c - (g/p)*c²/2`.

`OAI.NumberTheory.BSD.Collision.area_le` is a mesh version. We compute via triangle areas,
writing the integrand as a signed combination of ramps.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.Collision

open Finset

/-- Descending ramp. -/
private def w (g t d : ℝ) : ℝ := max (t - d/g) 0

private def A (g t d : ℝ) : ℝ := g * (w g t d)^2 / 2

private lemma ramp_step {g t x y : ℝ} (hg : 0 < g) :
    (y-x) * w g t y ≤ A g t x - A g t y := by
  cash [g * (w g t x - w g t y)^2] unfold [A, w]

variable {p g u v b c t : ℝ}

-- u=a/p, v=c/p
private lemma decomp (hp : 1 ≤ p) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hc : p*v = c) (ht : t = b + u + c - v) (y : ℝ) :
    min c (w g t y) + min (b + p * w g u y) (w g t y) - w g t y =
      w g t y - w g (t-c) y - w g (t-b) y + p * w g u y - (p-1) * w g (u-v) y := by
  have hc' : 0 ≤ c := by cash
  have hm : min c (w g t y) = w g t y - w g (t-c) y := by cash only [hc'] unfold [w]
  rw [hm]
  suffices e : w g t y - min (b + p * w g u y) (w g t y) =
      w g (t-b) y - p * w g u y + (p-1) * w g (u-v) y by cash only [e]
  rw [show w g t y - min (b + p * w g u y) (w g t y) =
      max (t-b-y/g - p * w g u y) 0 from by cash only [hb, hp] unfold [w]]
  unfold w
  generalize y/g = z
  rw [ht, ← hc]
  cash only [hp, hv, (p-1)*(u-v-z)]

/-- Remaining area less an allowance for mesh errors. -/
private def potential (p g u v b c t h y : ℝ) : ℝ :=
  A g t y - A g (t-c) y - A g (t-b) y + p * A g u y - (p-1) * A g (u-v) y -
    h * (2 * w g t y + p * w g u y)

private lemma step (hp : 1 ≤ p) (hg : 0 < g) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hc : p*v = c) (ht : t = b + u + c - v) (x y h : ℝ) (hxy : y-x = h) :
    potential p g u v b c t h x - potential p g u v b c t h y ≤
      h * (min c (w g t y) + min (b + p * w g u y) (w g t y) - w g t x) := by
  have r := fun t x y => @ramp_step g t x y hg
  cash only [hp, hxy, decomp (g := g) hp hb hv hc ht y,
    r t y x, r (t-c) x y, r (t-b) x y, r u y x, r (u-v) x y] unfold [potential]

private lemma start (hp : 1 ≤ p) (hg : 0 < g) (hu : 0 ≤ u)
    (hc : p*v = c) (ht : t = b + u + c - v) (ht' : 0 ≤ t) (h : ℝ) :
    g*b*c + g*u*c - g*v*c/2 - h*(2*t+p*u) ≤ potential p g u v b c t h 0 := by
  have wa (x : ℝ) (hx : 0 ≤ x) : w g x 0 = x := by simp [w, hx]
  have aa (x : ℝ) (hx : 0 ≤ x) : A g x 0 = g*x^2/2 := by rw [A, wa _ hx]
  have le (x : ℝ) : A g x 0 ≤ g*x^2/2 := by cash only [hg] unfold [A, w]
  rw [potential, aa t ht', aa u hu, wa t ht', wa u hu]
  subst c t
  cash only [hp, le (b + u + p*v - v - p*v), le (b + u + p*v - v - b), le (u-v)]

private lemma finish (hg : 0 < g) (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hut : u ≤ t) (h D : ℝ) (hD : g*t ≤ D) :
    potential p g u v b c t h D = 0 := by
  have hw (x : ℝ) (hx : x ≤ t) : w g x D = 0 := by cash only [hx, hg, hD] unfold [w]
  unfold potential A
  rw [hw t le_rfl, hw u hut, hw (t-c) (sub_le_self _ hc), hw (t-b) (sub_le_self _ hb),
      hw (u-v) ((sub_le_self _ hv).trans hut)]
  ring

/-- Mesh lower bound for the integral saving. Subtracted width uses the left
endpoint; positive terms use the right endpoint. -/
public theorem area_le {a h : ℝ} (hp : 1 ≤ p) (hg : 0 < g) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : t = b + a/p + (1-1/p)*c)
    (n : ℕ) (d s r : ℕ → ℝ) (hd0 : d 0 = 0) (hd : ∀ i, d (i+1) - d i = h)
    (hD : g*t ≤ d n) (hs : ∀ i, s i = max (t - d i/g) 0)
    (hr : ∀ i, r i = b + max (a - d i/(g/p)) 0) :
    g*b*c + (g/p)*a*c - (g/p)*c^2/2 ≤
      ∑ i ∈ range n, h * (min c (s (i+1)) + min (r (i+1)) (s (i+1)) - s i)
      + h*(2*t+a) := by
  let u := a/p
  let v := c/p
  have hu : p*u = a := by cash only [hp]
  have hv : p*v = c := by cash only [hp]
  have hu0 : 0 ≤ u := by cash only [hp, ha]
  have hv0 : 0 ≤ v := by cash only [hp, hc]
  have ht' : t = b + u + c - v := by cash only [ht]
  have hut : u ≤ t := by cash -zeta only [ht', hp, hb, hv0, hv]
  have hr' (i) : r i = b + p * w g u (d i) := by
    rw [hr, div_div_eq_mul_div]
    cash only [hp] unfold [w]
  let f := potential p g u v b c t h
  rw [← sub_le_iff_le_add]
  calc
    _ = g*b*c + g*u*c - g*v*c/2 - h*(2*t+p*u) := by rw [hu]; dsimp [u, v]; ring
    _ ≤ f 0 := start hp hg hu0 hv ht' (hu0.trans hut) h
    _ = ∑ i ∈ range n, (f (d i) - f (d (i+1))) := by
      have hf : f (d n) = 0 := finish hg hb hv0 hc hut h _ hD
      rw [sum_range_sub' (fun i => f (d i)), hd0, hf, sub_zero]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [hs (i+1), hs i, hr']
      exact step hp hg hb hv0 hv ht' _ _ _ (hd i)

end OAI.NumberTheory.BSD.Collision
