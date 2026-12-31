module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Nimbus
public import OAI.NumberTheory.Langlands.BlochKato.SR.Inflate

/-!
# Solar prism for a patch, SR §30

A saturated reading in the joint hot (or cold) direction gives
isometry on all thermal lines, then on each chart.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open _root_.Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c : Rack E}

/-- Prism metric: exact in the covariance direction. -/
def Prism {X Y : Type} {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : ℝ) (E : Nimbus Y) (f : X → Cov.Point ι → Y) : Prop :=
  ∀ t, 0 < t → ∀ x P Q, E t (f x P) (f x Q) ^ 2 =
    t^2 * dist P Q ^ 2 / n

namespace Briar

/-- Unit-temperature joint direction. We track saturation only for
nonempty racks here, simplifying the chart formulas. -/
def Tilt (p : Briar G a) (f : G.X a → ℝ) (v : ℝ) : Prop :=
  ∀ s t, f (p.L (G.o _) s) - f (p.L (G.o _) t) = (s-t)*G.mass a*v

namespace Draft
variable {p : Briar G a}

lemma mass_nonneg (h : p.Draft) : 0 ≤ G.mass a := h.speed ▸ sq_nonneg _

lemma beam_dist (h : p.Draft) (x y P Q s t) :
    dist (p.beam x P s) (p.beam y Q t)^2 =
      dist x y ^ 2 + dist P Q ^ 2/G.n +
        (s-t)*(2*(Cov.logVol P - Cov.logVol Q)/G.n) + (s-t)^2*G.mass a := by
  rw [←h.scale,←h.scale,h.dist_sq,Cov.dist_scale_sq,Cov.Point.dist_comm,
    Cov.dist_scale_sq,Cov.Point.dist_comm,Cov.logVol_scale,Grove.mass]
  ring

lemma ruler_beam (h : p.Draft) (x P) : Ruler (p.beam x P) (G.mass a) := by
  rw [←h.speed]; exact (h.faces_beam x P).ruler

lemma one (h : p.Draft) (x s) : p.beam x 1 s = p.L x s := by
  rw [←h.scale,Cov.scale_one]; exact h.ball ..

private lemma linear (A B : ℝ) (e : ∀ t, t*A ≤ B) : A = 0 := by
  by_contra ne
  have := e ((B+1)/A)
  rw [div_mul_cancel₀ _ ne] at this
  linarith

/-- Total tilt prescribes the reading on the whole chart. -/
lemma total (h : p.Draft) (m : G.mass a ≠ 0) {f v} (v0 : v ≠ 0)
    (lip : ∀ x y, (f x - f y)^2 ≤ dist x y ^ 2 * (v^2 * G.mass a))
    (e : p.Tilt f v)
    (x P) :
    f (p.inflate x P) - f (p.L (G.o _) 0) = Cov.logVol P/G.n * v := by
  have b (t : ℝ) : f (p.beam (G.o _) 1 t) =
      f (p.L (G.o _) 0) + t*G.mass a*v := by
    rw [h.one]; linarith [e t 0]
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp (linear _
    ((dist x (G.o _) ^ 2 + dist P 1 ^ 2/G.n)*(v^2*G.mass a)) ?_)).resolve_left
    (show 2*G.mass a*v ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) m) v0)
  intro t
  have d := lip (p.beam x P 0) (p.beam (G.o _) 1 (-t))
  rw [b,h.beam_dist,Cov.logVol_one] at d
  unfold inflate
  linear_combination d + sq_nonneg (f (p.beam x P 0) - f (p.L (G.o _) 0))

end Draft

/-- Witnesses for one of the two ends with all temperatures.
`v = 1` is cold, `v = -1` hot. -/
def Streak (p : Briar G a) (E' : Nimbus (G.X a)) : Prop :=
  G.mass a ≠ 0 ∧ ∃ v : ℝ, v^2 = 1 ∧
    ∀ b : ℝ, 0 < b → ∃ f, E'.Reading (b^2*G.mass a) f ∧
      (∀ x y, (f x - f y)^2 ≤ dist x y ^ 2 * (b^2*G.mass a)) ∧
      p.Tilt f (b*v)

namespace Draft
variable {p : Briar G a}
variable {N : Nimbus (G.X a)}

lemma full (h : p.Draft) (r : N.Law) (st : p.Streak N)
    (x P s t) : N.Full (p.beam x P s) (p.beam x P t) := by
  obtain ⟨m,v,hv,rw⟩ := st
  have vn : v ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
  have dir (s t : ℝ) (ht : (t-s)*v > 0) : N.Full (p.beam x P s) (p.beam x P t) := by
    apply r.full
    intro u hu
    let b := u*((t-s)*v)
    have hb : 0 < b := mul_pos hu ht
    obtain ⟨f,sun,lip,e⟩ := rw b hb
    rw [h.ruler_beam x P]
    have w : ((t-s)*v)^2 = (s-t)^2 := by rw [mul_pow,hv]; ring
    rw [←w]
    have tot (s) : f (p.beam x P s) - f (p.L (G.o _) 0) =
        (Cov.logVol P/G.n + s*G.mass a) * (b*v) := by
      rw [←h.scale,h.total m (mul_ne_zero hb.ne' vn) _ e,Cov.logVol_scale,Grove.mass]
      · ring
      · rw [mul_pow,hv,mul_one]; exact lip
    rw [←mul_assoc,←mul_pow]
    refine ⟨f,sun,le_of_eq ?_⟩
    unfold b at tot
    linear_combination tot s - tot t
  rcases lt_trichotomy 0 ((t-s)*v) with ht | ht | ht
  · exact dir s t ht
  · have e := sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right vn)
    intro b hb; rw [e,r.self hb,dist_self]; ring
  · exact r.swap (dir t s (by linarith))

lemma prism (h : p.Draft) (r : N.Law) (st : p.Streak N)
    (pa : Prism G.n N (G.ins (.start _))) :
    Prism G.n N p.inflate := by
  intro t ht x P Q
  refine r.const_chill (h.chills x P) (h.chills x Q) ht ?_ ?_
  · intro u
    exact r.parallel (h.ruler_beam _ _) (h.full r st x P) (h.ruler_beam _ _)
      (h.full r st x Q) (h.beam_dist x x P Q) ht u 0
  · intro u; rw [mist,mist,pa t ht,Cov.dist_scale]

lemma aligned (h : p.Draft)
    (pr : Prism G.n N p.inflate)
    (x P Q) : N.Full (p.inflate x P) (p.inflate x Q) := by
  intro t ht; rw [pr t ht,h.dist_sq,dist_self]; ring

/-- Bounded distance from passive points on upper cones. -/
lemma near (h : p.Draft) (x) (P) :
    ∃ C, ∀ Q, P ≤ Q →
      dist (p.inflate x Q) (G.ins (.start _) x Q) ≤ C := by
  obtain ⟨y,hy⟩ := (G.d (.nil E)).nonempty
  obtain ⟨A,_,w⟩ := h.start hy
  let t := dist P 1
  let R := √(dist x y ^ 2 + t^2 * G.mass a)
  refine ⟨ 2*R + A, ?_⟩
  intro Q pq
  let S := Cov.scale t Q
  have wS : ballQ (-0) ≤ S := by
    rw [neg_zero,ballQ,←Cov.scale_one,Cov.scale_zero]
    exact (Cov.le_scale_dist P 1).trans (Cov.scale_mono pq)
  have d : dist (p.inflate y S) (G.ins (.start _) y S) ≤ A := by
    simpa [mist,inflate] using (w _ _ wS).2 0 le_rfl
  apply (dist_triangle4 _ (p.inflate y S) (G.ins (.start _) y S) _).trans
  rw [dist_comm (G.ins _ y _)]
  rw [show 2*R + A = R + A + R by ring]
  have e : dist Q S ^ 2 / G.n = t^2 * G.mass a := by
    unfold S
    rw [Cov.dist_scale_sq,Grove.mass]; simp; ring
  refine add_le_add (add_le_add ?_ d) ?_
  · apply Real.le_sqrt_of_sq_le
    rw [h.dist_sq,e]
  · apply Real.le_sqrt_of_sq_le
    rw [h.base.chart,e]

lemma cooler (h : p.Draft) (r : N.Law)
    (pr : Prism G.n N p.inflate)
    {f k} (read : N.Reading k f)
    (lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ y z, f y - f z ≤ L * dist y z)
    (x) (Q : ℝ → Cov.Point a.ι) (d : ℝ)
    (line : ∀ s t, dist (Q s) (Q t) ^ 2 = (s-t)^2*d)
    (mono : Monotone Q)
    (v : ℝ) (lo : ∀ t, 0 ≤ t →
      t*v ≤ f (G.ins (.start _) x (Q t)) - f (G.ins (.start _) x (Q 0))) :
    ∀ t, 0 ≤ t → t*v ≤ f (p.inflate x (Q t)) - f (p.inflate x (Q 0)) := by
  obtain ⟨L,hL,lip⟩ := lip
  obtain ⟨C,hC⟩ := h.near x (Q 0)
  have m : Monotone fun t => f (p.inflate x (Q t)) - t*v := by
    refine uphill (c := f (G.ins (.start _) x (Q 0)) - L*C) ?_ ?_
    · intro s t
      have b := r.concave read (p := p.inflate x (Q ((s+t)/2)))
        (h.aligned pr x (Q s) (Q t)) (by
          simp only [h.dist_sq,dist_self,line]; exact le_of_eq (by ring))
      linear_combination b
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have b := lip (G.ins (.start _) x (Q t)) (p.inflate x (Q t))
      rw [dist_comm] at b
      linear_combination lo t ht + b + L*hC _ (mono ht)
  intro t ht
  linarith [m ht]

end Draft
end Briar
end OAI.NumberTheory.Langlands.BlochKato.SR
