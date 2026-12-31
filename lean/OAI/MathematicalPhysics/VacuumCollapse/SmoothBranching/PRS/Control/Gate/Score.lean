module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale

/-!
# Cauchy criterion for publishing a laser expansion

`Stamp` and `Close` are the bounds used for taking a shadow to all ordinary
orders in a sequence of metrics (e.g., evaluations of higher-and-higher
order WKB expansions) in the radiation construction. `Close` is just
value comparison; later on, interpolation can be used to compare derivatives
as well.

A design feature needed for the path synchronization: `print` is an *ordinary*
operation, which delivers shadowing whenever the sequence happens to satisfy
our bounds to all ordinary finite orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Cyl Stab.Laser
open scoped ContDiff

/-- Generous degree for polynomial derivative bounds. -/
def expo (j : ℕ) : ℕ :=
  (100 * j + 100) ^ (100 * j + 100)

structure Stamp (Ω : Scale) (p : Hy ℕ) (g : Hy Fabric) : Prop where
  echo : Ev (Echo p g)
  smooth : Ev (IsCd ∞ g)
  bound (j : ℕ) : Ev (CdBall j g (Ω.K ^ expo j))

def Close (Ω : Scale) (n : ℕ) (g h : Hy Fabric) : Prop :=
  ∀ x : Hy (V 4), Ev (x ≠ 0) → ‖g x - h x‖ ≲[Ω.sub] Ω.a ^ (n - 20)

variable {Ω : Scale} {p : Hy ℕ} {n m : ℕ}

section
open scoped Ultra.Grow

variable {f g h : Hy Fabric}

theorem Close.of_ev (e : Ev (g = h)) : Close Ω n g h := by
  intro x _
  refine Budget.Bound.trans (.of_ev_eq ?_) .zero
  filter_upwards [e] with _ e
  rw [e, sub_self, norm_zero]

theorem Close.refl : Close Ω n g g := .of_ev (.of_forall rfl)

theorem Close.trans (a : Close Ω n f g) (b : Close Ω n g h) : Close Ω n f h :=
  fun x hx => Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))) ((a x hx).add (b x hx))

theorem Close.symm (c : Close Ω n f g) : Close Ω n g f :=
  fun x hx => Budget.Bound.trans (.of_ev_eq (.of_forall (norm_sub_rev ..))) (c x hx)

theorem Close.lower (c : Close Ω n f g) (hm : m ≤ n) : Close Ω m f g := by
  have e : Ev (Ω.a ≤ 1) := by ugrow [Ω.a_sub]
  intro x hx
  refine (c x hx).trans (.of_le (Ω.a_pos.mono fun h => pow_nonneg h.le _) ?_)
  filter_upwards [e, Ω.a_pos] with _ hi lo using pow_le_pow_of_le_one lo.le hi (by omega)

theorem Stamp.congr (hf : Stamp Ω p f) (e : Ev (f = g)) : Stamp Ω p g where
  echo := by filter_upwards [hf.echo, e] with _ h eq; rwa [← eq]
  smooth := by filter_upwards [hf.smooth, e] with _ h eq; rwa [← eq]
  bound j := by filter_upwards [hf.bound j, e] with _ h eq; rwa [← eq]

/-- If a number saves by every power, then it is negligible. -/
lemma savings {x : Hy ℝ}
    (h : ∀ n : ℕ, x ≲[Ω.sub] Ω.a ^ n) : x ≺[Ω.poly] 1 := by
  refine Ω.negl_iff.mpr fun n => ?_
  have a : x ≲[Ω.sub] (Ω.a ^ 4) ^ n * Ω.a := by
    simpa only [pow_succ, pow_mul] using h (4*n+1)
  have e : Ev (Ω.K ^ n * (Ω.a ^ 4) ^ n = 1) :=
    (Ω.K_pos.and Ω.a_pow).mono fun ⟨p, eq⟩ => by
      rw [eq, ← mul_pow, mul_inv_cancel₀ p.ne', one_pow]
  ugrow [a, e, Ω.a_sub, Ω.K_pos]

lemma slow {x : Hy ℝ} (h : x ≺[Ω.poly] 1) (n : ℕ) :
    x ≲[Ω.sub] Ω.a ^ n := by
  have b : 1 ≲[Ω.poly] Ω.a ^ n := by
    simpa only [one_pow] using Ω.a_poly.2.pow n
  ugrow [h, b, Ω.sub_le]

lemma shadow_iff :
    (∀ n, 20 ≤ n → Close Ω n g h) ↔
      ∀ x : Hy (V 4), Ev (x ≠ 0) → ‖g x - h x‖ ≺[Ω.poly] 1 :=
  ⟨fun hc x hx => savings fun k => by
      simpa only [Nat.add_sub_cancel] using hc (k+20) (by omega) x hx,
    fun hc _ _ x hx => slow (hc x hx) _⟩

end

/-- The high orders of a stamped sequence are of increasing reliability. -/
structure Reliable (Ω : Scale) (p : Hy ℕ) (g : ℕ → Hy Fabric) : Prop where
  stamp (n : ℕ) : 20 ≤ n → Stamp Ω p (g n)
  next (n : ℕ) : 20 ≤ n → Close Ω n (g n) (g (n+1))

namespace Reliable

lemma pair {g : ℕ → Hy Fabric} (h : Reliable Ω p g)
    (hn : 20 ≤ n) (hm : n ≤ m) : Close Ω n (g n) (g m) := by
  induction m, hm using Nat.le_induction with
  | base => exact .refl
  | succ m hnm ih =>
    exact ih.trans ((h.next m (hn.trans hnm)).lower hnm)

end Reliable

/-! ## Selection

Try to certify a finite prefix of an internal sequence; get a metric
which compares with each member of that prefix up to a `K` loss.
-/

structure Badge (K : ℝ) (p : ℕ) (g : ℕ → Fabric) (j : ℕ) (f : Fabric) : Prop where
  echo : Echo p f
  smooth : IsCd ∞ f
  bound : CdBall j f (K ^ expo j)
  close : 20 ≤ j → ∀ x, x ≠ 0 →
    ‖f x - g j x‖ ≤ K * |(K ^ (-1/4 : ℝ)) ^ (j-20)|

open Classical in
/-- Try to attain as many badges as possible up to an a priori cap.
This is an ordinary selection operation. -/
def print (K : ℝ) (p : ℕ) (g : ℕ → Fabric) : Fabric :=
  let n := Nat.findGreatest (fun m => ∃ f, ∀ j ≤ m, Badge K p g j f) ⌊K⌋₊
  epsilon fun f => ∀ j ≤ n, Badge K p g j f

theorem print_spec {K : ℝ} {p : ℕ} {g : ℕ → Fabric}
    (h : n ≤ ⌊K⌋₊) (hf : ∃ f, ∀ j ≤ n, Badge K p g j f) :
    Badge K p g n (print K p g) := by
  classical
  let P (m : ℕ) := ∃ f, ∀ j ≤ m, Badge K p g j f
  have e := Nat.findGreatest_spec (P := P) h hf
  exact Classical.epsilon_spec e n (Nat.le_findGreatest (P := P) h hf)

namespace Reliable

variable {g : ℕ → Hy Fabric} {s : Hy (ℕ → Fabric)}
  (h : Reliable Ω p g) (hs : ∀ n : ℕ, Ev (s n = g n))

include h hs

lemma badge {j : ℕ} (hm : 20 ≤ m) (hj : j ≤ m) :
    Ev (Badge Ω.K p s j (g m)) := by
  have cmp : Ev (20 ≤ j → ∀ x, x ≠ 0 →
      ‖g m x - s j x‖ ≤ Ω.K * |Ω.a ^ (j-20)|) := by
    refine ev_imp.mpr fun h20 => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have c := (h.pair (ev_const.mp h20) hj).symm.trans (.of_ev ((hs j).mono fun e => e.symm))
    simpa only [abs_norm, Real.rpow_one] using Ω.sub_iff.mp (c x hx) 1 one_pos
  have t := h.stamp m hm
  filter_upwards [cmp, t.echo, t.smooth, t.bound j] with i c e a b using ⟨e, a, b, c⟩

lemma print_badge (j : ℕ) : Ev (Badge Ω.K p s j (print Ω.K p s)) := by
  let m := max 20 j
  have all : Ev (∀ k : Fin (j+1), Badge Ω.K p s k.val (g m)) :=
    Filter.eventually_all.mpr fun k =>
      badge h hs (le_max_left ..) ((Nat.lt_succ_iff.mp k.isLt).trans (le_max_right ..))
  filter_upwards [all, Ω.huge j (.const _)] with i bnd hj
  exact print_spec (Nat.le_floor hj.le) ⟨_, fun i hi => bnd ⟨i, Nat.lt_succ_iff.mpr hi⟩⟩

theorem print_stamp : Stamp Ω p (print Ω.K p s) where
  echo := (h.print_badge hs 0).mono fun b => b.echo
  smooth := (h.print_badge hs 0).mono fun b => b.smooth
  bound j := (h.print_badge hs j).mono fun b => b.bound

lemma print_cost (j : ℕ) (hj : 20 ≤ j) (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    Ev (‖print Ω.K p s x - g j x‖ ≤ Ω.K * Ω.a ^ (j-20)) := by
  filter_upwards [Ω.a_pos, hx, h.print_badge hs j, hs j] with _ hp hx b e
  have c : ‖print Ω.K p s x - s j x‖ ≤ Ω.K * |Ω.a ^ (j-20)| := b.close hj x hx
  rwa [e, abs_of_pos (pow_pos hp _)] at c

theorem print_close (n : ℕ) (hn : 20 ≤ n) :
    Close Ω n (print Ω.K p s) (g n) := by
  refine Close.trans ?_ (h.pair hn (Nat.le_add_right n 4)).symm
  intro x hx
  refine Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [Ω.K_pos, Ω.a_pow, h.print_cost hs (n+4) (by omega) x hx] with _ p e c
  rwa [show n+4-20 = 4 + (n-20) by omega, pow_add, e, mul_inv_cancel_left₀ p.ne'] at c

end Reliable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate
