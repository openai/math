module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.GravityAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Station
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve

/-!
# Trial geometry, weights, and Hessian estimates

The weights in our iteration are moderate, with up to two large scales.
We need to move between the weighted gauges and classical Cd gauges.
Here we prepare some coarse comparisons. In particular, even with
the second scale arbitrarily large, at each individual step there is
(internally) a comparison with Cm at a corresponding *total* order
(here Cm means classical gauges, not the iteration index).
We also prepare an upper semicontinuity condition for varying metrics.
We also gather some geometric facts along trial perturbations (signature,
escape certificate, critical estimates). Main sections:

* Comparisons and embeddings: `Weaker`, `Crest`, `Climb`, `Persists`.
* Trial geometry: `Profiled`, `Trial`, `Ready`.
* Weighted Sobolev costs (`Soft`, `Factor` etc.) for the cap.
* `Key`: weights as used in the Nash scheme.
* Collar geometry: extensions from the cap.
* Second variations (`Stitch`, `CapCost`, `Profiled.secant`, `Profiled.remainder`).
* Weak case, including `WeakAPI`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render hiding Slow
open SmoothBranching.Cyl SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Ultra Filter Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped Quick

/-! ## Weight comparisons -/

section

variable [Zoom] [Depth] [Early]

lemma moderate_tw (j : ℝ) : Moderate (tw r j) :=
  .tw (r_pos.mono le_of_lt) _

lemma moderate_wt {N : Hy ℝ} (hN : Ev (1 ≤ N)) (J m i : ℝ) :
    Moderate (wt r N J m i) :=
  .wt (r_pos.mono le_of_lt) (hN.mono (le_trans zero_le_one)) ..

lemma Heavy.moderate {w : Hy (ℝ → ℝ)} (hw : Heavy w) :
    Moderate w := by
  obtain ⟨J, m, i, N, _, _, hN, he⟩ := hw
  have h := moderate_wt hN J m i
  refine h.congr (fun k hk => ?_) (fun k hk => ?_)
  · filter_upwards [he, h.pos hk] with _ he hp; rwa [he]
  · have eq : Ev (w k = Spaces.wt r N J m i k) :=
      he.mono fun e => congrFun e k
    ugrow [eq]

end

/-- Pointwise preorder used for the exact bounds in the iteration. -/
def Weaker (v w : ℝ → ℝ) : Prop :=
  ∀ k : ℝ, 1 ≤ k → |v k| ≤ |w k|

namespace Weaker

variable {v w : ℝ → ℝ} {g : Tensor} {A : ℝ}

private lemma prep (h : Weaker v w) (k : ℝ) (hk : 1 ≤ k) :
    |v k| ≤ 1 * |w k| :=
  (h k hk).trans (one_mul _).ge

lemma control (h : Weaker v w) {x : Pack} (hx : controlG g w x A) :
    controlG g v x A := by
  rw [← one_mul A]
  exact ⟨x_wmono zero_le_one h.prep hx.1, h_wmono zero_le_one h.prep hx.2.1,
    h_wmono zero_le_one h.prep hx.2.2⟩

lemma force (h : Weaker v w) {x : Force} (hx : forceG g w x A) :
    forceG g v x A := by
  rw [← one_mul A]
  exact ⟨y_wmono zero_le_one h.prep hx.1, h_wmono zero_le_one h.prep hx.2⟩

variable {δ N J m i i' j : ℝ}

private lemma tau_one {k : ℝ} (hd : 0 ≤ δ) (hk : 1 ≤ k) : 1 ≤ tau δ k :=
  le_add_of_nonneg_right (mul_nonneg hd (zero_le_one.trans hk))

private lemma tw_pos {k : ℝ} (hd : 0 ≤ δ) (hk : 1 ≤ k) (j : ℝ) : 0 < tw δ j k :=
  Real.rpow_pos_of_pos (one_pos.trans_le (tau_one hd hk)) _

private lemma abs_tw {k : ℝ} (hd : 0 ≤ δ) (hk : 1 ≤ k) (j : ℝ) :
    |tw δ j k| = tw δ j k := abs_of_pos (tw_pos hd hk j)

lemma of_tw (hd : 0 ≤ δ) (hi : i ≤ j) : Weaker (tw δ i) (tw δ j) := by
  intro k hk
  rw [abs_tw hd hk, abs_tw hd hk]
  exact Real.rpow_le_rpow_of_exponent_le (tau_one hd hk) hi

lemma to_tw (hd : 0 ≤ δ) (hN : 1 ≤ N) (hm : 0 ≤ m) (hj : j ≤ J+i) :
    Weaker (tw δ j) (wt δ N J m i) := by
  intro k hk
  rw [wt, abs_mul]
  exact (of_tw hd hj k hk).trans
    (le_mul_of_one_le_right (abs_nonneg _) ((Real.one_le_rpow
      (tau_one (div_nonneg hd (zero_le_one.trans hN)) hk) hm).trans (le_abs_self _)))

private lemma of_delta {δ' : ℝ} (hd : 0 ≤ δ) (hle : δ ≤ δ') (hm : 0 ≤ m) :
    Weaker (tw δ m) (tw δ' m) := by
  intro k hk
  rw [abs_tw hd hk, abs_tw (hd.trans hle) hk]
  exact Real.rpow_le_rpow (zero_le_one.trans (tau_one hd hk))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hk))) hm

lemma total (hd : 0 ≤ δ) (hN : 1 ≤ N) (hm : 0 ≤ m) (hj : J+i+m ≤ j) :
    Weaker (wt δ N J m i) (tw δ j) := by
  intro k hk
  refine le_trans ?_ (of_tw hd hj k hk)
  unfold wt tw
  rw [abs_mul,
    Real.rpow_add (one_pos.trans_le (tau_one hd hk)) (J+i) m, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (of_delta (div_nonneg hd (zero_le_one.trans hN)) (div_le_self hd hN) hm k hk)
    (abs_nonneg _)

lemma shift (hd : 0 ≤ δ) (hi : i ≤ i') :
    Weaker (wt δ N J m i) (wt δ N J m i') := by
  intro k hk
  rw [wt, wt, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (of_tw hd (add_le_add le_rfl hi) k hk) (abs_nonneg _)

lemma step {N' : ℝ} (hd : 0 ≤ δ) (hN : 1 ≤ N) (hle : N ≤ N') (hm : 0 ≤ m) :
    Weaker (wt δ N' J m i) (wt δ N J m i) := by
  intro k hk
  rw [wt, wt, abs_mul, abs_mul]
  have hn := one_pos.trans_le hN
  exact mul_le_mul_of_nonneg_left
    (of_delta (div_nonneg hd (hn.le.trans hle)) (div_le_div_of_nonneg_left hd hn hle) hm k hk)
    (abs_nonneg _)

end Weaker

def Loses (B : Budget) (v w : Hy (ℝ → ℝ)) : Prop :=
  ∀ k : Hy ℝ, Ev (1 ≤ k) → v k ≲[B] w k

lemma Loses.of_weaker {B : Budget} {v w : Hy (ℝ → ℝ)} (hle : Ev (Weaker v w)) :
    Loses B v w := by
  intro k hk
  have e : Ev (|v k| ≤ |w k|) := filter_all _ => (¡hle) k ¡hk
  ugrow [e]

section

variable [Zoom] [Depth] [Early] {N : Hy ℝ} {i i' j m J : ℝ} {B : Budget}

lemma loses_tw (hi : i ≤ j) : Loses B (tw r i) (tw r j) :=
  .of_weaker (filter_all _ => .of_tw (¡r_pos).le hi)

lemma loses_shift (hi : i ≤ i') : Loses B (wt r N J m i) (wt r N J m i') :=
  .of_weaker (filter_all _ => .shift (¡r_pos).le hi)

lemma loses_high (hN : Ev (1 ≤ N)) (hm : 0 ≤ m) (hj : J+i+m ≤ j) :
    Loses B (wt r N J m i) (tw r j) :=
  .of_weaker (filter_all _ => .total (¡r_pos).le ¡hN hm hj)

lemma loses_low (hN : Ev (1 ≤ N)) (hm : 0 ≤ m) (hj : j ≤ J+i) :
    Loses B (tw r j) (wt r N J m i) :=
  .of_weaker (filter_all _ => .to_tw (¡r_pos).le ¡hN hm hj)

end

/-! ## Embedding costs -/

section

variable {E T : Type} [AddCommGroup E] [Module ℝ E]
  {p q : Hy (T → Gauge E)} {S : Hy (Set T)}

/-- Recover internal embeddings, including uniformly. -/
lemma uniform_drop [Nonempty T] {B : Budget} {d : Hy ℝ}
    (hp : ∀ t : Hy T, EvValid (p t)) (hq : ∀ t : Hy T, EvValid (q t))
    (h : ∀ t : Hy T, Ev (t ∈ S) → ∀ (x : Hy E) (a : Hy ℝ),
      x ≲g[B, p t] a → x ≲g[B, q t] d*a) :
    Ev (∃ C > 0, ∀ t ∈ S, ∀ x a, p t x a → q t x (C*a)) := by
  have h₁ : Ev (∀ t, (p t).Valid) := ev_forall.mpr hp
  have h₂ : Ev (∀ t, (q t).Valid) := ev_forall.mpr hq
  obtain ⟨C, _, hc, hv⟩ := gbound_uniform
    (fun z : T × E × ℝ => z.1 ∈ S ∧ p z.1 z.2.1 z.2.2) (fun z => q z.1)
    (fun z => z.2.1) (fun z => d*z.2.2)
    (h₂.mono fun e _ _ => e _)
    (fun _ hz => h _ ((ev_and.mp hz).1) _ _ (.of_ball (ev_and.mp hz).2))
  filter_upwards [h₁, h₂, hc, hv] with _ hp hq hc hv
  refine ⟨C * |d| + 1, by positivity, fun t ht x a ha =>
    (hq t).mono (hv (t,x,a) ⟨ht, ha⟩) ?_⟩
  change C * |d * a| ≤ _
  rw [abs_mul, abs_of_nonneg ((hp t).nonneg ha), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ((hp t).nonneg ha)

lemma ev_drop {p q : Hy (Gauge E)} {B : Budget} {d : Hy ℝ} (hp : EvValid p)
    (hq : EvValid q) (h : ∀ (x : Hy E) (a : Hy ℝ),
      x ≲g[B, p] a → x ≲g[B, q] d*a) :
    Ev (Drop p q) := by
  have hd := uniform_drop (T := Unit) (S := univ) (p := fun _ => p) (q := fun _ => q)
    (fun _ => hp) (fun _ => hq) (fun _ _ => h)
  filter_upwards [hp, hq, hd] with _ hp hq hd
  obtain ⟨_, hc, hd⟩ := hd
  exact ⟨hp, hq, _, hc, hd () trivial⟩

lemma ev_drop' {p q : Hy (Gauge E)} {B : Budget} (hp : EvValid p) (hq : EvValid q)
    (h : ∀ (x : Hy E) (a : Hy ℝ), x ≲g[B, p] a → x ≲g[B, q] a) :
    Ev (Drop p q) :=
  ev_drop (d := 1) (B := B) hp hq fun x a hx => by simpa only [one_mul] using h x a hx

end

section

variable [Zoom]

/-- Upper power bound on a weight. -/
def Crest (w : Hy (ℝ → ℝ)) (n : ℕ) : Prop :=
  ∀ k : Hy ℝ, Ev (1 ≤ k) → w k ≲[subp] k ^ (n : ℝ)

/-- Lower power bound, with a cost. -/
def Climb (w : Hy (ℝ → ℝ)) (n : ℕ) (A : Hy ℝ) : Prop :=
  ∀ k : Hy ℝ, Ev (1 ≤ k) → k ^ (n : ℝ) ≲[subp] A * w k

variable [Depth] [Early] {n : ℕ} {j J m i : ℝ} {N : Hy ℝ}

lemma crest_tw [Slow] (h : j ≤ n) : Crest (tw r j) n := by
  intro k hk
  refine (loses_tw h k hk).trans ?_
  unfold tw tau
  have he : 1 + r*k ≲[subp] k := by ugrow [r_pos,r_lt,hk]
  simpa only [Real.rpow_natCast] using he.pow n

lemma crest_wt [Slow] (hN : Ev (1 ≤ N)) (hm : 0 ≤ m) (hn : J+i+m ≤ n) :
    Crest (wt r N J m i) n :=
  fun k hk => (loses_high hN hm hn k hk).trans (crest_tw le_rfl k hk)

omit [Depth] [Early] in
private lemma pow_le_tw {δ k : Hy ℝ} (hd : Ev (0 < δ)) (hk : Ev (1 ≤ k)) (hj : 0 ≤ j) :
    k ^ j ≲[subp] δ ^ (-j) * tw δ j k := by
  refine Budget.of_bound _ (Bound.of_le (hk.mono
    (fun hk => Real.rpow_nonneg (zero_le_one.trans hk) _)) ?_)
  filter_upwards [hd, hk] with _ hd hk
  rw [Real.rpow_neg hd.le, ← div_eq_inv_mul, le_div_iff₀' (Real.rpow_pos_of_pos hd _),
    ← Real.mul_rpow hd.le (zero_le_one.trans hk)]
  exact Real.rpow_le_rpow (mul_nonneg hd.le (zero_le_one.trans hk))
    (le_add_of_nonneg_left zero_le_one) hj

omit [Depth] [Early] in
private lemma pow_le_pow {k : Hy ℝ} (hk : Ev (1 ≤ k)) (h : i ≤ j) :
    k ^ i ≲[subp] k ^ j :=
  Budget.of_bound _ (Bound.of_le
    (hk.mono (fun hk => Real.rpow_nonneg (zero_le_one.trans hk) _))
    (hk.mono (fun hk => Real.rpow_le_rpow_of_exponent_le hk h)))

lemma climb_tw (h : (n : ℝ) ≤ j) :
    Climb (tw r j) n (r ^ (-j)) :=
  fun _ hk => (pow_le_pow hk h).trans (pow_le_tw r_pos hk ((Nat.cast_nonneg _).trans h))

lemma climb_wt (hN : Ev (1 ≤ N)) (hm : 0 ≤ m) (hj : 0 ≤ J+i)
    (hn : (n : ℝ) ≤ J+i+m) :
    Climb (wt r N J m i) n (r ^ (-(J+i)) * (r/N) ^ (-m)) := by
  intro k hk
  have hd : Ev (0 < r/N) := filter_all _ => div_pos ¡r_pos (one_pos.trans_le ¡hN)
  refine (pow_le_pow hk hn).trans ?_
  unfold wt
  ugrow [hk,pow_le_tw r_pos hk hj,pow_le_tw hd hk hm,r_pos,hN]

end

section

variable [Zoom] {w : Hy (ℝ → ℝ)} {n : ℕ} {A : Hy ℝ}

lemma Crest.pays (hc : Crest w n) {s : ℝ} (hs : s ≤ 2)
    (k : Hy ℝ) (hk : Ev (1 ≤ k)) :
    k ^ s * w k ≲[subp] 1 * k ^ (↑(n+6 : ℕ) : ℝ) := by
  push_cast
  have h : s ≤ 6 := le_trans hs (by norm_num)
  ugrow [pow_le_pow hk h,hk,hc k hk]

lemma Climb.pays (hc : Climb w (n+6) A) {s : ℝ} (hs : -2 ≤ s)
    (k : Hy ℝ) (hk : Ev (1 ≤ k)) :
    k^((n:ℝ)+5/2) ≲[subp] A * k^s * w k := by
  have h := hc k hk
  push_cast at h
  have h₁ : -3.5 ≤ s := le_trans (by norm_num) hs
  ugrow [pow_le_pow hk h₁,hk,h]

variable [Depth] [Early] [Slow] [CylAPI]

lemma low_kit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SpaceKit subp E :=
  CylAPI.spaces le_rfl

lemma poly_kit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SpaceKit poly E :=
  CylAPI.spaces subp_poly

variable {g : Hy Tensor} {x : Hy Pack} {f : Hy Force}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : Hy (V 4 → E)} {s : ℝ} {a : Hy ℝ}

namespace Crest

variable (hc : Crest w n)
include hc

lemma to_h (hs : s ≤ 2) (hu : u ≲g[subp, cd (n+6)] a) :
    u ≲g[subp, H s w] a := by
  simpa only [one_mul] using low_kit.cd_to_h hu (hc.pays hs)

lemma to_x (hg : GoodMetric (met g)) (hw : Moderate w) (hu : u ≲g[subp, cd (n+6)] a) :
    u ≲g[subp, Spaces.X (met g) w] a := by
  have h := hc.pays (show (1:ℝ) ≤ 2 by norm_num)
  simp only [Real.rpow_one] at h
  simpa only [one_mul] using low_kit.cd_to_x hg hw hu (by omega) h

lemma to_y (hu : u ≲g[subp, cd (n+6)] a) :
    u ≲g[subp, Y (met g) w] a := by
  simpa only [one_mul] using low_kit.cd_to_y (g := met g) hu (hc.pays (by norm_num))

lemma to_control (hg : GoodMetric (met g)) (hw : Moderate w) (hx : x ≲g[subp, cd (n+6)] a) :
    x ≲g[subp, controlG g w] a :=
  let h := cd_prod_iff.mp hx
  let h' := cd_prod_iff.mp h.2
  control_iff.mpr ⟨hc.to_x hg hw h.1, hc.to_h (by norm_num) h'.1, hc.to_h (by norm_num) h'.2⟩

lemma to_force (hf : f ≲g[subp, cd (n+6)] a) :
    f ≲g[subp, forceG g w] a :=
  let h := cd_prod_iff.mp hf
  force_iff.mpr ⟨hc.to_y h.1, hc.to_h (by norm_num) h.2⟩

lemma drop_h (hs : s ≤ 2) : Ev (Drop (cd (n+6) (E := V 4 → E)) (H s w)) :=
  ev_drop' cd_ok h_ok (fun _ _ => hc.to_h hs)

lemma drop_control (hg : GoodMetric (met g)) (hw : Moderate w) :
    Ev (Drop (cd (n+6)) (controlG g w)) :=
  ev_drop' cd_ok control_ok (fun _ _ => hc.to_control hg hw)

lemma drop_force : Ev (Drop (cd (n+6)) (forceG g w)) :=
  ev_drop' cd_ok force_ok (fun _ _ => hc.to_force)

end Crest

namespace Climb

variable (hc : Climb w (n+6) A)
include hc

lemma of_h (hs : -2 ≤ s) (hu : u ≲g[subp, H s w] a) :
    u ≲g[subp, cd n] A * a :=
  low_kit.h_to_cd hu (hc.pays hs)

lemma of_x (hu : u ≲g[subp, Spaces.X (met g) w] a) :
    u ≲g[subp, cd n] A * a :=
  low_kit.x_to_cd hu (hc.pays (by norm_num))

lemma of_y (hg : GoodMetric (met g)) (hw : Moderate w)
    (hu : u ≲g[subp, Y (met g) w] a) :
    u ≲g[subp, cd n] A * a :=
  low_kit.y_to_cd hg hw hu (hc.pays (by norm_num))

lemma of_control (hx : x ≲g[subp, controlG g w] a) :
    x ≲g[subp, cd n] A * a :=
  let h := control_iff.mp hx
  cd_prod_iff.mpr ⟨hc.of_x h.1, cd_prod_iff.mpr
    ⟨hc.of_h (by norm_num) h.2.1, hc.of_h (by norm_num) h.2.2⟩⟩

lemma of_force (hg : GoodMetric (met g)) (hw : Moderate w)
    (hf : f ≲g[subp, forceG g w] a) :
    f ≲g[subp, cd n] A * a :=
  let h := force_iff.mp hf
  cd_prod_iff.mpr ⟨hc.of_y hg hw h.1, hc.of_h (by norm_num) h.2⟩

lemma drop_h (hs : -2 ≤ s) : Ev (Drop (H s w) (cd n (E := V 4 → E))) :=
  ev_drop h_ok cd_ok (fun _ _ => hc.of_h hs)

lemma drop_control : Ev (Drop (controlG g w) (cd n)) :=
  ev_drop control_ok cd_ok (fun _ _ => hc.of_control)

lemma uniform_control :
    Ev (∃ C > 0, ∀ g x a, controlG g w x a → cd n x (C*a)) := by
  have h := uniform_drop (T := Tensor) (S := univ)
    (p := fun g => controlG g w) (q := fun _ => cd n)
    (fun _ => control_ok) (fun _ => cd_ok) (fun _ _ _ _ => hc.of_control)
  exact h.mono fun ⟨_, hC, h⟩ => ⟨_, hC, fun g => h g trivial⟩

lemma drop_force (hg : GoodMetric (met g)) (hw : Moderate w) :
    Ev (Drop (forceG g w) (cd n)) :=
  ev_drop force_ok cd_ok (fun _ _ => hc.of_force hg hw)

end Climb

end

/-! ## Upper semicontinuity -/

section

variable {ι : Type} {l : Filter ι} {n : ℕ}

/-- Persistence of a ball condition, with a little slack. -/
def Persists {E : Type} [AddCommGroup E] [Module ℝ E] [CdScale E]
    (G : Tensor → Gauge E) (g : Tensor) (n : ℕ) : Prop :=
  ∀ ⦃ι : Type⦄ ⦃l : Filter ι⦄ ⦃g' : ι → Tensor⦄,
    GTends (cd n) g' l g →
    ∀ ⦃x⦄ ⦃x' : ι → E⦄, GTends (cd n) x' l x →
    ∀ ⦃a b : ℝ⦄, G g x a → a < b → ∀ᶠ i in l, G (g' i) (x' i) b

variable {g : Tensor}

section

variable {E F : Type}
  [AddCommGroup E] [Module ℝ E] [CdScale E]
  [AddCommGroup F] [Module ℝ F] [CdScale F]

lemma Persists.prod {G : Tensor → Gauge E} {H : Tensor → Gauge F}
    (hG : Persists G g n) (hH : Persists H g n) :
    Persists (fun g => (G g).prod (H g)) g n :=
  fun _ _ _ hg _ _ hx _ _ ha hlt => (hG hg hx.fst ha.1 hlt).and (hH hg hx.snd ha.2 hlt)

lemma persists_const {p : Gauge E} {k : ℕ} (hp : Drop (cd k) p) (hk : k ≤ n) :
    Persists (fun _ => p) g n := by
  intro _ _ _ _ x x' hx a b ha hlt
  filter_upwards [hp.tendsto (hx.lower hk).tendsto (b-a) (sub_pos.mpr hlt)] with i hi
  simpa only [sub_add_cancel] using hp.tgt.add hi ha

end

lemma GTends.matrix {g' : ι → Tensor} (hg : GTends (cd n) g' l g) :
    GTends (cd n) (fun i => met (g' i)) l (met g) :=
  hg.mapSmooth EAlg.mat EAlg.mat.contDiff (map_zero _)

lemma persists_of_upper {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Coeff → Gauge (V 4 → E)} (h : Upper G (met g) n) :
    Persists (fun g => G (met g)) g n := by
  intro _ _ _ hg x x' hx a b ha hlt
  obtain ⟨δ, hd, h⟩ := h x hx.mem a ha (b-a) (sub_pos.mpr hlt)
  rw [add_sub_cancel] at h
  filter_upwards [hg.matrix.tendsto δ hd, hx.tendsto δ hd] with _ he hf
  exact h _ _ he hf

end

namespace Crest

variable [Zoom] [Depth] [Early] [Slow] [CylAPI]
  {w : Hy (ℝ → ℝ)} {g : Hy Tensor} {n : ℕ}
  (hc : Crest w n) (hg : GoodMetric (met g)) (hw : Moderate w)
include hc hg hw

lemma persists_control :
    Ev (Persists (fun g => controlG g w) g (n+10)) := by
  have hu := (low_kit (E := EAlg.Ten ℝ)).x_upper hg hw n (A := 1) (by simpa [Crest] using hc)
  exact filter_all _ => (persists_of_upper ¡hu).prod
    ((persists_const ¡(hc.drop_h (show (-1:ℝ)/2 ≤ 2 by norm_num))
      (show n+6 ≤ n+10 by omega)).prod
      (persists_const ¡(hc.drop_h (show (-1:ℝ)/2 ≤ 2 by norm_num)) (by omega)))

lemma persists_force :
    Ev (Persists (fun g => forceG g w) g (n+10)) := by
  have hu := (low_kit (E := EAlg.Ten ℝ)).y_upper hg hw n (A := 1) (by simpa [Crest] using hc)
  exact filter_all _ => (persists_of_upper ¡hu).prod
    (persists_const ¡(hc.drop_h (show (-3:ℝ)/2 ≤ 2 by norm_num)) (by omega))

end Crest

/-! ## Trial geometry -/

open MeasureTheory

lemma Hugs.trans {g f f' : Hy Tensor} (h : Hugs g f) (h' : Hugs f f') :
    Hugs g f' := by
  intro x
  have tri : Ev (‖f' x - g x‖ ≤ ‖f' x - f x‖ + ‖f x - g x‖) :=
    .of_forall (by intro; simpa only [dist_eq_norm_sub] using dist_triangle (f' x) (f x) (g x))
  ugrow [tri, h x, h' x]

section

variable [Zoom] [Depth] {p : Hy ℕ} {α : Hy ℝ}
  {g ref : Hy Tensor} {a : Hy Pack} {B : Hy BlockField}

variable [Early]

namespace Profiled

variable (h : Profiled p α g ref B a)
include h

lemma metric : GoodMetric (met ref) :=
  h.nearby.goodMetric h.point

lemma ref_slick : Slick ref :=
  fun n => (h.nearby.bound h.point n).mem

lemma backdrop : Backdrop ref a.1 (b ^ (0.39 : ℝ)) :=
  ⟨h.metric, h.slick.fst, h.shield, by ugrow []⟩

variable [Slow]

lemma sup (x : Hy (V 4)) : ‖a.1 x - ref x‖ ≲[subp] b ^ (0.39 : ℝ) := by
  by_cases hz : Ev (x = 0)
  · have he : Ev (‖a.1 x - ref x‖ = 0) := by
      filter_upwards [hz, h.slick.fst.at_zero, h.ref_slick.at_zero] with _ hz h₁ h₂
      rw [hz, h₁, h₂, sub_self, norm_zero]
    ugrow [he]
  exact h.shield.sup (ev_not.mpr hz)

lemma hugs : Hugs g a.1 :=
  h.nearby.hugs.trans (fun x => by tempoB [h.sup x])

lemma signature : Signature a.1 :=
  h.point.signature h.hugs

end Profiled

omit [Depth] in
lemma Nearby.critical (h : Nearby g ref) :
    Ev (Critical (ref - g) (b ^ (0.003 : ℝ))) := by
  obtain ⟨a, ha, hs⟩ := h 1
  have he : Ev (Critical.relax a ≤ b ^ (0.003 : ℝ)) := by
    unfold Critical.relax
    ugrow [hs,b_small,b_pos]
  exact filter_all _ => (Critical.of_cd ¡ha).mono ¡he

variable [Slow]

lemma Ready.critical (h : Ready p α g ref B a) :
    Ev (Critical (a.1 - g) (b ^ (0.002 : ℝ))) := by
  have hs : Ev (∀ x, ‖a.1 x - ref x‖ ≤ b ^ (0.003 : ℝ)) :=
    ev_forall.mpr fun x => by ugrow [h.sup x,b_small,b_pos]
  have hd : Ev (∀ j, intGrad ringSet (recenter j (a.1 - ref)) ≤ b ^ (0.003 : ℝ)) :=
    ev_forall.mpr fun j => by ugrow [h.grad j,b_small,b_pos]
  have he : Ev (Critical (a.1 - ref) (b ^ (0.003 : ℝ))) :=
    filter_all _ => ⟨¡((h.slick.fst.sub h.ref_slick).isCd 1), ¡hs, ¡hd⟩
  have le : Ev (8 * (b^(0.003:ℝ)+b^(0.003:ℝ)) ≤ b^(0.002:ℝ)) := by ugrow [b_small,b_pos]
  filter_upwards [he, h.nearby.critical, le] with _ he hr le
  simpa only [sub_add_sub_cancel] using (he.add hr).mono le

end

section

variable [Zoom] [Depth]

/-- Trials for the Hessian estimates. -/
structure Trial (ref : Hy Tensor) (α : Hy ℝ) (w : Hy (ℝ → ℝ)) (x : Hy Pack) : Prop where
  slick : Slick x
  cap : Ev (Cap α x.2.1)
  small : x ≲g[poly, controlG ref w] r ^ (1.79 : ℝ)

variable {ref : Hy Tensor} {α : Hy ℝ} {w : Hy (ℝ → ℝ)} {x : Hy Pack}

namespace Trial

lemma zero : Trial ref α w 0 :=
  ⟨.zero, .of_forall Cap.zero, control_ok.zero⟩

variable (hx : Trial ref α w x)
include hx

lemma add {y : Hy Pack} (hy : Trial ref α w y) : Trial ref α w (x+y) :=
  ⟨hx.slick.add hy.slick, filter_all _ => (¡hx.cap).add ¡hy.cap,
    control_ok.add hx.small hy.small⟩

lemma x_bound : x.1 ≲g[poly, Spaces.X (met ref) w] r ^ (1.79 : ℝ) :=
  (control_iff.mp hx.small).1

lemma stress : x.2.1 ≲g[poly, H (-1/2) w] r ^ (1.79 : ℝ) :=
  (control_iff.mp hx.small).2.1

lemma lose {v : Hy (ℝ → ℝ)} (h : Loses poly v w) : Trial ref α v x :=
  ⟨hx.slick, hx.cap, control_mono hx.small h⟩

end Trial

variable [Early] [Slow] [Deep] [CylAPI]

lemma hugs_of_x (hm : GoodMetric (met ref)) (f : Hy Tensor) {u : Hy Tensor}
    (hu : u ≲g[poly, Spaces.X (met ref) (tw r 2)] r ^ (1.79 : ℝ)) :
    Hugs f (f+u) := by
  intro z
  simp only [Pi.add_apply, add_sub_cancel_left]
  tempo [x_sup hm subp_poly hu z]

variable {p : Hy ℕ} {g : Hy Tensor} {a : Hy Pack} {B : Hy BlockField}

lemma Profiled.signature_of_x (h : Profiled p α g ref B a)
    {u : Hy Tensor} (hu : u ≲g[poly, Spaces.X (met ref) (tw r 2)] r ^ (1.79 : ℝ)) :
    Signature (a.1 + u) :=
  h.point.signature (h.hugs.trans (hugs_of_x h.metric _ hu))

lemma Profiled.signature_trial (h : Profiled p α g ref B a)
    (hx : Trial ref α (tw r 2) x) : Signature (a+x).1 :=
  h.signature_of_x hx.x_bound

namespace Trial

variable (hx : Trial ref α (tw r 303) x) (hm : GoodMetric (met ref))
include hx

omit [Slow] [Deep] [CylAPI] in
lemma two : Trial ref α (tw r 2) x := hx.lose (loses_tw (by norm_num))

include hm

lemma critical : Ev (Critical x.1 (b ^ (0.002 : ℝ))) := by
  have hs : Ev (∀ z, ‖x.1 z‖ ≤ b ^ (0.002 : ℝ)) :=
    ev_forall.mpr fun z => by tempo [x_sup hm subp_poly hx.two.x_bound z]
  have hd : Ev (∀ j, intGrad ringSet (recenter j x.1) ≤ b ^ (0.002 : ℝ)) := by
    refine ev_forall.mpr fun j => ?_
    have e := poly_kit.x_critical hm (hx.slick.fst.isCd 3)
      (hx.x_bound.xMono (loses_tw (by norm_num))) j
    unfold intGrad
    tempo [e]
  exact filter_all _ => ⟨¡(hx.slick.fst.isCd 1), ¡hs, ¡hd⟩

lemma exit : Exit.Trial x.1 := by
  refine ⟨(hx.slick.fst.isCd 301).mono (fun h _ => h.contDiffAt), ev_forall.mpr fun j => ?_⟩
  obtain ⟨f, hf, hs, hd⟩ := (poly_kit.x_boost hm 301 (hx.slick.fst.isCd (301+2))
    (hx.x_bound.xMono (loses_tw (by norm_num))) j).str
  have he := (hs.lrestrict (u := Icc (-1) 1)).lintegral_sq
  simp only [Real.norm_eq_abs, sq_abs] at he
  have hb : Ev ((∫ t in Icc (-1:ℝ) 1, f t ^ 2) ≤ r ^ (2.2 : ℝ)) := by tempo [he]
  exact filter_all _ => ⟨f, ¡hf, ¡hb, ¡hd⟩

end Trial

namespace Ready

variable (h : Ready p α g ref B a) (hx : Trial ref α (tw r 303) x)
include h hx

lemma critical_add : Ev (Critical ((a+x).1 - g) (b ^ (0.001 : ℝ))) := by
  have le : Ev (8 * (b^(0.002:ℝ)+b^(0.002:ℝ)) ≤ b^(0.001:ℝ)) := by ugrow [b_small,b_pos]
  filter_upwards [h.critical, hx.critical h.metric, le] with _ ha hx le
  rw [Prod.fst_add, add_sub_right_comm]
  exact (ha.add hx).mono le

variable (hl : Ev (Loops p x))
include hl

lemma rough : Exit.Rough p ref (a+x).1 :=
  h.safe.rough (hx.exit h.metric) (hl.mono fun h => h.fst.echo)

lemma ma [Damping.EscapeAPI] : Ev (Damping.Ma Exit.rate (a+x).1) := by
  obtain ⟨_, _, _, hcert, _⟩ := h.rough hx hl
  have hb := (h.signature_trial hx.two).base
  have hc := (h.slick.add hx.slick).fst.isCd 2
  exact filter_all _ => Damping.EscapeAPI.ma_of_escape ¡hcert.escape ¡hb ¡h.point.hp
    ((¡h.loops).add ¡hl).fst.echo (fun _ => (¡hc).contDiffAt)

lemma returns [Damping.EscapeAPI] [Gravity.API] [UpgradeAPI] [Cap.DZAPI] [Witness.API]
    (hz : Ev (res B (a+x) = 0)) (hr : Ev (Reachable p α B (a+x) (200 + baseLevel))) :
    Ev (Returns p α S b g B (a+x)) :=
  h.point.returns (h.slick.add hx.slick)
    (filter_all _ => (¡h.loops).add ¡hl)
    (filter_all _ => (¡h.cap).add ¡hx.cap)
    (h.ma hx hl) (h.critical_add hx) hz hr

end Ready

end

/-! ## Soft costs and multipliers -/

section

variable [Zoom] [Depth] [Early] {w : Hy (ℝ → ℝ)}

lemma Heavy.loses {B : Budget} {j : ℝ} (hw : Heavy w) (hj : j ≤ 10) :
    Loses B (Spaces.tw r j) w := by
  obtain ⟨J, m, i, N, hJ, hm, hN, hw⟩ := hw
  exact .of_weaker (by
    filter_upwards [hw,r_pos,hN] with _ hw hr hN
    rw [hw]; exact .to_tw hr.le hN hm (hj.trans hJ))

lemma Heavy.crest [Slow] (hw : Heavy w) : ∃ n, Crest w n := by
  obtain ⟨J, m, i, N, _, hm, hN, hw⟩ := hw
  refine ⟨⌈J+i+m⌉₊, fun k hk => ?_⟩
  have he : Ev (w k = Spaces.wt r N J m i k) := hw.mono fun e => congrFun e k
  exact (by ugrow [he] : w k ≲[subp] Spaces.wt r N J m i k).trans
    (crest_wt hN hm (Nat.le_ceil _) k hk)

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t : ℝ} {w v : Hy (ℝ → ℝ)} {u : Hy (V 4 → E)} {B : Budget} {a d : Hy ℝ}

lemma h_trade (h : u ≲g[B, H s w] a)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^t * v k ≲[B] d * (k^s * w k)) :
    u ≲g[B, H t v] d*a := by
  exact h_two (a := d) (b := d) h h (by ugrow []) (by ugrow [])
    (fun k hk => by ugrow [hw k hk])

lemma h_switch (h : u ≲g[B, H s w] a)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^t * v k ≲[B] k^s * w k) :
    u ≲g[B, H t v] a := by
  simpa only [one_mul] using h_trade (t := t) (v := v) h
    (d := 1) (fun k hk => by simpa only [one_mul] using hw k hk)

end

section

variable [Zoom]

local notation "Fld(" E ")" => Hy (V 4 → E)

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- For the cap estimates: slickness and a cost estimate in a weighted H gauge. -/
structure Costs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : ℝ) (w : Hy (ℝ → ℝ)) (u : Fld(E)) (a : Hy ℝ) : Prop where
  slick : Slick u
  bound : u ≲g[poly, H s w] a

abbrev Soft (w : Hy (ℝ → ℝ)) (u : Fld(E)) (a : Hy ℝ) := Costs (-1/2) w u a
abbrev Firm (w : Hy (ℝ → ℝ)) (u : Fld(E)) (a : Hy ℝ) := Costs (1/2) w u a
abbrev Loose [Depth] (w : Hy (ℝ → ℝ)) (u : Fld(E)) (a : Hy ℝ) :=
  Costs (-3/2) (w * tau r) u a

variable {s : ℝ} {w : Hy (ℝ → ℝ)}
  {u u' : Fld(E)} {v : Fld(F)} {a c : Hy ℝ}

namespace Costs

protected lemma zero : Costs s w (E := E) 0 a := ⟨.zero, h_ok.zero⟩

protected lemma add (h : Costs s w u a) (h' : Costs s w u' a) :
    Costs s w (u+u') a :=
  ⟨h.slick.add h'.slick, h_ok.add h.bound h'.bound⟩

protected lemma neg (h : Costs s w u a) : Costs s w (-u) a :=
  ⟨h.slick.neg, h_ok.neg h.bound⟩

protected lemma sub (h : Costs s w u a) (h' : Costs s w u' a) :
    Costs s w (u-u') a :=
  ⟨h.slick.sub h'.slick, h_ok.sub h.bound h'.bound⟩

lemma congr (h : Costs s w u a) (he : Ev (u = u')) :
    Costs s w u' a :=
  ⟨h.slick.congr he, h.bound.congr he⟩

lemma trans (h : Costs s w u a) (le : a ≲[poly] c) :
    Costs s w u c :=
  ⟨h.slick, h.bound.trans le⟩

protected lemma sum {ι : Type} [Fintype ι] {u : Hy (ι → V 4 → E)}
    (h : ∀ i : ι, Costs s w (u i) a) :
    Costs s w (∑ i, u i) a := by
  classical
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma clm (h : Costs s w u a) (L : E →L[ℝ] F) :
    Costs s w (fun x => L (u x)) a :=
  ⟨h.slick.clm L, h.bound.hClm L⟩

lemma soft (h : Firm w u a) : Soft w u a :=
  ⟨h.slick, h_switch h.bound (fun _ hk => by ugrow [hk])⟩

lemma loose [Depth] [Early] [Slow] (h : Soft w u a) : Loose w u a :=
  ⟨h.slick, h_switch h.bound (fun _ hk => by
    simp only [Pi.mul_apply, tau]; ugrow [hk,r_pos,r_lt])⟩

lemma of_x {g : Hy Coeff} (hu : Slick u) (h : u ≲g[poly, Spaces.X g w] a) :
    Firm w u a :=
  ⟨hu, h.xH⟩

lemma low [Depth] [Early] [Slow] [Deep] [LayerAPI]
    (hu : Soft w u a) (hv : Soft w v c) (hw : Heavy w)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Loose w (fun x => L (u x) (v x)) (r ^ (-1.5 : ℝ) * a * c) :=
  ⟨hu.slick.bilinear hv.slick L,
    (LayerAPI.product hw hu.slick hv.slick L).low hu.bound hv.bound⟩

lemma high [Depth] [Early] [Slow] [Deep] [LayerAPI]
    (hu : Firm w u a) (hv : Soft w v c) (hw : Heavy w)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Soft w (fun x => L (u x) (v x)) (r ^ (-1.5 : ℝ) * a * c) :=
  ⟨hu.slick.bilinear hv.slick L,
    (LayerAPI.product hw hu.slick hv.slick L).high hu.bound hv.bound⟩

variable [Depth] [Early] [Slow] [CylAPI]

lemma rpd (hu : Firm w u a) (hw : Heavy w) (i : Fin 4) :
    Soft w (rpd i u) a := by
  refine ⟨hu.slick.rpd i, ?_⟩
  rw [show (-1:ℝ)/2 = 1/2 - 1 by norm_num]
  exact poly_kit.h_rpd hw.moderate hu.bound (hu.slick.isCd 1) i

lemma absorb (hw : Heavy w) {ε : Hy ℝ} (he : ε ≺[poly] 1)
    (hu : Slick u)
    (h : ∀ n : Hy ℝ, Soft w u n → Soft w u (|a| + |ε*n|)) :
    Soft w u a := by
  obtain ⟨k, hc⟩ := hw.crest
  have hm : Ev ((H (-1/2) w).mem u) :=
    filter_all _ => (¡(hc.drop_h (show (-1:ℝ)/2 ≤ 2 by norm_num))).mem ¡(hu _)
  let n : Hy ℝ := (H (-1/2) w).norm u
  have hn : Soft w u n := ⟨hu, h_ok.iff.mpr ⟨hm, by unfold n; ugrow []⟩⟩
  have le : n ≲[poly] |a| + |ε*n| := h_ok.norm (h n hn).bound
  exact hn.trans (by ugrow [le, he])

end Costs

/-- A multiplier on the negative half-order space. It suffices to test
scalar inputs. -/
structure Factor (w : Hy (ℝ → ℝ)) (u : Fld(E)) (a : Hy ℝ) : Prop where
  slick : Slick u
  test {f : Fld(ℝ)} {c : Hy ℝ} (hf : Soft w f c) :
    Soft w (fun x => f x • u x) (a*c)

namespace Factor

lemma congr (h : Factor w u a) (he : Ev (u = u')) : Factor w u' a :=
  ⟨h.slick.congr he, fun hf =>
    (h.test hf).congr (he.mono fun e => by rw [e])⟩

lemma trans (h : Factor w u a) (le : a ≲[poly] c) : Factor w u c :=
  ⟨h.slick, fun hf => (h.test hf).trans (by ugrow [le])⟩

protected lemma zero : Factor w (E := E) 0 a :=
  ⟨.zero, fun _ => by simp only [Pi.zero_apply, smul_zero]; exact Costs.zero⟩

protected lemma add (h : Factor w u a) (h' : Factor w u' a) : Factor w (u+u') a :=
  ⟨h.slick.add h'.slick, fun hf => by
    simp only [Pi.add_apply, smul_add]; exact (h.test hf).add (h'.test hf)⟩

protected lemma neg (h : Factor w u a) : Factor w (-u) a :=
  ⟨h.slick.neg, fun hf => by simp only [Pi.neg_apply, smul_neg]; exact (h.test hf).neg⟩

protected lemma sub (h : Factor w u a) (h' : Factor w u' a) : Factor w (u-u') a := by
  simp only [sub_eq_add_neg]; exact h.add h'.neg

protected lemma sum {ι : Type} [Fintype ι] {u : Hy (ι → V 4 → E)}
    (h : ∀ i : ι, Factor w (u i) a) :
    Factor w (∑ i, u i) a := by
  classical
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma clm (h : Factor w u a) (L : E →L[ℝ] F) :
    Factor w (fun x => L (u x)) a :=
  ⟨h.slick.clm L, fun hf => by simpa only [map_smul] using (h.test hf).clm L⟩

lemma act (hu : Factor w u a) (hv : Soft w v c) (L : E →L[ℝ] F →L[ℝ] G) :
    Soft w (fun x => L (u x) (v x)) (a*c) := by
  let d := Module.finBasis ℝ F
  have h : Soft w (∑ i, fun x => L (u x) ((d.coord i) (v x) • d i)) (a*c) := by
    apply Costs.sum; intro i
    have hf : Soft w (fun x => d.coord i (v x)) c := hv.clm (d.coord i).toContinuousLinearMap
    simpa only [map_smul, ContinuousLinearMap.flip_apply]
      using (hu.test hf).clm (L.flip (d i))
  exact h.congr (.of_forall (by
    intro; funext x
    rw [Finset.sum_apply, ← map_sum]
    exact congrArg _ (d.sum_repr _)))

lemma bilinear (hu : Factor w u a) (hv : Factor w v c) (L : E →L[ℝ] F →L[ℝ] G) :
    Factor w (fun x => L (u x) (v x)) (a*c) :=
  ⟨hu.slick.bilinear hv.slick L, fun hf => by
    simpa only [map_smul, mul_assoc] using hu.act (hv.test hf) L⟩

variable [Depth] [Early] [Slow]

lemma of_mac [CylAPI] (hu : Mac u) (hw : Heavy w) : Factor w u 1 := by
  let L : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hs : Slick u := hu.fine
  refine ⟨hs, fun hf => ⟨hs.bilinear hf.slick L, ?_⟩⟩
  simp only [one_mul]
  exact poly_kit.h_mul hw.moderate hf.bound (hu.clm L)

variable [Deep] [LayerAPI]

lemma of_layer (hu : Layer u a) (hs : Slick u) (hw : Heavy w) : Factor w u a :=
  let L : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  ⟨hs, fun hf => ⟨hs.bilinear hf.slick L,
    (LayerAPI.product hw hs hf.slick L).layer hu hf.bound⟩⟩

lemma of_thin (hu : ThinJet u (a*r)) (hs : Slick u) (hw : Heavy w) :
    Factor w u (r ^ (0.5 : ℝ) * a) :=
  let L : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  ⟨hs, fun hf => ⟨hs.bilinear hf.slick L,
    (LayerAPI.product hw hs hf.slick L).thin hu hf.bound⟩⟩

lemma of_firm (hu : Firm w u a) (hw : Heavy w) :
    Factor w u (r ^ (-1.5 : ℝ) * a) :=
  ⟨hu.slick, fun hf => hu.high hf hw (ContinuousLinearMap.lsmul ℝ ℝ).flip⟩

end Factor

end

/-! ## Two-scale keys -/

/-- Two regularity indices and second scale. The indices are ordinary
natural numbers, not hyperintegers. We use these both to state
the estimates and to pass to internal (finite regularity) results,
for specified finite orders. -/
structure Key where
  J : ℕ
  m : ℕ
  N : Hy ℝ
  hj : 1000 ≤ J
  hm : 30 ≤ m
  hN : Ev (1 ≤ N)

namespace Key

variable (q : Key)

def top : ℕ := q.J + q.m

lemma top_eq : q.J + q.m = q.top := rfl

lemma big : 1000 ≤ q.top := q.hj.trans (Nat.le_add_right ..)

lemma big_j : (1000:ℝ) ≤ q.J := by exact_mod_cast q.hj

/-- Increase the first index. -/
def up (n : ℕ) : Key where
  J := q.J + n
  m := q.m
  N := q.N
  hj := q.hj.trans (Nat.le_add_right ..)
  hm := q.hm
  hN := q.hN

/-- A key high enough that the low index (even shifted by -100)
beats a specified order. -/
def high (n : ℕ) : Key where
  J := n + 1000
  m := 30
  N := 1
  hj := Nat.le_add_left ..
  hm := le_rfl
  hN := .of_forall le_rfl

variable [Zoom] [Depth]

abbrev w (i : ℝ) : Hy (ℝ → ℝ) := wt r q.N q.J q.m i

variable {i j : ℝ} {n : ℕ} {B : Budget}

lemma heavy (hi : -500 ≤ i) : Heavy (q.w i) :=
  Heavy.wt q.hN (by linarith only [hi,q.big_j]) (Nat.cast_nonneg _)

lemma heavy₀ : Heavy (q.w 0) := q.heavy (by norm_num)

variable [Early]

lemma mod (i : ℝ) : Moderate (q.w i) := moderate_wt q.hN ..

lemma low (h : i ≤ q.J + j) : Loses B (tw r i) (q.w j) :=
  loses_low q.hN (Nat.cast_nonneg _) h

lemma low' (hi : i ≤ 400) (hj : -500 ≤ j) : Loses B (tw r i) (q.w j) :=
  q.low (by linarith only [hi,hj,q.big_j])

lemma high_low (hj : -500 ≤ j) : Loses B (tw r n) ((high n).w j) :=
  (high n).low (by simp only [high]; push_cast; linarith only [hj])

lemma total (h : q.top + i ≤ j) : Loses B (q.w i) (tw r j) :=
  loses_high q.hN (Nat.cast_nonneg _) (by
    rw [add_right_comm, ← Nat.cast_add]; exact h)

lemma higher (i : ℝ) (B : Budget) : ∃ n : ℕ, Loses B (q.w i) (tw r n) :=
  ⟨_, q.total (Nat.le_ceil _)⟩

lemma shift (h : i ≤ j) : Loses B (q.w i) (q.w j) :=
  loses_shift h

lemma twist (k : Hy ℝ) (hk : Ev (1 ≤ k)) (i j : ℝ) :
    Ev (q.w i k = q.w j k * tw r (i-j) k) := by
  filter_upwards [r_pos,hk] with _ hr hk
  unfold w wt tw
  have hp : 0 < tau r k := by unfold tau; positivity
  rw [mul_right_comm _ _ (_ ^ (i-j)), ← Real.rpow_add hp]
  rw [add_right_comm _ j, add_assoc, sub_add_cancel]

lemma loose (h : i ≤ j+1) : Loses B (q.w i) (q.w j * tau r) := by
  intro k hk
  refine (q.shift h k hk).trans ?_
  have e := q.twist k hk (j+1) j
  simp only [add_sub_cancel_left, tw, Real.rpow_one] at e
  simp only [Pi.mul_apply]
  ugrow [e]

lemma dual (h : i < j) : DualWeight B (q.w i)⁻¹ (q.w j) := by
  refine ⟨j-i, sub_pos.mpr h, fun k hk => ?_⟩
  simp only [Pi.inv_apply]
  ugrow [q.twist k hk j i, (q.mod i).pos hk]

lemma up_left {n : ℕ} (h : n + i ≤ j) :
    Loses B ((q.up n).w i) (q.w j) := by
  intro k hk
  simp only [up, w, wt, Nat.cast_add, add_assoc]
  exact q.shift h k hk

lemma up_right {n : ℕ} (h : i ≤ n + j) :
    Loses B (q.w i) ((q.up n).w j) := by
  intro k hk
  simp only [up, w, wt, Nat.cast_add, add_assoc]
  exact q.shift h k hk

lemma crest [Slow] (h : q.top + i ≤ (n : ℝ)) : Crest (q.w i) n :=
  crest_wt q.hN (Nat.cast_nonneg _) (by rw [add_right_comm, ← Nat.cast_add]; exact h)

lemma climbs (hi : -500 ≤ i) (h : (n : ℝ) ≤ q.top + i) :
    ∃ A : Hy ℝ, Climb (q.w i) n A :=
  ⟨_, climb_wt q.hN (Nat.cast_nonneg _) (by linarith only [hi,q.big_j])
    (by rw [add_right_comm, ← Nat.cast_add]; exact h)⟩

end Key

/-! ## Collar geometry -/

def backInv (g : Tensor) : Coeff :=
  puncture (fun z => (met g z)⁻¹)

lemma StationPoint.inv_mac [Zoom] [Early] {p : Hy ℕ} {α : Hy ℝ} {g : Hy Tensor}
    {B : Hy BlockField} (h : StationPoint p α g B) :
    Mac (backInv g) :=
  fun n => (h.bounds n (cd_valid (n := n)) (fun x => backInv x.1)
    (fun _ _ _ _ d _ hx _ _ _ _ t => t.fst.post (fun z => (EAlg.mat z)⁻¹)
      (fun z hz => (contDiffAt_matrix_inv (d.stable hx z hz)).comp z
        EAlg.mat.contDiff.contDiffAt))).mono mac_subp

section

variable [Zoom] [Depth]

lemma ThinJet.sup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (V 4 → E)} {σ : Hy ℝ} (h : ThinJet u σ) (hu : Slick u)
    (z : Hy (V 4)) : ‖u z‖ ≲[poly] σ := by
  by_cases hz : Ev (z = 0)
  · have he : Ev (‖u z‖ = 0) := by
      filter_upwards [hz, hu.at_zero] with _ hz hu
      rw [hz, hu, norm_zero]
    ugrow [he]
  refine sup_via_spotBand (fun j y hy => ?_) (ev_not.mpr hz)
  simpa only [density, jnorm_zero, smul_zero, add_zero] using
    h 0 j y (hy.mono fun hy => interior_subset (spot_subset hy))

variable {p : Hy ℕ} {α σ : Hy ℝ} {g ref e : Hy Tensor}
  {B : Hy BlockField} {a : Hy Pack}

lemma Collar.trans (h : Collar α g a σ) {d : Hy ℝ} (le : σ ≲[poly] d) :
    Collar α g a d :=
  let ⟨_, he, hx, ht, hl⟩ := h.ext
  ⟨h.stress.trans le, _, he, hx, ht.trans (by ugrow [le]), fun i => (hl i).trans le⟩

/-- Choose an extension from the cap as in the collar hypothesis.
`e` here is the metric difference from `g`. -/
structure Shawl (p : Hy ℕ) (α : Hy ℝ) (g ref : Hy Tensor)
    (B : Hy BlockField) (a : Hy Pack) (σ : Hy ℝ) (e : Hy Tensor) : Prop
    extends Profiled p α g ref B a where
  small : σ ≲[poly] 1
  stress : Layer (a.2.1 - grav g) σ
  cloth : Slick e
  extend : Ev (∀ y, y ≠ 0 → α ≤ lat y → a.1 =ᶠ[𝓝 y] g + e)
  thin : ThinJet e (σ*r)
  layer (i : Fin 4) : Layer (rpd i e) σ

lemma Profiled.shawl' (h : Profiled p α g ref B a)
    (hc : Collar α g a σ) (hs : σ ≲[poly] 1) :
    ∃ e : Hy Tensor, Shawl p α g ref B a σ e :=
  let ⟨_, he, hx, ht, hl⟩ := hc.ext
  ⟨_, h, hs, hc.stress, he, hx, ht, hl⟩

lemma Profiled.shawl (h : Profiled p α g ref B a) :
    ∃ e : Hy Tensor, Shawl p α g ref B a 1 e :=
  h.shawl' h.collar (by ugrow [])

variable [Early] [Slow]

private lemma weak_shell : r ^ (0.49 : ℝ) ≲[subp] b ^ (0.39 : ℝ) := by
  ugrow [r_tick,b_lt]

private lemma weak_collar : √r ≲[poly] 1 := by ugrow [r_pos,r_lt]

namespace WeakProfile

variable (h : WeakProfile p α g B a)
include h

lemma profiled : Profiled p α g g B a :=
  ⟨h.point, .refl g, h.slick, h.cap, h.shield.mono weak_shell, h.collar.trans weak_collar⟩

lemma backdrop : Backdrop g a.1 (r ^ (0.49 : ℝ)) :=
  ⟨h.profiled.metric, h.slick.fst, h.shield, weak_shell⟩

lemma shawl : ∃ e : Hy Tensor, Shawl p α g g B a (√r) e :=
  h.profiled.shawl' h.collar weak_collar

end WeakProfile

variable [Deep]

namespace Shawl

variable (h : Shawl p α g ref B a σ e)
include h

lemma cloth_hugs : Hugs g (g+e) := by
  intro z
  simp only [Pi.add_apply, add_sub_cancel_left]
  tempo [h.thin.sup h.cloth z,h.small]

lemma stable : Ev (Stable (g+e)) :=
  (h.point.signature h.cloth_hugs).stable

variable {w : Hy (ℝ → ℝ)}

lemma stable_trial [CylAPI] {x : Hy Pack} (hw : Heavy w)
    (hx : Trial ref α w x) :
    Ev (Stable (g+e+x.1)) :=
  (h.point.signature (h.cloth_hugs.trans
    (hugs_of_x h.metric _ (hx.x_bound.xMono (hw.loses (by norm_num)))))).stable

variable [LayerAPI] (hw : Heavy w)
include hw

lemma cloth_factor : Factor w e σ :=
  (Factor.of_thin h.thin h.cloth hw).trans (by ugrow [r_pos,r_lt])

lemma change {x : Hy Pack} (hx : Trial ref α w x) :
    Factor w (e+x.1) (r ^ (0.29 : ℝ)) :=
  ((Factor.of_thin h.thin h.cloth hw).trans (by ugrow [h.small,r_pos,r_lt])).add
    ((Factor.of_firm (Costs.of_x hx.slick.fst hx.x_bound) hw).trans (by ugrow [r_pos]))

lemma stress_factor : Factor w (a.2.1 - grav g) σ :=
  Factor.of_layer h.stress (h.slick.snd.fst.sub (fun n => (h.point.grav_bound n).mem)) hw

lemma stress_cost [CylAPI] : Factor w a.2.1 1 :=
  (((h.stress_factor hw).trans h.small).add
    (Factor.of_mac (fun n => (h.point.grav_bound n).mono mac_subp) hw)).congr
    (.of_forall (sub_add_cancel ..))

end Shawl

end

/-!
# Second variations

Cap part: the Christoffel symbols on the cap and their variation.
The `Layer` hypothesis is only needed down to order -1/2.
We combine its multiplier estimate with the more costly product
estimate on two trial factors. Lower indices first; then raise
using absorption against the station background.

Then the full Hessian estimates and the special weak comparison.
-/

/-! ## Algebra on fields -/

namespace Stitch

open SmoothBranching.EAlg SmoothBranching.Render.Gravity

local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "U" => Mat 4 10
abbrev Yarn := V 4 → U

/-- The scaled Christoffel symbols as fields, and analogously their variation. -/
def Γ (g : Tensor) : Yarn := puncture fun x => chr (rj1 g x)

def Γ' (g h : Tensor) : Yarn :=
  puncture fun x => fderiv ℝ chr (rj1 g x) (rj1 h x)

/-- Lower the index. -/
def sink (g : Tensor) (P : Yarn) : Yarn :=
  fun x => mat (g x) * P x

def rise (g : Tensor) (P : Yarn) : Yarn :=
  fun x => backInv g x * P x

def hit (P : Yarn) (s : Tensor) : VField :=
  fun x => P x *ᵥ s x

/-- Principal first-order expression. -/
def mainTerm (g : Tensor) : Yarn :=
  fun x => chrLow (rj1 g x).2

section

variable {g h : Tensor} {P : Yarn}

lemma rise_sink (hg : Stable g) (hz : P 0 = 0) : rise g (sink g P) = P := by
  funext x
  unfold rise sink backInv
  by_cases hx : x = 0
  · rw [hx, hz, Matrix.mul_zero, Matrix.mul_zero]
  rw [puncture_eq _ hx]
  exact Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hg.det_ne hx))

lemma main_zero (g : Tensor) : mainTerm g 0 = 0 := by
  simp only [mainTerm, rj1_eq, rpd_at_zero]
  exact map_zero _

lemma sink_gamma (hg : Stable g) : sink g (Γ g) = mainTerm g := by
  funext x
  unfold sink Γ
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero, Matrix.mul_zero, main_zero]
  rw [puncture_eq _ hx]
  exact lower_chr (g := rj1 g x) (hg.det_ne hx)

lemma sink_gamma' (hg : Stable g) (u : Tensor) :
    sink g (Γ' g u) = mainTerm u - sink u (Γ g) := by
  funext x
  rw [Pi.sub_apply]
  unfold sink Γ' Γ
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero, puncture_at_zero, Matrix.mul_zero, Matrix.mul_zero,
      sub_zero, main_zero]
  rw [puncture_eq _ hx, puncture_eq _ hx]
  exact lower_chr_lin (g := rj1 g x) (hg.det_ne hx) (rj1 u x)

lemma main_sub (hg : IsCd 1 g) (hh : IsCd 1 h) : mainTerm (g-h) = mainTerm g - mainTerm h := by
  funext x
  simp only [Pi.sub_apply, mainTerm, rj1_linear.sub hg hh, Prod.snd_sub, map_sub]

lemma sink_sub (g : Tensor) (P Q : Yarn) : sink g (P-Q) = sink g P - sink g Q :=
  funext fun _ => Matrix.mul_sub ..

lemma sub_sink (g h : Tensor) (P : Yarn) : sink (g-h) P = sink g P - sink h P := by
  funext x
  simp only [sink, Pi.sub_apply, map_sub, Matrix.sub_mul]

lemma sink_split (g : Tensor) (P Q : Yarn) : sink g P = sink g (P-Q) + sink g Q := by
  rw [sink_sub, sub_add_cancel]

lemma sub_hit (P Q : Yarn) (s : Tensor) : hit (P-Q) s = hit P s - hit Q s :=
  funext fun _ => Matrix.sub_mulVec ..

lemma hit_sub (P : Yarn) (s t : Tensor) : hit P (s-t) = hit P s - hit P t :=
  funext fun _ => Matrix.mulVec_sub ..

lemma gamma_diff (hg : IsCd 1 g) (hh : IsCd 1 h) (sg : Stable g) (sh : Stable h) :
    sink g (Γ g - Γ h) = mainTerm (g-h) - sink (g-h) (Γ h) := by
  rw [sink_sub, sink_gamma sg, main_sub hg hh, sub_sink, sink_gamma sh,
    sub_sub_sub_cancel_right]

lemma gamma'_diff (sg : Stable g) (sh : Stable h) (u : Tensor) :
    sink g (Γ' g u - Γ' h u) = -(sink u (Γ g - Γ h)) - sink (g-h) (Γ' h u) := by
  rw [sink_sub, sink_gamma' sg, sink_sub, sub_sink, sink_gamma' sh]
  abel

lemma gamma_rem (hg : IsCd 1 g) (hh : IsCd 1 h) (sg : Stable g) (sh : Stable h) :
    sink g (Γ g - Γ h - Γ' h (g-h)) = -(sink (g-h) (Γ' h (g-h))) := by
  rw [sink_sub, gamma_diff hg hh sg sh, sub_sink g h (Γ' h _), sink_gamma' sh,
    neg_sub]

end

/-! ## Cap replacement -/

def Overlap (α : ℝ) (g h : Tensor) : Prop :=
  ∀ y, y ≠ 0 → α ≤ lat y → g =ᶠ[𝓝 y] h

namespace Overlap

variable {α : ℝ} {g h s : Tensor}

lemma refl (α : ℝ) (g : Tensor) : Overlap α g g := fun _ _ _ => .refl _ _

lemma add_right (he : Overlap α g h) (u : Tensor) : Overlap α (g+u) (h+u) :=
  fun y hy hl => (he y hy hl).add (.refl _ _)

private lemma chr_zero : chr (0 : WJ.Jet1 G) = 0 := by
  change chr (0,0) = 0
  simpa only [zero_smul] using chr_smul 0 0 0

lemma div_eq (he : Overlap α g h) (hs : Cap α s) :
    divert g s = divert 0 s + hit (Γ h) s := by
  funext x
  simp only [Pi.add_apply, divert, hit, Γ]
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero, puncture_at_zero, puncture_at_zero, Matrix.zero_mulVec, add_zero]
  rw [puncture_eq _ hx, puncture_eq _ hx, puncture_eq _ hx, dJet_eq, dJet_eq,
    rj1_linear.zero, Pi.zero_apply, chr_zero, Matrix.zero_mulVec, zero_add, rj1_fst]
  by_cases hl : α ≤ lat x
  · rw [rj1_congr (he x hx hl), add_comm]
  rw [hs x ⟨hx, lt_of_not_ge hl⟩, Matrix.mulVec_zero, Matrix.mulVec_zero, add_comm]

lemma var_eq (he : Overlap α g h) (hs : Cap α s) (u : Tensor) :
    divertLin g u s = hit (Γ' h u) s := by
  funext x
  simp only [divertLin, hit, Γ']
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero, puncture_at_zero, Matrix.zero_mulVec]
  rw [puncture_eq _ hx, puncture_eq _ hx]
  by_cases hl : α ≤ lat x
  · rw [rj1_congr (he x hx hl)]
  rw [hs x ⟨hx, lt_of_not_ge hl⟩, Matrix.mulVec_zero, Matrix.mulVec_zero]

end Overlap

section

variable {α : ℝ} {B : BlockField} {x y v : Pack} {g h : Tensor}
  (ex : Overlap α x.1 g) (ey : Overlap α y.1 h)
  (cx : Cap α x.2.1) (cy : Cap α y.2.1)
lemma res_second : (res B x).2 = divert x.1 x.2.1 := rfl

include ex ey cx cy

lemma second_diff (cv : Cap α v.2.1) :
    (lin B x v - lin B y v).2 =
      hit (Γ g - Γ h) v.2.1 +
      hit (Γ' g v.1 - Γ' h v.1) x.2.1 +
      hit (Γ' h v.1) (x.2.1-y.2.1) := by
  rw [Prod.snd_sub, lin_second, lin_second, ex.div_eq cv, ey.div_eq cv,
    ex.var_eq cx, ey.var_eq cy, sub_hit, sub_hit, hit_sub]
  abel

lemma second_rem (sx : IsCd 1 x.2.1) (sy : IsCd 1 y.2.1) :
    (res B x - res B y - lin B y (x-y)).2 =
      hit (Γ g - Γ h) (x.2.1-y.2.1) +
      hit (Γ g - Γ h - Γ' h (x.1-y.1)) y.2.1 := by
  rw [Prod.snd_sub, Prod.snd_sub, res_second, res_second, lin_second,
    Prod.snd_sub, Prod.fst_sub, Prod.fst_sub, (divert_linear y.1).sub sx sy,
    ex.div_eq cx, ey.div_eq cx, ey.var_eq cy, hit_sub,
    sub_hit (Γ g) (Γ h) x.2.1, sub_hit (_ - _)]
  abel

end

/-! ## Regularity -/

section

variable {ι : Type} {l : Filter ι} {n : ℕ}
  {g h : Tensor} {g' h' : ι → Tensor}

lemma continuous_gamma (hg : GTends (cd (n+1)) g' l g) (sg : Stable g) :
    GTends (cd n) (fun i => Γ (g' i)) l (Γ g) :=
  hg.jet1.post _ (fun _ hz => chr_cd contDiffAt_id
    (sg.project hz Prod.fst continuous_fst (fun _ => rfl)))

lemma continuous_gamma' (hg : GTends (cd (n+1)) g' l g) (sg : Stable g)
    (hh : GTends (cd (n+1)) h' l h) :
    GTends (cd n) (fun i => Γ' (g' i) (h' i)) l (Γ' g h) :=
  (hg.jet1.pair hh.jet1).post (fun z => fderiv ℝ chr z.1 z.2) fun _ hz =>
    (chr_fderiv_cd contDiffAt_fst
      (sg.project hz (fun z => z.1.1) continuous_fst.fst (fun _ => rfl))).clm_apply
      contDiffAt_snd

end

section

variable {g h : Hy Tensor}

lemma gamma_slick (hg : Slick g) (sg : Ev (Stable g)) :
    Slick (Γ g) :=
  fun n => filter_all _ => (continuous_gamma (cd_const ¡(hg (n+1))) ¡sg).mem

lemma gamma'_slick (hg : Slick g) (sg : Ev (Stable g)) (hh : Slick h) :
    Slick (Γ' g h) :=
  fun n => filter_all _ =>
    (continuous_gamma' (cd_const ¡(hg (n+1))) ¡sg (cd_const ¡(hh (n+1)))).mem

lemma gamma_mac [Zoom] [Early] {p : Hy ℕ} {α : Hy ℝ} {B : Hy BlockField}
    (hg : StationPoint p α g B) :
    Mac (Γ g) :=
  fun n => (hg.bounds (n+1) cd_valid (fun x => Γ x.1)
    (fun _ _ _ _ d _ hx _ _ _ _ t => continuous_gamma t.fst (d.stable hx))).mono mac_subp

end

/-! ## Elementary estimates -/

private def asBilinear {E F G' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G') : E →L[ℝ] F →L[ℝ] G' :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

private def multB : M →L[ℝ] U →L[ℝ] U :=
  asBilinear <| LinearMap.mk₂ _ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
    (fun _ _ _ => Matrix.mul_smul ..)

private def lowerB : G →L[ℝ] U →L[ℝ] U :=
  multB.comp mat

private def vectorB : U →L[ℝ] G →L[ℝ] V 4 :=
  asBilinear (Matrix.mulVecBilin ..)

private def chief (i : Fin 4) : G →L[ℝ] U :=
  chrLow.comp (ContinuousLinearMap.single ℝ (fun _ => G) i)

private lemma main_sum (g : Tensor) :
    mainTerm g = ∑ i, fun x => chief i (rpd i g x) := by
  funext x
  simp only [mainTerm, Finset.sum_apply, chief, ContinuousLinearMap.comp_apply]
  rw [← map_sum, rj1_eq]
  congr 1
  exact (Finset.univ_sum_single (fun i => rpd i g x)).symm

section

variable [Zoom] {w : Hy (ℝ → ℝ)} {a c : Hy ℝ} {g : Hy Tensor} {P : Hy Yarn}

lemma sink_factor (hg : Factor w g a) (hP : Factor w P c) :
    Factor w (sink g P) (a*c) :=
  hg.bilinear hP lowerB

lemma sink_left (hg : Factor w g a) (hP : Soft w P c) :
    Soft w (sink g P) (a*c) :=
  hg.act hP lowerB

lemma sink_right (hg : Soft w g a) (hP : Factor w P c) :
    Soft w (sink g P) (c*a) :=
  hP.act hg lowerB.flip

lemma hit_left (hP : Factor w P c) (hg : Soft w g a) :
    Soft w (hit P g) (c*a) :=
  hP.act hg vectorB

lemma hit_right (hP : Soft w P c) (hg : Factor w g a) :
    Soft w (hit P g) (a*c) :=
  hg.act hP vectorB.flip

lemma rise_cost (hg : Factor w (backInv g) 1) (hP : Soft w P c) :
    Soft w (rise g P) c := by
  exact (hg.act hP multB).trans (by ugrow [])

lemma main_factor (h : ∀ i : Fin 4, Factor w (rpd i g) a) :
    Factor w (mainTerm g) a := by
  simp only [main_sum]
  exact .sum fun i => (h i).clm _

variable [Depth] [Early] [Slow] (hw : Heavy w)
include hw

lemma main_soft [CylAPI] (hg : Firm w g a) : Soft w (mainTerm g) a := by
  simp only [main_sum]
  apply Costs.sum
  exact fun i => (hg.rpd hw i).clm _

variable [Deep] [LayerAPI]

lemma sink_high (hg : Firm w g a) (hP : Soft w P c) :
    Soft w (sink g P) (r ^ (-1.5 : ℝ) * a * c) :=
  hg.high hP hw lowerB

lemma hit_low (hP : Soft w P c) (hg : Soft w g a) :
    Loose w (hit P g) (r ^ (-1.5 : ℝ) * c * a) :=
  hP.low hg hw vectorB

end

/-! ## Raising indices -/

section

variable [Zoom]

/-- Lowering with `g` controls cost in Soft. -/
structure Raises (w : Hy (ℝ → ℝ)) (g : Hy Tensor) : Prop where
  slick : Slick g
  stable : Ev (Stable g)
  recover {P : Hy Yarn} {a : Hy ℝ} (hP : Slick P)
    (hc : Soft w (sink g P) a) : Soft w P a

variable {w : Hy (ℝ → ℝ)} {a : Hy ℝ} {g h : Hy Tensor}

namespace Raises

lemma one (hg : Raises w g) : Ev (IsCd 1 g) := hg.slick.isCd 1

lemma gamma (hg : Raises w g) : Slick (Γ g) := gamma_slick hg.slick hg.stable

lemma gamma' (hg : Raises w g) (hh : Slick h) : Slick (Γ' g h) :=
  gamma'_slick hg.slick hg.stable hh

lemma recover_factor (hg : Raises w g) {P : Hy Yarn} (hP : Slick P)
    (hc : Factor w (sink g P) a) :
    Factor w P a := by
  refine ⟨hP, fun hf => hg.recover
    (hf.slick.bilinear hP (ContinuousLinearMap.lsmul ℝ ℝ)) ?_⟩
  exact (hc.test hf).congr (.of_forall (funext fun _ => (Matrix.mul_smul ..).symm))

lemma of_inv (hg : Factor w (backInv g) 1) (hs : Slick g) (ht : Ev (Stable g)) :
    Raises w g :=
  ⟨hs, ht, fun hP hc => (rise_cost hg hc).congr
    (filter_all _ => rise_sink ¡ht ¡hP.at_zero)⟩

lemma change [Depth] [Early] [Slow] [CylAPI] (hg : Raises w g) (hw : Heavy w)
    (hclose : Factor w (h-g) a) (ha : a ≺[poly] 1)
    (hs : Slick h) (ht : Ev (Stable h)) :
    Raises w h := by
  refine ⟨hs, ht, fun hP hc =>
    Costs.absorb hw ha hP (fun n hn => hg.recover hP ?_)⟩
  refine Costs.congr ((hc.trans (by ugrow [])).sub ((sink_left hclose hn).trans (by ugrow []))) ?_
  exact .of_forall (by intro; rw [sub_sink, sub_sub_cancel])

end Raises

/-- Soft control also for the product with Γ. -/
structure Slides (w : Hy (ℝ → ℝ)) (g : Hy Tensor) : Prop extends Raises w g where
  right {u : Hy Tensor} {a : Hy ℝ} (hu : Firm w u a) : Soft w (sink u (Γ g)) a

/-- Stronger than `Slides`. -/
structure Holds (w : Hy (ℝ → ℝ)) (g : Hy Tensor) : Prop extends Raises w g where
  factor : Factor w (Γ g) 1

lemma Holds.slides (hg : Holds w g) : Slides w g :=
  ⟨hg.toRaises, fun hu => (sink_right hu.soft hg.factor).trans (by ugrow [])⟩

end

/-! ## Estimates for secants -/

namespace Slides

variable [Zoom] [Depth] [Early] [Slow] [CylAPI]
  {w : Hy (ℝ → ℝ)} (hw : Heavy w)
  {g h u : Hy Tensor} {a c : Hy ℝ}
include hw

lemma variation (hg : Slides w g) (hu : Firm w u a) :
    Soft w (Γ' g u) a :=
  hg.recover (hg.gamma' hu.slick)
    (((main_soft hw hu).sub (hg.right hu)).congr
      (filter_all _ => (sink_gamma' ¡hg.stable _).symm))

lemma difference (hg : Raises w g) (hh : Slides w h) (hd : Firm w (g-h) a) :
    Soft w (Γ g - Γ h) a :=
  hg.recover (hg.gamma.sub hh.gamma)
    (((main_soft hw hd).sub (hh.right hd)).congr
      (filter_all _ => (gamma_diff ¡hg.one ¡hh.one ¡hg.stable ¡hh.stable).symm))

variable [Deep] [LayerAPI]

lemma change (hg : Raises w g) (hh : Slides w h)
    (hd : Firm w (g-h) (r ^ (1.79 : ℝ))) :
    Slides w g := by
  refine ⟨hg, fun hu => ?_⟩
  have hs := sink_high hw hu (difference hw hg hh hd)
  exact ((hs.trans (by ugrow [r_pos,r_lt])).add (hh.right hu)).congr
    (.of_forall (sink_split ..).symm)

lemma secant (hg : Slides w g) (hh : Slides w h)
    (hd : Firm w (g-h) a) (hu : Firm w u c) :
    Soft w (Γ' g u - Γ' h u) (r ^ (-1.5 : ℝ) * a * c) :=
  hg.recover ((hg.gamma' hu.slick).sub (hh.gamma' hu.slick))
    ((((sink_high hw hu (difference hw hg.toRaises hh hd)).neg.trans (by ugrow [])).sub
      (sink_high hw hd (variation hw hh hu))).congr
      (filter_all _ => (gamma'_diff ¡hg.stable ¡hh.stable u).symm))

lemma remainder (hg : Slides w g) (hh : Slides w h) (hd : Firm w (g-h) a) :
    Soft w (Γ g - Γ h - Γ' h (g-h)) (r ^ (-1.5 : ℝ) * a * a) :=
  hg.recover ((hg.gamma.sub hh.gamma).sub (hh.gamma' hd.slick))
    ((sink_high hw hd (variation hw hh hd)).neg.congr
      (filter_all _ => (gamma_rem ¡hg.one ¡hh.one ¡hg.stable ¡hh.stable).symm))

end Slides

namespace Holds

variable [Zoom] {w : Hy (ℝ → ℝ)} {g h : Hy Tensor} {a c : Hy ℝ}

lemma difference (hg : Raises w g) (hh : Holds w h)
    (hd : Factor w (g-h) a) (hm : Factor w (mainTerm (g-h)) a) :
    Factor w (Γ g - Γ h) a :=
  hg.recover_factor (hg.gamma.sub hh.gamma)
    ((hm.sub ((sink_factor hd hh.factor).trans (by ugrow []))).congr
      (filter_all _ => (gamma_diff ¡hg.one ¡hh.one ¡hg.stable ¡hh.stable).symm))

lemma of_difference (hg : Raises w g) (hh : Holds w h)
    (hd : Factor w (Γ g - Γ h) 1) :
    Holds w g :=
  ⟨hg, (hd.add hh.factor).congr (.of_forall (sub_add_cancel ..))⟩

lemma variation_diff [Depth] [Early] [Slow] [CylAPI] (hw : Heavy w)
    (hg : Holds w g) (hh : Holds w h)
    (hd : Factor w (g-h) a) (he : Factor w (Γ g - Γ h) a)
    {u : Hy Tensor} (hu : Firm w u c) :
    Soft w (Γ' g u - Γ' h u) (a*c) :=
  hg.recover ((hg.gamma' hu.slick).sub (hh.gamma' hu.slick))
    (((sink_right hu.soft he).neg.sub (sink_left hd (Slides.variation hw hh.slides hu))).congr
      (filter_all _ => (gamma'_diff ¡hg.stable ¡hh.stable u).symm))

lemma station [Depth] [Early] [Slow] [CylAPI] (hw : Heavy w)
    {p : Hy ℕ} {α : Hy ℝ} {B : Hy BlockField} (h : StationPoint p α g B) :
    Holds w g :=
  ⟨.of_inv (Factor.of_mac h.inv_mac hw) h.g_slick h.stable,
    .of_mac (gamma_mac h) hw⟩

end Holds

end Stitch

open Stitch

/-! ## The cap Hessian -/

section

variable [Zoom]

/-- Input costs for the cap variations. In particular (X) control
is not necessary here. -/
structure CapCost (α : Hy ℝ) (w : Hy (ℝ → ℝ)) (u : Hy Pack) (d : Hy ℝ) : Prop where
  cap : Ev (Cap α u.2.1)
  met : Firm w u.1 d
  stress : Soft w u.2.1 d

variable {α : Hy ℝ} {w : Hy (ℝ → ℝ)} {u : Hy Pack} {d : Hy ℝ} {g : Hy Tensor}

lemma CapCost.of_control (hu : Slick u) (hc : Ev (Cap α u.2.1))
    (h : u ≲g[poly, controlG g w] d) :
    CapCost α w u d :=
  let z := control_iff.mp h
  ⟨hc, Costs.of_x hu.fst z.1, ⟨hu.snd.fst,z.2.1⟩⟩

lemma CapCost.first {u : Hy Tensor} (hu : Firm w u d) :
    CapCost α w (u,0,0) d :=
  ⟨.of_forall Cap.zero, hu, Costs.zero⟩

lemma CapCost.second {s : Hy Tensor} (hs : Soft w s d) (hc : Ev (Cap α s)) :
    CapCost α w (0,s,0) d :=
  ⟨hc, Costs.zero, hs⟩

variable [Depth] {x y : Hy Pack}

lemma Trial.cost (hx : Trial g α w x) : CapCost α w x (r ^ (1.79 : ℝ)) :=
  .of_control hx.slick hx.cap hx.small

lemma Trial.diff_cost (hx : Trial g α w x) (hy : Trial g α w y)
    (hd : x-y ≲g[poly, controlG g w] d) :
    CapCost α w (x-y) d :=
  .of_control (hx.slick.sub hy.slick) (filter_all _ => (¡hx.cap).sub ¡hy.cap) hd

end

section

variable [Zoom] [Depth] {p : Hy ℕ} {α : Hy ℝ} {g ref : Hy Tensor}
  {B : Hy BlockField} {a : Hy Pack} {w : Hy (ℝ → ℝ)}

lemma Profiled.trial_cap (h : Profiled p α g ref B a)
    {x : Hy Pack} (hx : Trial ref α w x) :
    Ev (Cap α (a+x).2.1) :=
  filter_all _ => (¡h.cap).add ¡hx.cap

namespace Shawl

variable {σ : Hy ℝ} {e : Hy Tensor} (h : Shawl p α g ref B a σ e)
include h

lemma overlap : Ev (Overlap α a.1 (g+e)) := h.extend

lemma trial_overlap (x : Hy Pack) : Ev (Overlap α (a+x).1 (g+e+x.1)) :=
  h.overlap.mono fun h => h.add_right _

variable [Early] [Slow] [Deep] [CylAPI] [LayerAPI] (hw : Heavy w)
include hw

lemma trial_raises {x : Hy Pack} (hx : Trial ref α w x) :
    Raises w (g+e+x.1) :=
  (Holds.station hw h.point).toRaises.change hw
    ((h.change hw hx).congr (.of_forall (by intro; rw [add_assoc, add_sub_cancel_left])))
    (by tempo []) ((h.point.g_slick.add h.cloth).add hx.slick.fst) (h.stable_trial hw hx)

lemma raises : Raises w (g+e) := by
  simpa only [Prod.fst_zero, add_zero] using h.trial_raises hw .zero

lemma gamma_diff : Factor w (Γ (g+e) - Γ g) σ := by
  refine Holds.difference (h.raises hw) (Holds.station hw h.point) ?_ ?_ <;>
    simp only [add_sub_cancel_left]
  · exact h.cloth_factor hw
  · exact main_factor (fun i => .of_layer (h.layer i) (h.cloth.rpd i) hw)

lemma holds : Holds w (g+e) :=
  .of_difference (h.raises hw) (Holds.station hw h.point) ((h.gamma_diff hw).trans h.small)

variable {x y u : Hy Pack} {d c : Hy ℝ}

lemma slides (hx : Trial ref α w x) : Slides w (g+e+x.1) :=
  Slides.change hw (h.trial_raises hw hx) (h.holds hw).slides
    (hx.cost.met.congr (.of_forall (add_sub_cancel_left ..).symm))

lemma hit_trial (hx : Trial ref α w x) {P : Hy Yarn} (hP : Soft w P d) :
    Loose w (hit P (a+x).2.1) d := by
  have h₁ := (hit_right hP (h.stress_cost hw)).loose
  have h₂ := hit_low hw hP hx.cost.stress
  exact ((h₁.trans (by ugrow [])).add (h₂.trans (by ugrow [r_pos, r_lt]))).congr
    (.of_forall (funext fun z => (Matrix.mulVec_add (P z) (a.2.1 z) (x.2.1 z)).symm))

lemma cap_secant (hx : Trial ref α w x) (hy : Trial ref α w y)
    (hd : CapCost α w (x-y) d) (hu : CapCost α w u c) :
    Loose w (lin B (a+x) u - lin B (a+y) u).2 (r ^ (-1.5 : ℝ) * d * c) := by
  have fx := h.slides hw hx
  have fy := h.slides hw hy
  have fd : Firm w ((g+e+x.1) - (g+e+y.1)) d := by
    simp only [add_sub_add_left_eq_sub]
    exact hd.met
  have st : Soft w ((a+x).2.1 - (a+y).2.1) d := by
    simp only [Prod.snd_add, Prod.fst_add, add_sub_add_left_eq_sub]
    exact hd.stress
  have h₁ := hit_low hw (Slides.difference hw fx.toRaises fy fd) hu.stress
  have h₂ := h.hit_trial hw hx (Slides.secant hw fx fy fd hu.met)
  have h₃ := hit_low hw (Slides.variation hw fy hu.met) st
  exact ((h₁.add h₂).add (h₃.trans (by ugrow []))).congr
    (filter_all _ => (second_diff ¡(h.trial_overlap x) ¡(h.trial_overlap y)
      ¡(h.trial_cap hx) ¡(h.trial_cap hy) ¡hu.cap).symm)

lemma cap_remainder (hx : Trial ref α w x) (hy : Trial ref α w y)
    (hd : CapCost α w (x-y) d) :
    Loose w (res B (a+x) - res B (a+y) - lin B (a+y) (x-y)).2
      (r ^ (-1.5 : ℝ) * d^2) := by
  have fx := h.slides hw hx
  have fy := h.slides hw hy
  have fd : Firm w ((g+e+x.1) - (g+e+y.1)) d := by
    simp only [add_sub_add_left_eq_sub]; exact hd.met
  have st : Soft w ((a+x).2.1 - (a+y).2.1) d := by
    simp only [Prod.snd_add, Prod.fst_add, add_sub_add_left_eq_sub]; exact hd.stress
  have h₁ := hit_low hw (Slides.difference hw fx.toRaises fy fd) st
  have h₂ := h.hit_trial hw hy (Slides.remainder hw fx fy fd)
  refine ((h₁.add h₂).trans (by ugrow [])).congr ?_
  filter_upwards [h.trial_overlap x, h.trial_overlap y, h.trial_cap hx, h.trial_cap hy,
    (h.slick.add hx.slick).snd.fst.isCd 1, (h.slick.add hy.slick).snd.fst.isCd 1]
    with _ ox oy cx cy sx sy
  simpa only [Prod.fst_add, add_sub_add_left_eq_sub] using
    (second_rem (B := B) ox oy cx cy sx sy).symm

lemma compare (hu : CapCost α w u c) :
    Soft w (lin B a u - lin B (whole B g) u).2 (σ*c) := by
  have hg := Holds.station hw h.point
  have hh := h.holds hw
  have hd := h.gamma_diff hw
  have dv := Holds.variation_diff hw hh hg
    ((h.cloth_factor hw).congr (.of_forall (add_sub_cancel_left ..).symm))
    hd hu.met
  have h₁ := hit_left hd hu.stress
  have h₂ := hit_right dv (h.stress_cost hw)
  have h₃ := hit_right (Slides.variation hw hg.slides hu.met) (h.stress_factor hw)
  simp only [one_mul] at h₂
  exact ((h₁.add h₂).add h₃).congr
    (filter_all _ => (second_diff ¡h.overlap
      (show Overlap α (whole B g).1 g from .refl _ _)
      ¡h.cap (¡h.point.seeded).reg.vac ¡hu.cap).symm)

lemma tail_soft (hu : CapCost α w u c) :
    Soft w ((lin B a u).2 - divert 0 u.2.1) c := by
  have hh := h.holds hw
  have h₁ := hit_left hh.factor hu.stress
  have h₂ := hit_right (Slides.variation hw hh.slides hu.met) (h.stress_cost hw)
  simp only [one_mul] at h₁ h₂
  refine (h₁.add h₂).congr ?_
  filter_upwards [h.overlap, hu.cap, h.cap] with _ e cu ca
  rw [lin_second, e.div_eq cu, e.var_eq ca, add_assoc, add_sub_cancel_left]

end Shawl

namespace Profiled

variable [Early] [Slow] [Deep] [CylAPI] [LayerAPI]
  (h : Profiled p α g ref B a)
  {x y u : Hy Pack} {c d : Hy ℝ}
include h

/-- Soft bound for the lower order (cap) part of the linearized
divergence equation at the approximate base point. -/
lemma tail_soft (hw : Heavy w) (hu : CapCost α w u c) :
    Soft w ((lin B a u).2 - divert 0 u.2.1) c :=
  let ⟨_, he⟩ := h.shawl
  he.tail_soft hw hu

/-- The change in this tail when we perturb it by a trial. -/
lemma tail_change (hw : Heavy w) (hx : Trial ref α w x) (hu : CapCost α w u c) :
    Loose w (lin B (a+x) u - lin B a u).2 (r ^ (0.29 : ℝ) * c) := by
  obtain ⟨_, he⟩ := h.shawl
  have hd : CapCost α w (x-0) (r ^ (1.79 : ℝ)) := by simp only [sub_zero]; exact hx.cost
  have hc := he.cap_secant hw hx Trial.zero hd hu
  simp only [add_zero] at hc
  exact hc.trans (by ugrow [r_pos])

variable [GravityAPI] {q : Key}

/-- Second variation estimate (secant form). -/
lemma secant (hx : Trial ref α (q.w 0) x) (hy : Trial ref α (q.w 0) y)
    (hd : x-y ≲g[poly, controlG ref (q.w 0)] d)
    (su : Slick u) (cu : Ev (Cap α u.2.1))
    (hu : u ≲g[poly, controlG ref (q.w 0)] c) :
    lin B (a+x) u - lin B (a+y) u
      ≲g[poly, forceG ref (q.w (-10))] r ^ (-1.5 : ℝ) * d * c := by
  refine force_iff.mpr ⟨?_,?_⟩
  · simp only [secant_first]
    have ht := GravityAPI.trial h.backdrop q.hN (le_trans (by decide) q.hj) q.m
    exact ht.secant hx.slick.fst hy.slick.fst hx.x_bound hy.x_bound
      (control_iff.mp hd).1 su.fst (control_iff.mp hu).1
  · obtain ⟨_, he⟩ := h.shawl
    have hc := he.cap_secant q.heavy₀ hx hy (hx.diff_cost hy hd)
      (CapCost.of_control su cu hu)
    exact hc.bound.hMono (q.loose (by norm_num))

/-- Quadratic remainder bound. -/
lemma remainder (hx : Trial ref α (q.w 0) x) (hy : Trial ref α (q.w 0) y)
    (hd : x-y ≲g[poly, controlG ref (q.w 0)] d) :
    res B (a+x) - res B (a+y) - lin B (a+y) (x-y)
      ≲g[poly, forceG ref (q.w (-10))] r ^ (-1.5 : ℝ) * d^2 := by
  refine force_iff.mpr ⟨?_,?_⟩
  · have ht := GravityAPI.trial h.backdrop q.hN (le_trans (by decide) q.hj) q.m
    refine (ht.remainder hx.slick.fst hy.slick.fst hx.x_bound hy.x_bound
      (control_iff.mp hd).1).congr ?_
    filter_upwards [h.point.b_slick.isCd 2, (h.slick.add hx.slick).canAdd,
      (h.slick.add hy.slick).canAdd] with _ hb h₁ h₂
    simpa only [Prod.fst_add, add_sub_add_left_eq_sub] using (remainder_first hb h₁ h₂).symm
  · obtain ⟨_, he⟩ := h.shawl
    exact (he.cap_remainder q.heavy₀ hx hy (hx.diff_cost hy hd)).bound.hMono
      (q.loose (by norm_num))

end Profiled

end

/-! ## Weak profiles -/

namespace Key

variable [Zoom] [Depth] [Early] (q : Key) {B : Budget} {g : Hy Tensor} {d : Hy ℝ}

lemma control {u : Hy Pack} (h : ∀ n : ℕ, u ≲g[B, controlG g (tw r n)] d) (i : ℝ) :
    u ≲g[B, controlG g (q.w i)] d :=
  let ⟨n, hn⟩ := q.higher i B
  control_mono (h n) hn

lemma force {f : Hy Force} (h : ∀ n : ℕ, f ≲g[B, forceG g (tw r n)] d) (i : ℝ) :
    f ≲g[B, forceG g (q.w i)] d :=
  let ⟨n, hn⟩ := q.higher i B
  force_mono (h n) hn

end Key

namespace WeakProfile

variable [Zoom] [Depth] [Early] [Slow] [Deep] [CylAPI] [GravityAPI] [LayerAPI]
  {p : Hy ℕ} {α : Hy ℝ} {g : Hy Tensor} {B : Hy BlockField}
  {a : Hy Pack} (h : WeakProfile p α g B a) {u : Hy Pack}
include h

lemma linear_cost (hu : Slick u) (hc : Ev (Cap α u.2.1))
    {c : Hy ℝ} (hb : ∀ n : ℕ, u ≲g[poly, controlG g (tw r n)] c) (n : ℕ) :
    lin B a u - lin B (whole B g) u ≲g[poly, forceG g (tw r n)] r ^ (0.49 : ℝ) * c := by
  refine force_iff.mpr ⟨?_, ?_⟩
  · simp only [secant_first]
    exact (GravityAPI.shell h.backdrop).change n hu.fst
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using (control_iff.mp (hb (n+2))).1)
  · obtain ⟨_, he⟩ := h.shawl
    let q := Key.high n
    have comp := he.compare q.heavy₀ (CapCost.of_control hu hc (q.control hb 0))
    have hw := comp.bound.hMono (Key.high_low (n := n) (by norm_num))
    exact (h_switch hw (fun _ hk => by ugrow [hk])).trans (by ugrow [r_pos,r_lt])

lemma lifts : Lifts p α g g B a := by
  intro z v ht hc hv
  have sv : Slick v := fun n => (hv n).mono fun e => ⟨_,e⟩
  have hu (i : Fin 2) (n : ℕ) : v i ≲g[poly, controlG g (tw r n)] 1 :=
    ((crest_tw (n := n) le_rfl).to_control h.profiled.metric (moderate_tw _)
      (cd_two_iff.mp (.of_ball (hv (n+6))) i)).mono subp_poly
  exact ⟨v, sv, ht, hc, fun n i => hu i n, fun n i =>
    (h.linear_cost (sv.sheet i) (hc.mono (fun e => e i)) (hu i) n).trans
      (by ugrow [r_pos,r_lt])⟩

lemma compare (hu : Slick u) (hc : Ev (Cap α u.2.1))
    (hb : ∀ n : ℕ, u ≲g[far, controlG g (tw r n)] r^2) (n : ℕ) :
    res B (a + u) - res B a - lin B (whole B g) u
      ≲g[poly, forceG g (tw r n)] r ^ (2.48 : ℝ) := by
  have hw (k : ℕ) : u ≲g[poly, controlG g (tw r k)] r ^ (1.99 : ℝ) :=
    let ⟨_, hu, hs⟩ := hb k
    ⟨_, hu, by ugrow [hs,r_pos,r_small]⟩
  let q := Key.high n
  have hd := q.control hw 0
  have hx : Trial g α (q.w 0) u := ⟨hu, hc, hd.trans (by ugrow [r_pos,r_lt])⟩
  have hr := h.profiled.remainder hx Trial.zero
    (hd.congr (.of_forall (sub_zero _).symm))
  simp only [sub_zero, add_zero] at hr
  have h₁ := force_mono hr (Key.high_low (n := n) (by norm_num))
  have h₂ := h.linear_cost hu hc hw n
  exact (force_ok.add (h₁.trans (by ugrow [r_pos])) (h₂.trans (by ugrow [r_pos]))).congr
    (.of_forall (sub_add_sub_cancel ..))

end WeakProfile

theorem recovers_weak [CylAPI] [GravityAPI] [LayerAPI] : WeakAPI where
  base h := ⟨h.profiled, h.lifts⟩
  compare h := h.compare

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Solve.recovers_weak

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve
