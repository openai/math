module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Conormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.DN
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Estimates for critical transport

First, notation for uniform estimates (`Bound`, `Jet`).

We work uniformly over an arbitrary family of solutions on one patch.
A `Scene` provides the basic estimates, including the (lossy) localized
estimate of differences at `fee`.

`Pair` tracks the two solutions and their difference in uniform conormal jets.
It has two grades:
* `regular`: the available bounds (`fee`); also keeps absolute values bounded.
* `sharp`: bounds we'll obtain for critical slots (`price`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genInjectivity false

sb_fix_matrix

noncomputable section

@[expose] public section
open SmoothBranching
open scoped SmoothBranching.RealArith

open SmoothBranching.Far SmoothBranching.Far.Sys SmoothBranching.Middle Set Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

section

/-! ## Calculus of bounds -/

variable {α E F : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A uniform bound in terms of a cost function; implies the cost is nonnegative. -/
def Bound (s : Set α) (u : α → E) (w : α → ℝ) : Prop :=
  ∃ C > 0, ∀ z ∈ s, ‖u z‖ ≤ C * w z

namespace Bound

variable {s : Set α} {u v : α → E} {w r : α → ℝ}

lemma nonneg (h : Bound s u w) {z} (hz : z ∈ s) : 0 ≤ w z := by
  obtain ⟨_, p, h⟩ := h
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h z hz)) p

lemma of_le (h : ∀ z ∈ s, ‖u z‖ ≤ w z) : Bound s u w :=
  ⟨1, one_pos, fun z hz => by rw [one_mul]; exact h z hz⟩

lemma of_const {C} (h : ∀ z ∈ s, ‖u z‖ ≤ C) : Bound s u 1 :=
  ⟨max 1 C, lt_max_of_lt_left one_pos, fun z hz =>
    (h z hz).trans (by simp)⟩

lemma const (s : Set α) (c : E) : Bound s (fun _ => c) 1 :=
  of_const (fun _ _ => le_rfl)

lemma via {t : α → F} (h : Bound s t w) (g : ∀ z ∈ s, ‖u z‖ ≤ ‖t z‖) : Bound s u w := by
  obtain ⟨C, p, h⟩ := h
  exact ⟨C, p, fun z hz => (g z hz).trans (h z hz)⟩

lemma viaReal (h : Bound s r w) (g : ∀ z ∈ s, ‖u z‖ ≤ r z) : Bound s u w :=
  via h (fun z hz => (g z hz).trans (le_abs_self _))

lemma through (h : Bound s r w) {u : α → ℝ} (p : ∀ z ∈ s, 0 ≤ u z)
    (g : ∀ z ∈ s, u z ≤ r z) : Bound s u w :=
  viaReal h (fun z hz => by rw [Real.norm_of_nonneg (p z hz)]; exact g z hz)

lemma congr (h : Bound s u w) (g : ∀ z ∈ s, v z = u z) : Bound s v w :=
  via h (fun z hz => by rw [g z hz])

lemma mono (h : Bound s u w) (g : ∀ z ∈ s, w z ≤ r z) : Bound s u r := by
  obtain ⟨C, p, h⟩ := h
  exact ⟨C, p, fun z hz => (h z hz).trans (mul_le_mul_of_nonneg_left (g z hz) p.le)⟩

lemma trans (h : Bound s u w) (g : Bound s w r) : Bound s u r := by
  obtain ⟨C, p, h⟩ := h
  obtain ⟨D, q, g⟩ := g
  refine ⟨C * D, mul_pos p q, fun z hz => (h z hz).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (g z hz)) p.le

lemma restrict (h : Bound s u w) {t} (g : t ⊆ s) : Bound t u w := by
  obtain ⟨C, p, h⟩ := h
  exact ⟨C, p, fun z hz => h z (g hz)⟩

lemma norm (h : Bound s u w) : Bound s (fun z => ‖u z‖) w := via h (by simp)

lemma neg (h : Bound s u w) : Bound s (fun z => - u z) w := via h (by simp)

lemma add (h : Bound s u w) (g : Bound s v w) : Bound s (fun z => u z + v z) w := by
  obtain ⟨C, p, h⟩ := h
  obtain ⟨D, q, g⟩ := g
  refine ⟨C + D, add_pos p q, fun z hz => (norm_add_le ..).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h z hz) (g z hz)

lemma sub (h : Bound s u w) (g : Bound s v w) : Bound s (fun z => u z - v z) w := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

variable {a b : α → ℝ}

lemma mul (h : Bound s a w) (g : Bound s b r) : Bound s (fun z => a z * b z) (w * r) := by
  obtain ⟨C, p, h⟩ := h
  obtain ⟨D, q, g⟩ := g
  refine ⟨C * D, mul_pos p q, fun z hz => ?_⟩
  rw [norm_mul, Pi.mul_apply, mul_mul_mul_comm C]
  exact mul_le_mul (h z hz) (g z hz) (norm_nonneg _) ((norm_nonneg _).trans (h z hz))

lemma mul_left (h : Bound s a 1) (g : Bound s b w) : Bound s (fun z => a z * b z) w := by
  simpa only [one_mul] using h.mul g

lemma mul_right (h : Bound s a w) (g : Bound s b 1) : Bound s (fun z => a z * b z) w := by
  simpa only [mul_one] using h.mul g

lemma eventually (h : Bound s u w) :
    ∀ᶠ C in atTop, ∀ z ∈ s, ‖u z‖ ≤ C * w z := by
  obtain ⟨C, _, g⟩ := id h
  filter_upwards [eventually_ge_atTop C] with D hd z hz using
    (g z hz).trans (mul_le_mul_of_nonneg_right hd (h.nonneg hz))

end Bound

namespace Bound

variable {β : Type} {s : Set α} {w r : α → ℝ} {u : α → E}

lemma pull {t : Set β} {p : β → α} (h : Bound s u w) (g : MapsTo p t s) :
    Bound t (fun x => u (p x)) (fun x => w (p x)) := by
  obtain ⟨C, c, h⟩ := h
  exact ⟨C, c, fun _ hx => h _ (g hx)⟩

lemma refl (h : ∀ z ∈ s, 0 ≤ w z) : Bound s w w :=
  of_le fun _ hz => (Real.norm_of_nonneg (h _ hz)).le

lemma zero (h : ∀ z ∈ s, 0 ≤ w z) : Bound s (fun _ => (0 : E)) w :=
  of_le fun _ hz => (norm_zero.trans_le (h _ hz))

lemma compact {β : Type} [TopologicalSpace β] {t : Set β} {p : α → β} {u : β → E}
    (c : IsCompact t) (g : MapsTo p s t) (d : ContinuousOn u t) :
    Bound s (fun z => u (p z)) 1 := by
  obtain ⟨C, h⟩ := c.exists_bound_of_continuousOn d
  exact of_const (fun _ hz => h _ (g hz))

lemma root (h : Bound s (fun z => ‖u z‖ * ‖u z‖) w) :
    Bound s u (fun z => √(w z)) := by
  obtain ⟨C, c, h⟩ := h
  exact ⟨√C, Real.sqrt_pos.mpr c, fun z hz => by
    rw [← Real.sqrt_mul c.le]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact (le_abs_self _).trans (h z hz)⟩

variable {ι : Type} [Fintype ι]

lemma app {u : α → ι → E} (h : Bound s u w) (i) : Bound s (fun z => u z i) w :=
  via h (fun _ _ => norm_le_pi_norm _ _)

lemma entry {m n} {u : α → Mat m n} (h : Bound s u w) (i j) : Bound s (fun z => u z i j) w :=
  (app h i).app j

lemma sum [Nonempty ι] {x : ι → α → E} (h : ∀ i, Bound s (x i) w) :
    Bound s (fun z => ∑ i, x i z) w := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact zero fun _ => (h i).nonneg
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma pi [Nonempty ι] {u : α → ι → E} (h : ∀ i, Bound s (fun z => u z i) w) :
    Bound s u w :=
  viaReal (sum fun i => (h i).norm) (fun z _ =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i =>
      Finset.single_le_sum (f := fun i => ‖u z i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

section
variable [NormedSpace ℝ E] {v : α → ℝ}

lemma smul (h : Bound s v w) (g : Bound s u r) : Bound s (fun z => v z • u z) (w * r) :=
  via (h.mul g.norm) (by simp [norm_smul])

lemma smul_left (h : Bound s v 1) (g : Bound s u w) : Bound s (fun z => v z • u z) w := by
  simpa only [one_mul] using h.smul g

lemma smul_right (h : Bound s v w) (g : Bound s u 1) : Bound s (fun z => v z • u z) w := by
  simpa only [mul_one] using h.smul g

end

lemma bil {n} [NeZero n] {m : α → Mat n n} {v v' : α → V n} {r' : α → ℝ}
    (h : Bound s m w) (a : Bound s v r) (b : Bound s v' r') :
    Bound s (fun z => SmoothBranching.bil (m z) (v z) (v' z)) (w * (r * r')) := by
  rw [mul_left_comm]
  exact sum fun i => (a.app i).mul (sum fun j => (h.entry i j).mul (b.app j))

end Bound

variable {I : Type} [NormedSpace ℝ E] [NormedSpace ℝ F]

open Function (uncurry)

abbrev cylinder (s : Set (V 4)) : Set (I × V 4) := {p | p.2 ∈ s}

/-- A uniform conormal jet bound. The family index is just to be able to
assert uniformity across solutions. -/
structure Jet (s : Set (V 4)) (n : ℕ) (u : I → V 4 → E) (w : I → V 4 → ℝ) : Prop where
  pos {z} : z ∈ s → 0 < z 0
  cd (i : I) {z} : z ∈ s → ContDiffAt ℝ n (u i) z
  bound : Bound (cylinder s) (fun p => cnorm n (u p.1) p.2) (uncurry w)

abbrev SingleJet (s : Set (V 4)) (n : ℕ) (u : V 4 → E) (w : V 4 → ℝ) :=
  Jet s n (fun _ : Unit => u) (fun _ => w)

variable {s : Set (V 4)} {n m : ℕ} {u v : I → V 4 → E}
  {a b w r : I → V 4 → ℝ}

namespace Jet
open SmoothBranching.Extensions

lemma exists_pos (h : Jet s n u w) :
    ∃ C > 0, ∀ j, ∀ z ∈ s, cnorm n (u j) z ≤ C * w j z := by
  obtain ⟨C, p, h⟩ := h.bound
  exact ⟨C, p, fun j z hz => (le_abs_self _).trans (h (j, z) hz)⟩

lemma exists_bound (h : Jet s n u 1) : ∃ C, ∀ j, ∀ z ∈ s, cnorm n (u j) z ≤ C := by
  obtain ⟨C, _, h⟩ := h.exists_pos
  exact ⟨C, by simpa using h⟩

lemma lower (h : Jet s n u w) (hm : m ≤ n) : Jet s m u w :=
  ⟨h.pos, fun _ _ hz => (h.cd _ hz).of_le (Nat.cast_le.mpr hm),
    h.bound.through (fun _ _ => cnorm_nonneg ..) (fun _ _ => cnorm_mono hm)⟩

lemma restrict (h : Jet s n u w) {t} (ht : t ⊆ s) : Jet t n u w :=
  ⟨fun hz => h.pos (ht hz), fun _ _ hz => h.cd _ (ht hz), h.bound.restrict (fun _ hz => ht hz)⟩

lemma congr (h : Jet s n u w) (g : ∀ j, ∀ z ∈ s, v j =ᶠ[𝓝 z] u j) : Jet s n v w :=
  ⟨h.pos, fun _ _ hz => (h.cd _ hz).congr_of_eventuallyEq (g _ _ hz),
    h.bound.congr fun _ hz => cnorm_congr (h.pos hz) (g _ _ hz)⟩

lemma mono (h : Jet s n u w) (g : ∀ j, ∀ z ∈ s, w j z ≤ r j z) : Jet s n u r :=
  ⟨h.pos, h.cd, h.bound.mono (fun _ hz => g _ _ hz)⟩

lemma trans (h : Jet s n u w) (g : Bound (cylinder s) (uncurry w) (uncurry r)) : Jet s n u r :=
  ⟨h.pos, h.cd, h.bound.trans g⟩

lemma add (h : Jet s n u w) (g : Jet s n v w) : Jet s n (fun j z => u j z + v j z) w :=
  ⟨h.pos, fun _ _ hz => (h.cd _ hz).add (g.cd _ hz),
    (h.bound.add g.bound).through (fun _ _ => cnorm_nonneg ..)
      (fun _ hz => cnorm_add (h.pos hz) (h.cd _ hz) (g.cd _ hz))⟩

lemma neg (h : Jet s n u w) : Jet s n (fun j z => -u j z) w :=
  ⟨h.pos, fun _ _ hz => (h.cd _ hz).neg, h.bound.congr fun _ _ => cnorm_neg⟩

lemma sub (h : Jet s n u w) (g : Jet s n v w) : Jet s n (fun j z => u j z - v j z) w := by
  simp only [sub_eq_add_neg]; exact h.add g.neg

lemma zero (p : ∀ {z}, z ∈ s → 0 < z 0) (g : ∀ j, ∀ z ∈ s, 0 ≤ w j z) :
    Jet s n (fun _ _ => (0 : E)) w :=
  ⟨p, fun _ _ _ => contDiffAt_const,
    Bound.of_le (fun z hz => by simpa [cnorm_const, uncurry] using g z.1 z.2 hz)⟩

lemma const (p : ∀ {z}, z ∈ s → 0 < z 0) (c : E) :
    Jet s n (fun (_ : I) _ => c) 1 :=
  ⟨p, fun _ _ _ => contDiffAt_const,
    (Bound.const (cylinder s) ‖c‖).congr fun _ _ => cnorm_const ..⟩

lemma smul (h : Jet s n a w) (g : Jet s n u r) :
    Jet s n (fun j z => a j z • u j z) (w * r) :=
  ⟨h.pos, fun _ _ hz => (h.cd _ hz).smul (g.cd _ hz),
    (((Bound.const (cylinder s) ((2 : ℝ) ^ n)).mul_left h.bound).mul g.bound).through
      (fun _ _ => cnorm_nonneg ..)
      (fun _ hz => cnorm_smul (h.pos hz) (h.cd _ hz) (g.cd _ hz))⟩

lemma mul (h : Jet s n a w) (g : Jet s n b r) :
    Jet s n (fun j z => a j z * b j z) (w * r) := h.smul g

lemma mul_left (h : Jet s n a 1) (g : Jet s n b w) : Jet s n (fun j z => a j z * b j z) w := by
  simpa only [one_mul] using h.mul g

lemma mul_right (h : Jet s n a w) (g : Jet s n b 1) : Jet s n (fun j z => a j z * b j z) w := by
  simpa only [mul_one] using h.mul g

lemma tang (h : Jet s (n + 1) u w) (i : Fin 3) : Jet s n (fun j => pd i.succ (u j)) w :=
  ⟨h.pos, fun _ _ hz => (h.cd _ hz).pd _ (by simp),
    h.bound.through (fun _ _ => cnorm_nonneg ..)
      (fun _ hz => cnorm_pd_succ (h.pos hz) (by simpa using h.cd _ hz) i)⟩

lemma euler (h : Jet s (n + 1) u w) : Jet s n (fun j z => z 0 • pd 0 (u j) z) w :=
  ⟨h.pos, fun _ _ hz => (contDiff_apply ..).contDiffAt.smul ((h.cd _ hz).pd _ (by simp)),
    h.bound.through (fun _ _ => cnorm_nonneg ..)
      (fun _ hz => cnorm_euler (h.pos hz) (by simpa using h.cd _ hz))⟩

lemma post (h : Jet s n u 1) {φ : E → F} {t} (ht : IsCompact t)
    (d : ∀ e ∈ t, ContDiffAt ℝ n φ e) (g : ∀ j, ∀ z ∈ s, u j z ∈ t) :
    Jet s n (fun j z => φ (u j z)) 1 := by
  obtain ⟨C, c⟩ := h.exists_bound
  obtain ⟨D, _, b⟩ := cnorm_comp_compact ht d C
  exact ⟨h.pos, fun _ _ hz => (d _ (g _ _ hz)).comp _ (h.cd _ hz),
    Bound.of_const (fun _ hz =>
      (Real.norm_of_nonneg (cnorm_nonneg ..)).le.trans
        (b (h.pos hz) (h.cd _ hz) (g _ _ hz) (c _ _ hz)))⟩

lemma map (h : Jet s n u w) (L : E →L[ℝ] F) : Jet s n (fun j z => L (u j z)) w :=
  ⟨h.pos, fun _ _ hz => L.contDiff.contDiffAt.comp _ (h.cd _ hz),
    ((Bound.const (cylinder s) ‖L‖).mul_left h.bound).through
      (fun _ _ => cnorm_nonneg ..)
      (fun _ hz => cnorm_clm_comp (h.pos hz) L (h.cd _ hz))⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → I → V 4 → E}

lemma sum (h : ∀ i, Jet s n (x i) w) : Jet s n (fun j z => ∑ i, x i j z) w := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact zero (h i).pos fun j z => (h i).bound.nonneg (z := (j, z))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma pi {f : I → V 4 → ι → E} (h : ∀ i, Jet s n (fun j z => f j z i) w) : Jet s n f w := by
  classical
  have b := sum (fun i => (h i).map (ContinuousLinearMap.single ℝ (fun _ => E) i))
  refine b.congr (fun _ _ _ => .of_forall fun z => ?_)
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

omit [Nonempty ι] in
lemma app {f : I → V 4 → ι → E} (h : Jet s n f w) (i : ι) : Jet s n (fun j z => f j z i) w :=
  h.map (ContinuousLinearMap.proj i)

lemma entry {a b} {m : I → V 4 → Mat a b} (h : Jet s n m w) (i j) :
    Jet s n (fun k z => m k z i j) w :=
  (Jet.app h i).app j

lemma nonneg (h : Jet s n u w) (i) {z} (hz : z ∈ s) : 0 ≤ w i z :=
  h.bound.nonneg (z := (i, z)) hz

attribute [local irreducible] cnorm

lemma reindex (h : Jet s n u w) {J : Type} (f : J → I) :
    Jet s n (fun j => u (f j)) (fun j => w (f j)) :=
  ⟨h.pos, fun j _ hz => h.cd (f j) hz, h.bound.pull
    (p := fun p : J × V 4 => (f p.1, p.2)) (fun _ hz => hz)⟩

lemma eval (h : Jet s n u w) (i) : SingleJet s n (u i) (w i) := h.reindex (fun _ => i)

lemma single {u : Unit → V 4 → E} {w} (h : Jet s n u w) :
    Bound s (cnorm n (u ())) (w ()) :=
  h.bound.pull (p := fun z => ((), z)) (fun _ hz => hz)

lemma value {u : Unit → V 4 → E} {w} (h : Jet s n u w) :
    Bound s (u ()) (w ()) :=
  h.single.viaReal fun _ hz => norm_le_cnorm _ _ (h.pos hz)

end Jet

end

/-! ## Costs and scene -/

/-- A crude loss in tracking the envelope from the gate. -/
def fee (A : Envelope) (z : V 4) : ℝ :=
  A.f (Real.log (height z)) * wt false (z 1) / η (z 0)

lemma log_gate {q : V 4} {G : ℝ} (hp : 0 < G) :
    fromLog q 0 ≤ G ↔ Y2s G ≤ q 0 := by
  rw [← s2Y_Y2s hp, Y2s_s2Y, fromLog_zero, s2Y, s2Y, Real.exp_le_exp]
  constructor <;> intro h <;> rarith [h]

/-- An integrable error profile along incoming characteristics. -/
def pace (T : ℝ) (z : V 4) := η (z 0) + wt false (z 1 - T)

structure Robust (m : Mat 4 4) : Prop where
  lapse : 0 < f m
  screen : (σ m).PosDef
  det : m.det ≠ 0

def mixed (K : Met) (z : V 4) := z 0 • Sya K z

lemma fee_pos (A : Envelope) (z) : 0 < fee A z :=
  div_pos (mul_pos (A.pos _) (wt_pos ..)) (η_pos _)

lemma pace_pos (T z) : 0 < pace T z :=
  add_pos (η_pos _) (wt_pos ..)

variable {z : V 4}

lemma price_pos (A : Envelope) (hz : 0 < z 0) : 0 < price A z :=
  div_pos (mul_pos (A.pos _) (wt_pos ..)) (Real.sqrt_pos.mpr hz)

lemma eta_small {Y : ℝ} (h : Y ∈ Ioc 0 1) : η Y ≤ 1 :=
  (η_mono h.1 h.2).trans (by simp [η, Y2s])

lemma fee_le_eta (A : Envelope) (hz : z 0 ∈ Ioc 0 1) :
    fee A z ≤ η (z 0) * price A z := by
  rw [price, fee, ← η_pow_eight hz.1, ← mul_div_assoc]
  rw [div_le_div_iff₀ (η_pos _) (pow_pos (η_pos _) _)]
  have h : η (z 0) ^ 8 ≤ η (z 0) ^ 2 :=
    pow_le_pow_of_le_one (η_pos _).le (eta_small hz) (by decide)
  exact (mul_le_mul_of_nonneg_left h (mul_pos (A.pos _) (wt_pos ..)).le).trans
    (by apply le_of_eq; ring)

lemma log_height (hz : 0 < z 0) :
    Real.log (height z) = z 1 + Real.log (z 0) := by
  rw [height, Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp]

lemma wt_eq (t) : wt false t = Real.exp (t / 2) := by simp [wt, rate]

lemma fee_floor (A : Envelope) (l) (hz : z 0 ∈ Ioc 0 1) (hl : l ≤ z 1) :
    A.f l * wt false l ≤ fee A z := by
  rw [fee, le_div_iff₀ (η_pos _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (A.slow l (Real.log (height z))) (wt_pos ..).le) (η_pos _).le).trans ?_
  rw [mul_assoc, mul_assoc, wt_eq, wt_eq, η, Y2s]
  refine mul_le_mul_of_nonneg_left ?_ (A.pos _).le
  rw [log_height hz.1, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  rcases abs_cases (l - (z 1 + Real.log (z 0))) with h | h <;>
    rarith [h.1, hl, Real.log_nonpos hz.1.le hz.2]

lemma fee_le_price (A : Envelope) (hy : z 0 ∈ Ioc 0 1) :
    fee A z ≤ price A z :=
  (fee_le_eta A hy).trans (mul_le_of_le_one_left (price_pos A hy.1).le (eta_small hy))

variable {I : Type}

structure Stage (I : Type) where
  R : Met
  K : I → Met
  G : ℝ
  top : ℝ
  A : I → Envelope
  gate : G ∈ Ioc 0 1
  vacuum : ∀ i, ∀ z ∈ zone G top 2, LocalVac 400 (K i) z
  vacuumR : ∀ z ∈ zone G top 2, LocalVac 400 R z

inductive Grade | regular | sharp
open Grade

namespace Stage
variable (s : Stage I)

def dom : Grade → Set (V 4)
  | regular => zone s.G s.top 2
  | sharp => zone s.G s.top (3 / 2)

def cost : Grade → I → V 4 → ℝ
  | regular => fun i z => min 1 (fee (s.A i) z)
  | sharp => fun i z => price (s.A i) z

abbrev full := s.dom regular

lemma pos (hz : z ∈ s.full) : 0 < z 0 := hz.1.1

lemma unit (hz : z ∈ s.full) : z 0 ∈ Ioc 0 1 :=
  ⟨hz.1.1, hz.1.2.trans s.gate.2⟩

lemma sub {k} : s.dom k ⊆ s.full := by
  cases k
  · exact fun _ hz => hz
  · exact fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans (by rarith)⟩

lemma cost_pos {k} (i : I) (hz : z ∈ s.dom k) : 0 < s.cost k i z := by
  cases k
  · exact lt_min one_pos (fee_pos ..)
  · exact price_pos _ hz.1.1

lemma interior (i : I) (hz : z ∈ s.full) : Interior (s.K i) z :=
  ⟨s.pos hz, (s.vacuum i _ hz).of_le (by decide)⟩

lemma inside (hz : z ∈ s.full) : Interior s.R z :=
  ⟨s.pos hz, (s.vacuumR _ hz).of_le (by decide)⟩

end Stage

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform tracking in one of two grades.
Regular inputs: capped cost min 1 fee. Sharp results: price on slightly smaller
angular patch. Always cost 1 on reference. In particular products of regular and
sharp are sharp: split so the difference in the sharp factor is multiplied by a
controlled (actual) regular factor and difference in the regular factor is
multiplied by a reference factor. -/
structure Pair (s : Stage I) (k : Grade) (n : ℕ) (u : Met → V 4 → E) : Prop where
  ref : Jet (s.dom k) n (fun _ : I => u s.R) 1
  diff : Jet (s.dom k) n (fun i => u (s.K i) - u s.R) (s.cost k)

abbrev Stage.Raw (s : Stage I) := Pair (E := E) s regular
abbrev Stage.Sharp (s : Stage I) := Pair (E := E) s sharp

structure Scene (I : Type) extends Stage I where
  safe : Set M
  compact : IsCompact safe
  robust : ∀ m ∈ safe, Robust m
  safeK : ∀ i, ∀ z ∈ toStage.full, K i z ∈ safe
  safeR : ∀ z ∈ toStage.full, R z ∈ safe
  slow : ∀ i, ∀ z ∈ toStage.full, cnorm 240 (bsh ∘ K i) z ≤ pace top z / 256
  normalR : Jet toStage.full 240 (fun _ : I => pd 0 R) 1
  schoutenR : Jet toStage.full 240 (fun _ : I => Coord.schouten R) 1
  traceR : Jet toStage.full 240 (fun _ : I => pd 0 (trS R)) 1
  base : toStage.Raw 240 (fun K => K)
  twist : toStage.Raw 240 (fun K => pd 0 (bsh ∘ K))
  screen : toStage.Raw 240 Saa
  cross : toStage.Raw 240 mixed

namespace Pair

variable {s : Stage I} {k : Grade} {n m : ℕ} {u v : Met → V 4 → E}
  {a b : Met → V 4 → ℝ}

lemma lower (h : Pair s k n u) (hm : m ≤ n) : Pair s k m u :=
  ⟨h.ref.lower hm, h.diff.lower hm⟩

lemma promote (h : s.Raw n u) : Pair s k n u := by
  cases k
  · exact h
  · exact ⟨h.ref.restrict s.sub, (h.diff.restrict s.sub).mono fun _ _ hz =>
      (min_le_right ..).trans (fee_le_price _ (s.unit (s.sub hz)))⟩

lemma left (h : s.Raw n u) : Jet s.full n (fun i => u (s.K i)) 1 :=
  ((h.diff.mono fun _ _ _ => min_le_left ..).add h.ref).congr fun _ _ _ =>
    .of_forall fun _ => (sub_add_cancel ..).symm

lemma actual (h : Pair s k n u) :
    Jet (s.dom k) n (fun i => u (s.K i)) (1 + s.cost k) :=
  ((h.diff.mono fun _ _ _ => le_add_of_nonneg_left zero_le_one).add
    (h.ref.mono fun _ _ hz => le_add_of_nonneg_right (s.cost_pos _ hz).le)).congr
      fun _ _ _ => .of_forall fun _ => (sub_add_cancel ..).symm

lemma congr (h : Pair s k n u) (g : ∀ K z, Interior K z → v K z = u K z) :
    Pair s k n v := by
  have e K z (d : Interior K z) : v K =ᶠ[𝓝 z] u K :=
    d.near.mono fun _ dx => g K _ dx
  exact ⟨h.ref.congr fun _ _ hz => e _ _ (s.inside (s.sub hz)),
    h.diff.congr fun _ _ hz =>
      (e _ _ (s.interior _ (s.sub hz))).sub (e _ _ (s.inside (s.sub hz)))⟩

lemma refl {v : V 4 → E} (h : Jet s.full n (fun _ : I => v) 1) :
    s.Raw n (fun _ => v) :=
  ⟨h, by
    simp only [sub_self]
    exact Jet.zero s.pos fun _ _ hz => (s.cost_pos _ hz).le⟩

lemma const (c : E) : s.Raw n (fun _ _ => c) := .refl (.const s.pos _)

lemma add (h : Pair s k n u) (g : Pair s k n v) :
    Pair s k n (fun K z => u K z + v K z) :=
  ⟨h.ref.add g.ref, (h.diff.add g.diff).congr fun _ _ _ =>
    .of_forall fun _ => add_sub_add_comm ..⟩

lemma sub (h : Pair s k n u) (g : Pair s k n v) :
    Pair s k n (fun K z => u K z - v K z) :=
  ⟨h.ref.sub g.ref, (h.diff.sub g.diff).congr fun _ _ _ =>
    .of_forall fun _ => sub_sub_sub_comm ..⟩

lemma mul (h : s.Raw n a) (g : Pair s k n b) :
    Pair s k n (fun K z => a K z * b K z) :=
  ⟨h.promote.ref.mul_left g.ref,
    (((h.left.restrict s.sub).mul_left g.diff).add
      (h.promote.diff.mul_right g.ref)).congr fun _ _ _ => .of_forall fun _ => by
        simp only [Pi.sub_apply]; ring⟩

lemma mul_right (h : Pair s k n a) (g : s.Raw n b) :
    Pair s k n (fun K z => a K z * b K z) :=
  (g.mul h).congr fun _ _ _ => mul_comm ..

lemma map (h : Pair s k n u) (L : E →L[ℝ] F) :
    Pair s k n (fun K z => L (u K z)) :=
  ⟨h.ref.map L,
    (h.diff.map L).congr fun _ _ _ => .of_forall fun _ => (map_sub L _ _).symm⟩

variable {ι : Type} [Fintype ι]

lemma app {f : Met → V 4 → ι → E}
    (h : Pair s k n f) (i : ι) : Pair s k n (fun K z => f K z i) :=
  h.map (ContinuousLinearMap.proj i)

lemma entry {a b} {f : Met → V 4 → Mat a b}
    (h : Pair s k n f) (i j) : Pair s k n (fun K z => f K z i j) :=
  (app h i).app j

lemma pi [Nonempty ι] {f : Met → V 4 → ι → E}
    (h : ∀ i, Pair s k n (fun K z => f K z i)) : Pair s k n f :=
  ⟨Jet.pi fun i => (h i).ref, Jet.pi fun i => (h i).diff⟩

lemma sum [Nonempty ι] {x : ι → Met → V 4 → E}
    (h : ∀ i, Pair s k n (x i)) :
    Pair s k n (fun K z => ∑ i, x i K z) :=
  ⟨Jet.sum fun i => (h i).ref, (Jet.sum fun i => (h i).diff).congr fun _ _ _ =>
    .of_forall fun _ => by simp [Finset.sum_sub_distrib]⟩

lemma germ (h : Pair s k (n + 1) u) (i) {z} (hz : z ∈ s.dom k) (j) :
    pd i (u (s.K j)) - pd i (u s.R) =ᶠ[𝓝 z] pd i (u (s.K j) - u s.R) := by
  filter_upwards [(h.actual.cd j hz).eventually (by simp),
    (h.ref.cd j hz).eventually (by simp)] with x a b
  exact (pd_sub (a.differentiableAt (by simp)) (b.differentiableAt (by simp))).symm

lemma tang (h : Pair s k (n + 1) u) (i : Fin 3) :
    Pair s k n (fun K => pd i.succ (u K)) :=
  ⟨h.ref.tang i, (h.diff.tang i).congr fun _ _ hz => h.germ _ hz _⟩

lemma euler (h : Pair s k (n + 1) u) :
    Pair s k n (fun K z => z 0 • pd 0 (u K) z) := by
  refine ⟨h.ref.euler, h.diff.euler.congr fun i _ hz => ?_⟩
  filter_upwards [h.germ 0 hz i] with x hx
  rw [Pi.sub_apply, ← smul_sub]
  exact congrArg _ hx

end Pair

lemma Scene.pair (s : Scene I) [CompleteSpace E] (φ : M → E)
    (h : ∀ m, Robust m → ContDiffAt ℝ 241 φ m) :
    s.Raw 240 (fun K z => φ (K z)) := by
  have d m hm := h m (s.robust _ hm)
  have a := s.base.left.post s.compact (fun e he => (d e he).of_le (by decide)) s.safeK
  have b := s.base.ref.post s.compact (fun e he => (d e he).of_le (by decide)) (fun _ => s.safeR)
  obtain ⟨A, a'⟩ := s.base.left.exists_bound
  obtain ⟨B, b'⟩ := s.base.ref.exists_bound
  obtain ⟨C, _, c⟩ := cnorm_comp_sub (k := 240) s.compact d (max A B)
  exact ⟨b, a.pos, (a.sub b).cd,
    ((Bound.const _ C).mul_left s.base.diff.bound).through
      (fun _ _ => cnorm_nonneg ..)
      (fun p hz => c (a.pos hz) (s.base.left.cd _ hz) (s.base.ref.cd p.1 hz)
        (s.safeK _ _ hz) (s.safeR _ hz)
        ((a' _ _ hz).trans (le_max_left ..)) ((b' p.1 _ hz).trans (le_max_right ..)))⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip
