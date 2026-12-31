module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Standard-radius patches

An `OnPatch` estimate holds on a ball with positive standard-at-level radius
around a hyperpoint; in particular it holds in the halo there (points at
distance less than every such radius). For internal tests or level jet
bounds at a fixed order, the converse holds, by saturation. For other kinds
of estimates where one lacks such a rule (e.g., "for all standard orders"),
one can use simultaneous patch statements like filter statements.

* `.and`, `.mono`: combine.
* `.halo`, `.center`: specialize.
* `.pull`: if f maps halo of x to halo of y, estimates on patch around y
  pull back to a patch around x.
* `.patch`: on a patch, have a patch.
* `.of_ev`, `.of_jet`: by saturation, such hypotheses on halo give patches.
* `.germ`: turn `Ev` on patch into `Ev` of an eventual statement on patch.
* `.radius`: extract a common radius for several patches.

Elaboration tip: specify `(p := fun ...)` explicitly to `.of_ev`,
`.germ`; specify `(f := fun ...)` to `.pull`.
See also `halo_map_jet`, `halo_lipschitz`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open scoped FilterAll Grow

open Filter Budget Topology

/-- A property holds on a level-standard-radius patch. -/
def OnPatch (k : ℕ) {E : Type*} [NormedAddCommGroup E] (x : Hy E)
    (p : Hy E → Prop) : Prop :=
  ∃ r : Hy ℝ, Std k r ∧ Ev (0 < r) ∧ ∀ y : Hy E, Ev (‖y - x‖ ≤ r) → p y

/-- Helper for extracting same radius. E.g.
```
obtain ⟨r, hr, hp, h₁, h₂, h₃⟩ :=
  (h₁.radius.and (h₂.radius.and h₃.radius)).out
```
-/
def ByRadius (k : ℕ) (p : Hy ℝ → Prop) : Prop :=
  ∃ r : Hy ℝ, Std k r ∧ Ev (0 < r) ∧ ∀ s : Hy ℝ, Ev (s ≤ r) → p s

variable {k : ℕ}

namespace ByRadius
variable {p q : Hy ℝ → Prop}

theorem and (hp : ByRadius k p) (hq : ByRadius k q) :
    ByRadius k (fun r => p r ∧ q r) := by
  obtain ⟨r, hr, hpr, hp⟩ := hp
  obtain ⟨s, hs, hps, hq⟩ := hq
  refine ⟨min r s, hr.map₂ hs min, filter_all _ => lt_min ¡hpr ¡hps, fun t ht => ?_⟩
  simp only [le_min_iff] at ht
  exact ⟨hp t ht.left, hq t ht.right⟩

theorem out (h : ByRadius k p) :
    ∃ r : Hy ℝ, Std k r ∧ Ev (0 < r) ∧ p r :=
  let ⟨r, hr, hp, h⟩ := h; ⟨r, hr, hp, h _ (.of_forall le_rfl)⟩

end ByRadius

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {x y : Hy E} {p q : Hy E → Prop}

namespace OnPatch

theorem radius (h : OnPatch k x p) :
    ByRadius k (fun r => ∀ y : Hy E, Ev (‖y - x‖ ≤ r) → p y) :=
  let ⟨r, hr, hp, h⟩ := h
  ⟨r, hr, hp, fun _ hs y hy => h y (filter_all _ => le_trans ¡hy ¡hs)⟩

theorem radius_zero (h : OnPatch k 0 p) :
    ByRadius k (fun r => ∀ y : Hy E, Ev (‖y‖ ≤ r) → p y) := by
  simpa only [sub_zero] using h.radius

theorem and (hp : OnPatch k x p) (hq : OnPatch k x q) :
    OnPatch k x (fun y => p y ∧ q y) :=
  let ⟨r, hr, hpos, hp, hq⟩ := (hp.radius.and hq.radius).out
  ⟨r, hr, hpos, fun y hy => ⟨hp y hy, hq y hy⟩⟩

theorem mono (hp : OnPatch k x p) (h : ∀ y : Hy E, p y → q y) :
    OnPatch k x q :=
  let ⟨r, hr, hpos, hp⟩ := hp
  ⟨r, hr, hpos, fun y hy => h y (hp y hy)⟩

theorem ball {r : Hy ℝ} (hr : Std k r) (hp : Ev (0 < r)) :
    OnPatch k x (fun y => Ev (‖y - x‖ ≤ r)) :=
  ⟨r, hr, hp, fun _ => id⟩

theorem one : OnPatch k x (fun y => Ev (‖y - x‖ ≤ 1)) :=
  ball (.const 1) (.of_forall one_pos)

theorem lim : OnPatch k x (fun y => ‖y - x‖ ≲[level k] 1) :=
  one.mono fun _ hy => (level k).of_bound (.of_le (.of_forall (norm_nonneg _)) hy)

lemma small_lt {a r : Hy ℝ} (h : a ≺[level k] 1) (hr : Std k r) (hp : Ev (0 < r)) :
    Ev (a < r) :=
  (infinitesimal_level_iff.mp h r hr hp).mono (fun h => (le_abs_self _).trans_lt h)

theorem halo (h : OnPatch k x p) (hy : ‖y - x‖ ≺[level k] 1) : p y :=
  let ⟨_, hr, hp, h⟩ := h; h y ((small_lt hy hr hp).mono le_of_lt)

theorem halo_zero {p : Hy E → Prop} (h : OnPatch k 0 p) (hy : ‖y‖ ≺[level k] 1) : p y :=
  h.halo (by simpa only [sub_zero] using hy)

theorem center (h : OnPatch k x p) : p x :=
  h.halo (by simp only [sub_self, norm_zero]; ugrow [])

theorem patch (h : OnPatch k x p) : OnPatch k x (fun y => OnPatch k y p) := by
  obtain ⟨r, hr, hp, h⟩ := h
  have h' := hr.map (· / 2)
  have hp' := hp.mono (fun hp => half_pos hp)
  refine ⟨_, h', hp', fun y hy => ⟨_, h', hp', fun z hz => h z ?_⟩⟩
  exact filter_all _ => (norm_sub_le_norm_sub_add_norm_sub z y x).trans
    ((add_le_add ¡hz ¡hy).trans (add_halves r).le)

theorem of_close (h : OnPatch k x p) (hy : ‖y - x‖ ≺[level k] 1) :
    OnPatch k y p := h.patch.halo hy

theorem nhds {p : Hy (E → Prop)} (h : OnPatch k x (fun y => Ev (p y))) :
    Ev (∀ᶠ z in 𝓝 x, p z) := by
  obtain ⟨r, _, hp, h⟩ := h
  have s : Ev (∀ y, ‖y - x‖ ≤ r → p y) := ev_forall.mpr fun y => ev_imp.mpr (h y)
  simp only [← dist_eq_norm] at s
  exact filter_all _ => mem_of_superset (Metric.closedBall_mem_nhds x ¡hp) (fun z hz => (¡s) z hz)

theorem germ {p : Hy (E → Prop)} (h : OnPatch k x (fun y => Ev (p y))) :
    OnPatch k x (fun y => Ev (∀ᶠ z in 𝓝 y, p z)) :=
  h.patch.mono fun _ hy => hy.nhds

theorem uniform {α : Type*} [Nonempty α] {d a : Hy (α → ℝ)} {p : Hy (α → Prop)}
    (h : ∀ y : Hy α, d y ≺[level k] 1 → Ev (p y) ∧ a y ≲[level k] 1) :
    ∃ r C : Hy ℝ, Std k r ∧ Std k C ∧ Ev (0 < r) ∧
      Ev (∀ y, |d y| ≤ r → p y ∧ |a y| ≤ C) := by
  by_contra hn
  have hs (n : Hy ℕ) (hn' : Std k n) :
      Ev (∃ y, |d y| ≤ ((n : ℝ) + 1)⁻¹ ∧ ¬(p y ∧ |a y| ≤ n)) := by
    have ht : ¬ Ev (∀ y, |d y| ≤ ((n : ℝ) + 1)⁻¹ → p y ∧ |a y| ≤ n) :=
      fun ht => hn ⟨_, _, hn'.map (fun n => ((n : ℝ) + 1)⁻¹),
        hn'.map (fun n => (n : ℝ)), filter_all _ => by positivity, ht⟩
    simpa only [not_forall, exists_prop] using ev_not.mpr ht
  obtain ⟨n, _, hn', ht⟩ := std_overspill
    (fun n => ∃ y, |d y| ≤ ((n : ℝ) + 1)⁻¹ ∧ ¬(p y ∧ |a y| ≤ n)) hs
  obtain ⟨y, ht⟩ := ev_exists.mp ht
  have hu : 1 ≺[level k] n := mt natCast_level_iff.mp hn'
  have hd : d y ≺[level k] 1 := by ugrow [ht.left, hu]
  have hp := (h y hd).1
  have ha : a y ≺[level k] n := by ugrow [(h y hd).2, hu]
  have hle := ha.strict.lt
  simp only [abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)] at hle
  exact (ev_not.mp ht.right) (filter_all _ => ⟨¡hp, (¡hle).le⟩)

theorem of_ev {p : Hy (E → Prop)} (h : ∀ y : Hy E, ‖y - x‖ ≺[level k] 1 → Ev (p y)) :
    OnPatch k x (fun y => Ev (p y)) := by
  obtain ⟨r, _, hr, _, hp, ht⟩ := uniform (d := fun y => ‖y - x‖)
    (p := p) (a := fun _ => 1) fun y hy => ⟨h y hy, .refl _⟩
  simp only [abs_norm] at ht
  exact ⟨_, hr, hp, fun y hy => filter_all _ => ((¡ht) y ¡hy).1⟩

theorem pull {f : Hy (F → E)} {z : Hy F} (h : OnPatch k x p)
    (hf : ∀ y : Hy F, ‖y - z‖ ≺[level k] 1 → ‖f y - x‖ ≺[level k] 1) :
    OnPatch k z (fun y => p (f y)) := by
  obtain ⟨r, hr, hp, h⟩ := h
  exact (of_ev (p := fun y => ‖f y - x‖ ≤ r) fun y hy =>
    (small_lt (hf y hy) hr hp).mono le_of_lt).mono fun _ hy => h _ hy

theorem of_jet [NormedSpace ℝ E] [NormedSpace ℝ F] {f : Hy (E → F)} {n : Hy ℕ}
    (h : ∀ y : Hy E, ‖y - x‖ ≺[level k] 1 → JetAt (level k) n 1 f y) :
    OnPatch k x (fun y => JetAt (level k) n 1 f y) := by
  obtain ⟨r, C, hr, hC, hp, ht⟩ := uniform (d := fun y => ‖y - x‖)
    (p := ContDiffAt ℝ n f) (a := jnorm n f) fun y hy => ⟨(h y hy).cd, (h y hy).2⟩
  simp only [abs_norm] at ht
  refine ⟨_, hr, hp, fun y hy => ⟨filter_all _ => ((¡ht) y ¡hy).1, ?_⟩⟩
  exact (bound_one _).mpr ⟨C, hC, filter_all _ => ((¡ht) y ¡hy).2⟩

theorem pull_segment [NormedSpace ℝ E] {f g : Hy (F → E)} {z : Hy F}
    (h : OnPatch k x p)
    (hf : ∀ y : Hy F, ‖y - z‖ ≺[level k] 1 → ‖f y - x‖ ≺[level k] 1)
    (hg : ∀ y : Hy F, ‖y - z‖ ≺[level k] 1 → ‖g y - x‖ ≺[level k] 1) :
    OnPatch k z (fun y => ∀ w : Hy E, Ev (w ∈ segment ℝ (f y) (g y)) → p w) := by
  obtain ⟨r, hr, hp, h⟩ := h
  have s := ball (x := x) hr hp
  refine ((s.pull (f := f) hf).and (s.pull (f := g) hg)).mono fun y hy w hw => h w ?_
  rcases hy with ⟨hyf, hyg⟩
  simp only [← dist_eq_norm, ← Metric.mem_closedBall] at hyf hyg ⊢
  exact filter_all _ => (convex_closedBall x r).segment_subset ¡hyf ¡hyg ¡hw

end OnPatch

theorem halo_segment [NormedSpace ℝ E] {z w : Hy E}
    (hy : ‖y - x‖ ≺[level k] 1) (hz : ‖z - x‖ ≺[level k] 1)
    (h : Ev (w ∈ segment ℝ y z)) :
    ‖w - x‖ ≺[level k] 1 := by
  apply infinitesimal_level_iff.mpr
  intro ε hε hp
  filter_upwards [h, OnPatch.small_lt hy hε hp, OnPatch.small_lt hz hε hp]
    with i h hy hz
  rw [abs_norm]
  simp only [← dist_eq_norm, ← Metric.mem_ball] at hy hz ⊢
  exact (convex_ball x ε).segment_subset hy hz h

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {f : Hy (E → F)}

theorem segment_lipschitz {b : Budget}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt b 1 1 f z) :
    ‖f x - f y‖ ≲[b] ‖x - y‖ := by
  obtain ⟨C, hC, hp, h⟩ := jetAt_uniform b (· ∈ segment ℝ x y)
    (fun _ => 1) (fun _ => 1) (fun _ => f) id h
  simp only [id, abs_one, mul_one, Nat.cast_one] at h
  refine ⟨C, (bound_one _).mp hC, hp, ?_⟩
  simp only [abs_norm]
  filter_upwards [h] with i h
  refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z hz).1.differentiableAt one_ne_zero) ?_
    (right_mem_segment ..) (left_mem_segment ..)
  intro z hz
  rw [← norm_iteratedFDeriv_one]
  exact (iteratedFDeriv_le_jnorm le_rfl).trans (h z hz).2

theorem halo_lipschitz {z : Hy E} {b : Budget}
    (h : ∀ w : Hy E, ‖w - x‖ ≺[level k] 1 → JetAt b 1 1 f w)
    (hy : ‖y - x‖ ≺[level k] 1) (hz : ‖z - x‖ ≺[level k] 1) :
    ‖f y - f z‖ ≲[b] ‖y - z‖ :=
  segment_lipschitz fun w hw => h w (halo_segment hy hz hw)

theorem halo_map_jet {z : Hy F}
    (h : ∀ w : Hy E, ‖w - x‖ ≺[level k] 1 → JetAt (level k) 1 1 f w)
    (hz : ‖f x - z‖ ≺[level k] 1) (hy : ‖y - x‖ ≺[level k] 1) :
    ‖f y - z‖ ≺[level k] 1 := by
  have hl := halo_lipschitz (z := x) h hy (by simp only [sub_self, norm_zero]; ugrow [])
  have ht : Ev (‖f y - z‖ ≤ ‖f y - f x‖ + ‖f x - z‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  have hp : Ev (0 ≤ ‖f y - z‖) := .of_forall (norm_nonneg _)
  ugrow [hy, hz, hl, ht, hp]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
