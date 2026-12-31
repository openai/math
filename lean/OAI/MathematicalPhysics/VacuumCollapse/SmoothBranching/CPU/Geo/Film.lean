module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Album
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonPatch
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PolyBudget
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUPathsLensBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit

/-!
# Pin incidences and film correction

Provider `CPU.Geo.Film.permit` of `GatePermitAPI`,
including the correction lemma `graph` and its use for exclusion
(second part of file).

## Film correction

When a partial bridge is too short to give sufficiently accurate
samples on the reference film, we correct the film a little
(Cj3). Here we construct the correcting graph, including the junction estimates.

Use a subpower budget `bk E` at the local decay scale `E`.
Haze losses in fading are harmless there. There is one exception:
when comparing fading derivatives to lens hardness, a genuine
little-oh is needed. We prove it at the YY budget. The junction
residual gives a lower bound on the gradient. The gradient is
smaller than hardness by a factor from the transverse displacement;
a near-minimal hardness would give a gain that beats the haze losses.

We obtain a hardness `H` with:

* strict dominance over the d-derivative bound, at YY budget;
* after normalization by H, a bounded 3-jet for the lens gradient,
  in a halo with the working budget;
* a transverse chord lower bound with YY budget, even comparing
  to a point not known to be in that halo (at fixed nearby scalar).

Normalizing at H gives a bounded invertible change of coordinates
from entry variables (z, q) (q is final unstable) to terminal wing
point and normalized junction residual. Lipschitz invertibility
on the working halo has a useful extension: even to a point farther
out (still in the YY halo), the chord lower bound holds. To see
this, if failing, then in particular the terminal scalar and q
have small variation, and one infers small variation in the entry
scalar. This permits use of the transverse chord bound; variation
of the fading slope term absorbed using strict dominance.

Thus samples nearby in terminal wing coordinates can actually use
the same branch of the change of coordinates. Reading off the final
p then defines a graph with small jet. Graphs patched for a finite
collection of samples yield `graph` below. No assumption that
samples are separated.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Film

set_option autoImplicit false

noncomputable section
open scoped Ultra.Auction Ultra.Grow Ultra.UPar

section

open Ultra Param Hb Filter
open scoped FastInstances FastInstances.Normed

local notation "ly" => Budget.level YY

def bk (E : Hy ℝ) : Budget := Budget.subpow 0 E⁻¹

structure Small (E : Hy ℝ) : Prop where
  pos : Ev (0 < E)
  tiny : E ≺[ly] 1

variable {E : Hy ℝ}

namespace Small

variable (h : Small E)
include h

lemma huge : Huge YY E⁻¹ := by
  rw [huge_iff]
  ugrow [h.pos, h.tiny]

lemma huge₀ : Huge 0 E⁻¹ := h.huge.of_level (Nat.zero_le _)

lemma tower : ly ≤ bk E :=
  (Budget.level_le_subpow _ _).trans (h.huge.subpow_anti (Nat.zero_le _))

lemma strict : E ≺[bk E] 1 := by
  unfold bk
  ugrow [h.huge₀.one_strict]

variable {x y : Hy ℝ}

lemma save (e : x ≺[bk E] y) :
    ∃ c : ℝ, 0 < c ∧ x ≲[bk E] E ^ c * y := by
  obtain ⟨a, sa, pa, f⟩ := h.huge₀.strict_subpow_iff.mp e
  obtain ⟨c, ec⟩ := std_zero_iff.mp sa
  have pc : 0 < c := by aprice [pa, ec]
  refine ⟨c, pc, ?_⟩
  aprice [ec, f, h.pos]

lemma of_all (e : ∀ c : ℝ, 0 < c → E ^ c * x ≲[bk E] y) :
    x ≲[bk E] y := by
  by_contra k
  have k' : y ≺[bk E] x := k
  obtain ⟨c, pc, l⟩ := h.save k'
  aprice [l, pc, e (c/2) (by positivity), k', h.pos, h.strict]

lemma infinite_pow {n : Hy ℕ} (e : x ≺[bk E] 1) (p : Ev (0 ≤ x))
    (hn : ∀ m : ℕ, Ev (m ≤ n)) : x ^ n ≺[bk E] E := by
  obtain ⟨c, pc, l⟩ := h.save e
  obtain ⟨m, hm⟩ := exists_nat_gt (1/c)
  rw [div_lt_iff₀ pc] at hm
  have k : x ^ n ≲[bk E] x ^ m :=
    .of_le (p.mono fun p => pow_nonneg p _) (by
      have u : Ev (x ≤ 1) := by ugrow [e]
      filter_upwards [p, u, hn m] with i p u v
      exact pow_le_pow_of_le_one p u v)
  simp only [mul_one] at l
  have j : x ^ m ≲[bk E] (E ^ c) ^ m := l.pow m
  have i : (E ^ c) ^ m ≺[bk E] E := by aprice [h.pos, h.strict, hm]
  exact fun g => i (g.trans (k.trans j))

omit h in lemma haze_small (c : ℝ) (p : 0 < c) : Ev (haze ≤ c) := by
  have e : Ev (c⁻¹ < (giant 1130 : ℝ)) :=
    (Std.const (k := 0) _).lt_giant_real (by decide)
  unfold haze ι D
  aprice [p, e]

lemma haze_strict : E ^ haze ≺[ly] 1 := by
  have s : Std YY haze := by
    unfold haze ι D
    ustd [(std_giant (k := 1130) (by decide)).mono (show _ ≤ YY by decide)]
  have g := (h.huge.rpow s (by upar)).one_strict_level
  aprice [g, h.pos]

lemma refocus : E ^ haze ≐[bk E] 1 := by
  refine ⟨h.haze_strict.bound.mono h.tower, h.of_all fun c p => ?_⟩
  simp only [mul_one]
  have e : Ev (0 < E ∧ E ≤ 1) := by ugrow [h.pos, h.tiny]
  exact .of_le (e.mono fun e => Real.rpow_nonneg e.1.le _)
    ((e.and (haze_small c p)).mono fun e =>
      Real.rpow_le_rpow_of_exponent_ge e.1.1 e.1.2 e.2)

lemma bright : E ^ (- haze) ≐[bk E] 1 := by aprice [h.refocus, h.pos]
lemma fdim : E ^ (1 - haze) ≐[bk E] E := by aprice [h.refocus, h.pos]
lemma fdim' : E ^ (1 + haze) ≐[bk E] E := by aprice [h.refocus, h.pos]

end Small

variable [Scale] {a : Hy ℝ}

/-- Decay scale of a passage that's not too long. -/
structure Active (E a : Hy ℝ) : Prop where
  ok : Scale.Ok
  upper : Ev (a ≤ 0.32)
  tiny : E ≺[ly] 1
  lower : Ev (hh ^ (a - 0.01) ≤ E)

def residual (a : Hy ℝ) : Hy ℝ := hh ^ (a - 0.001)

namespace Active

variable (h : Active E a)
include h

lemma small : Small E :=
  ⟨((h.ok.rpow_pos _).and h.lower).mono fun e => e.1.trans_le e.2, h.tiny⟩

lemma hh_third : Ev (hh ^ (0.32 : ℝ) ≤ E) := by
  have e : Ev (a - 0.01 ≤ 0.32) := by aprice [h.upper]
  filter_upwards [h.ok.pos, h.ok.lt_one, h.lower, e] with i p l s g
  exact (Real.rpow_le_rpow_of_exponent_ge p l.le g).trans s

lemma strict_h : hh ≺[bk E] 1 := by
  ugrow [h.hh_third, h.ok.pos, h.small.strict]

lemma strict_residual : residual a ≺[bk E] E := by
  unfold residual
  aprice [h.lower, h.ok.pos, h.strict_h]

lemma import_residual {x : Hy ℝ} (e : x ≲[sub] hh ^ a) :
    x ≲[bk E] residual a := by
  unfold residual
  aprice [h.ok.pos, h.ok.strict, e]

lemma export_residual {x : Hy ℝ} (e : x ≲[bk E] residual a) :
    x ≲[sub] hh ^ (a - 0.011) := by
  unfold residual at e
  aprice [h.ok.pos, h.strict_h, e]

lemma quad_aux {c : Hy ℝ} (g : Ev (0.7 ≤ c)) :
    hh ^ c ≺[bk E] E := by aprice [h.ok.pos, h.strict_h, h.hh_third, g]

lemma linear : hh ^ (1 - ι) ≺[bk E] E := h.quad_aux (by upar)

lemma quadratic : hh ^ (1 - 2 * ι) ≺[bk E] E := h.quad_aux (by upar)

end Active

section
omit [Scale]

/-- Hardness estimates to use in correcting the film. -/
structure Grip (E : Hy ℝ) (z : Hy (V 3)) (Ψ : Hy (V 3 → ℝ)) (H : Hy ℝ) : Prop where
  small : Small E
  upper : H ≲[ly] 1
  lower : E ^ (1 - haze) ≺[ly] H
  jet (z' : Hy (V 3)) : ‖z' - z‖ ≺[bk E] 1 → JetAt (bk E) 3 H (gradY Ψ) z'
  pair (x y : Hy (V 3)) : ‖x - z‖ ≺[bk E] 1 → ‖y‖ ≺[ly] 1 →
    Ev (y 0 = x 0) → H * ‖y - x‖ ≲[ly] ‖gradY Ψ y - gradY Ψ x‖

lemma Grip.lower' {z : Hy (V 3)} {Ψ : Hy (V 3 → ℝ)} {H : Hy ℝ}
    (g : Grip E z Ψ H) : E ≲[bk E] H :=
  g.small.fdim.2.trans (g.lower.bound.mono g.small.tower)

variable {X : Type*} [SeminormedAddCommGroup X]

lemma tiny_of_halo {x z : Hy X} (s : Small E)
    (hz : ‖z‖ ≺[ly] 1) (h : ‖x - z‖ ≺[bk E] 1) : ‖x‖ ≺[ly] 1 := by
  vgrow! [hz, h, s.tower]

lemma sides (z : Hy (V 3)) : Ev (‖z‖ = max |z 0| ‖sp z‖) :=
  .of_forall (by intro; simpa only [tx_sp, Real.norm_eq_abs] using norm_tx (z 0) (sp z))

lemma transverse {x y : Hy (V 3)} (e : Ev (y 0 = x 0)) :
    Ev (‖y-x‖ = ‖sp y - sp x‖) := by
  filter_upwards [e, sides (y-x)] with i e s
  simpa [sp_sub, e] using s

end

/-! ## Hardness in the marked case -/

structure Patch (E a : Hy ℝ) (Ψ : Hy (V 3 → ℝ)) (f : Hy Focus) (r : Hy ℝ) : Prop
    extends LensPatch f Ψ r, Active E a where
  radius : Ev (0 < r)
  size : 1 ≲[ly] r
  late : Ev (giant 1000 ≤ f.m)

variable {z : Hy (V 3)} {Ψ : Hy (V 3 → ℝ)} {f : Hy Focus} {r : Hy ℝ}

namespace Patch

variable (p : Patch E a Ψ f r)
include p

lemma inside (hz : ‖z‖ ≺[ly] 1) : Ev (‖z‖ < r) := by
  ugrow [hz, p.radius, p.size]

lemma pieces (z : Hy (V 3)) :
    Ev (‖sp z‖ ^ (f.D - 2) ≤ f.hard z ∧ |z 0| ^ (2 * f.m) ≤ f.hard z ∧
      f.defocus ≤ f.hard z) := by
  filter_upwards [p.shape.defocus_nonneg] with i hi
  unfold Focus.hard
  exact ⟨le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) hi,
    le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) hi,
    le_add_of_nonneg_left (by positivity)⟩

lemma hard_upper (hz : ‖z‖ ≺[ly] 1) : f.hard z ≲[ly] 1 := by
  have e : Ev (|z 0| ≤ 1 ∧ ‖sp z‖ ≤ 1) := by aprice [hz, sides z]
  unfold Focus.hard
  exact .add (.add
    (.of_le (.of_forall (by intro; positivity))
      (e.mono fun e => pow_le_one₀ (norm_nonneg _) e.2))
    (.of_le (.of_forall (by intro; positivity))
      (e.mono fun e => pow_le_one₀ (abs_nonneg _) e.1)))
    p.shape.defocus.bound

lemma axis (hz : ‖z‖ ≺[ly] 1) :
    |z 0| ^ (J - 1) ≲[ly] f.hard z ^ 2 := by
  have e : Ev (|z 0| ≤ 1) := by aprice [hz, sides z]
  have jd : Ev (D * 2 ≤ J - 1) := by upar
  refine .of_le (.of_forall (by intro; positivity)) ?_
  filter_upwards [p.pieces z, jd, p.shape.two_mul_le, e] with i h j d e
  calc
    _ ≤ |z 0| ^ (2 * f.m * 2) :=
      pow_le_pow_of_le_one (abs_nonneg _) e ((Nat.mul_le_mul_right 2 d).trans j)
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h.2.1 2

lemma radial (hz : ‖z‖ ≺[ly] 1) :
    ‖gradY Ψ z - gradY Ψ (tx (z 0) 0)‖ ≲[ly]
      (f.hard z + hh ^ (1 - 2 * ι)) * ‖sp z‖ := by
  have hx : Ev (‖tx (z 0) (sp z)‖ < r) := by simpa only [tx_sp] using p.inside hz
  have hy : Ev (‖tx (z 0) (0 : V 2)‖ < r) :=
    p.inside (by simp only [norm_tx, Real.norm_eq_abs, norm_zero]; aprice [hz, sides z])
  have h := (p.pair hx hy).1
  simp only [max_eq_left (LensBounds.hard_mono (x := (0 : V 2)) (by simp))] at h
  simp only [sub_zero, tx_sp] at h
  exact h

lemma axis_grad (hz : ‖z‖ ≺[ly] 1) :
    ‖gradY Ψ (tx (z 0) 0)‖ ≲[ly] hh ^ (1 - ι) + f.hard z ^ 2 := by
  have g := p.grad_axis (u := z 0) (by aprice [p.inside hz, sides z])
  ugrow [g, p.axis hz, p.ok.pos]

lemma gap (hz : ‖z‖ ≺[ly] 1)
    (hg : E ^ (1 + haze) ≲[ly] ‖gradY Ψ z‖) :
    E ^ (1 - haze) ≺[ly] f.hard z := by
  intro low
  -- If hardness this low, axis alone can't give the gradient.
  have low₂ : (f.hard z)^2 ≺[bk E] E := by
    ugrow [low.mono p.small.tower, p.small.fdim, p.small.strict, p.small.pos]
  have tiny : ‖gradY Ψ (tx (z 0) 0)‖ ≺[ly] E ^ (1 + haze) := by
    ugrow [(p.axis_grad hz).mono p.small.tower, low₂, p.linear,
      p.small.fdim', p.small.tower]
  have need : E ^ (1 + haze) ≲[ly] (E ^ (1 - haze)) * ‖sp z‖ := by
    have h : hh ^ (1 - 2 * ι) ≲[ly] E ^ (1 - haze) := by
      ugrow [p.quadratic, p.small.fdim, p.small.tower]
    vgrow! [tiny, hg, p.radial hz, low, h]

  -- Forces transverse displacement. One more haze loss makes it pointwise.
  have yy : Ev (E ^ (3 * haze) ≤ ‖sp z‖) := by
    ugrow [need, p.small.pos, p.small.haze_strict]
  have expo : Ev ((3 * haze) * (↑(D - 2) : ℝ) ≤ 0.5) := by upar
  have high : Ev (E ^ (0.5 : ℝ) ≤ f.hard z) := by
    have tau : Ev (E ≤ 1) := by ugrow [p.tiny]
    filter_upwards [p.pieces z, yy, expo, p.shape.degree, p.small.pos, tau] with i h y u d g v
    rw [d] at h
    apply (Real.rpow_le_rpow_of_exponent_ge g v u).trans
    rw [Real.rpow_mul_natCast g.le]
    exact (pow_le_pow_left₀ (Real.rpow_nonneg g.le _) y _).trans h.1
  apply low₂
  ugrow [high, p.small.pos]

variable {x y : Hy (V 3)}

lemma hard_shift (e : ‖x - y‖ ≺[bk E] 1) :
    f.hard x ≲[ly] f.hard y + E := by
  have pp := p.small.pos
  have py := p.shape.hard_nonneg y
  have aux (u v : Hy ℝ) (n : Hy ℕ) (hu : Ev (0 ≤ u)) (hv : Ev (0 ≤ v ^ n))
      (sn : Std YY n) (hn : ∀ m : ℕ, Ev (m ≤ n)) (low : Ev (v ^ n ≤ f.hard y))
      (tiny : v ≺[ly] u → u ≺[bk E] 1) :
      u ^ n ≲[ly] f.hard y + E := by
    by_cases h : u ≲[ly] v
    · exact (h.pow_of_closed (Budget.level_pow sn)).trans
        (.of_le hv ((low.and pp).mono fun g => le_add_of_le_of_nonneg g.1 g.2.le))
    · ugrow [p.small.infinite_pow (tiny h) hu hn, p.small.tower, pp, py]
  have big (m : ℕ) : Ev (m + 2 ≤ f.m) := by
    have b := (Std.const (k := 0) (m+2)).lt_giant (l := 1000) (by decide)
    exact (b.and p.late).mono fun g => g.1.le.trans g.2
  obtain ⟨s, t⟩ := ev_and.mp (p.pieces y)
  obtain ⟨t, d⟩ := ev_and.mp t
  show ‖sp x‖ ^ (f.D - 2) + |x 0| ^ (2 * f.m) + f.defocus ≲[ly] _
  refine .add (.add ?_ ?_)
    (.of_le p.shape.defocus_nonneg ((d.and pp).mono fun g =>
      le_add_of_le_of_nonneg g.1 g.2.le))
  · refine aux _ ‖sp y‖ _ (.of_forall (norm_nonneg _))
      (.of_forall (pow_nonneg (norm_nonneg _) _)) (by ustd [p.shape.stdD]) ?_ s ?_
    · intro m
      filter_upwards [p.shape.degree, p.shape.two_mul_le, big m] with i d h b
      omega
    · intro h
      have q : Ev (‖sp x - sp y‖ ≤ ‖x - y‖) := .of_forall (norm_sp_le (x - y))
      have l : ‖sp x‖ ≲[ly] ‖x - y‖ := by vgrow! [q, h]
      ugrow [l, e, p.small.tower]
  · refine aux _ |y 0| _ (.of_forall (abs_nonneg _))
      (.of_forall (pow_nonneg (abs_nonneg _) _)) (by ustd [p.shape.stdM]) ?_ t ?_
    · intro m
      filter_upwards [big m] with i b
      omega
    · intro h
      have q : Ev (|x 0 - y 0| ≤ ‖x - y‖) := .of_forall (norm_le_pi_norm (x - y) 0)
      have l : |x 0| ≲[ly] ‖x - y‖ := by ugrow [q, h]
      ugrow [l, e, p.small.tower]

lemma pair_aux (hx : ‖x‖ ≺[ly] 1) (hy : ‖y‖ ≺[ly] 1) (e : Ev (y 0 = x 0)) :
    max (f.hard y) (f.hard x) * ‖sp y - sp x‖ ≲[ly]
      ‖gradY Ψ y - gradY Ψ x‖ + hh ^ (1 - 2 * ι) * ‖sp y - sp x‖ := by
  have k : Ev (tx (x 0) (sp y) = y) := e.mono fun e => by rw [← e, tx_sp]
  have b := (p.pair (u := x 0) (x := sp y) (y := sp x)
    ((k.and (p.inside hy)).mono fun g => by rw [g.1]; exact g.2)
    (by simpa only [tx_sp] using p.inside hx)).2
  obtain ⟨c, hc, pc, f⟩ := b
  refine ⟨c, hc, pc, ?_⟩
  filter_upwards [k, f] with i k f
  simpa only [k, tx_sp] using f

variable (hz : ‖z‖ ≺[ly] 1) (low : E ^ (1 - haze) ≺[ly] f.hard z)
include hz low

omit hz in lemma stable (hx : ‖x - z‖ ≺[bk E] 1) :
    f.hard x ≐[ly] f.hard z := by
  have e : E ≺[ly] f.hard z := by ugrow [low, p.small.haze_strict, p.small.pos]
  have hx' : ‖z - x‖ ≺[bk E] 1 := by simpa only [norm_sub_rev] using hx
  ugrow [e, p.hard_shift hx, p.hard_shift hx']

omit hz in lemma quad : hh ^ (1 - 2 * ι) ≺[ly] f.hard z := by
  have e : hh ^ (1 - 2 * ι) ≺[ly] E ^ (1 - haze) := by
    ugrow [p.quadratic, p.small.fdim, p.small.tower]
  ugrow [e, low]

lemma chord (hx : ‖x - z‖ ≺[bk E] 1) (hy : ‖y‖ ≺[ly] 1) (e : Ev (y 0 = x 0)) :
    f.hard z * ‖y - x‖ ≲[ly] ‖gradY Ψ y - gradY Ψ x‖ := by
  have l : f.hard z ≲[ly] max (f.hard y) (f.hard x) :=
    (p.stable low hx).2.trans (.of_le (p.shape.hard_nonneg _) (.of_forall (le_max_right ..)))
  ugrow [p.pair_aux (tiny_of_halo p.small hz hx) hy e, l, p.quad low, transverse e]

lemma grad_upper (hx : ‖x - z‖ ≺[bk E] 1) :
    ‖gradY Ψ x‖ ≲[ly] f.hard z := by
  have g := tiny_of_halo p.small hz hx
  have t := (p.stable low hx).1
  have s : ‖sp x‖ ≲[ly] 1 := by aprice [g, sides x]
  have d : hh ^ (1 - ι) ≲[ly] f.hard z := by
    have d : hh ^ (1 - ι) ≺[ly] E ^ (1 - haze) := by
      ugrow [p.linear, p.small.fdim, p.small.tower]
    ugrow [d, low]
  vgrow! [t, s, d, p.radial g, p.quad low, p.axis_grad g, p.hard_upper g]

omit hz low in lemma all_jet (hx : ‖x‖ ≺[ly] 1) :
    AllJetAt (bk E) 1 (gradY Ψ) x := by
  have h : AllJetAt (bk E) 1 Ψ x := by
    intro n
    have j : Ev (n < J) := (Std.const (k := 0) _).lt_giant (by decide)
    exact ((p.jets x (p.inside hx)).of_le (j.mono fun e => e.le)).mono_budget p.small.tower
  exact AllJetAt.pi (fun i => h.pd i.succ)

lemma jet (hx : ‖x-z‖ ≺[bk E] 1) :
    JetAt (bk E) 3 (f.hard z) (gradY Ψ) x := by
  have fj (y : Hy (V 3)) (hy : ‖y-x‖ ≺[bk E] 1) :=
    p.all_jet (tiny_of_halo p.small hz (Budget.StrictBound.norm_gap_trans hy hx))
  refine ⟨(fj x (by simp only [sub_self]; vgrow []) 3).cd, p.small.of_all ?_⟩
  intro c pc
  have aux (d : ℝ) (pd : 0 < d) (dc : d ≤ c) (ld : d ≤ 1) :
      E ^ c * jnorm 3 (gradY Ψ) x ≲[bk E] f.hard z := by
    have t := (AllJetAt.interp (fun _ hy =>
      (p.grad_upper hz low (Budget.StrictBound.norm_gap_trans hy hx)).mono p.small.tower) fj pd ld 3).bound
    have s := p.small.fdim.2.trans (low.bound.mono p.small.tower)
    simp only [abs_one, Real.one_rpow, mul_one] at t
    aprice [t, s, pd, dc, p.small.strict, p.small.pos]
  exact aux _ (lt_min pc one_pos) (min_le_left ..) (min_le_right ..)

omit low in lemma grip (hg : E ^ (1 + haze) ≲[ly] ‖gradY Ψ z‖) :
    Grip E z Ψ (f.hard z) := by
  have low := p.gap hz hg
  exact ⟨p.small, p.hard_upper hz, low, fun _ => p.jet hz low, fun _ _ => p.chord hz low⟩

end Patch

/-! ## Halo calculus and the full-rank case -/

section
omit [Scale]

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def HaloJet (b : Budget) (A : Hy ℝ) (g : Hy (X → Y)) (x : Hy X) : Prop :=
  ∀ y : Hy X, ‖y-x‖ ≺[b] 1 → JetAt b 3 A g y

variable {b : Budget} {A : Hy ℝ} {g : Hy (X → Y)} {x y c : Hy X}

omit [NormedSpace ℝ X] in
lemma tiny_self : ‖x-x‖ ≺[b] 1 := by simp only [sub_self]; vgrow []

lemma HaloJet.here (h : HaloJet b A g c) : JetAt b 3 A g c := h c tiny_self

lemma HaloJet.lip (h : HaloJet b A g c)
    (hx : ‖x-c‖ ≺[b] 1) (hy : ‖y-c‖ ≺[b] 1) :
    ‖g x-g y‖ ≲[b] A * ‖x-y‖ := by
  refine PB.lip fun z hz => (h z ?_).of_le (ev_const.mpr (by decide))

  have t : ‖z-c‖ ≲[b] ‖x-c‖ + ‖y-c‖ := PB.seg_sub (by ugrow []) (by ugrow []) hz
  ugrow [t, hx, hy]

lemma HaloJet.taylor (h : HaloJet b 1 g c)
    (hx : ‖x-c‖ ≺[b] 1) (hy : ‖y-c‖ ≺[b] 1) :
    ‖g x - g y - fderiv ℝ g c (x-y)‖ ≲[b] (‖x-c‖ + ‖y-c‖) * ‖x-y‖ := by
  simpa only [one_mul] using PB.increment (B := ‖x-c‖ + ‖y-c‖) (x := x) (y := y) (a := c)
    (by ugrow []) (by ugrow [])
    (fun z hz => (h z (by ugrow [hx, hy, hz])).of_le (ev_const.mpr (by decide)))

lemma HaloJet.taylor_iff (h : HaloJet b 1 g c)
    (hx : ‖x-c‖ ≺[b] 1) (hy : ‖y-c‖ ≺[b] 1) :
    ‖x-y‖ ≲[b] ‖g x - g y‖ ↔ ‖x-y‖ ≲[b] ‖fderiv ℝ g c (x-y)‖ := by
  constructor <;> intro e <;> vgrow! [e, h.taylor hx hy, hx, hy]

lemma haloJet_zero (h : ∀ z : Hy X, ‖z‖ ≺[b] 1 → JetAt b 3 A g z) :
    HaloJet b A g 0 := fun z hz => h z (by simpa only [sub_zero] using hz)

end

lemma gearJet (g : Sprocket Ψ) : HaloJet ly 1 (gear Ψ) 0 := by
  refine haloJet_zero fun z hz => ?_

  exact JetAt.add (JetAt.const (by vgrow [])) (JetAt.pd 0
    ((g.jet z hz).of_le (ev_const.mpr (by decide))))

lemma gear_same (g : Sprocket Ψ) (hz : ‖z‖ ≺[ly] 1) : gear Ψ z ≐[ly] 1 := by
  have e : ‖z - 0‖ ≺[ly] 1 := by simpa only [sub_zero]
  vgrow [g.gear, (gearJet g).here.val, (gearJet g).lip e tiny_self, e]

theorem findGrip (h : Active E a) (g : Sprocket Ψ)
    (hz : ‖z‖ ≺[ly] 1) (hg : E ^ (1 + haze) ≲[ly] ‖gradY Ψ z‖) :
    ∃ H : Hy ℝ, Grip E z Ψ H := by
  rcases g.shape with ⟨f, s, l, q⟩ | rank
  · obtain ⟨r, sr, pr, w⟩ := q.patch s h.ok
    have p : Patch E a Ψ f r :=
      { w, h with radius := pr, late := l, size := by ugrow [(sr.map (·⁻¹)).level_bound, pr] }
    exact ⟨_, p.grip hz hg⟩
  have jet (x : Hy (V 3)) (hx : ‖x‖ ≺[ly] 1) : JetAt ly 3 1 (gradY Ψ) x :=
    JetAt.pi (fun i => JetAt.pd i.succ ((g.jet x hx).of_le (ev_const.mpr (by decide))))
  refine ⟨1, h.small, .rfl, ?_, ?_, ?_⟩
  · ugrow [h.small.fdim, h.small.strict, h.small.tower]
  · intro x hx
    exact (jet x (tiny_of_halo h.small hz hx)).mono_budget h.small.tower

  · intro x y hx hy e
    simp only [one_mul]
    apply ((haloJet_zero jet).taylor_iff (by simpa only [sub_zero] using hy)
      (by simpa only [sub_zero] using tiny_of_halo h.small hz hx)).mpr
    obtain ⟨c, b, pc, f⟩ := rank (sp y - sp x)
    refine ⟨c, b, pc, ?_⟩
    filter_upwards [f, e, transverse e] with i f e t
    have k : tx 0 (sp y - sp x) = y - x := by
      rw [← sp_sub, ← show (y - x) 0 = 0 by simp [e], tx_sp]
    rw [k] at f
    rwa [t]

section
omit [Scale]
variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

lemma parts (x y : Hy (X × Y)) :
    Ev (‖x.1 - y.1‖ ≤ ‖x-y‖ ∧ ‖x.2-y.2‖ ≤ ‖x-y‖) :=
  .of_forall ⟨le_max_left .., le_max_right ..⟩

lemma tiny_parts {x y : Hy (X × Y)} {b : Budget} (h : ‖x-y‖ ≺[b] 1) :
    ‖x.1-y.1‖ ≺[b] 1 ∧ ‖x.2-y.2‖ ≺[b] 1 := by
  ugrow [parts x y, h]

end

/-! ## Inversion on a halo -/

section
omit [Scale]

open Topology Module

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Budget} {g : Hy (X → Y)} {c : Hy X}

/-- Map with bounded jet and lower Lipschitz bound from the center. -/
structure Focused (b : Budget) (g : Hy (X → Y)) (c : Hy X) : Prop where
  size : ‖c‖ ≲[b] 1
  jet : HaloJet b 1 g c
  lower (x : Hy X) : ‖x-c‖ ≺[b] 1 → ‖x-c‖ ≲[b] ‖g x - g c‖
  dim : finrank ℝ X = finrank ℝ Y

namespace Focused

variable (h : Focused b g c)
include h

lemma diff (v : Hy X) : ‖v‖ ≲[b] ‖fderiv ℝ g c v‖ := by
  obtain ⟨r, hr, p⟩ := b.exists_eps
  let s : Hy ℝ := r / (1 + ‖v‖)
  have e : s * ‖v‖ ≺[b] 1 := by unfold s; ugrow [hr]
  have q : Ev (0 < s) := by unfold s; ugrow [p]
  have t : ‖c + s • v - c‖ ≺[b] 1 := by
    simp only [add_sub_cancel_left]
    vgrow [e]
  have k := (h.jet.taylor_iff t tiny_self).mp (h.lower _ t)
  simp only [add_sub_cancel_left, map_smul] at k
  vgrow [k, q]

lemma pair {x y : Hy X} (hx : ‖x-c‖ ≺[b] 1) (hy : ‖y-c‖ ≺[b] 1) :
    ‖x-y‖ ≲[b] ‖g x - g y‖ :=
  (h.jet.taylor_iff hx hy).mpr (h.diff _)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

lemma unit : UnitOn b (fderiv ℝ g c) := by
  let L : Hy (X →L[ℝ] Y) := fderiv ℝ g c
  obtain ⟨C, hC, p, e⟩ := b.uniform (fun _ => True) (fun x => ‖x‖)
    (fun x => ‖L x‖) (fun x _ => h.diff x)
  simp only [true_implies, abs_norm] at e
  have i : Ev L.IsInvertible := by
    filter_upwards [e] with n k
    have j : Function.Injective L.toLinearMap := by
      refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
      change L x = 0 at hx
      have a := k x
      rw [hx, norm_zero, mul_zero] at a
      exact norm_eq_zero.mp (a.antisymm (norm_nonneg _))
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨j,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.dim).mp j⟩
      ).toContinuousLinearEquiv, rfl⟩
  refine ⟨i, PB.le (b.bound_one.mpr hC) ?_⟩
  change Ev (‖L.inverse‖ ≤ C)
  filter_upwards [e, i, p] with n k i p
  exact L.inverse.opNorm_le_bound p.le (fun y => by
    simpa only [i.self_apply_inverse] using k (L.inverse y))

omit h [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
abbrev test (f : X → Y) (z : Y × X) := f z.2 - z.1

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
lemma testJet {y : Hy Y} {x : Hy X} (hy : ‖y - g c‖ ≺[b] 1) (hx : ‖x - c‖ ≺[b] 1) :
    JetAt b 3 1 (test g) (y, x) := by
  have i : JetAt b 3 1 (fun z => z) (y, x) := .id (by
    vgrow! [hy, hx, h.size, h.jet.here.val])
  exact (i.snd.comp_left (h.jet _ hx) (.const _)).sub i.fst

lemma solve {y : Hy Y} (hy : ‖y - g c‖ ≺[b] 1) :
    ∃ x : Hy X, Ev (test g (y, x) = 0) ∧ ‖x - c‖ ≺[b] 1 ∧
      UnitOn b (fderiv ℝ (test g) (y, x) ∘L .inr ℝ Y X) := by
  have d : UnitOn b (fderiv ℝ (test g) (g c, c) ∘L .inr ℝ Y X) := by
    refine h.unit.congr ?_
    filter_upwards [(h.testJet tiny_self tiny_self).cd] with n k
    have eq := ((k.differentiableAt (by simp)).hasFDerivAt.comp c
      (hasFDerivAt_prodMk_right (g c) c)).fderiv
    simpa only [Function.comp_def, test, fderiv_sub_const] using eq

  obtain ⟨x, e, k, u⟩ := d.move_root (fun z hz =>
    (h.testJet (tiny_parts hz).1 (tiny_parts hz).2).of_le (ev_const.mpr (by decide)))
    (.of_forall (sub_self _)) hy
  exact ⟨x, e, by ugrow [k, hy], u⟩

omit h [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [NormedSpace ℝ X]
    [NormedSpace ℝ Y] in
lemma pick (g : X → Y) (c : X) (ε : ℝ) (p : 0 < ε) :
    ∃ G : Y → X, ∀ y x, g x - y = 0 → g (G y) - y = 0 ∧ ‖G y - c‖ ≤ ‖x-c‖ + ε := by
  suffices k : ∀ y, ∃ w, ∀ x, g x - y = 0 → g w - y = 0 ∧ ‖w - c‖ ≤ ‖x-c‖ + ε
    from Classical.skolem.mp k
  intro y
  by_cases e : ∃ x, g x - y = 0

  · let s : Set ℝ := (fun x => ‖x-c‖) '' {x | g x - y = 0}
    have m : s.Nonempty := Set.Nonempty.image _ (show {x | g x - y = 0}.Nonempty from e)
    have l : BddBelow s := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, -, rfl⟩
      exact norm_nonneg _
    obtain ⟨_, ⟨w, hw, rfl⟩, k⟩ := exists_lt_of_csInf_lt m
      (show sInf s < sInf s + ε from lt_add_of_pos_right _ p)
    exact ⟨w, fun x hx => ⟨hw, k.le.trans
      (add_le_add_left (csInf_le l ⟨x, hx, rfl⟩) ε)⟩⟩
  · exact ⟨0, fun x hx => (e ⟨x, hx⟩).elim⟩

lemma branch :
    ∃ G : Hy (Y → X), HaloJet b 1 G (g c) ∧
      ∀ y : Hy Y, ‖y-g c‖ ≺[b] 1 → Ev (g (G y) = y) ∧ ‖G y - c‖ ≺[b] 1 := by
  obtain ⟨r, hr, pr⟩ := b.exists_eps
  obtain ⟨G, hG⟩ := ev_exists.mp (pr.mono (pick g c r))
  have root (y : Hy Y) (hy : ‖y-g c‖ ≺[b] 1) :
      Ev (g (G y) = y) ∧ ‖G y - c‖ ≺[b] 1 ∧ UnitOn b (fderiv ℝ (test g) (y, G y) ∘L .inr ℝ Y X) := by
    obtain ⟨x, e, hx, u⟩ := h.solve hy
    have k := (hG.and e).mono (fun t => t.1 y x t.2)
    have q : ‖G y - c‖ ≺[b] 1 := by ugrow [k.right, hx, hr]
    refine ⟨k.left.mono sub_eq_zero.mp, q, u.congr ?_⟩
    obtain ⟨C, -, -, l⟩ := h.pair hx q
    filter_upwards [e, k, l] with i e k l
    rw [sub_eq_zero.mp e, sub_eq_zero.mp k.1] at l
    have e' : x = G y := by simpa [sub_eq_zero] using l
    rw [e']
  refine ⟨G, fun y hy => ?_, fun y hy => ⟨(root y hy).1, (root y hy).2.1⟩⟩
  obtain ⟨ey, q, u⟩ := root y hy
  have near (z : Hy Y) (hz : Ev (z ∈ Metric.ball y r)) : ‖z-g c‖ ≺[b] 1 := by
    simp only [Metric.mem_ball, dist_eq_norm] at hz
    exact Budget.StrictBound.norm_gap_trans (by ugrow [hz, hr]) hy
  have rel : Ev (∀ᶠ z in 𝓝 y, test g (z, G z) = 0) := by
    have e : Ev (∀ z ∈ Metric.ball y r, test g (z, G z) = 0) :=
      ev_forall.mpr fun z => ev_imp.mpr fun hz =>
        (root z (near z hz)).1.mono sub_eq_zero.mpr
    filter_upwards [pr, e] with i p k
    exact Eventually.mono (Metric.ball_mem_nhds y p) k
  have cont : Ev (ContinuousAt G y) := by
    obtain ⟨C, -, -, l⟩ := b.uniform (· ∈ Metric.ball y r) (fun z => ‖G z - G y‖)
      (fun z => ‖z-y‖) fun z hz => by
        obtain ⟨ez, qz, -⟩ := root z (near z hz)
        exact (h.pair qz q).trans (.of_ev_eq ((ez.and ey).mono fun k => by rw [k.1, k.2]))
    simp only [abs_norm] at l
    filter_upwards [pr, l] with i p k
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.mono (Metric.ball_mem_nhds y p) k) ?_
    have hct : Continuous (fun z => C * ‖z-y‖) :=
      continuous_const.mul (continuous_id'.sub continuous_const).norm
    simpa using hct.tendsto y

  have j := (h.testJet hy q).implicit (g := G) (k := 3) (by decide) u cont rel
  have v : ‖G y‖ ≲[b] 1 := by vgrow! [h.size, q]
  simpa only [sub_add_cancel] using j.add (JetAt.const v)

end Focused
end

/-! ## Normalized chart -/

abbrev Inside := V 3 × Side
abbrev Outside := (ℝ × Side) × V 2

def pull (l : Flare) (Ψ : V 3 → ℝ) (x : Inside) :=
  gear Ψ x.1 • l.d x

def slip (l : Flare) (Ψ : V 3 → ℝ) (x : Inside) :=
  gradY Ψ x.1 - pull l Ψ x

def tone (l : Flare) (x : Inside) :=
  l.A (x.1 0) + l.δ x

def chart (l : Flare) (Ψ : V 3 → ℝ) (H : ℝ) (x : Inside) : Outside :=
  ((tone l x, x.2), H⁻¹ • slip l Ψ x)

def base (w : BP) := (w.1.1, w.2)

/-- Hypotheses on the common mixed-data patch. -/
structure Range (E a : Hy ℝ) (l : Hy Flare) (Ψ : Hy (V 3 → ℝ)) (q : Hy Side) : Prop
    extends Active E a where
  fades : Fades E q l
  sprocket : Sprocket Ψ
  size : ‖q‖ ≲[ly] 1

variable {l : Hy Flare} {q : Hy Side} {w : Hy BP}

/-- Record of a sample occurring through this patch. -/
structure Contact (a : Hy ℝ) (l : Hy Flare) (Ψ : Hy (V 3 → ℝ)) (q : Hy Side)
    (w : Hy BP) (x : Hy Inside) : Prop where
  near : ‖x - (0, q)‖ ≺[ly] 1
  pin : ‖base w - (tone l x, x.2)‖ ≲[sub] hh ^ a
  error : ‖w.1.2 - l.p x‖ ≲[sub] hh ^ a
  slip : ‖slip l Ψ x‖ ≲[sub] hh ^ a

namespace Range

variable (p : Range E a l Ψ q) {x c : Hy Inside}

omit [Scale] in lemma small_z (hx : ‖x - (0, q)‖ ≺[ly] 1) : ‖x.1‖ ≺[ly] 1 := by
  simpa only [sub_zero] using (tiny_parts hx).1

omit [Scale] in lemma small_u (hx : ‖x - (0, q)‖ ≺[ly] 1) : x.1 0 ≺[ly] 1 := by
  vgrow [small_z hx]

omit [Scale] in lemma mvt (g : ℝ → ℝ) (u v : ℝ)
    (h : ∀ t ∈ Set.uIcc u v, DifferentiableAt ℝ g t) :
    ∃ t ∈ Set.uIcc u v, g u - g v = deriv g t * (u-v) := by
  have aux (a b : ℝ) (e : a < b) (d : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ g t) :
      ∃ t ∈ Set.uIcc a b, g b - g a = deriv g t * (b-a) := by
    rw [Set.uIcc_of_le e.le] at d ⊢
    obtain ⟨t, m, k⟩ := exists_deriv_eq_slope g e
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (Set.Ioo_subset_Icc_self ht)).differentiableWithinAt)
    exact ⟨t, Set.Ioo_subset_Icc_self m, ((eq_div_iff (sub_ne_zero.mpr e.ne')).mp k).symm⟩

  rcases lt_trichotomy u v with e | rfl | e
  · obtain ⟨t, m, k⟩ := aux u v e h
    exact ⟨t, m, by rw [← neg_sub (g v), k, ← mul_neg, neg_sub]⟩
  · exact ⟨u, Set.left_mem_uIcc, by simp⟩
  · rw [Set.uIcc_comm] at h ⊢
    exact aux v u e h

include p

lemma scalar {u v : Hy ℝ} (hu : u ≺[ly] 1) (hv : v ≺[ly] 1) :
    u - v ≲[bk E] l.A u - l.A v := by
  have tiny (t : Hy ℝ) (ht : Ev (t ∈ Set.uIcc u v)) : t ≺[ly] 1 := by
    change Ev (min u v ≤ t ∧ t ≤ max u v) at ht
    aprice [ht, hu, hv]
  have d : Ev (∀ t ∈ Set.uIcc u v, DifferentiableAt ℝ l.A t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      (p.fades.scalar t (tiny t ht)).1.cd.mono fun e => e.differentiableAt (by simp)
  obtain ⟨t, k⟩ := ev_exists.mp (d.mono (mvt l.A u v))
  have e := (p.fades.scalar t (tiny t k.left)).2
  ugrow [k.right, e.mono p.small.tower, p.small.refocus]

lemma slim (hx : ‖x - (0, q)‖ ≺[ly] 1) : ‖x‖ ≲[ly] 1 := by
  vgrow! [hx, p.size]

lemma jet_d (hx : ‖x - (0, q)‖ ≺[ly] 1) :
    JetAt ly 3 (E ^ (1 - haze)) l.d x ∧ E ^ (1 + haze) ≲[ly] ‖l.d x‖ :=
  (p.fades.chart x.1 x.2 (small_z hx) (tiny_parts hx).2).2.2

lemma jet_p : HaloJet ly (E ^ (1 - haze)) l.p (0, q) :=
  fun x hx => (p.fades.chart x.1 x.2 (small_z hx) (tiny_parts hx).2).2.1

lemma jet_δ : HaloJet ly (E ^ (1 - haze)) l.δ (0, q) :=
  fun x hx => (p.fades.chart x.1 x.2 (small_z hx) (tiny_parts hx).2).1

lemma jet_pull : HaloJet ly (E ^ (1 - haze)) (pull l Ψ) (0, q) := by
  intro x hx
  have i : JetAt ly 3 1 (fun x => x) x := .id (p.slim hx)
  have j := i.fst.comp_left (gearJet p.sprocket x.1 (by simpa using small_z hx)) (.const _)
  exact (j.smul (p.jet_d hx).1 (.const _)).mono (by ugrow [])

lemma jet_tone (hx : ‖x - (0, q)‖ ≺[ly] 1) :
    JetAt (bk E) 3 1 (tone l) x := by
  have i : JetAt ly 3 1 (fun x => x) x := .id (p.slim hx)
  have j := (i.fst.apply 0).comp_left (p.fades.scalar _ (small_u hx)).1 (.const _)
  exact ((j.mono_budget p.small.tower).mono p.small.bright.1).add
    (((p.jet_δ x hx).mono_budget p.small.tower).mono
      (p.small.fdim.1.trans p.small.strict.bound))

lemma grip (r : Contact a l Ψ q w c) :
    ∃ H : Hy ℝ, Grip E c.1 Ψ H := by
  refine findGrip p.toActive p.sprocket (small_z r.near) ?_
  have err : ‖slip l Ψ c‖ ≺[ly] E ^ (1 + haze) := by
    ugrow [p.import_residual r.slip, p.strict_residual, p.small.fdim', p.small.tower]
  unfold slip pull at err
  vgrow! [err, (p.jet_d r.near).2, gear_same p.sprocket (small_z r.near)]

lemma still (hc : ‖c - (0, q)‖ ≺[ly] 1) (hx : ‖x-c‖ ≺[bk E] 1) :
    ‖x-(0, q)‖ ≺[ly] 1 := Budget.StrictBound.norm_gap_trans (by ugrow [hx, p.small.tower]) hc

lemma post (hc : ‖c - (0, q)‖ ≺[ly] 1) :
    HaloJet (bk E) E l.p c :=
  fun x hx => ((p.jet_p x (p.still hc hx)).mono_budget p.small.tower).mono p.small.fdim.1

variable {H : Hy ℝ} (g : Grip E c.1 Ψ H)
include g

lemma jet (hc : ‖c - (0, q)‖ ≺[ly] 1) :
    HaloJet (bk E) 1 (chart l Ψ H) c := by
  intro x hx
  have t := p.still hc hx
  have i : JetAt (bk E) 3 1 (fun x => x) x := .id ((p.slim t).mono p.small.tower)
  refine ((p.jet_tone t).prodMk i.snd).prodMk ?_
  have j : JetAt (bk E) 3 H (slip l Ψ) x :=
    (i.fst.comp_left (g.jet _ (tiny_parts hx).1) (.const _)).sub
      (((p.jet_pull x t).mono g.lower.bound).mono_budget p.small.tower)
  exact (j.const_smul .rfl).mono (by ugrow [])

omit p g [Scale] in
lemma spread (x c : Hy Inside) :
    Ev (‖tone l x - tone l c‖ ≤ ‖chart l Ψ H x - chart l Ψ H c‖ ∧
      ‖x.2 - c.2‖ ≤ ‖chart l Ψ H x - chart l Ψ H c‖ ∧
      |H⁻¹| * ‖slip l Ψ x - slip l Ψ c‖ ≤ ‖chart l Ψ H x - chart l Ψ H c‖) := by
  refine .of_forall ?_
  intro
  simp only [chart, Prod.mk_sub_mk, Prod.norm_def, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact ⟨le_trans (le_max_left ..) (le_max_left ..),
    le_trans (le_max_right ..) (le_max_left ..), le_max_right ..⟩

/-- Lower bound for mixed-data coordinates, even to the outer halo.
We need both budgets here. -/
lemma chord (hc : ‖c - (0, q)‖ ≺[ly] 1) (hx : ‖x - (0, q)‖ ≺[ly] 1) :
    ‖x-c‖ ≲[bk E] ‖chart l Ψ H x - chart l Ψ H c‖ := by
  by_contra hb
  have bad : ‖chart l Ψ H x - chart l Ψ H c‖ ≺[bk E] ‖x-c‖ := hb
  have span := spread (l := l) (Ψ := Ψ) (H := H) x c
  have qsmall : ‖x.2 - c.2‖ ≺[ly] ‖x-c‖ := by ugrow [span.right.left, bad, p.small.tower]
  have usmall : x.1 0 - c.1 0 ≺[bk E] ‖x-c‖ := by
    have e : tone l x - tone l c ≺[bk E] ‖x-c‖ := by ugrow [span.left, bad]
    have k : Ev (tone l x - tone l c =
        l.A (x.1 0) - l.A (c.1 0) + (l.δ x - l.δ c)) :=
      .of_forall (by intro; unfold tone; abel)
    ugrow [e, k, (p.jet_δ.lip hx hc).mono p.small.tower, p.small.fdim, p.small.strict,
      p.scalar (small_u hx) (small_u hc)]
  have slips : ‖slip l Ψ x - slip l Ψ c‖ ≺[ly] H * ‖x-c‖ := by
    ugrow [span.right.right, bad, g.lower, p.small.tower]

  have tiny : ‖gradY Ψ x.1 - gradY Ψ c.1‖ ≺[ly] H * ‖x-c‖ := by
    have k : Ev (gradY Ψ x.1 - gradY Ψ c.1 =
        (slip l Ψ x - slip l Ψ c) + (pull l Ψ x - pull l Ψ c)) :=
      .of_forall (by intro; unfold slip; abel)
    -- Strict comparison back at YY: pull increments smaller too.
    vgrow [slips, k, p.jet_pull.lip hx hc, g.lower]
  let z : Hy (V 3) := tx (x.1 0) (sp c.1)
  have short : ‖z - c.1‖ ≺[bk E] ‖x-c‖ := by
    have k : Ev (‖z - c.1‖ = |x.1 0 - c.1 0|) := by
      refine .of_forall ?_
      intro
      have e := norm_tx (x.1 0 - c.1 0) (sp c.1 - sp c.1)
      rw [tx_sub, tx_sp] at e
      simpa [z] using e
    ugrow [usmall, k]
  have hz : ‖z - c.1‖ ≺[bk E] 1 := by
    vgrow [short, p.small.tower, p.slim hx, p.slim hc]
  have tiny₂ : ‖gradY Ψ z - gradY Ψ c.1‖ ≺[ly] H * ‖x-c‖ := by
    ugrow [HaloJet.lip g.jet hz tiny_self, short, p.small.tower, g.lower]
  have t : ‖x.1-z‖ ≺[ly] ‖x-c‖ := by
    ugrow [tiny.norm_gap_trans tiny₂.norm_gap_symm, g.pair z x.1 hz (small_z hx) (.of_forall rfl)]

  have t₁ : ‖x.1-c.1‖ ≺[ly] ‖x-c‖ := by
    exact t.norm_gap_trans (short.antitone p.small.tower)
  have eq : Ev (‖x-c‖ = max ‖x.1-c.1‖ ‖x.2-c.2‖) := .of_forall rfl
  aprice [eq, t₁, qsmall]

lemma focus (hc : ‖c - (0, q)‖ ≺[ly] 1) :
    Focused (bk E) (chart l Ψ H) c :=
  ⟨(p.slim hc).mono p.small.tower, p.jet g hc, fun _ hx => p.chord g hc (p.still hc hx),
    by simp [Inside, Outside, V]⟩

lemma close (r : Contact a l Ψ q w x) :
    ‖(base w, 0) - chart l Ψ H x‖ ≲[bk E] H⁻¹ * residual a := by
  have k := p.import_residual r.pin
  have h : residual a ≲[bk E] H⁻¹ * residual a := by
    ugrow [g.lower, g.upper, p.small.tower]
  unfold chart
  exact Budget.Bound.max (k.trans h) (show ‖0 - H⁻¹ • slip l Ψ x‖ ≲[bk E] _ by
    vgrow [p.import_residual r.slip])

lemma tiny_chart (r : Contact a l Ψ q w x) :
    ‖(base w, 0) - chart l Ψ H x‖ ≺[bk E] 1 := by
  ugrow [p.close g r, p.strict_residual, g.lower']

end Range

/-- A local graph of size E (working budget), fitting through
the required accuracy at further nearby terminal samples
that satisfy the common cut equations. -/
lemma Range.map (p : Range E a l Ψ q)
    {c : Hy Inside} (r : Contact a l Ψ q w c) :
    ∃ G : Hy (ℝ × Side → Side), HaloJet (bk E) E G (base w) ∧
      ∀ w' : Hy BP, ‖base w' - base w‖ ≺[bk E] 1 →
      ∀ x : Hy Inside, Contact a l Ψ q w' x →
        ‖w'.1.2 - G (base w')‖ ≲[sub] hh ^ (a - 0.011) := by
  obtain ⟨H, g⟩ := p.grip r
  have h := p.focus g r.near
  obtain ⟨R, j, solve⟩ := h.branch

  have post := p.post r.near
  have tiny (u : Hy (ℝ × Side)) (hu : ‖u-base w‖ ≺[bk E] 1) :
      ‖(u, 0) - chart l Ψ H c‖ ≺[bk E] 1 := by
    apply Budget.StrictBound.norm_gap_trans _ (p.tiny_chart g r)
    simp only [Prod.mk_sub_mk]
    vgrow [hu]
  refine ⟨fun u => l.p (R (u, 0)), fun u hu => ?_, fun w' hw x k => ?_⟩
  · have i : JetAt (bk E) 3 1 (fun u => (u, (0 : V 2))) u :=
      (JetAt.id (by vgrow! [tiny u hu, h.jet.here.val])).prodMk JetAt.zero
    have ir := i.comp_left (j _ (tiny u hu)) (.const _)
    exact ir.comp_left (post _ (solve _ (tiny u hu)).2) (.const _)
  · have tx := tiny _ hw
    obtain ⟨ey, ty⟩ := solve _ tx
    have near : ‖x-c‖ ≺[bk E] 1 := by
      have e := p.tiny_chart g k
      have t : ‖chart l Ψ H x - (base w', 0)‖ ≺[bk E] 1 := by
        simpa only [norm_sub_rev] using e
      ugrow [p.chord g r.near k.near, Budget.StrictBound.norm_gap_trans t tx]

    have d : ‖R (base w', 0) - x‖ ≲[bk E] H⁻¹ * residual a :=
      (h.pair ty near).trans (.trans (.of_ev_eq (ey.mono fun e => by rw [e])) (p.close g k))
    apply p.export_residual
    have e : ‖l.p x - l.p (R (base w', 0))‖ ≲[bk E] residual a := by
      simpa only [norm_sub_rev] using (post.lip ty near).trans
        (show _ ≲[bk E] residual a by ugrow [d, g.lower'])
    exact (p.import_residual k.error).norm_gap_trans e

/-! ## Patching finitely many samples -/

abbrev FilmGraph := ℝ × Side → Side

def Faint (G : Hy FilmGraph) : Prop :=
  ∀ x : Hy (ℝ × Side), Ev (ContDiffAt ℝ (3:ℕ) G x) ∧ jnorm 3 G x ≺[ly] 1

def Fits (a : Hy ℝ) (G : Hy FilmGraph) (w : Hy BP) : Prop :=
  ‖w.1.2 - G (base w)‖ ≲[sub] hh ^ (a - 0.011)

/-- Membership of a terminal base point in a patch. -/
def Within (r : Hy ℝ) (w w' : Hy BP) : Prop :=
  ‖base w' - base w‖ ≺[ly] r

section
omit [Scale]

lemma Faint.zero : Faint (fun _ => 0) := by
  intro x
  have j : JetAt ly 3 0 (fun _ => (0 : Side)) x := .zero
  exact ⟨j.cd, by ugrow [j.bound]⟩

lemma Faint.add {G F : Hy FilmGraph} (g : Faint G) (f : Faint F) : Faint (G + F) := by
  intro x
  have j : JetAt ly 3 (|jnorm 3 G x| + |jnorm 3 F x|) (G + F) x :=
    JetAt.add ⟨(g x).1, by ugrow []⟩ ⟨(f x).1, by ugrow []⟩
  exact ⟨j.cd, by ugrow [j.bound, (g x).2, (f x).2]⟩

lemma scaleCompose {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Budget} {m : Hy ℝ} {f : Hy (X → X)} {g : Hy (X → ℝ)} {x : Hy X}
    (p : 1 ≲[b] m) (hf : JetAt b 3 m f x) (hg : JetAt b 3 1 g (f x)) :
    JetAt b 3 (m^3) (g ∘ f) x := by
  have l := (Budget.Bound.const (Nat.factorial 3)).mul_left hg.bound
  apply JetAt.of_bound (l.mul_left ((p.max hf.bound).pow 3))
  filter_upwards [hg.cd, hf.cd] with i a b
  exact ⟨a.comp _ b, jnorm_comp a b⟩

lemma mask {c : Hy (ℝ × Side)} {G : Hy FilmGraph} {d : Hy ℝ}
    (s : Small E) (h : HaloJet (bk E) E G c)
    (lo : Ev (E ^ (0.02 : ℝ) ≤ d)) (hi : Ev (d ≤ E ^ (0.01 : ℝ))) :
    ∃ F : Hy FilmGraph, Faint F ∧ ∀ x : Hy (ℝ × Side),
      (Ev (‖x-c‖ ≤ d) → Ev (F x = G x)) ∧ (Ev (2*d ≤ ‖x-c‖) → Ev (F x = 0)) := by
  let χ : ContDiffBump (0 : ℝ × Side) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let k : Hy ((ℝ × Side) → ℝ × Side) := fun x => d⁻¹ • (x - c)
  have pos : Ev (0 < d) := by ugrow [lo, s.pos]
  have tiny : d ≺[bk E] 1 := by ugrow [pos, hi, s.pos, s.strict]
  refine ⟨fun x => χ (k x) • G x, ?_, ?_⟩
  · intro x
    have j : JetAt (bk E) 3 ((d⁻¹)^3 * E) (fun x => χ (k x) • G x) x := by
      by_cases b : Ev (‖k x‖ ≤ 2)
      · have span : ‖x-c‖ ≺[bk E] 1 := by
          unfold k at b
          vgrow [b, pos, tiny]
        have ja : JetAt (bk E) 3 1 (fun x => x - c) x :=
          JetAt.affine_of_val (L := ContinuousLinearMap.id ℝ _) (.const _) span.bound

        have jk : JetAt (bk E) 3 d⁻¹ k x :=
          (ja.const_smul .rfl).mono (by ugrow [])
        have jc : JetAt (bk E) 3 1 χ (k x) :=
          JetAt.of_compact (isCompact_closedBall 0 2) (fun _ _ => by
            simpa using (χ.contDiff (n := 3)).contDiffAt) (by simpa using b)
        have jm : JetAt (bk E) 3 ((d⁻¹)^3) (fun x => χ (k x)) x :=
          scaleCompose (g := χ) (f := k) (by ugrow [pos, tiny]) jk jc
        exact jm.smul (h x span) (.const _)
      · apply JetAt.zero.congr
        filter_upwards [ev_not.mpr b] with i b
        have hc : ContinuousAt k x :=
          by unfold k; fun_prop
        filter_upwards [hc.norm.eventually (le_mem_nhds (not_le.mp b))] with y e
        rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact e), zero_smul]
    exact ⟨j.cd, by ugrow [s.strict, j.bound, lo, s.pos, s.tower]⟩
  · intro x
    constructor
    · intro e
      filter_upwards [e, pos] with i e pos
      rw [χ.one_of_mem_closedBall _, one_smul]
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos]
      simpa [χ] using e

    · intro e
      filter_upwards [e, pos] with i e pos
      rw [χ.zero_of_le_dist _, zero_smul]
      rw [dist_zero_right]
      simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), le_inv_mul_iff₀ pos]
      simpa [χ, mul_comm] using e

lemma max_index {I : Type*} {s : Finset I} (n : s.Nonempty) (r : I → Hy ℝ) :
    ∃ i ∈ s, ∀ j ∈ s, Ev (r j ≤ r i) := by
  let : Nonempty I := ⟨n.choose⟩
  have e : Ev (∃ i ∈ s, ∀ j ∈ s, r j ≤ r i) :=
    .of_forall (s.exists_max_image _ n)
  obtain ⟨i, k⟩ := ev_exists.mp e
  obtain ⟨i₀, f⟩ := std_zero_iff.mp ((Std.const (k := 0) (s : Set I)).of_mem_finite
    (.of_forall s.finite_toSet) k.left)
  have h : Ev (i₀ ∈ s ∧ ∀ j ∈ s, r j ≤ r i₀) := (k.and f).mono fun t => by
    rw [← t.2]; exact t.1
  exact ⟨i₀, ev_const.mp h.left, fun j m => h.right.mono (fun t => t j m)⟩

lemma Within.self (w : Hy BP) (pr : Ev (0 < r)) : Within r w w := by
  unfold Within
  simp only [sub_self]
  vgrow [pr]

lemma Within.fuse {u v : Hy BP} {r' : Hy ℝ}
    (h : Within r w v) (g : Within r' u v) (e : Ev (0 < r' ∧ r' ≤ r)) : Within r w u := by
  unfold Within at *
  exact ((g.trans_bound (by ugrow [e])).norm_gap_symm).norm_gap_trans h

end

lemma Fits.change {F G : Hy FilmGraph} (h : Fits a G w) (e : Ev (G (base w) = F (base w))) :
    Fits a F w := .trans (.of_ev_eq (e.mono fun e => by dsimp only; rw [e])) h

variable {I : Type*} {v : I → Hy BP} {s : Finset I}

/-- Patch based at a sample not already fitted at zero. -/
def Layer (a : Hy ℝ) (v : I → Hy BP) (s : Finset I) (i : I) (r : Hy ℝ) : Prop :=
  Ev (0 < r) ∧ ∃ F : Hy FilmGraph, Faint F ∧ ∀ j ∈ s,
    (Within r (v i) (v j) → Fits a F (v j)) ∧
    (¬ Within r (v i) (v j) → Ev (F (base (v j)) = 0))

lemma layer {i : I} (m : i ∈ s) {G : Hy FilmGraph}
    (h : Small E) (j : HaloJet (bk E) E G (base (v i)))
    (cover : ∀ n ∈ s, Within (E ^ (0.01 : ℝ)) (v i) (v n) → Fits a G (v n)) :
    ∃ r : Hy ℝ, Layer a v s i r := by
  classical
  let r : Hy ℝ := E ^ (0.01 : ℝ)
  have pr : Ev (0 < r) := h.pos.mono fun e => Real.rpow_pos_of_pos e _
  let t := s.filter (fun n => Within r (v i) (v n))
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨m, Within.self _ pr⟩⟩
  obtain ⟨n, u, l⟩ := max_index ht (fun k => ‖base (v k) - base (v i)‖)
  have e : ‖base (v n) - base (v i)‖ ≺[ly] r := (Finset.mem_filter.mp u).2
  let d : Hy ℝ := ‖base (v n) - base (v i)‖ + E ^ (0.02 : ℝ)
  have lo : Ev (E ^ (0.02 : ℝ) ≤ d) := .of_forall (le_add_of_nonneg_left (norm_nonneg _))
  have g : d ≺[ly] r := by
    unfold d
    unfold r at e ⊢
    ugrow [e, h.pos, h.tiny]
  have hi : Ev (d ≤ r) := by ugrow [g, pr]
  obtain ⟨F, f, k⟩ := mask h j lo hi

  refine ⟨r, pr, F, f, fun j mj => ⟨fun near => (cover j mj near).change ?_, fun far => (k _).2 ?_⟩⟩
  · have le := l j (Finset.mem_filter.mpr ⟨mj, near⟩)
    have q : Ev (‖base (v j) - base (v i)‖ ≤ d) := by
      filter_upwards [le, h.pos] with n le p
      exact le_add_of_le_of_nonneg le (Real.rpow_nonneg p.le _)
    exact ((k _).1 q).mono fun e => e.symm
  · unfold Within at far
    ugrow [far, g, pr]

lemma get_layer (ok : Scale.Ok) (upper : Ev (a ≤ 0.32))
    {W : Hy BP → Prop} (neg : Negative a q W) (size : ‖q‖ ≲[ly] 1)
    (all : ∀ i ∈ s, W (v i) ∧ ‖(v i).2 - q‖ ≺[ly] 1)
    {i : I} (m : i ∈ s) (high : ¬ Fits a 0 (v i)) :
    ∃ r : Hy ℝ, Layer a v s i r := by
  rcases neg _ (all _ m).1 with low | ⟨E, l, Ψ, lower, tiny, fade, gear, develop⟩
  · exact (high (by simpa only [Fits, Pi.zero_apply, sub_zero] using low)).elim
  have p : Range E a l Ψ q := ⟨⟨ok, upper, tiny, lower⟩, fade, gear, size⟩

  let r : Hy ℝ := E ^ (0.01 : ℝ)
  have pr : Ev (0 < r) := p.small.pos.mono fun e => Real.rpow_pos_of_pos e _
  have contact (n : I) (u : n ∈ s) (near : Within r (v i) (v n)) :
      ∃ x : Hy Inside, Contact a l Ψ q (v n) x := by
    have span : (v n).1.1 - (v i).1.1 ≲[ly] E ^ (0.001 : ℝ) := by
      unfold Within r at near
      have t : Ev (‖(v n).1.1 - (v i).1.1‖ ≤ ‖base (v n) - base (v i)‖) :=
        (parts (base (v n)) (base (v i))).left
      ugrow [t, near, p.small.pos, tiny]
    obtain ⟨z, g, ⟨f, e⟩, k⟩ := develop _ (all _ u).1 span
    refine ⟨(z, (v n).2), ?_, ?_, e, k⟩
    · simp only [Prod.mk_sub_mk, sub_zero]
      vgrow [g, (all _ u).2]
    · simp only [base, tone, Prod.mk_sub_mk, sub_self]
      vgrow [f]
  obtain ⟨c, t⟩ := contact i m (Within.self _ pr)
  obtain ⟨G, j, h⟩ := p.map t
  refine layer m p.small j (fun n u near => ?_)
  obtain ⟨x, k⟩ := contact n u near
  refine h _ ?_ _ k
  ugrow [(show ‖base (v n)-base (v i)‖ ≺[ly] E ^ (0.01 : ℝ) from near).bound.mono p.small.tower,
    p.small.strict, p.small.pos]

lemma patch (r : I → Hy ℝ) (t : Finset I) (ts : t ⊆ s)
    (h : ∀ i ∈ t, Layer a v s i (r i)) :
    ∃ F : Hy FilmGraph, Faint F ∧ ∀ j ∈ s,
      ((∃ i ∈ t, Within (r i) (v i) (v j)) → Fits a F (v j)) ∧
      ((∀ i ∈ t, ¬ Within (r i) (v i) (v j)) → Ev (F (base (v j)) = 0)) := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|nt
    · exact ⟨0, Faint.zero, fun j _ => ⟨by simp, fun _ => .of_forall rfl⟩⟩
    obtain ⟨i, m, e⟩ := max_index nt r
    obtain ⟨p, F, f, d⟩ := h i m
    let u := t.filter fun n => ¬ Within (r i) (v i) (v n)
    have lt : u ⊂ t :=
      ⟨Finset.filter_subset .., fun b => (Finset.mem_filter.mp (b m)).2 (Within.self _ p)⟩
    obtain ⟨G, g, k⟩ := ih u lt (lt.1.trans ts) (fun n a => h n (lt.1 a))
    refine ⟨F+G, f.add g, fun j mj => ⟨?_, ?_⟩⟩
    · rintro ⟨n, mn, b⟩
      by_cases ht : Within (r i) (v i) (v j)

      · apply ((d j mj).1 ht).change
        have z := (k j mj).2 (fun n m r => (Finset.mem_filter.mp m).2
          (ht.fuse r ((h _ (lt.1 m)).1.and (e _ (lt.1 m)))))
        filter_upwards [z] with i z
        rw [Pi.add_apply, z, add_zero]
      · have un : n ∈ u := by
          have rev : Within (r n) (v j) (v n) := by simpa only [Within, norm_sub_rev] using b
          exact Finset.mem_filter.mpr ⟨mn, fun q => ht (q.fuse rev ((h n mn).1.and (e n mn)))⟩
        apply ((k j mj).1 ⟨n, un, b⟩).change
        filter_upwards [(d j mj).2 ht] with i z
        rw [Pi.add_apply, z, zero_add]
    · intro far
      filter_upwards [(d j mj).2 (far i m), (k j mj).2 (fun n a => far n (lt.1 a))]
        with i z e
      rw [Pi.add_apply, z, e, add_zero]

/-- Finite-sample film correction. The film can be taken through
the samples within the required accuracy, using a globally C³,
C³-small graph perturbation in seam coordinates. -/
theorem graph (ok : Scale.Ok) (upper : Ev (a ≤ 0.32))
    {W : Hy BP → Prop} (neg : Negative a q W) (size : ‖q‖ ≲[ly] 1)
    (all : ∀ i ∈ s, W (v i) ∧ ‖(v i).2 - q‖ ≺[ly] 1) :
    ∃ G : Hy FilmGraph, Faint G ∧ ∀ i ∈ s, Fits a G (v i) := by
  classical
  let t := s.filter fun i => ¬ Fits a 0 (v i)
  have e (i : I) : ∃ r : Hy ℝ, i ∈ t → Layer a v s i r := by
    by_cases m : i ∈ t
    · obtain ⟨n, h⟩ := Finset.mem_filter.mp m
      obtain ⟨r, f⟩ := get_layer ok upper neg size all n h
      exact ⟨r, fun _ => f⟩
    · exact ⟨0, fun n => (m n).elim⟩
  obtain ⟨r, h⟩ := Classical.skolem.mp e
  obtain ⟨G, g, k⟩ := patch r t (Finset.filter_subset ..) h
  refine ⟨G, g, fun j mj => ?_⟩
  by_cases far : ∀ i ∈ t, ¬ Within (r i) (v i) (v j)
  · have f : Fits a 0 (v j) := by
      by_contra h'
      have m : j ∈ t := Finset.mem_filter.mpr ⟨mj, h'⟩
      exact far j m (Within.self _ (h j m).1)
    exact f.change (((k j mj).2 far).mono fun e => e.symm)

  · apply (k j mj).1
    push Not at far
    exact far

end

/-!
# Gate incidence

Use the corrected films from above to pass from limiting
to actual exclusion in a pin view.
-/

section
open SmoothBranching.Extensions

open Ultra Param Code Generic _root_.Filter Bichar
open Hb (Wing BP)
open scoped FastInstances FastInstances.Normed Topology

local notation "ly" => Budget.level YY

lemma ev_lt {a b : Hy ℝ} (h : a ≺[ly] 1) (s : Std YY b) (p : Ev (0 < b)) : Ev (a < b) :=
  (Budget.infinitesimal_level_iff.mp h b s p).mono fun e => (le_abs_self _).trans_lt e

lemma ev_le {a b : Hy ℝ} (h : a ≺[ly] 1) (s : Std YY b) (p : Ev (0 < b)) : Ev (a ≤ b) :=
  (ev_lt h s p).mono le_of_lt

lemma ev_all {ι : Type} [Finite ι] {P : Hy (ι → Prop)} (h : ∀ i : ι, Ev (P i)) :
    Ev (∀ i, P i) := eventually_all.mpr h

lemma std_fin {ι X : Type} [Finite ι] {f : Hy (ι → X)}
    (s : ∀ i, Std YY (f i)) : Std YY f := by
  have t := fun i => std_iff.mp (s i)
  obtain ⟨y, h⟩ := Classical.skolem.mp t
  refine ⟨fun i => y i, ?_, fun a b e => funext fun i => (h i).2 a b e⟩
  have e : Ev (∀ i, f i = y i) := ev_all fun i => (h i).1
  exact e.mono fun e => funext e

/-! ## Smooth convergence through the graph correction -/

abbrev Display := Wing → V 3 × V 4

def record (G : FilmGraph) (w : Wing) : BP :=
  ((w.1, G w), w.2)

def Screen (d : Hy Scene) (s : Hy Shot) (F : Hy Display) :=
  ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧
    Ev (TendsCOn 3 (onFiber YY) @F (d.film s) (Metric.closedBall s.wing r))

lemma index_halo : InHalo YY (onFiber YY) inferInstance :=
  ⟨std_onFiber, (fiber_near std_onFiber).mp (.of_forall (by intro; exact tendsto_id))⟩

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma halo_jet {F F₀ : Hy (X → Y)} {x y : Hy X}
    (n : NearStd YY x y) (s : Std YY F₀) (h : Ev (TendsCAt 3 (onFiber YY) @F F₀ x)) :
    NearStdJet YY 3 F₀ x F y :=
  index_halo.nearJet (.const 3) (.const (@F)) s n h

lemma uniform_jet {l : Filter UIdx} {G : Hy (X → Y)}
    (cd : ∀ᶠ i in l, ∀ x, ContDiffAt ℝ (3 : ℕ) (@G i) x)
    (tiny : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, jnorm 3 (@G i) x < ε) :
    ∀ x, TendsCAt 3 l @G 0 x := by
  refine fun x => ⟨contDiffAt_const, fun hk _ => ?_, fun k hk => ?_⟩
  · filter_upwards [tendsto_fst.eventually cd] with p h using (h _).of_le hk
  · rw [iteratedFDeriv_zero, Pi.zero_apply, Metric.tendsto_nhds]
    intro ε p
    filter_upwards [tendsto_fst.eventually (tiny ε p)] with q h
    rw [dist_zero_right]
    exact (iteratedFDeriv_le_jnorm (Nat.cast_le.mp hk)).trans_lt (h _)

end

lemma Faint.tends {G : Hy FilmGraph} (g : Faint G) :
    Ev (∀ x, TendsCAt 3 (onFiber YY) @G 0 x) := by
  have cd : Ev (∀ x, ContDiffAt ℝ (3 : ℕ) G x) := ev_forall.mpr fun x => (g x).1
  have t : Ev (∀ ε : ℝ, 0 < ε → ∀ᶠ i in onFiber YY, ∀ x, jnorm 3 (@G i) x < ε) := by
    rw [Std.ev_forall (k := YY)]
    · intro ε s
      refine ev_imp.mpr fun p => ?_
      have e : Ev (∀ x, jnorm 3 G x < ε) := ev_forall.mpr fun x => ev_lt (g x).2 s p
      filter_upwards [e.fiber YY, s.fiber_eq] with i e f
      filter_upwards [e, f] with j e f
      rwa [← f]
    · exact std_onFiber.map (fun l ε => 0 < ε → ∀ᶠ i in l, ∀ x, jnorm 3 (@G i) x < ε)
  filter_upwards [cd.fiber YY, t] with i h k using uniform_jet h k

lemma record_tends {l : Filter UIdx} {G : Hy FilmGraph}
    (h : ∀ x, TendsCAt 3 l @G 0 x) (w : Wing) :
    TendsCAt 3 l (fun i => record (@G i)) photo w :=
  (contDiffAt_fst.tendsCAt.prodMk (h w)).prodMk contDiffAt_snd.tendsCAt

lemma photo_dist (w v : Wing) : dist (photo w) (photo v) = dist w v := by
  simp only [photo, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]

variable {d : Hy Scene} {s : Hy Shot}

lemma make_screen {F F₀ : Hy (BP → V 3 × V 4)} {r : Hy ℝ} {G : Hy FilmGraph}
    (g : Faint G) (sr : Std YY r) (p : Ev (0 < r))
    (e : Ev (F₀ ∘ photo = d.film s))
    (h : Ev (TendsCOn 3 (onFiber YY) @F F₀ (Metric.ball (photo s.wing) r))) :
    Screen d s (F ∘ record G) := by
  refine ⟨r / 2, sr.map (· / 2), p.mono half_pos, ?_⟩
  filter_upwards [g.tends, p, e, h] with i t q e h
  rw [← e]
  intro w hw
  have hm : photo w ∈ Metric.ball (photo s.wing) r := by
    rw [Metric.mem_ball, photo_dist]
    exact lt_of_le_of_lt hw (half_lt_self q)
  exact (record_tends t w).andThen (h _ hm)

def Admits (d : Hy Scene) (s : Hy Shot) (F : Hy Display) (r : Hy ℝ) :=
  ∀ δ : Hy ℝ, Std YY δ → Ev (0 < δ) → Ev (d.NearFilm s F r δ)

lemma Admits.mono {r q : Hy ℝ} {F : Hy Display}
    (h : Admits d s F r) (e : Ev (q ≤ r)) : Admits d s F q := by
  intro δ sd p
  filter_upwards [h δ sd p, e] with i k l w m using k w (m.trans l)

lemma pair_jet {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F F₀ : Hy (X → Y)} {x y : Hy X} {δ : Hy ℝ}
    (n : NearStd YY x y) (s : Std YY F₀) (h : Ev (TendsCAt 3 (onFiber YY) @F F₀ x))
    (sd : Std YY δ) (p : Ev (0 < δ)) :
    Ev (ContDiffAt ℝ 3 F y ∧ ∀ k : ℕ, k ≤ 3 →
      dist (iteratedFDeriv ℝ k F y) (iteratedFDeriv ℝ k F₀ y) ≤ δ) := by
  have j := halo_jet n s h
  have j₀ := n.nearJet (.const 3) s j.regular
  refine j.jet.cd.and (ev_forall.mpr fun k => ev_imp.mpr fun w => ?_)
  have e := ev_le ((j.close k w).add (j₀.close k w)) sd p
  filter_upwards [e] with i e
  exact (dist_triangle_right ..).trans e

lemma Screen.admits {F : Hy Display} (h : Screen d s F) (sd : Std YY d) (ss : Std YY s) :
    ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ Admits d s F r := by
  obtain ⟨r, sr, p, h⟩ := h
  refine ⟨r, sr, p, fun δ u v => ev_forall.mpr fun y => ev_imp.mpr fun m => ?_⟩
  obtain ⟨x, mx, n⟩ := NearStd.of_compact
    ((ss.map Shot.wing).map₂ sr Metric.closedBall)
    (.of_forall (by intro; exact isCompact_closedBall ..)) m
  exact pair_jet n (sd.map₂ ss Scene.film) (by
    filter_upwards [h, mx] with i g mx using g _ mx) u v

/-! ## Direction comparison -/

def Axis (k q : Hy (V 4)) := axisErr k q ≺[ly] 1

section

variable {p q r : Hy (V 4)}

lemma via (p q r : Hy (V 4)) :
    Ev (0 ≤ axisErr p r ∧ axisErr p r ≤ axisErr p q + axisErr q r) :=
  .of_forall ⟨axisErr_nonneg .., axisErr_triangle ..⟩

lemma Axis.eq (e : Ev (p = q)) : Axis p q := by
  have z : Ev (axisErr p q = 0) := by
    filter_upwards [e] with i e
    rw [e, axisErr_self]
  unfold Axis
  ugrow [z]

lemma Axis.refl (p : Hy (V 4)) : Axis p p := .eq (.of_forall rfl)

lemma Axis.symm (h : Axis p q) : Axis q p := by
  unfold Axis at *
  simpa only [axisErr_comm] using h

lemma Axis.trans (h : Axis p q) (k : Axis q r) : Axis p r := by
  unfold Axis at *
  ugrow [via p q r, h, k]

lemma axis_bound {b : Budget} (m : ‖p‖ ≐[b] 1) :
    axisErr p q ≲[b] ‖p-q‖ := by
  have e : Ev (0 ≤ axisErr p q ∧ axisErr p q * ‖p‖ ≤ 2 * ‖p-q‖) :=
    .of_forall ⟨axisErr_nonneg .., (mul_le_mul_of_nonneg_right
      (axisErr_le_dirErr ..) (norm_nonneg _)).trans (dirErr_le ..)⟩
  ugrow [m, e]

end

variable {a u t : Hy ℝ} {x k : Hy (V 4)} {q : Hy Phase} {z : Hy (Option Node)}
  {n : ℕ}

structure Span [Scale] (a : Hy ℝ) : Prop where
  ok : Scale.Ok
  range : Ev (0.09 ≤ a ∧ a ≤ 0.32)

structure Hit [Scale] (s : Hy Shot) (x : Hy (V 4)) (a : Hy ℝ)
    (f : Hy Display) (ξ : Hy (V 4)) (w : Hy Wing) : Prop where
  near : dist w s.wing ≺[ly] 1
  unit : ‖(f w).2‖ ≐[ly] 1
  axis : axisErr ξ (f w).2 ≲[sub] hh ^ (a - 0.011)
  endpoint : ‖(f w).1 - sp x‖ ≲[sub] hh ^ (a - 0.011)

lemma film_value (d : Scene) (s : Shot) :
    (d.film s s.wing).2 = directionCov d s := rfl

lemma hit [Scale] {F F₀ : Hy (BP → V 3 × V 4)} {G : Hy FilmGraph}
    {ξ : Hy (V 4)} {w : Hy BP}
    (b : Span a) (ss : Std YY s) (nonzero : Ev (directionCov d s ≠ 0))
    (s₀ : Std YY F₀) (e : Ev (F₀ ∘ photo = d.film s))
    (h : Ev (TendsCAt 3 (onFiber YY) @F F₀ (photo s.wing)))
    (fits : Fits a G w) (n : ‖w - photo s.wing‖ ≺[ly] 1)
    (endpt : ‖(F w).1 - sp x‖ ≲[sub] hh ^ a)
    (align : axisErr ξ (F w).2 ≲[sub] hh ^ a) :
    Hit s x a (F ∘ record G) ξ (base w) := by
  let y : Hy BP := record G (base w)
  have span : hh ^ (a - 0.011) ≺[sub] 1 := by
    aprice [b.range, b.ok.strict, b.ok.pos]
  have up : hh ^ a ≲[sub] hh ^ (a - 0.011) := by
    aprice [b.ok.strict, b.ok.pos]
  have close : ‖w-y‖ ≲[sub] hh ^ (a - 0.011) := by
    simpa only [y, Fits, record, base, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self,
      norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)] using fits
  have ny : ‖y - photo s.wing‖ ≺[ly] 1 := by
    exact ((close.trans_strict span).antitone level_le_sub).norm_gap_symm.norm_gap_trans n
  have prox {v : Hy BP} (hv : ‖v - photo s.wing‖ ≺[ly] 1) :
      NearStd YY (photo s.wing) v :=
    (NearStd.iff_dist (ss.map (fun s => photo s.wing))).mpr
      (by simpa only [dist_eq_norm] using hv)
  have jet : HaloJet ly 1 F (photo s.wing) :=
    fun _ hv => (halo_jet (prox hv) s₀ h).jet
  have diff : ‖F w - F y‖ ≲[sub] hh ^ (a - 0.011) := by
    ugrow [jet.lip n ny, level_le_sub, close]
  have p : Ev (‖(F₀ (photo s.wing)).2‖ ≠ 0) := by
    filter_upwards [e, nonzero] with i e p
    rw [show F₀ (photo s.wing) = _ from congrFun e s.wing, film_value]
    exact norm_ne_zero_iff.mpr p
  have unit {v : Hy BP} (hv : ‖v - photo s.wing‖ ≺[ly] 1) :
      ‖(F v).2‖ ≐[ly] 1 :=
    ((halo_jet (prox hv) s₀ h).value.snd.map_const continuous_norm).order_one p
  refine ⟨?_, unit ny, ?_, ?_⟩
  · exact ((prox n).fst.fst.prod (prox n).snd).close
  · change axisErr ξ (F y).2 ≲[sub] _
    have d : ‖(F w).2 - (F y).2‖ ≲[sub] _ :=
      .norm_of_le (.of_forall (norm_snd_le (F w - F y))) diff
    ugrow [via ξ (F w).2 (F y).2, align.trans up, axis_bound (q := (F y).2) (unit n),
      level_le_sub, d]
  · change ‖(F y).1 - sp x‖ ≲[sub] _
    exact Budget.Bound.norm_gap_trans
      (.norm_of_le (.of_forall (norm_fst_le (F y - F w))) diff.norm_gap_symm)
      (endpt.trans up)

/-! ## One corrected film per cluster -/

def Land (d : Scene) (t : ℝ) (q : Phase) (z : Option Node) (s : Shot) : Prop :=
  d.Launched .unstable s ∧ s.time = t ∧ (d.dir .unstable s).1 = q.1 ∧
    directionCov d s ≠ 0 ∧ ∀ m, z = some m → ¬ d.c.Reaches s.node m

structure Ready [Scale] (d : Hy Scene) (t : Hy ℝ) (q : Hy Phase) (z : Hy (Option Node))
    (x : Hy (V 4)) (a : Hy ℝ) (ξ : Hy (V 4)) (s : Hy Shot) (f : Hy Display)
    (w : Hy Wing) : Prop where
  std : Std YY s
  land : Ev (Land d t q z s)
  axis : Axis ξ (directionCov d s)
  screen : Screen d s f
  hit : Hit s x a f ξ w

structure Selection [Scale] (d : Hy Scene) (t : Hy ℝ) (q : Hy Phase) (z : Hy (Option Node))
    (x : Hy (V 4)) (a : Hy ℝ) (ξ : Hy (Fin n → V 4)) (s : Hy (Fin n → Shot))
    (f : Hy (Fin n → Display)) (w : Hy (Fin n → Wing)) : Prop where
  ready : ∀ i, Ready d t q z x a (ξ i) (s i) (f i) (w i)
  cluster : Ev (∀ i j, d.dir .unstable (s i) = d.dir .unstable (s j) →
    s i = s j ∧ f i = f j)

variable {ξ : Hy (Fin n → V 4)}

section

variable [Cal.Device] [Drum] [Built] [Badges] [Ribbons] [Scale]
  (b : Span a) (album : Album x k a u d t q z) (all : ∀ i, Exposed x a u (ξ i))
include b album all

lemma select_one (i : Fin n) :
    ∃ (s : Hy Shot) (f : Hy Display) (w : Hy (Fin n → Wing)),
      ∀ j : Fin n, Axis (ξ j) (ξ i) → Ready d t q z x a (ξ j) s f (w j) := by
  classical
  obtain ⟨s, ss, land, ai, F, W, l⟩ := album.input _ (all i)
  let m := Finset.univ.filter fun j : Fin n => Axis (ξ j) (ξ i)
  have samp (j : Fin n) : ∃ v : Hy BP, j ∈ m → W v ∧
      ‖(F v).1 - sp x‖ ≲[sub] hh ^ a ∧ axisErr (ξ j) (F v).2 ≲[sub] hh ^ a := by
    by_cases h : j ∈ m
    · obtain ⟨v, g⟩ := l.sample _ (all j) (Axis.trans (Finset.mem_filter.mp h).2 ai)
      exact ⟨v, fun _ => g⟩
    · exact ⟨0, fun e => (h e).elim⟩
  obtain ⟨v, g⟩ := Classical.skolem.mp samp
  have size := (ss.map (fun s => ‖s.wing.2‖)).level_bound
  have close : ∀ j ∈ m, W (v j) ∧ ‖(v j).2 - s.wing.2‖ ≺[ly] 1 := by
    intro j hj
    have near := l.near _ (g j hj).1
    exact ⟨(g j hj).1, Budget.Bound.trans_strict
      (.norm_of_le (.of_forall (norm_snd_le (v j - photo s.wing))) .rfl) near⟩
  obtain ⟨G, faint, fits⟩ := graph b.ok b.range.right l.negative size close
  obtain ⟨F₀, r, s₀, sr, p, e, conv⟩ := l.film
  refine ⟨s, F ∘ record G, fun j => base (v j), fun j ax =>
    ⟨ss, land, ax.trans ai, make_screen faint sr p e conv, ?_⟩⟩
  have m : j ∈ m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ax⟩
  obtain ⟨sample, endpt, align⟩ := g _ m
  refine hit b ss land.right.right.right.left s₀ e ?_ (fits j m) (l.near _ sample) endpt align
  filter_upwards [conv, p] with i h p using h _ (Metric.mem_ball_self p)

lemma select : ∃ s f w, Selection d t q z x a ξ s f w := by
  obtain ⟨s, hs⟩ := Classical.skolem.mp (select_one b album all)
  obtain ⟨f, hf⟩ := Classical.skolem.mp hs
  obtain ⟨w, hw⟩ := Classical.skolem.mp hf
  let r : Setoid (Fin n) := ⟨fun i j => Axis (ξ i) (ξ j),
    fun _ => .refl _, fun h => h.symm, fun h g => h.trans g⟩
  let rep := fun i => (Quotient.mk r i).out
  have ax (i : Fin n) : Axis (ξ i) (ξ (rep i)) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk r i)).symm
  have rd (i : Fin n) := hw (rep i) i (ax i)
  refine ⟨fun i => s (rep i), fun i => f (rep i), fun i => w (rep i) i,
    rd, ev_all fun i => ev_all fun j => ev_imp.mpr fun e => ?_⟩
  have v : Axis (directionCov d (s (rep i))) (directionCov d (s (rep j))) := by
    apply Axis.eq
    filter_upwards [(rd i).land, (rd j).land, e] with u p q e
    rw [directionCov, directionCov, p.2.1, q.2.1, e]
  have eq : Quotient.mk r i = Quotient.mk r j :=
    Quotient.sound (((rd i).axis.trans v).trans (rd j).axis.symm)
  have e : rep i = rep j := congrArg Quotient.out eq
  exact .of_forall (by intro; rw [e]; exact ⟨rfl, rfl⟩)

end

/-! ## Finite indexing of the clear-scene alternative -/

structure Pass (d : Scene) (t : ℝ) (q : Phase) (z : Option Node) (s : Fin n → Shot)
    (g : Gate) (c : ℤ) (slot : Fin n ≃ Fin 4) : Prop where
  mem : g ∈ d.c.gates
  time : t = d.p.gateTime g + c * d.P
  input : ∀ i, d.dir .unstable (s i) = d.p.ray (.arm (.into ⟨g, slot i⟩))
  red : z = none ↔ g.kind = .write
  emits : g.Emits → q = d.p.ray (.arm (.away g))

def Barrier (d : Scene) (t : ℝ) (q : Phase) (s : Fin n → Shot) (r δ : ℝ) : Prop :=
  ∀ (f : Fin n → Display) (w : Fin n → Wing) (c : Fin n → ℝ) (ε : ℝ),
    0 ≤ ε →
    (∀ i j, s i = s j → f i = f j) →
    (∀ i, d.NearFilm (s i) (f i) r δ) →
    (∀ i, dist (w i) (s i).wing ≤ δ) →
    (∀ i j, dist (f i (w i)).1 (f j (w j)).1 ≤ ε) →
    (∀ i, |c i| * ε ≤ δ) →
    δ < dist (∑ i, c i • (f i (w i)).2) (cov d.g t q)

def pad {X : Type} [Inhabited X] (f : Fin n → X) : ℕ → X :=
  Function.extend Fin.val f (fun _ => default)

lemma pad_val {X : Type} [Inhabited X] (f : Fin n → X) (i : Fin n) :
    pad f i = f i :=
  Fin.val_injective.extend_apply ..

lemma every {P : ℕ → Prop} (h : ∀ i : Fin n, P i) : ∀ i ∈ Finset.range n, P i :=
  fun i m => h ⟨i, Finset.mem_range.mp m⟩

lemma barrier {d : Scene} {t : ℝ} {q : Phase} {z : Option Node} {s : Fin n → Shot}
    (hn : n ≤ 4) (clear : d.Clear) (target : d.Target t q z)
    (land : ∀ i, Land d t q z (s i))
    (agree : ∀ i j, d.dir .unstable (s i) = d.dir .unstable (s j) → s i = s j)
    (no : ¬ ∃ g c slot, Pass d t q z s g c slot) {r : ℝ} (p : 0 < r) :
    ∃ δ, 0 < δ ∧ Barrier d t q s r δ := by
  have inc : d.Incidence t q z (Finset.range n) (pad s) :=
    ⟨by simpa, target,
     every (fun i => by rw [pad_val]; exact (land i).1),
     every (fun i => by rw [pad_val]; exact (land i).2.1),
     every (fun i => by rw [pad_val]; exact (land i).2.2.1),
     every (fun i => by rw [pad_val]; exact (land i).2.2.2.2),
     every (fun i => every (fun j => by rw [pad_val, pad_val]; exact agree i j))⟩
  rcases clear.cluster inc with gate | sep
  · exfalso; apply no
    obtain ⟨g, m, c, slot, time, -, bij, ar, out, red⟩ := gate
    have mem (i : Fin n) : i.val ∈ Finset.range n := Finset.mem_range.mpr i.isLt
    have eqv : Function.Bijective (fun i : Fin n => slot i.val) := by
      refine ⟨fun i j e => Fin.ext (bij.injOn (mem i) (mem j) e), fun v => ?_⟩
      obtain ⟨i, m, e⟩ := bij.surjOn (Set.mem_univ v)
      exact ⟨⟨i, Finset.mem_range.mp m⟩, e⟩
    refine ⟨g, c, Equiv.ofBijective _ eqv, m, time, fun i => ?_, ⟨?_, red⟩, fun e => (out e).2⟩
    · rw [← pad_val s i]; exact (ar _ (mem i)).2
    · intro e
      by_contra em
      have := (out em).1
      rw [e] at this
      contradiction
  obtain ⟨δ, pos, h⟩ := sep r p
  refine ⟨δ, pos, fun f w c ε ep uniq near dist pos cost => ?_⟩
  let F := Function.extend s f (fun _ => 0)
  have eqn (i : Fin n) : F (s i) = f i :=
    (show Function.FactorsThrough f s from fun {i j} => uniq i j).extend_apply _ i
  have less := h F (pad w) (pad c) ε ep
    (every (fun i => by rw [pad_val, eqn]; exact near i))
    (every (fun i => by rw [pad_val, pad_val]; exact dist i))
    (every (fun i => every (fun j => by simp only [pad_val, eqn]; exact pos i j)))
    (every (fun i => by rw [pad_val]; exact cost i))
  simpa only [Finset.sum_range, pad_val, eqn] using less

/-! ## A large-coefficient spanning test -/

structure Gain [Scale] (a : Hy ℝ) (k : Hy (V 4)) (ξ : Hy (Fin n → V 4)) : Prop where
  residual : ‖k - ∑ i, ξ i‖ ≺[ly] ‖k‖
  amplitude : ∀ i, hh ^ (a - 0.02) * ‖ξ i‖ ≺[sub] ‖k‖

lemma amplitude_aux (p q : V 4) :
    ‖p - (‖p‖ / ‖q‖) • q‖ = ‖p‖ * dirErr p q := by
  by_cases hp : ‖p‖ = 0
  · simp [norm_eq_zero.mp hp]
  rw [dirErr, div_eq_mul_inv, ← Real.norm_of_nonneg (norm_nonneg p),
    ← norm_smul]
  simp only [Real.norm_of_nonneg (norm_nonneg p), smul_sub, smul_inv_smul₀ hp, smul_smul]

lemma amplitude (p q : Hy (V 4)) : ∃ c : Hy ℝ,
    Ev (‖p - c • q‖ = ‖p‖ * axisErr p q ∧ |c| = ‖p‖ / ‖q‖) := by
  suffices Ev (∃ c : ℝ, ‖p - c • q‖ = ‖p‖ * axisErr p q ∧ |c| = ‖p‖ / ‖q‖)
      from ev_exists.mp this
  apply Ev.of_forall
  intro i
  rcases axisErr_cases p q with e | e
  · rw [e]; exact ⟨_, amplitude_aux .., abs_of_nonneg (by positivity)⟩
  · rw [e]
    refine ⟨-(‖p‖ / ‖q‖), ?_, ?_⟩
    · simpa only [norm_neg, smul_neg, neg_smul] using amplitude_aux p (-q)
    · rw [abs_neg, abs_of_nonneg (by positivity)]

lemma tiny_sum {f : Hy (Fin n → V 4)} (h : ∀ i, ‖f i‖ ≺[ly] 1) (s : Finset (Fin n)) :
    ‖∑ i ∈ s, f i‖ ≺[ly] 1 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; ugrow []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).norm_add ih

lemma gain [Scale] {target : Hy (V 4)} {v : Hy (Fin n → V 4)}
    (g : Gain a k ξ) (h : Axis k target) (u : ‖target‖ ≐[ly] 1)
    (unit : ∀ i, ‖v i‖ ≐[ly] 1) (ε : Hy ℝ)
    (axis : ∀ i, axisErr (ξ i) (v i) ≲[sub] ε)
    (rate : ε ≲[sub] hh ^ (a - 0.02)) :
    ∃ c : Hy (Fin n → ℝ),
      (∀ i, |c i| * ε ≺[ly] 1) ∧ dist (∑ i, c i • v i) target ≺[ly] 1 := by
  obtain ⟨r, er⟩ := amplitude target k
  obtain ⟨b, eb⟩ := Classical.skolem.mp (fun i => amplitude (ξ i) (v i))
  have mapped : ‖target - r • k‖ ≺[ly] 1 := by
    have h' := h.symm
    unfold Axis at h'
    ugrow [er.left, u, h']
  have size : |r| * ‖k‖ ≲[ly] 1 := by ugrow [er.right, u]
  have residual : ‖r • k - r • (∑ i, ξ i)‖ ≺[ly] 1 := by
    simp only [← smul_sub]
    vgrow [size, g.residual]
  have small (i : Fin n) : |r| * (‖ξ i‖ * ε) ≺[sub] 1 := by
    ugrow [g.amplitude i, rate, size.mono level_le_sub]
  refine ⟨fun i => r * b i, fun i => ?_, ?_⟩
  · apply Budget.StrictBound.antitone _ level_le_sub
    ugrow [(unit i).mono level_le_sub, (eb i).right, small i]
  · simp only [dist_eq_norm]
    apply Budget.StrictBound.norm_gap_symm
    apply (mapped.norm_gap_trans residual).norm_gap_trans
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← smul_smul, ← smul_sub]
    refine tiny_sum (f := fun i => r • (ξ i - b i • v i)) (fun i => ?_) _
    apply Budget.StrictBound.antitone _ level_le_sub
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [(eb i).left, axis i, small i]

lemma common_radius {S : Hy (Fin n → Shot)} {f : Hy (Fin n → Display)}
    (sd : Std YY d) (ss : ∀ i, Std YY (S i)) (scr : ∀ i, Screen d (S i) (f i))
    (m : Finset (Fin n)) :
    ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ ∀ i ∈ m, Admits d (S i) (f i) r := by
  induction m using Finset.induction_on with
  | empty => exact ⟨1, .const _, .of_forall one_pos, by simp⟩
  | @insert i m _ ih =>
    obtain ⟨r, sr, p, hr⟩ := ih
    obtain ⟨q, sq, t, hq⟩ := (scr i).admits sd (ss i)
    refine ⟨min r q, sr.map₂ sq min, ?_, fun j hj => ?_⟩
    · filter_upwards [p, t] with _ p t using lt_min p t
    rcases Finset.mem_insert.mp hj with rfl | jm
    · exact hq.mono (.of_forall (min_le_right ..))
    · exact (hr j jm).mono (.of_forall (min_le_left ..))

section
variable [Scale]
  {S : Hy (Fin n → Shot)} {f : Hy (Fin n → Display)} {w : Hy (Fin n → Wing)}
  (sel : Selection d t q z x a ξ S f w)

include sel

lemma incompatible {r δ : Hy ℝ} (ok : Scale.Ok)
    (adm : ∀ i, Admits d (S i) (f i) r) (sd : Std YY δ) (p : Ev (0 < δ))
    (g : Gain a k ξ) (h : Axis k (cov d.g t q)) (u : ‖cov d.g t q‖ ≐[ly] 1)
    (bar : Ev (Barrier d t q S r δ)) : False := by
  let v : Hy (Fin n → V 4) := fun i => (f i (w i)).2
  let ε : Hy ℝ := hh ^ (a - 0.02)
  have pos : Ev (0 < ε) := ok.rpow_pos _
  have rate : hh ^ (a - 0.011) ≺[sub] ε := by
    unfold ε; aprice [ok.strict, ok.pos]
  have hit := fun i => (sel.ready i).hit
  obtain ⟨c, cost, gap⟩ := gain (v := v) g h u (fun i => (hit i).unit) ε
    (fun i => (hit i).axis.trans rate.bound) .rfl
  have cst : Ev (∀ i, |c i| * ε ≤ δ) := ev_all fun i => ev_le (cost i) sd p
  have near : Ev (∀ i, dist (w i) (S i).wing ≤ δ) :=
    ev_all fun i => ev_le (hit i).near sd p
  have film : Ev (∀ i, d.NearFilm (S i) (f i) r δ) := ev_all fun i => adm i _ sd p
  have close : Ev (∀ i j, dist (f i (w i)).1 (f j (w j)).1 ≤ ε) := by
    simp only [dist_eq_norm]
    refine ev_all fun i => ev_all fun j => ?_
    ugrow [(hit i).endpoint.norm_gap_trans (hit j).endpoint.norm_gap_symm, rate, pos]
  suffices Ev False from ev_const.mp this
  filter_upwards [sel.cluster, bar, pos, film, near, close, cst, ev_le gap sd p]
    with _ cluster bar pos film near close cst gap
  exact gap.not_gt (bar f w c ε pos.le
    (fun i j e => (cluster i j (congrArg _ e)).2) film near close cst)

lemma pass [Cal.Device] [Drum] [Built] [Badges] [Ribbons]
    (album : Album x k a u d t q z) (g : Gain a k ξ) (ok : Scale.Ok) (hn : n ≤ 4) :
    Ev (∃ g c slot, Pass d t q z S g c slot) := by
  by_contra no
  have sd := album.std.map Prod.fst
  have ss := fun i => (sel.ready i).std
  have land : Ev (∀ i, Land d t q z (S i)) := ev_all fun i => (sel.ready i).land
  obtain ⟨r, sr, p, adm⟩ := common_radius sd ss
    (f := f) (fun i => (sel.ready i).screen) Finset.univ
  have e : Ev (∃ δ, 0 < δ ∧ Barrier d t q S r δ) := by
    filter_upwards [album.clear, album.target, land, sel.cluster, p, ev_not.mpr no]
      with _ clear target land cluster p no
    exact barrier hn clear target.1 land (fun i j e => (cluster i j e).1) no p
  rw [Std.ev_exists (k := YY)] at e
  · obtain ⟨δ, sδ, h⟩ := e
    refine incompatible sel ok (fun i => adm i (Finset.mem_univ _))
      sδ h.left g album.aligned ?_ h.right
    have st := album.std.map (fun (d, t, q, _) => ‖cov d.g t q‖)
    exact (NearStd.refl st).order_one (album.target.right.mono norm_ne_zero_iff.mpr)
  · exact (album.std.map₂ (std_fin ss) (fun (d, t, q, _) S r δ => 0 < δ ∧ Barrier d t q S r δ)).app sr

end

/-! ## Gate phase estimates to beam localization -/

section
variable [Scale]

lemma pinch (ok : Scale.Ok) {h : Hy Hinge} (ih : Hinge.Ingress h)
    (near : ‖x - (h.arm (some 0)).center‖ ≺[ly] 1)
    (cost : ∀ i : Fin 4, (h.arm (some i)).phase x ≲[sub] hh ^ (0.7 * σpin)) :
    ‖x - h.mark‖ ≲[sub] hh ^ (0.2 * σpin) := by
  have eqc : Ev (‖x - (h.arm (some 0)).center‖ = ‖x - h.mark‖) := by
    filter_upwards [ih.center_in] with _ e; rw [e]
  have k := ih.pinch.halo (y := x) (by ugrow [near, eqc])
  have j : JetAt sub 0 (hh ^ (0.7 * σpin)) (fun _ : ℝ => h.U x) 0 := by
    refine JetAt.pi fun i => .const ?_
    simpa only [Hinge.U, Real.norm_eq_abs] using (cost i).abs
  have pos : Ev (0 < σpin) := by upar
  aprice [(k.mono level_le_sub).trans j.val, ok.pos, ok.strict, pos]

lemma zoom (ok : Scale.Ok) {f : Hy Face} {o : Hy (V 4)}
    (sharp : SharpFace f) (frame : Framed x k f) (alive : Ev (k ≠ 0))
    (center : Ev (f.center = o))
    (cost : ‖x - o‖ ≲[sub] hh ^ (0.2 * σpin)) :
    OnBeam (0.2 * σpin) ⟨x, k⟩ f.stamp := by
  have price : ‖x - f.center‖ ≲[sub] hh ^ (0.2 * σpin) := by
    refine Budget.Bound.trans (.of_ev_eq ?_) cost
    filter_upwards [center] with _ e; rw [e]
  have up : hh ^ (0.001 : ℝ) ≲[sub] hh ^ (0.2 * σpin) := by
    have s : Ev (σpin < 0.001) := by upar
    aprice [ok.pos, ok.strict, s]
  have j : HaloJet ly 1 f.slope f.center :=
    fun _ n => .pi fun _ => ((sharp.phase.halo n).of_le (by upar)).pd _
  have aim : axisErr (f.slope x) (f.slope f.center) ≲[sub] hh ^ (0.2 * σpin) := by
    apply (axis_bound (frame.2.2.1.mono level_le_sub)).trans
    simpa only [one_mul] using ((j.lip frame.1 tiny_self).mono level_le_sub).trans
      (Budget.Bound.rfl.mul price)
  refine ⟨alive, price.add ?_⟩
  change axisErr k (f.slope f.center) ≲[sub] _
  ugrow [via k (f.slope x) (f.slope f.center), frame.2.2.2.trans up, aim]

end

lemma ev_choice {X : Type} [Finite X] {P : Hy (X → Prop)}
    (e : Ev (∃ x, P x)) : ∃ x : X, Ev (P x) := by
  by_contra! h
  have no : Ev (∀ x, ¬ P x) := ev_all fun x => ev_not.mpr (h x)
  suffices Ev False from ev_const.mp this
  filter_upwards [e, no] with _ e no
  obtain ⟨x, t⟩ := e
  exact no x t

variable [Built] [Cal.Device] [Cal.Program] [Stab.Bench] [Stab.Stock] [Colors]
  [Annual] [Drum] [Badges] [Ribbons] [RibbonsOK]

lemma reserve [Scale] (b : Span a) (album : Album x k a u d t q z)
    (gain : Gain a k ξ) (hn : n ≤ 4)
    (all : ∀ i, Exposed x a u (ξ i)) :
    Reserved x k (fun i => ξ i) := by
  obtain ⟨s, f, w, sel⟩ := select b album all
  obtain ⟨g, e⟩ := ev_exists.mp (pass sel album gain b.ok hn)
  obtain ⟨c, e⟩ := ev_exists.mp e
  obtain ⟨slot, pass⟩ := ev_choice e
  obtain ⟨j, stamp, out, inp⟩ := album.gate g c (pass.mono fun p => ⟨p.mem, p.time⟩)
  have frame (i : Fin n) : Framed x (ξ i) (inFace g j (slot i)) := by
    apply inp _ _ (all i)
    · filter_upwards [pass, (sel.ready i).land] with _ p l
      rw [← p.input i]; exact l.2.2.1
    · refine Axis.trans (sel.ready i).axis (.eq ?_)
      filter_upwards [pass, (sel.ready i).land] with _ p l
      rw [directionCov, l.2.1, p.input i]
  have viaSlot (l : Fin 4) : Framed x (ξ (slot.symm l)) (inFace g j l) := by
    simpa only [Equiv.apply_symm_apply] using frame (slot.symm l)
  have sharp := RibbonsOK.sharp stamp.alive
  have ih := sharp.ingress stamp.mem
  have price := pinch b.ok ih (viaSlot 0).1 (fun i => (viaSlot i).2.1)
  refine ⟨g, j, slot, stamp, fun i => ?_, ?_, fun emits => ?_⟩
  · obtain ⟨_, fire, -⟩ := all i
    exact zoom b.ok (ih.arm_in _) (frame i) fire.nonzero
      (ih.center_in.mono fun e => e _) price
  · exact album.red.trans (ev_iff.mp (pass.mono fun p => p.red))
  · have logic := sharp.logic (g := g) (by
      filter_upwards [stamp.mem, emits] with _ m e using (Circuit.mem_emitters _).mpr ⟨m, e⟩)
    apply zoom b.ok logic.arm_out _ (gain.residual.nz.mono norm_ne_zero_iff.mp)
      logic.center_out price
    apply out
    filter_upwards [pass, emits] with _ p e using ⟨e, mt p.red.mp e, p.emits e⟩

public theorem permit [AlbumAPI] : GatePermitAPI where
  in_price s f b := AlbumAPI.in_price s f b
  out_nonred s b := AlbumAPI.out_nonred s b
  incidence := by
    intro _ n x k a ξ v alive hn std range fire limit target residual amp
    have h : ∃ u : Hy ℝ, (Horizon ⟨x, k⟩ ∨ Catch 0.001 u ⟨x, k⟩) ∧ ∀ i, Ev (v i < u) := by
      rcases target with red | ⟨u, tar, lt⟩
      · exact ⟨0.6 * Splan + 1, .inl red,
          fun i => (limit i).mono fun e => e.trans_lt (lt_add_one _)⟩
      · exact ⟨u, .inr tar, lt⟩
    obtain ⟨u, tgt, lt⟩ := h
    obtain ⟨_, _, _, _, album⟩ := AlbumAPI.view alive std range tgt
    exact reserve (ξ := fun i => ξ i) ⟨alive.ok, range⟩ album ⟨residual, amp⟩ hn
      (fun i => ⟨v i, fire i, (limit i).and (lt i)⟩)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.Film.permit

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Film
