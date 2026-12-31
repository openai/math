module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Thin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Restore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Window -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Supported approximate solver on the time axis

Blend retarded solves started at different deep past times.
Negligible dependence on the start — even the splicing correction
(with possibly extreme choice of step) is negligible. Use
translation-covariant choices of solves, and a grid with the target
period if exact periodicity is desired.

For EFill.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Wave Set

variable {ι : Type}

local notation "Zone" => (Set (X 4))

-- begin internal

namespace Axis
open scoped Price

open Filter Topology
open Fourth.Twin (single single_sub single_smul single_congr)

variable [Fintype ι]
  {j : ℕ}

/-! ### Anchored solves -/

-- Truncate source so it is fully on by the anchor time.

def trunc (s : ℝ) (f : Field ι) := f - cut (s-2) 1 f

def clock (s : ℝ) : X 4 := X.cons s 0

section
variable {D : Zone} {A : LinearEq ι} {f : Field ι} {s L : ℝ}

lemma trunc_ok (hf : COn ⊤ f D) : Source D (trunc s f) (s-2) :=
  ⟨c_sub hf (cut_c zero_lt_one hf),
    fun _ _ h => sub_eq_zero.mpr (cut_before zero_lt_one h f).self_of_nhds.symm⟩

omit [Fintype ι] in
lemma trunc_now {x : X 4} (le : s ≤ x 0) : trunc s f x = f x := by
  have h := cut_after zero_lt_one (x := x) (s := s-2) (by simpa using le) f
  rw [trunc, Pi.sub_apply, h.self_of_nhds, Pi.zero_apply, sub_zero]

lemma clock_time (s : ℝ) : clock s 0 = s := rfl

lemma clock_add (s L : ℝ) : clock (s+L) = clock s + clock L := by
  unfold clock; rw [← X.cons_add, add_zero]

lemma moved {A' : LinearEq ι} (u : Field ι) (x v : X 4)
    (e : A x = A' (x+v)) :
    single A (fun y => u (y+v)) x = single A' u (x+v) := by
  unfold single Coeff.acc Coeff.vel WP.vel jet
  simp only [pds_comp_add_right, pd_comp_add_right, e]

-- Make the choice in coordinates centered at the anchor time.
-- Predicate in these coordinates depends only on D and on the
-- coefficients and source within D.

def Centered (D : Zone) (A : LinearEq ι) (f : Field ι) (s : ℝ) (u : Field ι) :=
  Source univ u (-2) ∧ ∀ x, x + clock s ∈ D →
    single (fun _ => A (x + clock s)) u x = trunc s f (x + clock s)

def anchor (D : Zone) (A : LinearEq ι) (f : Field ι) (s : ℝ) : Field ι :=
  fun x => Classical.epsilon (Centered D A f s) (x + -clock s)

lemma src_shift {u : Field ι} {t : ℝ} (hu : Source univ u s)
    (v : X 4) (le : t + v 0 ≤ s) :
    Source univ (fun x => u (x + v)) t :=
  ⟨fun x _ => (hu.smooth _ trivial).comp x (by fun_prop),
    fun _ _ h => hu.quiet _ trivial ((add_le_add h le_rfl).trans le)⟩

lemma anchor_ok (ha : Regular D A) (hf : COn ⊤ f D) (s : ℝ) :
    Source univ (anchor D A f s) (s-2) ∧
    Solves D A (anchor D A f s) (trunc s f) := by
  have h := trunc_ok (s := s) hf
  have ex : ∃ u, Centered D A f s u :=
    ⟨_, src_shift (h.output ha) (clock s) (by rw [clock_time]; price only),
      fun x hx => (moved _ x _ rfl).trans ((h.solves ha).eqn hx)⟩
  obtain ⟨hu, eq⟩ := Classical.epsilon_spec ex
  have out : Source univ (anchor D A f s) (s-2) :=
    src_shift hu _ (by rw [Pi.neg_apply, clock_time]; price only)
  refine ⟨out, c_restrict out.smooth (subset_univ _), h.smooth, fun x hx => ?_⟩
  specialize eq (x + -clock s)
  rw [neg_add_cancel_right] at eq
  exact (moved _ _ _ rfl).trans (eq hx)

structure Period (D : Zone) (A : LinearEq ι) (f : Field ι) (L : ℝ) : Prop where
  dom (x) : x + clock L ∈ D ↔ x ∈ D
  coeff (x) : x ∈ D → A (x + clock L) = A x
  src (x) : x ∈ D → f (x + clock L) = f x

lemma veil_shift {r : ℝ} (hp : 0 < r) (s L : ℝ) (x : X 4) :
    veil (s+L) r (x + clock L) = veil s r x := by
  apply fog_shift_eq hp
  intro z _
  change (x + clock L + z) 0 ≤ _ ↔ (x+z) 0 ≤ _
  rw [add_right_comm, Pi.add_apply, clock_time, add_le_add_iff_right]

lemma anchor_shift (h : Period D A f L) (s : ℝ) (x : X 4) :
    anchor D A f (s+L) (x + clock L) = anchor D A f s x := by
  have eq : Centered D A f (s+L) = Centered D A f s := by
    funext u
    apply propext
    refine and_congr_right fun _ => forall_congr' fun y => ?_
    rw [clock_add, ← add_assoc, h.dom]
    refine imp_congr_right fun hy => ?_
    simp only [trunc, Pi.sub_apply, cut, h.coeff _ hy, h.src _ hy,
      show s+L-2 = s-2+L by ring, veil_shift zero_lt_one]
  unfold anchor
  rw [eq, clock_add, neg_add_rev, ← add_assoc, add_neg_cancel_right]

end

/-! ### Splicing neighboring anchors -/

-- Patch for times from s to s+H. The solve anchored at s-B
-- is turning on, the one anchored H earlier is turning off.

def patch (D : Zone) (A : LinearEq ι) (f : Field ι) (H B s : ℝ) : Field ι :=
  let now := anchor D A f (s-B)
  let prev := anchor D A f (s-H-B)
  now - fun x => veil s (H/4) x • (now-prev) x

def left (H t : ℝ) := (⌊t/H⌋ : ℤ) * H

def grid (D : Zone) (A : LinearEq ι) (f : Field ι) (H B : ℝ) : Field ι :=
  fun x => patch D A f H B (left H (x 0)) x

section
variable {D W : Zone} {A : LinearEq ι} {f : Field ι}
  {H r : ℝ}

lemma left_iff (hp : 0 < H) (t : ℝ) (i : ℤ) :
    ⌊t/H⌋ = i ↔ i*H ≤ t ∧ t < i*H + H := by
  rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp, add_mul, one_mul]

lemma left_mem (hp : 0 < H) (t : ℝ) :
    t ∈ Ico (left H t) (left H t + H) :=
  (left_iff hp t _).mp rfl

lemma grid_local (hp : 0 < H) (B : ℝ) (x : X 4) :
    grid D A f H B =ᶠ[𝓝 x] patch D A f H B (left H (x 0)) := by
  let i := ⌊x 0/H⌋
  let s := left H (x 0)
  obtain ⟨(l : s ≤ x 0), (u : x 0 < s+H)⟩ := left_mem hp (x 0)
  have h : ∀ᶠ y : X 4 in 𝓝 x, y 0 ∈ Ioo (s-H/2) (s+H) :=
    (continuous_apply _).continuousAt.eventually
      (Ioo_mem_nhds (by price only [l, hp]) u)
  refine h.mono fun y ⟨lo, up⟩ => ?_
  change patch D A f H B (left H (y 0)) y = patch D A f H B s y
  rcases le_or_gt s (y 0) with le | lt
  · rw [left, (left_iff hp _ i).mpr ⟨le, up⟩]
    rfl
  have eq : (↑(i-1 : ℤ) : ℝ)*H = s-H := by
    change _ = i*H - H
    push_cast
    ring
  rw [left, (left_iff hp _ (i-1)).mpr (by rw [eq]; price only [hp, lo, lt]), eq]
  have hr : 0 < H/4 := by positivity
  have past := (veil_one hr lt.le).self_of_nhds
  have later := (veil_zero hr (show s-H+2*(H/4) ≤ y 0 by price only [lo])).self_of_nhds
  simp only [patch, Pi.sub_apply, past, later, zero_smul, one_smul, sub_zero, sub_sub_cancel]

lemma grid_smooth (hp : 0 < H) (ha : Regular D A) (hf : COn ⊤ f D) (B : ℝ) :
    COn ⊤ (grid D A f H B) univ := by
  intro x hx
  have c (s) := (anchor_ok ha hf s).1.smooth x hx
  have p (s) : CAt ⊤ (patch D A f H B s) x :=
    (c _).sub ((veil_c s (by positivity : 0 < H/4) x).smul ((c _).sub (c _)))
  exact (p _).congr_of_eventuallyEq (grid_local hp B x)

lemma grid_shift (hp : 0 < H) (h : Period D A f H) (B : ℝ) (x : X 4) :
    grid D A f H B (x + clock H) = grid D A f H B x := by
  have eq : left H ((x + clock H) 0) = left H (x 0) + H := by
    rw [left, left, Pi.add_apply, clock_time, add_div, div_self hp.ne', Int.floor_add_one]
    push_cast
    rw [add_mul, one_mul]
  rw [grid, eq, grid]
  simp only [patch, Pi.sub_apply, add_sub_right_comm _ H B,
    show left H (x 0) + H - H = left H (x 0) - H + H by ring, anchor_shift h,
    veil_shift (by positivity : 0 < H/4)]

/-! ### Cavity preservation -/

structure Reply (D W : Zone) (A : LinearEq ι) (u f : Field ι) : Prop where
  solve : Solves D A u f
  past : Retarded D u
  zero : EqOn u 0 W

variable {g u v : Field ι}

lemma Reply.sub (hu : Reply D W A u f) (hv : Reply D W A v g) :
    Reply D W A (u-v) (f-g) := by
  obtain ⟨s, h⟩ := hu.past
  obtain ⟨t, h'⟩ := hv.past
  exact ⟨hu.solve.sub hv.solve,
    ⟨_, (h.earlier (min_le_left s t)).sub (h'.earlier (min_le_right s t))⟩,
    fun x hx => sub_eq_zero.mpr ((hu.zero hx).trans (hv.zero hx).symm)⟩

lemma Reply.scale (hu : Reply D W A u f) (a : ℝ) :
    Reply D W A (a • u) (a • f) := by
  obtain ⟨s, h⟩ := hu.past
  refine ⟨⟨fun _ hx => contDiffAt_const.smul (hu.solve.smooth _ hx),
    fun _ hx => contDiffAt_const.smul (hu.solve.source _ hx), fun x hx => ?_⟩,
    ⟨s, fun x hx le => by rw [Pi.smul_apply, h x hx le, smul_zero]⟩,
    fun x hx => by rw [Pi.smul_apply, hu.zero hx, Pi.zero_apply, smul_zero]⟩
  rw [single_smul A a ((hu.solve.smooth x hx).lower le_top), hu.solve.eqn hx]
  rfl

-- The cavity is preserved by uniqueness on W.

lemma anchor_cavity (ha : Regular D A) (hc : InCavity D W A r f) (s : ℝ) :
    Reply D W A (anchor D A f s) (trunc s f) := by
  obtain ⟨hu, solve⟩ := anchor_ok ha hc.smooth s
  refine ⟨solve, ⟨_, hu.quiet.restrict (subset_univ _)⟩, ?_⟩
  intro x hx
  exact hc.reg.quiet (solve.restrict hc.sub)
    ⟨_, hu.quiet.restrict (subset_univ _)⟩
    (by
      intro y hy _
      rw [trunc, Pi.sub_apply, cut, hc.zero hy, Pi.zero_apply, smul_zero, sub_self])
    x hx le_rfl

lemma grid_zero (ha : Regular D A) (hc : InCavity D W A r f) (H B : ℝ) :
    EqOn (grid D A f H B) 0 W := by
  intro x hx
  simp only [grid, patch, Pi.sub_apply, (anchor_cavity ha hc _).zero hx, sub_self, smul_zero,
    sub_zero]

end

/-! ### Moving the exponential origin or slope -/

variable {D W : ℋ Zone} {A : ℋ (LinearEq ι)} {γ r : ℋ ℝ}
  {K : Scale} {x b : ℝ} {f : ℋ (Field ι)}

-- If the support allows it, reweight by a different exponential.

lemma tilt {a : ℋ ℝ} {W : View K (X 4)}
    (hf : (view K D γ).Band j x b f)
    (h : ∀ p : ℋ (X 4), W.has p → Ev (p ∈ tsupport f) →
      Ev (p ∈ D) ∧ Ev (Real.exp (a + γ*p 0) ≤ W.w p)) :
    W.Band j x b (Real.exp a • f) := by
  rw [← add_zero b]
  refine hf.scale_supported _ (fun p hp supp => ?_)
  obtain ⟨pd, le⟩ := h p hp supp
  refine ⟨pd, .of_le ?_⟩
  evt [le]
  change ‖Real.exp a * Real.exp (γ*p 0)‖ ≤ _
  rw [← Real.exp_add, Real.rpow_zero, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le.trans (le_abs_self _)

/-! ### Reserving for the time cutoff -/

def priceTag (k δ : ℝ) := k + δ⁻¹

-- Arbitrary step, even minuscule. Pay for the transition on its own scale.

lemma mute (s δ : ℋ ℝ) (hp : Ev (0 < δ)) (d : View K (X 4)) :
    d.bare.Null (Real.exp (-priceTag K.val δ) • veil s δ) := by
  intro n a p _
  have v : K.g.Sym n (veil s δ) p (fun _ => δ⁻¹) 1 :=
    (fog_sym K.g hp _ p).lower le_top
  have paid := (Gauge.Sym.const (.refl (a := Real.exp (-priceTag K.val δ)))).mul v
  refine ⟨paid.uc, fun w hw _ => ?_⟩
  apply (paid.bound w hw).trans
  apply Gauge.Dom.of_const (C := w.length.factorial)
  evt [hp, K.tendsto.eventually ((isLittleO_exp_neg_mul_rpow_atTop zero_lt_one a).bound one_pos)]
    with hp h
  rw [neg_one_mul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  simp only [List.map_const', List.prod_replicate, mul_one, one_pow]
  change _ ≤ _ * |1 * _|
  rw [one_mul, Real.norm_of_nonneg (by positivity), priceTag, neg_add, Real.exp_add, mul_assoc,
    Real.exp_neg (δ⁻¹), ← div_eq_inv_mul, mul_comm _ (|_|)]
  exact mul_le_mul h ((div_le_iff₀' (Real.exp_pos _)).mpr
    ((div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by positivity) _)))
    (by positivity) (abs_nonneg _)

-- How far back to start solving? Over this lag even
-- decay at rate 1/k will yield the needed exp(-priceTag),
-- muted even when compared with cutoff costs.

def lag (k H : ℝ) := k * priceTag k (H/4)

def current (K : Scale) (D : ℋ Zone) (γ s : ℋ ℝ) :=
  (view K D γ).restrict (fun p => Ev (s ≤ p 0))

/-! ### Estimates -/

section
variable [DecidableEq ι]

lemma lower_rate (K : Scale) (hs : Stable D A j γ) :
    Stable D A j (γ-K.val⁻¹) := by
  obtain ⟨R, g, good, track, cv, rate⟩ := hs.ref
  refine ⟨hs.reg, hs.cones, hs.order, R, g, good, track, ?_, rate⟩
  simpa only [sub_zero] using! Tendsto.sub cv (tendsto_inv_atTop_zero.comp K.tendsto)

variable (thin : Thin D A j r)
  (hc : Ev (InCavity D W A r f))
  (ha : (View.of K D).Band (j-4) x 0 A)
include thin hc ha

-- Band estimate for the single retarded solutions. Thin cavity
-- provides spatial support slice by slice.

lemma received (ready : ∀ k ≥ j, Stable D A k γ)
    {u g : ℋ (Field ι)}
    (hu : Ev (Reply D W A u g))
    (hg : (view K D γ).Band (j-1) x b g) :
    (view K D γ).Band (j-2) x b u := by
  intro n p (hp : Ev (p ∈ D))
  apply thin.band ready (T := p 0) (hu.mono fun h => h.solve.past)
    (hu.mono fun h => h.past) _ (ha.restrict (view_past (γ := γ)).bare)
    (hg.restrict view_past) n p (hp.and (Ev.all le_rfl))
  evt [hu, hc]
  exact fun t _ => InCavity.small_at
    { hc with smooth := hu.solve.smooth, zero := hu.zero } t

variable (ready : ∀ k ≥ j, Stable D A k γ)
include ready

-- Pay for the splice by moving between two growth exponents.
-- A correction supported in the past gives a small effect now,
-- so small that one can splice even over tiny step sizes.

lemma faded {H : ℋ ℝ} (hp : Ev (0 < H)) (s : ℋ ℝ)
    {u g : ℋ (Field ι)}
    (hu : Ev (Reply D W A u g))
    (hg : (view K D γ).Band (j-1) x b g)
    (support : Ev (tsupport g ⊆ {p | p 0 ≤ s - lag K.val H})) :
    (current K D γ s).Null (cut s (H/4) u) := by
  let d := current K D γ s
  let P : ℋ ℝ := priceTag K.val (H/4)
  let z : ℋ ℝ := K.val⁻¹ * s
  -- First view at the lower exponent with weight normalized
  -- at s - lag. Then convert back normalizing at s.
  have bound : d.Band (j-2) x b (Real.exp z • (Real.exp (P-z) • u)) := by
    refine tilt (received thin hc ha (fun k h => lower_rate K (ready k h))
      (hu.mono fun h => h.scale _) (tilt hg ?_)) ?_
    · refine fun p h supp => ⟨h, ?_⟩
      evt [supp, support]
      apply Real.exp_le_exp.mpr
      have le : p 0 ≤ s - K.val * P := support supp
      unfold z
      have := K.pos
      linear_combination K.val⁻¹ * le - P * inv_mul_cancel₀ K.pos.ne'
    · exact fun p hp _ => ⟨hp.1, by
        evt [hp.2] with le
        apply Real.exp_le_exp.mpr
        unfold z
        have := K.pos
        linear_combination K.val⁻¹ * le⟩
  -- Combine bound (for exp(P) times the solution)
  -- with cutoff (with exp(-P)).
  apply (View.null_iff_band (j-2) x).mpr
  intro a
  have fog := mute s (H/4) (hp.mono fun h => by positivity) d
  have merge := bound.smul_left (fog.band (b := a-b))
  rw [sub_add_cancel] at merge
  refine merge.congr (Ev.all (funext ?_))
  intro p
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul, cut]
  rw [mul_comm _ (veil ..), mul_assoc, ← Real.exp_add, ← Real.exp_add]
  rw [show -priceTag K.val (H/4) + (z + (P-z)) = 0 by unfold P; ring, Real.exp_zero, mul_one]

-- Turn reply bounds into grid bounds using negligibility of time
-- transition term ("gap").

lemma grid_bound (hf : (view K D γ).Band (j-1) x b f) {H : ℋ ℝ} (hp : Ev (0 < H)) :
    (view K D γ).Band (j-2) x b (grid D A f H (lag K.val H)) ∧
    (view K D γ).Null (f - single A (grid D A f H (lag K.val H))) := by
  have hs := ready _ le_rfl
  let B : ℋ ℝ := lag K.val H
  let v : ℋ (ℝ → Field ι) := fun s => anchor D A f (s-B)
  let gap : ℋ (ℝ → Field ι) := fun s => cut s (H/4) (v s - v (s-H))
  have feed (s : ℋ ℝ) : (view K D γ).Band (j-1) x b (trunc (s-B) f) :=
    hf.sub (cut_band zero_lt_one hf (s-B-2))
  have reply (s : ℋ ℝ) : Ev (Reply D W A (v s) (trunc (s-B) f)) :=
    (hs.reg.and hc).mono fun h => anchor_cavity h.1 h.2 _
  have band (s : ℋ ℝ) : (view K D γ).Band (j-2) x b (v s) :=
    received thin hc ha ready (reply s) (feed s)

  have cheap (s : ℋ ℝ) : (current K D γ s).Null (gap s) := by
    apply faded thin hc ha ready hp s (((reply s).and (reply (s-H))).mono fun h => h.1.sub h.2)
      ((feed s).sub (feed (s-H)))
    evt [hp]
    apply Ends.support
    intro p _ le
    change s-B ≤ p 0 at le
    rw [Pi.sub_apply, trunc_now le, trunc_now (by price only [le, hp]), sub_self]

  -- Locally the grid is one patch, v - gap.
  let d := view K D γ
  have sub (s) : (current K D γ s).Sub d := View.restrict_sub
  have mem (p : ℋ (X 4)) (h : d.has p) : (current K D γ (left H (p 0))).has p :=
    ⟨h, hp.mono fun h => (left_mem h _).1⟩
  have bound : d.Band (j-2) x b (grid D A f H B) := by
    intro n p h
    let s : ℋ ℝ := left H (p 0)
    have val := ((band s).restrict (sub s)).sub (cheap s).band
    exact (val n p (mem p h)).congr (hp.mono fun h => grid_local h B p)
  -- Thus it suffices to show equation residual negligible in value.
  -- Only gap contributes.
  refine ⟨bound, hs.reg_view.null (hf.cap.sub (bound.cap.single ha.cap)) ?_⟩
  intro a p h
  let s : ℋ ℝ := left H (p 0)
  let nil := (cheap s).single (ha.cap.restrict (sub s).bare)
  refine (nil.bd a p (mem p h)).congr ?_
  have hv := (cheap s).uc p (mem p h) 2 le_top
  change Ev (p ∈ D) at h
  evt [hp, h, reply s, hv] with hp h reply hv
  have local_eq : grid D A f H B =ᶠ[𝓝 p] v s - gap s := grid_local hp B p
  rw [Pi.sub_apply, single_congr A local_eq,
    single_sub A ((reply.solve.smooth p h).lower le_top) hv, reply.solve.eqn h,
    trunc_now ((sub_le_self s ?_).trans (left_mem hp _).1), sub_sub_cancel]
  unfold B lag priceTag
  have := K.pos
  positivity

end

def step (L : ℝ) := if 0 < L then L else 1

lemma step_pos (L : ℝ) : 0 < step L := by
  unfold step
  split
  · assumption
  · exact zero_lt_one

end Axis
open Axis

-- end internal

/-! ### The solver -/

/-- Patched retarded solver with optional period. Here k is carrier (`K.val`).
Setting L=0 is fine unless exact periodicity needed. -/
public def filled [Fintype ι] (k : ℝ) (D : Zone) (A : LinearEq ι) (f : Field ι) (L : ℝ) :
    Field ι := /-impl-/
  grid D A f (step L) (lag k (step L))

variable [Fintype ι]

section
variable {D : Zone} {A : LinearEq ι} {f : Field ι} {L : ℝ}

public theorem Regular.filled_smooth (ha : Regular D A) (hf : COn ⊤ f D) (k L : ℝ) :
    COn ⊤ (filled k D A f L) univ := /-impl-/
  grid_smooth (step_pos L) ha hf _

public theorem filled_periodic (k : ℝ)
    (hL : 0 < L) (hD : ∀ x, x + X.cons L 0 ∈ D ↔ x ∈ D)
    (hA : ∀ x ∈ D, A (x + X.cons L 0) = A x)
    (hF : ∀ x ∈ D, f (x + X.cons L 0) = f x) :
    Cyl.Periodic (filled k D A f L) L := /-impl-/ by
  rw [filled, step, ite_eq_left hL]
  exact grid_shift hL ⟨hD, hA, hF⟩ _

end

public theorem InCavity.filled {D W : Zone} {A : LinearEq ι} {f : Field ι} {r : ℝ}
    (h : InCavity D W A r f) (ha : Regular D A) (k L : ℝ) :
    InCavity D W A r (filled k D A f L) := /-impl-/
  { h with
    smooth := c_restrict (ha.filled_smooth h.smooth k L) (subset_univ _)
    zero := grid_zero ha h _ _ }

variable [DecidableEq ι]
  {D W : ℋ Zone} {A : ℋ (LinearEq ι)} {j : ℕ} {γ r : ℋ ℝ}

variable {K : Scale} {x b : ℝ} {f : ℋ (Field ι)}

/-- Full band and negligible residual for cavity solver. -/
public theorem fill (ready : ∀ k ≥ j, Stable D A k γ) (thin : Thin D A j r)
    (hc : Ev (InCavity D W A r f))
    (ha : (View.of K D).Band (j-4) x 0 A)
    (hf : (view K D γ).Band (j-1) x b f)
    (L : ℋ ℝ) :
    (view K D γ).Band (j-2) x b (filled K.val D A f L) ∧
    (view K D γ).Null (f - Fourth.Twin.single A (filled K.val D A f L)) := /-impl-/
  grid_bound thin hc ha ready hf (Ev.all (step_pos L))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
