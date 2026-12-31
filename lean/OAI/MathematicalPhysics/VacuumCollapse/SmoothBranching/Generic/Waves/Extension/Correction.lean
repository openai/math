module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Extending a wave from a collar

Finite accuracy. Suppose `f` (an actual coefficient of the field)
already has a wave representation on a collar, with phase-space tube
continuing through the outer zone. We switch on `μ f` across that
collar, incurring a commutator error. This is still (up to a small
error) a modulated slow amplitude times K; we solve for a correction
of the form of a slow amplitude on the same tube. We have cut the
retarded problem after the horizon: the transport needs only bounded
flights (see `Flight`).

This corrects **only** the commutator error, not direct errors
on the actual equation or effects of the sensors. Those are handled
in applying stability to the difference of the switched-on coefficient
and the correction.

For this extension argument we also set up the accuracy calculus,
including a mixed chain estimate used later. Overall:
* Accuracy calculus (`chain`).
* Ray retreat (`Flight.Good.age_hits`).
* Correct the commutator (`Passage.correct`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
## Probe continuation: estimates calculus

Use finite accuracy orders (powers of the large frequency). In
particular we give the mixed-coefficient chain estimate used for
pairs of probes with disjoint footprints.
-/

section

open Set Filter Topology Ultra
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

@[expose] public section
open scoped Ultra.Grow

abbrev J {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (a : Hy ℝ)
    (f : Hy (X → E)) (x : Hy X) := JetAt .base k a f x

def gap (j : ℕ) : Hy ℝ := (K ^ j)⁻¹

variable {j k m n : ℕ} {a b : Hy ℝ}

lemma one_K [UIdx] : 1 ≤ K := le_max_of_le_left (by norm_num)

lemma K_pos [UIdx] : 0 < K := one_pos.trans_le one_K

lemma K_le (h : j ≤ k) : K ^ j ≲[.base] K ^ k :=
  .of_le (.of_forall (pow_nonneg K_pos.le _))
    (.of_forall (pow_le_pow_right₀ one_K h))

lemma K_one : 1 ≲[.base] K ^ k := by simpa only [pow_zero] using K_le (Nat.zero_le k)

lemma gap_le (h : j ≤ k) : gap k ≲[.base] gap j :=
  .of_le (.of_forall (inv_nonneg.mpr (pow_nonneg K_pos.le _))) (.of_forall
    (inv_anti₀ (pow_pos K_pos _) (pow_le_pow_right₀ one_K h)))

lemma gap_one : gap k ≲[.base] 1 := by
  simpa only [gap, pow_zero, inv_one] using gap_le (Nat.zero_le k)

lemma gap_cost (h : j + k ≤ n) : K ^ k * gap n ≲[.base] gap j := by
  refine ((Budget.Bound.refl (K ^ k)).mul (gap_le h)).trans ?_
  have he : ∀ [UIdx], K ^ k * gap (j + k) = gap j := by
    intro
    rw [gap, pow_add, mul_inv_rev, mul_inv_cancel_left₀ (pow_pos K_pos _).ne']
    rfl
  simp only [he]
  exact .rfl

lemma K_pow_poly : K ^ j ≲[poly] 1 := by simpa only [one_pow] using K_poly.pow j

lemma gap_poly : 1 ≲[poly] gap j := by
  unfold gap
  have h : Ev (K ^ j ≠ 0) := .of_forall (pow_pos K_pos _).ne'
  ugrow [K_pow_poly (j := j), h]

lemma poly_gap (h : a ≺[poly] 1) : a ≲[.base] gap n :=
  Budget.base.of_bound
    ((show a ≺[poly] gap n from fun g => h (gap_poly.trans g)).strict.bound)

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {x : Hy X} {u v y : Hy (X → E)}

lemma polyn (h : J k a u x) (ha : a ≲[poly] 1) :
    JetAt poly k 1 u x := (h.mono_budget poly.base_le).mono ha

lemma step_gap (h : JetAt poly k step u x) : J k (gap n) u x :=
  ⟨h.cd, poly_gap (fun g => step_tiny (g.trans h.bound))⟩

lemma step_smul (h : JetAt poly k 1 u x) :
    JetAt poly k step (fun z => step • u z) x := by
  simpa only [mul_one] using h.const_smul (Budget.Bound.refl step)

private lemma step_tendsto (h : JetAt poly k step u x) :
    Near (𝓝 0) (u x) := by
  rw [near_nhds_iff]
  simp only [dist_zero_right]
  exact (show ‖u x‖ ≺[poly] 1 from fun g => step_tiny (g.trans h.val)).strict

/-- The value coming from the fixed background. -/
structure Point (k : ℕ) (x : Hy X) (e : E) (u : Hy (X → E)) : Prop where
  near : Near (𝓝 e) (u x)
  jet : J k 1 u x

namespace Point

variable {e : E}

lemma prod {f : F} {v : Hy (X → F)} (hu : Point k x e u) (hv : Point k x f v) :
    Point k x (e, f) (fun z => (u z, v z)) := ⟨hu.near.prodMk_nhds hv.near, hu.jet.prodMk hv.jet⟩

private lemma apart (hu : Point k x e u)
    (h : JetAt poly k step (fun z => v z - u z) x) : Point k x e v := by
  have h₁ := (step_tendsto h).add hu.near
  have h₂ := ((step_gap (n := 0) h).mono gap_one).add hu.jet
  simp only [sub_add_cancel, zero_add] at *
  exact ⟨h₁, h₂⟩

private lemma poly (h : Point k x e u) : JetAt Generic.poly k 1 u x :=
  polyn h.jet .rfl

end Point

variable {e : E} {f : E → F}

private lemma cd_chord (hf : ContDiffAt ℝ (k + 2 : ℕ) f e) :
    ContDiffAt ℝ (k + 1 : ℕ) (chord f) (e, e) := by
  apply contDiffAt_chord _ (by simp)
  rw [← Nat.cast_succ, segment_same]
  exact fun z hz => (mem_singleton_iff.mp hz) ▸ hf

section
variable [CompleteSpace F]

private lemma chord_near (hf : ContDiffAt ℝ (k + 2 : ℕ) f e)
    (hu : Point k x e u) (hv : Point k x e v) :
    Ev (∀ᶠ z in 𝓝 x, chord f (v z, u z) (v z - u z) = f (v z) - f (u z)) := by
  have hcd := hf.of_le (show (1 : ℕ∞ω) ≤ ((k + 2 : ℕ):ℕ∞ω) by exact_mod_cast Nat.succ_pos _)
  have h := eventually_chord_apply_sub (x := e) (y := e) (f := f) (by
    rw [segment_same]; exact fun _ hz => (mem_singleton_iff.mp hz) ▸ hcd)
  have huv := hv.prod hu
  exact ((huv.near.eventually h.eventually_nhds).and huv.jet.cd).mono fun _ h =>
    h.2.continuousAt.eventually h.1

private lemma chord_main {u₀ : Hy (X → E)} (hf : ContDiffAt ℝ (k + 2 : ℕ) f e)
    (h₀ : Point k x e u₀)
    (hu : JetAt poly k step (fun z => u z - u₀ z) x)
    (hv : JetAt poly k step (fun z => v z - u₀ z) x)
    (hy : JetAt poly k 1 y x) :
    J k (gap n) (fun z => chord f (v z, u z) (y z) - fderiv ℝ f (u₀ z) (y z)) x := by
  have a := (h₀.apart hv).prod (h₀.apart hu)
  have b := h₀.prod h₀
  have h := (hv.prodMk hu).comp_sub_of_near a.poly b.poly (cd_chord hf) a.near b.near
  apply step_gap
  simpa only [mul_one, chord_diag, sub_apply] using h.clm_apply hy (.const _)

end

section
variable [UIdx] {V : Type} [AddCommGroup V] [Module ℝ V] {i : ℕ}

private def d (x y : V) := step⁻¹ • (y - x)

private lemma diff (x y : V) : y - x = step • d x y :=
  (smul_inv_smul₀ step_pos.ne' _).symm

private lemma lone (x : Cu V) :
    coef {i} x = d (vertex ∅ x) (vertex {i} x) := by
  rw [coef_eq, cdif_singleton, Finset.card_singleton, pow_one]; rfl

private lemma twice (h : i ≠ j) (x : Cu V) :
    coef {i, j} x = d (d (vertex ∅ x) (vertex {j} x))
      (d (vertex {i} x) (vertex {i, j} x)) := by
  have hn : i ∉ ({j} : Finset ℕ) := Finset.mem_singleton.not.mpr h
  rw [coef_eq, cdif_insert hn, cdif_singleton, cdif_singleton, vertex_cshift, vertex_cshift,
    Finset.card_insert_of_notMem hn, Finset.card_singleton]
  rw [pow_succ, pow_one, mul_inv_rev, mul_smul, smul_sub step⁻¹ (_ - _)]
  rw [Finset.empty_union, Finset.union_comm, Finset.singleton_union]
  rfl

private lemma twist (a b c v : V) :
    d b v = d a c + step • d (d a b) (d c v) := by
  rw [← diff]
  unfold d
  rw [← smul_sub, ← smul_add]
  congr 1
  abel

end

private lemma near_d [CompleteSpace F] (hf : ContDiffAt ℝ (k + 2 : ℕ) f e)
    (hu : Point k x e u) (hv : Point k x e v) :
    Ev (∀ᶠ z in 𝓝 x, d (f (u z)) (f (v z)) = chord f (v z, u z) (d (u z) (v z))) := by
  filter_upwards [chord_near hf hu hv] with _ h
  exact h.mono fun _ he => by rw [d, d, map_smul, he]

private lemma Jet_step (h : JetAt poly k 1 (fun z => d (u z) (v z)) x) :
    JetAt poly k step (fun z => v z - u z) x :=
  (step_smul h).congr (.of_forall (Eventually.of_forall (fun _ => diff ..)))

private lemma d_bound [CompleteSpace F] (hf : ContDiffAt ℝ (k + 1 : ℕ) f e)
    (hu : Point k x e u) (hv : Point k x e v)
    (h : J k a (fun z => d (u z) (v z)) x) :
    J k a (fun z => d (f (u z)) (f (v z))) x := by
  have H := h.const_smul (Budget.Bound.refl step)
  simp only [← diff] at H
  have h' := H.comp_sub_of_near hv.jet hu.jet hf hv.near hu.near
  have he : ∀ [UIdx], step⁻¹ * (step * a) = a := inv_mul_cancel_left₀ step_pos.ne' _
  simpa only [d, he] using h'.const_smul (Budget.Bound.refl step⁻¹)

variable [CompleteSpace F]

private lemma d_pair {s₀ s₁ s₂ s₃ : Hy (X → E)} (hf : ContDiffAt ℝ (k + 2 : ℕ) f e)
    (h₀ : Point k x e s₀)
    (h₁ : J k (gap (n + m)) (fun z => d (s₀ z) (s₁ z)) x)
    (h₂ : J k (K ^ m) (fun z => d (s₀ z) (s₂ z)) x)
    (h : JetAt poly k 1 (fun z => d (d (s₀ z) (s₁ z)) (d (s₂ z) (s₃ z))) x) :
    J k (gap n) (fun z =>
      d (d (f (s₀ z)) (f (s₁ z))) (d (f (s₂ z)) (f (s₃ z))) -
        fderiv ℝ f (s₀ z) (d (d (s₀ z) (s₁ z)) (d (s₂ z) (s₃ z)))) x := by
  have h₃ : J k (K ^ m) (fun z => d (s₁ z) (s₃ z)) x := by
    have H := (step_gap (n := m) (step_smul h)).mono (gap_one.trans (K_one (k := m)))
    exact (h₂.add H).congr (.of_forall (Eventually.of_forall fun _ => twist ..))
  have d₁ := Jet_step (polyn (h₁.mono gap_one) .rfl)
  have d₂ := Jet_step (polyn h₂ K_pow_poly)
  have d₃ : JetAt poly k step (fun z => s₃ z - s₀ z) x := by
    simpa only [sub_add_sub_cancel] using (Jet_step (polyn h₃ K_pow_poly)).add d₁
  have p₁ := h₀.apart d₁
  have p₂ := h₀.apart d₂
  have p₃ := h₀.apart d₃
  have hh := d_bound (cd_chord hf) (p₁.prod h₀) (p₃.prod p₂) (show
    J k (K ^ m) (fun z => d (s₁ z, s₀ z) (s₃ z, s₂ z)) x from h₃.prodMk h₂)
  have hcross := (hh.clm_apply h₁ (.const _)).mono (gap_cost le_rfl)
  apply (hcross.add (chord_main hf h₀ d₂ d₃ h)).congr
  filter_upwards [near_d hf h₀ p₁, near_d hf p₂ p₃] with _ h01 h23
  filter_upwards [h01, h23] with z h₁ h₂
  rw [h₁, h₂]
  generalize d (s₀ z) (s₁ z) = a
  generalize d (s₂ z) (s₃ z) = b
  simp only [d, map_smul, map_sub, smul_apply, sub_apply, smul_sub]
  abel

variable {s : HC (X → E)} {t : Finset ℕ}

/-- For a mixed change, the lower (single) terms are controlled, and
at the given point one of the pair is small. -/
def Apart (k n : ℕ) (t : Finset ℕ) (s : HC (X → E)) (x : Hy X) : Prop :=
  (∃ i, t = {i}) ∨ ∃ i j m, i ≠ j ∧ t = {i, j} ∧
    J k (K ^ m) (fun z => coef {i} (s z)) x ∧ J k (gap (n + m)) (fun z => coef {j} (s z)) x

private lemma d_one (hf : ContDiffAt ℝ (k + 2 : ℕ) f e) (hu : Point k x e u)
    (h : JetAt poly k 1 (fun z => d (u z) (v z)) x) :
    J k (gap n) (fun z => d (f (u z)) (f (v z)) - fderiv ℝ f (u z) (d (u z) (v z))) x := by
  have hv := Jet_step h
  have hu' : JetAt poly k step (fun z => u z - u z) x := by simp only [sub_self]; exact .zero
  apply (chord_main hf hu hu' hv h).congr
  filter_upwards [near_d hf hu (hu.apart hv)] with _ h
  filter_upwards [h] with z h
  rw [h]

/-- Coefficient chain estimate. -/
theorem chain (hf : ContDiffAt ℝ (k + 2 : ℕ) f e)
    (h₀ : Point k x e (vertex ∅ s))
    (hs : Apart k n t s x)
    (h : JetAt poly k 1 (fun z => coef t (s z)) x) :
    J k (gap n) (fun z => coef t (f (s z)) - fderiv ℝ f (vertex ∅ s z) (coef t (s z))) x := by
  rcases hs with ⟨i, rfl⟩ | ⟨i, j, m, hij, rfl, hi, hj⟩
  · simp only [lone] at h ⊢
    exact d_one (v := vertex {i} s) hf h₀ h
  · simp only [lone] at hi hj
    simp (disch :=  exact hij) only [twice] at h ⊢
    exact d_pair (s₁ := vertex {j} s) (s₂ := vertex {i} s) (s₃ := vertex {i, j} s) hf h₀ hj hi h

end

end

/-!
## Ray elapsed time to a collar section

For exterior continuation (Xp2). We have ray geometry including a
strict escape function, on a periodic annulus. We need a launch surface
and a genuine ray age: its derivative along transport is exactly 1 and
everywhere we can integrate to age 0 without leaving the zone.
We cut a section in a transition collar, transverse to all the
packets; existence of a hitting time follows by a compact barrier
argument.

We measure height with the operating range starting above -1; use
the section -4/5.
-/

section

open Set Filter Topology
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

@[expose] public section

abbrev r (x : V 4) := rad (sp x)
abbrev shift (P : ℝ) := tx P (0 : V 3)
abbrev Per {Y : Type} (P : ℝ) (f : V 4 → Y) := Function.Periodic f (shift P)

lemma continuous_r : Continuous r := continuous_rad.comp continuous_sp

lemma cd_r {x : V 4} {k : ℕ∞ω} (hx : 0 < r x) : ContDiffAt ℝ k r x :=
  (contDiffAt_rad (rad_pos_iff.mp hx)).comp x contDiff_sp.contDiffAt

variable {P : ℝ}

lemma per_r : Per P r := by
  intro x
  simp [r, sp_add, shift]

lemma on_period (hp : 0 < P) (x : V 4) :
    ∃ i : ℤ, (x + i • shift P) 0 ∈ Icc 0 P := by
  obtain ⟨i, hi, _⟩ := existsUnique_add_zsmul_mem_Ico hp (x 0) 0
  rw [zero_add] at hi
  exact ⟨i, by simpa [shift] using Ico_subset_Icc_self hi⟩

lemma compact_box (P a : ℝ) : IsCompact {x : V 4 | x 0 ∈ Icc 0 P ∧ r x ≤ a} :=
  (txCLE 3).symm.toHomeomorph.isProperMap.isCompact_preimage
    ((isCompact_Icc (a := 0) (b := P)).prod (isCompact_rad_le (n := 3) a))

lemma min_periodic (hp : 0 < P) {S : Set (V 4)} {f : V 4 → ℝ}
    (hne : S.Nonempty)
    (hc : IsCompact {x : V 4 | x 0 ∈ Icc 0 P ∧ x ∈ S})
    (hf : ContinuousOn f S)
    (he : ∀ x ∈ S, ∀ i : ℤ, x + i • shift P ∈ S ∧ f (x + i • shift P) = f x) :
    ∃ x ∈ S, IsMinOn f S x := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨i, hi⟩ := on_period hp z
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn ⟨_, hi, (he z hz i).1⟩ (hf.mono fun _ h => h.2)
  refine ⟨x, hx.2, fun y hy => ?_⟩
  obtain ⟨j, hj⟩ := on_period hp y
  exact (hm ⟨hj, (he y hy j).1⟩).trans_eq (he y hy j).2

/-! ## Retreat data -/

def layer (h : V 4 → ℝ) (R : ℝ) := {x | -1 < h x ∧ r x < R}

def lane (h : V 4 → ℝ) (R : ℝ) (ρ : V 4 → ℝ) :=
  {x | x ∈ layer h R ∧ ρ x < 2}

lemma open_layer {h R} (hc : Continuous h) : IsOpen (layer h R) :=
  (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_r continuous_const)

structure Flight where
  h : V 4 → ℝ
  ρ : V 4 → ℝ
  tag : V 4 → ℝ
  velocity : V 4 → V 4
  P : ℝ
  R : ℝ
  lip : ℝ

namespace Flight

variable (F : Flight)

abbrev zone := lane F.h F.R F.ρ

structure Good (m : ℕ) : Prop where
  pos : 0 < F.P
  rim : F.lip ∈ Ioo 0 F.R
  high : ∀ x ∈ F.zone, F.lip ≤ r x → 0 < F.h x
  per_h : Per F.P F.h
  per_ρ : Per F.P F.ρ
  per_tag : Per F.P F.tag
  periodic : ∀ x ∈ F.zone, F.velocity (x + shift F.P) = F.velocity x
  order : m ≠ 0
  cd : ContDiff ℝ m F.h
  ρ : ∀ x ∈ layer F.h F.R, DifferentiableAt ℝ F.ρ x
  reg : ∀ x ∈ F.zone, ContDiffAt ℝ m F.velocity x
  tag : ∀ x ∈ F.zone, DifferentiableAt ℝ F.tag x
  pace : ∀ x ∈ F.zone, 0 < fderiv ℝ F.tag x (F.velocity x)
  lock : ∀ x ∈ F.zone, fderiv ℝ F.ρ x (F.velocity x) = 0
  rise : ∀ x ∈ F.zone, F.h x ≤ 0 → 0 < fderiv ℝ F.h x (F.velocity x)
  radial : ∀ x ∈ F.zone, F.lip ≤ r x → 0 < fderiv ℝ r x (F.velocity x)

def wind := ode (univ ×ˢ F.zone) (fun p => F.velocity p.2)

def line := F.wind.flow 0

abbrev life := F.wind.life 0

lemma start (x) : F.line x 0 = x := F.wind.flow_self ..

namespace Good

variable {F : Flight} {m : ℕ} (g : F.Good m) {x : V 4} {t s : ℝ}
include g

lemma open_zone : IsOpen F.zone :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem ((open_layer g.cd.continuous).mem_nhds hx.1)
      ((g.ρ _ hx.1).continuousAt (gt_mem_nhds hx.2))

lemma per_zone (i : ℤ) (x) : x + i • shift F.P ∈ F.zone ↔ x ∈ F.zone := by
  change ((-1 < _ ∧ _ < F.R) ∧ F.ρ _ < 2) ↔ _
  rw [g.per_h.zsmul i, g.per_ρ.zsmul i, per_r.zsmul i]
  rfl

private lemma cd_vel :
    ContDiffOn ℝ m (fun p => F.velocity p.2) (univ (α := ℝ) ×ˢ F.zone) :=
  fun p hp => ((g.reg _ hp.2).comp p contDiffAt_snd).contDiffWithinAt

lemma one : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast Nat.pos_of_ne_zero g.order

lemma valid : F.wind.Good :=
  ode_good_of_contDiffOn (isOpen_univ.prod g.open_zone) (g.cd_vel.of_le g.one)

lemma initial (hx : x ∈ F.zone) : 0 ∈ F.life x :=
  g.valid.lives_refl ⟨trivial, hx⟩

lemma finish (ht : t ∈ F.life x) : F.line x t ∈ F.zone :=
  (g.valid.finish ht).2

lemma deriv (ht : t ∈ F.life x) :
    HasDerivAt (F.line x) (F.velocity (F.line x t)) t :=
  Evolution.Good.hasDerivAt g.valid ht

private lemma inject {I : Set ℝ} {γ : ℝ → V 4} (hI : IsPreconnected I)
    (hs : ∀ t ∈ I, γ t ∈ F.zone ∧ HasDerivAt γ (F.velocity (γ t)) t)
    (h0 : 0 ∈ I) (e : γ 0 = x) (ht : t ∈ I) :
    t ∈ F.life x ∧ F.line x t = γ t := by
  subst x
  have h : F.wind.Sol γ I := fun t ht => ⟨⟨trivial, (hs t ht).1⟩, (hs t ht).2.hasDerivWithinAt⟩
  exact ⟨g.valid.lives_of_sol hI h h0 ht, g.valid.eq_of_sol hI h h0 ht⟩

lemma move (hs : s ∈ F.life x) (ht : t ∈ F.life x) :
    t - s ∈ F.life (F.line x s) ∧ F.line (F.line x s) (t - s) = F.line x t := by
  have hI := (g.valid.isPreconnected_life 0 x).image (· - s)
    (continuous_id.sub continuous_const).continuousOn
  rw [← sub_add_cancel t s] -- also rewrites t-s
  rw [add_sub_cancel_right]
  apply g.inject (γ := fun u => F.line x (u + s)) hI _ ⟨s, hs, sub_self s⟩
    (congrArg _ (zero_add s)) ⟨_, ht, rfl⟩
  intro u hu
  have hu' : u + s ∈ F.life x := by obtain ⟨v, hv, rfl⟩ := hu; rwa [sub_add_cancel]
  exact ⟨g.finish hu', by
    simpa only [one_smul] using! (g.deriv hu').scomp u ((hasDerivAt_id' u).add_const s)⟩

private lemma vel_shift (i : ℤ) (hx : x ∈ F.zone) :
    F.velocity (x + i • shift F.P) = F.velocity x := by
  classical
  let v := F.zone.indicator F.velocity
  have h : Per F.P v := by
    intro y
    have eq : y + shift F.P ∈ F.zone ↔ y ∈ F.zone := by simpa using g.per_zone 1 y
    unfold v
    by_cases hy : y ∈ F.zone
    · rw [indicator_of_mem (eq.mpr hy), indicator_of_mem hy]
      exact g.periodic y hy
    · rw [indicator_of_notMem (eq.not.mpr hy), indicator_of_notMem hy]
  have e := h.zsmul i x
  unfold v at e
  rwa [indicator_of_mem ((g.per_zone _ _).mpr hx), indicator_of_mem hx] at e

lemma line_shift (i : ℤ) (ht : t ∈ F.life x) :
    t ∈ F.life (x + i • shift F.P) ∧
    F.line (x + i • shift F.P) t = F.line x t + i • shift F.P := by
  apply g.inject (γ := fun s => F.line x s + i • shift F.P)
    (g.valid.isPreconnected_life 0 x) _ (g.valid.uIcc_life ht left_mem_uIcc)
    (by rw [start]) ht
  intro u hu
  exact ⟨(g.per_zone _ _).mpr (g.finish hu), by
    rw [g.vel_shift i (g.finish hu)]
    exact (g.deriv hu).add_const _⟩

lemma through (ht : t ∈ F.life x) : uIcc 0 t ⊆ F.life x := g.valid.uIcc_life ht

lemma back (ht : t ∈ F.life x) :
    -t ∈ F.life (F.line x t) ∧ F.line (F.line x t) (-t) = x := by
  simpa [start] using g.move ht (g.through ht left_mem_uIcc)

lemma aperture (ht : t ∈ F.life x) : F.ρ (F.line x t) = F.ρ x := by
  have d u (hu : u ∈ F.life x) : HasDerivAt (F.ρ ∘ F.line x) 0 u := by
    have hx := g.finish hu
    have h := (g.ρ _ hx.1).hasFDerivAt.comp_hasDerivAt u (g.deriv hu)
    rwa [g.lock _ hx] at h
  have e := (g.valid.isOpen_life 0 x).is_const_of_deriv_eq_zero
    (g.valid.isPreconnected_life 0 x)
    (fun u hu => (d u hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (d _ hu).deriv) ht (g.through ht left_mem_uIcc)
  simpa only [Function.comp_apply, start] using e

private lemma dh (ht : t ∈ F.life x) : HasDerivAt (F.h ∘ F.line x)
    (fderiv ℝ F.h (F.line x t) (F.velocity (F.line x t))) t :=
  ((g.cd.differentiable (one_pos.trans_le g.one).ne') _).hasFDerivAt.comp_hasDerivAt t (g.deriv ht)

omit g in
private lemma earlier {f : ℝ → ℝ} {a : ℝ} (d : HasDerivAt f a t) (ha : 0 < a) :
    ∀ᶠ s in 𝓝[<] t, f s < f t := by
  have ev := (d.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).eventually (lt_mem_nhds ha)
  filter_upwards [ev, self_mem_nhdsWithin] with s hs (lt : s < t)
  rw [slope_comm, slope_def_field] at hs
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr lt)).mp hs)

lemma lower (hs : s ∈ F.life x) (ht : t ∈ F.life x) (lt : s < t)
    (low : F.h (F.line x t) ≤ 0) : F.h (F.line x s) < F.h (F.line x t) := by
  have sub := (g.valid.isPreconnected_life 0 x).ordConnected.out hs ht
  have prev (u : ℝ) (h₁ : s < u) (h₂ : u ≤ t) (hl : F.h (F.line x u) ≤ 0) :
      ∃ v ∈ Icc s t, F.h (F.line x v) < F.h (F.line x u) := by
    have hu := sub ⟨h₁.le, h₂⟩
    have h := earlier (g.dh hu) (g.rise _ (g.finish hu) hl)
    obtain ⟨v, hv, w⟩ := (h.and (Ico_mem_nhdsLT h₁)).exists
    exact ⟨v, ⟨w.1, w.2.le.trans h₂⟩, hv⟩
  obtain ⟨v, hv, w⟩ := prev t lt le_rfl low
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMinOn ⟨v, hv⟩
    (fun _ h => (g.dh (sub h)).continuousAt.continuousWithinAt)

  have hup := (hm hv).trans_lt w
  rcases hu.1.eq_or_lt with rfl | h
  · exact hup
  obtain ⟨z, hz, zz⟩ := prev u h hu.2 (hup.le.trans low)
  exact (zz.not_ge (hm hz)).elim

lemma cd_line (ht : t ∈ F.life x) :
    ContDiffAt ℝ m (fun p => F.line p.1 p.2) (x, t) := by
  have h := Evolution.Good.contDiffOn_flowMap g.valid g.one (by simp) g.cd_vel
  have hc := h.contDiffAt (g.valid.isOpen_flowSet.mem_nhds
    (show (0, x, t) ∈ F.wind.flowSet from ht))
  exact hc.comp (x, t) (contDiffAt_const.prodMk contDiffAt_id)

end Good

/-! ## Section -/

abbrev launch : ℝ := -(4 / 5)

def hits (x : V 4) (t : ℝ) : Prop :=
  t ∈ F.life x ∧ F.h (F.line x t) = launch

namespace Good
variable {F : Flight} {m : ℕ} (g : F.Good m) {x : V 4} {t s : ℝ}
include g

omit g in
private lemma low : launch ≤ 0 := by norm_num [launch]

private lemma unique (ht : F.hits x t) (hs : F.hits x s) : t = s := by
  rcases lt_trichotomy t s with h | h | h
  · have h := g.lower ht.1 hs.1 h (hs.2.le.trans low)
    exact False.elim (h.ne (ht.2.trans hs.2.symm))
  · exact h
  have h := g.lower hs.1 ht.1 h (ht.2.le.trans low)
  exact False.elim (h.ne (hs.2.trans ht.2.symm))

omit g in
private lemma invert {L : ℝ →L[ℝ] ℝ} (hne : L 1 ≠ 0) : L.IsInvertible := by
  have hz : LinearMap.ker L.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have e : x * L 1 = 0 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      exact hx
    exact (mul_eq_zero.mp e).resolve_right hne
  exact ⟨.ofBijective L hz
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hz))), rfl⟩

private lemma persist (ht : F.hits x t) :
    ∃ u, ContDiffAt ℝ m u x ∧ ∀ᶠ y in 𝓝 x, F.hits y (u y) := by
  let f : V 4 × ℝ → ℝ := fun p => F.h (F.line p.1 p.2)
  have c : ContDiffAt ℝ m f (x, t) := g.cd.contDiffAt.comp _ (g.cd_line ht.1)
  have hm := (one_pos.trans_le g.one).ne'
  have dn : fderiv ℝ f (x, t) (0, 1) ≠ 0 := by
    have d := (c.differentiableAt hm).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    have rise := g.rise _ (g.finish ht.1) (ht.2.le.trans low)
    rw [← d.unique (g.dh ht.1)] at rise
    exact rise.ne'
  have i : (fderiv ℝ f (x, t) ∘L .inr ℝ (V 4) ℝ).IsInvertible := invert dn
  let u := c.implicitFunction hm i
  have cu : ContDiffAt ℝ m u x := c.contDiffAt_implicitFunction hm i
  have eu : u x = t := c.implicitFunction_apply_self hm i
  have mem₀ : (0, x, u x) ∈ F.wind.flowSet := by rw [eu]; exact ht.1
  have mem := (continuousAt_const.prodMk_nhds
    (continuousAt_id.prodMk_nhds cu.continuousAt)).eventually
      (g.valid.isOpen_flowSet.mem_nhds mem₀)
  exact ⟨u, cu, (mem.and (c.eventually_apply_implicitFunction hm i)).mono fun _ h =>
    ⟨h.1, h.2.trans ht.2⟩⟩

/- A failure to reach the launch section persists along that entire ray.
Use an extremum on the bad set, restricted to strictly interior heights,
radii and aperture. The escape function (or height itself if below) then
yields a contradiction by moving for a short time in the zone. -/

private def Bad (F : Flight) (x : V 4) := ¬∃ t, F.hits x t

private lemma shift_bad (i : ℤ) (h : Bad F x) : Bad F (x + i • shift F.P) := by
  rintro ⟨t, ht, e⟩
  have huv := g.line_shift (-i) ht
  have e' := (g.per_h.zsmul (-i) _).trans e
  rw [← huv.2] at e'
  apply h
  simpa only [neg_smul, add_neg_cancel_right] using
    (show ∃ t, F.hits (x + i • shift F.P + (-i) • shift F.P) t from ⟨_, huv.1, e'⟩)

private lemma closed_bad : IsClosed {x | Bad F x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨_, ht⟩ := not_not.mp hx
  obtain ⟨u, _, hu⟩ := g.persist ht
  exact hu.mono fun y hy => not_not.mpr ⟨_, hy⟩

private lemma bad_step (h : Bad F x) (ht : t ∈ F.life x) : Bad F (F.line x t) := by
  rintro ⟨s, hs, e⟩
  have huv := g.move (g.back ht).1 hs
  rw [(g.back ht).2] at huv
  exact h ⟨_, huv.1, by rw [huv.2, e]⟩

private lemma ne_launch (hx : x ∈ F.zone) (h : Bad F x) : F.h x ≠ launch :=
  fun e => h ⟨0, g.initial hx, by rw [start, e]⟩

private lemma escape {I : Set ℝ} {R : ℝ} (hx : x ∈ F.zone)
    (hI : IsClosed I) (hI₁ : I ⊆ Ioi (-1))
    (hxI : F.h x ∈ I) (hr : r x ≤ R) (hR : R < F.R)
    {f : V 4 → ℝ} (cf : ContinuousOn f F.zone) (pf : Per F.P f)
    (step : ∀ y ∈ F.zone, F.h y ∈ I → r y ≤ R → F.h y ≠ launch →
      ∃ t ∈ F.life y, F.h (F.line y t) ∈ I ∧ r (F.line y t) ≤ R ∧ f (F.line y t) < f y) :
    ∃ t, F.hits x t := by
  by_contra hb
  let C := {y | r y ≤ R} ∩ (F.h ⁻¹' I ∩ {y | Bad F y})
  have hc : IsClosed C := (isClosed_le continuous_r continuous_const).inter
    ((hI.preimage g.cd.continuous).inter g.closed_bad)
  have layer' : C ⊆ layer F.h F.R := fun _ hy =>
    ⟨hI₁ hy.2.1, hy.1.trans_lt hR⟩
  let K := C ∩ {y | F.ρ y = F.ρ x}
  have sub : K ⊆ F.zone := fun _ hy =>
    ⟨layer' hy.1, (show _ = F.ρ x from hy.2).trans_lt hx.2⟩
  have ck : IsClosed K := ContinuousOn.preimage_isClosed_of_isClosed
    (fun y h => (g.ρ _ (layer' h)).continuousAt.continuousWithinAt) hc isClosed_singleton

  have he : ∀ y ∈ K, ∀ i : ℤ, y + i • shift F.P ∈ K ∧ f (y + i • shift F.P) = f y := by
    rintro y ⟨⟨yr, (yh : F.h y ∈ I), yb⟩, yp⟩ i
    exact ⟨⟨⟨(per_r.zsmul i y).trans_le yr,
      (show F.h _ ∈ I from (g.per_h.zsmul i y).symm ▸ yh), g.shift_bad i yb⟩,
      (g.per_ρ.zsmul i y).trans yp⟩, pf.zsmul i y⟩
  obtain ⟨y, hy, mn⟩ := min_periodic (S := K) g.pos ⟨x, ⟨hr, hxI, hb⟩, rfl⟩
    ((compact_box F.P R).of_isClosed_subset
      ((isClosed_Icc.preimage (continuous_apply 0)).inter ck)
      (fun _ hz => ⟨hz.1, hz.2.1.1⟩))
    (cf.mono sub) he
  have bad := hy.1.2.2
  obtain ⟨t, ht, h₁, h₂, lt⟩ := step y (sub hy) hy.1.2.1 hy.1.1 (g.ne_launch (sub hy) bad)
  exact lt.not_ge (mn ⟨⟨h₂, h₁, g.bad_step bad ht⟩, (g.aperture ht).trans hy.2⟩)

private lemma near0 (hx : x ∈ F.zone) : Tendsto (F.line x) (𝓝 0) (𝓝 x) := by
  have h := (g.deriv (g.initial hx)).continuousAt.tendsto
  rwa [start] at h

private lemma near_life (hx : x ∈ F.zone) : ∀ᶠ t in 𝓝 0, t ∈ F.life x :=
  (g.valid.isOpen_life 0 x).mem_nhds (g.initial hx)

private lemma inward (hx : x ∈ F.zone) {R} (hl : F.lip ≤ R) (hr : r x ≤ R) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), r (F.line x t) < R := by
  rcases hr.eq_or_lt with rfl | h
  · have d := g.deriv (g.initial hx)
    have diff : DifferentiableAt ℝ r (F.line x 0) := by
      rw [start]
      exact (cd_r (g.rim.1.trans_le hl)).differentiableAt one_ne_zero
    have e := earlier (diff.hasFDerivAt.comp_hasDerivAt 0 d) (by rw [start]; exact g.radial x hx hl)
    simpa only [Function.comp_apply, start] using e
  · exact (g.near0 hx).mono_left nhdsWithin_le_nhds |>.eventually
      (continuous_r.continuousAt (gt_mem_nhds h))

private lemma arrives (hx : x ∈ F.zone) : ∃ t, F.hits x t := by
  let R := max F.lip (r x)
  have hr : r x ≤ R := le_max_right ..
  have hl : F.lip ≤ R := le_max_left ..
  have hR : R < F.R := max_lt g.rim.2 hx.1.2
  rcases le_total launch (F.h x) with h | h
  · have hmin : -1 < launch := by norm_num [launch]
    apply g.escape hx isClosed_Ici (fun _ h => hmin.trans_le h) h hr hR
      (fun _ h => (g.tag _ h).continuousAt.continuousWithinAt) g.per_tag
    intro y hy yh yr ne
    have ye := lt_of_le_of_ne yh (Ne.symm ne)
    have ev₁ := (g.near0 hy).eventually (g.cd.continuous.continuousAt (lt_mem_nhds ye))
    have d := (g.tag _ (g.finish (g.initial hy))).hasFDerivAt.comp_hasDerivAt 0
      (g.deriv (g.initial hy))
    have ev₂ := earlier d (by rw [start]; exact g.pace y hy)
    obtain ⟨t, h₁, h₂, h₃, h₄⟩ := ((g.near_life hy).filter_mono nhdsWithin_le_nhds |>.and
      ((ev₁.filter_mono nhdsWithin_le_nhds).and
        ((g.inward hy hl yr).and ev₂))).exists
    simp only [Function.comp_apply, start] at h₄
    exact ⟨t, h₁, mem_Ici.mpr h₂.le, h₃.le, h₄⟩

  · apply g.escape hx isClosed_Icc (fun _ h => hx.1.1.trans_le h.1) ⟨le_rfl, h⟩ hr hR
      g.cd.continuous.neg.continuousOn (fun _ => congrArg Neg.neg (g.per_h _))
    intro y hy yh yr ne
    have ye := lt_of_le_of_ne yh.2 ne
    have ev := (g.near0 hy).eventually (g.cd.continuous.continuousAt (gt_mem_nhds ye))
    have ev' := ((g.near_life hy).and ev).filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    obtain ⟨t, ⟨ht, h₁⟩, h₂⟩ := (ev'.and self_mem_nhdsWithin).exists
    have lo := h₁.trans_le low
    have h₃ := g.lower (g.initial hy) ht h₂ lo.le
    rw [start] at h₃
    have h₄ : r (F.line y t) < F.lip :=
      lt_of_not_ge fun ge => lo.not_ge (g.high _ (g.finish ht) ge).le
    exact ⟨_, ht, ⟨yh.1.trans h₃.le, h₁.le⟩, h₄.le.trans hl, neg_lt_neg h₃⟩

end Good

open Classical in
/-- Signed flight time since launch. -/
def age (x : V 4) : ℝ := if x ∈ F.zone then - Classical.epsilon (F.hits x) else 0

namespace Good
variable {F : Flight} {m : ℕ} (g : F.Good m) {x : V 4} {t : ℝ}
include g

lemma age_hits (hx : x ∈ F.zone) : F.hits x (-F.age x) := by
  rw [age, ite_eq_left hx, neg_neg]
  exact Classical.epsilon_spec (g.arrives hx)

lemma cd_age (hx : x ∈ F.zone) : ContDiffAt ℝ m F.age x := by
  obtain ⟨u, hu, h⟩ := g.persist (g.age_hits hx)
  apply hu.neg.congr_of_eventuallyEq
  filter_upwards [h, g.open_zone.mem_nhds hx] with y hy hy'
  exact neg_eq_iff_eq_neg.mp (g.unique (g.age_hits hy') hy)

lemma age_line (hx : x ∈ F.zone) (ht : t ∈ F.life x) :
    F.age (F.line x t) = F.age x + t := by
  have h := g.age_hits hx
  have e := g.move ht h.1
  have hage := g.unique (g.age_hits (g.finish ht)) ⟨e.1, by rw [e.2, h.2]⟩
  exact (neg_eq_iff_eq_neg.mp hage).trans (by abel)

lemma per_age : Per F.P F.age := by
  suffices ∀ x (i : ℤ), F.age (x + i • shift F.P) = F.age x from fun x => by simpa using this x 1
  intro x i
  by_cases hx : x ∈ F.zone
  · have h := g.age_hits hx
    have e := g.line_shift i h.1
    exact neg_injective (g.unique (g.age_hits ((g.per_zone _ _).mpr hx))
      ⟨e.1, by rw [e.2, g.per_h.zsmul i, h.2]⟩)
  · rw [age, age, ite_eq_right ((g.per_zone _ _).not.mpr hx), ite_eq_right hx]

lemma life_launch (hx : x ∈ F.zone) (ht : t ∈ uIcc 0 (-F.age x)) : t ∈ F.life x :=
  g.through (g.age_hits hx).1 ht

lemma kept_low (hx : x ∈ F.zone) (ht : t ∈ uIcc 0 (-F.age x))
    {a : ℝ} (ha : launch < a) (ha' : a ≤ 0) (h : F.h x < a) :
    F.h (F.line x t) < a := by
  rcases (mem_uIcc.mp ht) with ⟨_, ht'⟩ | ⟨_, ht'⟩
  · have e := g.age_hits hx
    rcases ht'.eq_or_lt with rfl | lt
    · exact e.2.trans_lt ha
    · exact (g.lower (g.life_launch hx ht) e.1 lt (e.2.le.trans low)).trans (e.2.trans_lt ha)
  · have h₀ : F.h (F.line x 0) < a := by rw [start]; exact h
    rcases ht'.eq_or_lt with rfl | lt
    · exact h₀
    · exact (g.lower (g.life_launch hx ht) (g.initial hx) lt (h₀.le.trans ha')).trans h₀

lemma rate (hx : x ∈ F.zone) :
    fderiv ℝ F.age x (F.velocity x) = 1 := by
  have c : DifferentiableAt ℝ F.age (F.line x 0) := (g.cd_age
    (g.finish (g.initial hx))).differentiableAt (one_pos.trans_le g.one).ne'
  have a := c.hasFDerivAt.comp_hasDerivAt 0 (g.deriv (g.initial hx))
  rw [start] at a
  refine a.unique (((hasDerivAt_id' (0 : ℝ)).const_add (F.age x)).congr_of_eventuallyEq ?_)
  exact (g.near_life hx).mono fun _ ht => g.age_line hx ht

end Good

end Flight

end

end

/-! ## Wave correction -/

open scoped Extensions.Matrix

open Set Filter Topology WJ Stab.Laser Ultra Focus
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

@[expose] public section

abbrev roof : ℕ := 1000000000

abbrev Field (ι : Type) := V 4 → ι → ℝ
abbrev Coeff (ι : Type) := V 4 → LC ι ℝ

structure Ray where
  φ : V 4 → ℝ
  ρ : V 4 → ℝ

/-- Through order `k` on `S`, including near its boundary (testing at
limited points). -/
def Through {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (V 4)) (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∀ ⦃z : V 4⦄ ⦃x : Hy (V 4)⦄, Near (𝓝 z) x → Ev (x ∈ S) → J k A f x

variable {ι : Type} [Fintype ι]

def readout : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  .pi fun i => Complex.reCLM ∘L .proj i

def pulse [UIdx] (p : Ray) (A : Wave ι) : Field ι :=
  readout ∘ modulate p.φ A

/-- Finite-order wave profile. A positive width is used for the
single waves; a negative sentinel (and nonnegative aperture function)
could encode a zero amplitude. -/
structure Fit (p : Ray) (P a : ℝ) (S : Set (V 4)) (k : ℕ)
    (f : Hy (Field ι)) (A : Hy (Wave ι)) : Prop where
  per : Ev (Per P A)
  mask : Ev (∀ x ∈ S, a < p.ρ x → A x = 0)
  amp : Through S k 1 A
  error : Through S k (gap k) (f - pulse p A)

def Represented (p : Ray) (P a : ℝ) (S : Set (V 4)) (k : ℕ)
    (f : Hy (Field ι)) : Prop :=
  ∃ A : Hy (Wave ι), Fit p P a S k f A

def μ (h : V 4 → ℝ) : V 4 → ℝ := fun x => Real.smoothTransition (3 * h x + 2)

def collar (h : V 4 → ℝ) (R : ℝ) : Set (V 4) :=
  {x | x ∈ layer h R ∧ h x < 0}

def belt (h : V 4 → ℝ) (R : ℝ) : Set (V 4) :=
  {x | -1 ≤ h x ∧ r x ≤ R}

def flight (p : Ray) (l : Coeff ι) (h : V 4 → ℝ) (P R' lip : ℝ) (tag : V 4 → ℝ) : Flight :=
  ⟨h, p.ρ, tag, fun x => (l x).vel (grad p.φ x), P, R', lip⟩

/-- Passage with a little room to spare; the ray geometry is needed
through a slightly larger radius R'. -/
structure Passage (p : Ray) (l : Coeff ι) (h : V 4 → ℝ) (P R R' : ℝ) : Prop where
  room : R < R'
  climb : ∃ lip < R, ∃ tag, (flight p l h P R' lip tag).Good roof
  reg : ∀ x ∈ belt h R', ContDiffAt ℝ roof l x
  ρ : ∀ x ∈ belt h R', ContinuousAt p.ρ x
  sign : ∀ x ∈ layer h R', 0 ≤ p.ρ x
  φ : ∀ x ∈ belt h R', ContDiffAt ℝ roof p.φ x
  per_φ : Per P p.φ
  per_l : ∀ x ∈ lane h R' p.ρ, l (x + shift P) = l x
  wave : ∀ x ∈ lane h R' p.ρ,
    symb (l x).a (grad p.φ x) = 0 ∧ (l x).tc (grad p.φ x) ≠ 0

variable {p : Ray} {l : Coeff ι} {P R R' a : ℝ} {h : V 4 → ℝ} {k : ℕ}

namespace Passage

variable (g : Passage p l h P R R')
include g

lemma pos : 0 < P := by obtain ⟨_, _, _, f⟩ := g.climb; exact f.pos
lemma cd : ContDiff ℝ roof h := by obtain ⟨_, _, _, f⟩ := g.climb; exact f.cd
lemma per_h : Per P h := by obtain ⟨_, _, _, f⟩ := g.climb; exact f.per_h
lemma per_ρ : Per P p.ρ := by obtain ⟨_, _, _, f⟩ := g.climb; exact f.per_ρ
lemma per_μ : Per P (μ h) := fun x => by unfold μ; rw [g.per_h]

lemma cd_μ : ContDiff ℝ roof (μ h) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul g.cd).add contDiff_const)

lemma openLayer : IsOpen (layer h R) := open_layer g.cd.continuous
lemma openCollar : IsOpen (collar h R) := g.openLayer.inter (isOpen_lt g.cd.continuous continuous_const)
lemma wider : layer h R ⊆ layer h R' := fun _ hx => ⟨hx.1, hx.2.trans g.room⟩

lemma near_belt {z : V 4} {x : Hy (V 4)} (hz : Near (𝓝 z) x) (hx : Ev (x ∈ layer h R')) : z ∈ belt h R' :=
  ⟨(Near.const _).le (hz.map_nhds g.cd.continuous.continuousAt) (hx.mono fun h => h.1.le),
   (hz.map_nhds continuous_r.continuousAt).le (Near.const _) (hx.mono fun h => h.2.le)⟩

lemma phase : Through (layer h R) roof 1 p.φ :=
  fun _ _ hz hx => JetAt.of_near (g.φ _ (g.near_belt hz (hx.mono fun h => g.wider h))) hz

lemma coeff : Through (layer h R) roof 1 l :=
  fun _ _ hz hx => JetAt.of_near (g.reg _ (g.near_belt hz (hx.mono fun h => g.wider h))) hz

lemma μ_one {x} (hx : -(1 / 4 : ℝ) < h x) : μ h =ᶠ[𝓝 x] fun _ => 1 :=
  (g.cd.continuous.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ h =>
    Real.smoothTransition.one_of_one_le (by linarith)

lemma μ_zero {x} (hx : h x < -0.7) : μ h =ᶠ[𝓝 x] fun _ => 0 :=
  (g.cd.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)

end Passage

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Hy ℝ} {u : Hy (V 4 → E)} {x : Hy (V 4)}

lemma weaken {m} (h : J m A u x) (hk : k ≤ m) : J k A u x :=
  h.of_le (.of_forall hk)

lemma by_scalar {v : Hy (V 4 → ℝ)} (h : J k 1 v x)
    (g : J k A u x) : J k A (v • u) x := by
  simpa only [one_mul] using! h.smul g (.const _)

lemma j2_bound {b : Budget} (h : JetAt b (k + 2) A u x) : JetAt b k A (j2 u) x := by
  refine JetAt.prodMk (JetAt.prodMk (h.of_le (.of_forall (by omega))) (JetAt.pi ?_)) (JetAt.pi ?_)
  · intro i; exact (h.pd _).of_le (.of_forall (by omega))
  · exact fun i => .pi fun j => (h.pd _).pd _

lemma germ2 (h : J (k + 2) A u x) :
    Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y) :=
  (weaken h (Nat.le_add_left 2 k)).cd.mono fun h => h.eventually (by decide)

lemma wc_bound {v : Hy (Field ι)} (g : J k 1 l x)
    (h : J (k + 2) A v x) : J k A (wc l v) x := by
  simpa only [one_mul] using! g.bilinear (LC.residL ι ℝ) (j2_bound h) (.const _)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : V 4 → E} {v : V 4 → ℝ}

lemma per_smul (hv : Per P v) (hu : Per P u) : Per P (v • u) :=
  fun _ => congrArg₂ (· • ·) (hv _) (hu _)

lemma per_pd (hu : Per P u) (i) : Per P (pd i u) := by
  intro x
  have e : (fun x => u (x + shift P)) = u := funext hu
  rw [pd, ← fderiv_comp_add_right, e]
  rfl

lemma per_j2 (hu : Per P u) : Per P (j2 u) :=
  fun x => Prod.ext (Prod.ext (hu x) (funext fun i => per_pd hu i x))
    (funext fun i => funext fun j => per_pd (per_pd hu j) i x)

end

omit [Fintype ι] in
lemma per_mod [UIdx] {A : Wave ι}
    (hp : Per P p.φ) (ha : Per P A) : Per P (modulate p.φ A) :=
  fun _ => by simp only [modulate, hp _, ha _]

lemma per_pulse [UIdx] {A : Wave ι}
    (hp : Per P p.φ) (ha : Per P A) : Per P (pulse p A) :=
  (per_mod hp ha).comp _

end

/-! ## Complex commutator

The field `raw` is `[emit l, μ h] (modulate p.φ A)`; instead of
computing the commutator explicitly we can use `SolverAPI.accelerator_bound`
twice (`load_jet`) because the phase is null.
-/

variable {ι : Type} [Fintype ι] {p : Ray} {l : Coeff ι} {P R R' a : ℝ} {h : V 4 → ℝ} {k : ℕ}

namespace Correct

section
variable (p l h) [UIdx]

def raw (A : Wave ι) :=
  emit l (μ h • modulate p.φ A) - μ h • emit l (modulate p.φ A)

def load (A : Wave ι) :=
  K⁻¹ • demod p.φ (raw p l h A)

variable {x : V 4}

omit [UIdx] in
lemma emit_period {A : Wave ι} (ha : Per P A) (hl : l (x + shift P) = l x) :
    emit l A (x + shift P) = emit l A x := by rw [emit, hl, per_j2 ha]; rfl

variable {p l h}

lemma load_period {A : Wave ι} (g : Passage p l h P R R')
    (ha : Per P A) (hx : x ∈ lane h R' p.ρ) :
    load p l h A (x + shift P) = load p l h A x := by
  have hm := per_mod g.per_φ ha
  suffices raw p l h A (x + shift P) = raw p l h A x by
    exact congrArg (K⁻¹ • ·) (congrArg₂ (· • ·) (congrArg untone (g.per_φ _)) this)
  exact congrArg₂ (· - ·)
    (emit_period l (per_smul g.per_μ hm) (g.per_l _ hx))
    (congrArg₂ (· • ·) (g.per_μ _) (emit_period l hm (g.per_l _ hx)))

lemma load_eq (A : Wave ι) :
    load p l h A = K⁻¹ • (accelerator p.φ l (μ h • A) - μ h • accelerator p.φ l A) := by
  have e : μ h • modulate p.φ A = modulate p.φ (μ h • A) :=
    funext fun x => smul_comm (μ h x) (tone (p.φ x)) (A x)
  unfold load raw
  rw [e]
  refine congrArg _ (funext fun x => ?_)
  simp only [demod, accelerator, Pi.sub_apply]
  rw [smul_sub]
  exact congrArg₂ (· - ·) rfl (smul_comm (untone (p.φ x)) (μ h x) (emit l (modulate p.φ A) x))

lemma raw_off {A : Wave ι}
    (d : (∃ c : ℝ, μ h =ᶠ[𝓝 x] fun _ => c) ∨ A =ᶠ[𝓝 x]0) : raw p l h A x = 0 := by
  let b := modulate p.φ A
  have hw : μ h • b =ᶠ[𝓝 x] (μ h x) • b := by
    rcases d with ⟨c, d⟩|d
    · filter_upwards [d] with y hy
      change μ h y • b y = μ h x • b y
      rw [hy, d.self_of_nhds]
    · filter_upwards [d] with y (hy : A y = 0)
      change μ h y • (b y) = μ h x • (b y)
      simp [b, modulate, hy]
  change wc (fun y => (l y).toComplex) (μ h • b) x - μ h x • wc (fun y => (l y).toComplex) b x = 0
  rw [wc_congr rfl hw, wc_const_smul, sub_self]

lemma load_off {A : Wave ι}
    (d : (∃ c : ℝ, μ h =ᶠ[𝓝 x] fun _ => c) ∨ A =ᶠ[𝓝 x]0) : load p l h A x = 0 := by
  simp [load, demod, raw_off d]

end

section
variable (g : Passage p l h P R R') {z : V 4}
include g

lemma openZ : IsOpen (lane h R' p.ρ) := by obtain ⟨_, _, _, f⟩ := g.climb; exact f.open_zone

lemma low (hz : z ∈ lane h R' p.ρ) (hh : h z < 0) : z ∈ collar h R := by
  obtain ⟨lip, hr, _, f⟩ := g.climb
  have small : r z < lip := lt_of_not_ge fun he => hh.not_ge (f.high _ hz he).le
  exact ⟨⟨hz.1.1, small.trans hr⟩, hh⟩

lemma load_jet [SolverAPI] {A : Hy (Wave ι)} (hk : k + 2 ≤ roof)
    (ha : Through (collar h R) (k + 2) 1 A) :
    LocalJet (lane h R' p.ρ) k 1 (load p l h A) := by
  intro z hz x hn
  by_cases lo : h z < 0
  · have h₁ := hn.mem (g.openCollar.mem_nhds (low g hz lo))
    have h₂ := hn.mem (g.openLayer.mem_nhds (low g hz lo).1)
    have μb : J (k + 2) 1 (μ h) x := weaken (JetAt.of_near g.cd_μ.contDiffAt hn) hk
    have e := hn.mem ((openZ g).mem_nhds hz)
    have gain {B : Hy (Wave ι)} (hb : J (k + 2) 1 B x) :
        J k K (accelerator p.φ l B) x := by
      simpa only [mul_one] using SolverAPI.accelerator_bound
        (weaken (g.phase hn h₂) hk) (weaken (g.coeff hn h₂) (show k ≤ roof by omega))
        (e.mono fun hx => ((openZ g).eventually_mem hx).mono fun _ hy => (g.wave _ hy).1) hb
    have h₃ := ha hn h₁
    have good := (gain (by_scalar μb h₃)).sub (by_scalar (weaken μb (by omega)) (gain h₃))
    simp only [load_eq]
    have ne : ∀ [UIdx], K⁻¹ * K = 1 := inv_mul_cancel₀ K_pos.ne'
    simpa only [ne] using! good.const_smul (Budget.Bound.refl K⁻¹)
  have hv := hn.eventually ((g.μ_one (x := z) (by linarith)).eventually_nhds.eventually_nhds)
  exact JetAt.zero.congr (hv.mono fun _ hv => hv.mono fun _ e => load_off (.inl ⟨_, e⟩))

end

/-! ## Solve on the lane by the finite retarded correction -/

def mute (p : Ray) (h : V 4 → ℝ) (R' a : ℝ) :=
  {x | x ∈ lane h R' p.ρ ∧ (h x < -0.7 ∨ a < p.ρ x)}

structure Thin (p : Ray) (l : Coeff ι) (h : V 4 → ℝ) (P R' a : ℝ) (k : ℕ)
    (A b : Hy (Wave ι)) : Prop where
  jet : LocalJet (lane h R' p.ρ) (k + 2) 1 b
  error : LocalJet (lane h R' p.ρ) k (gap k) (emit l (modulate p.φ b) - raw p l h A)
  per : Ev (Per P b)
  off : Ev (∀ x ∈ mute p h R' a, b x = 0)

section

variable (g : Passage p l h P R R')
include g

lemma mute_open : IsOpen (mute p h R' a) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, hc⟩
  apply inter_mem ((openZ g).mem_nhds hx)
  rcases hc with hc|hc
  · exact (g.cd.continuous.continuousAt.eventually (gt_mem_nhds hc)).mono fun _ => Or.inl
  exact ((g.ρ x ⟨hx.1.1.le, hx.1.2.le⟩).eventually (lt_mem_nhds hc)).mono fun _ => Or.inr

lemma mask_germ {S : Set (V 4)} (ho : IsOpen S) (sub : S⊆layer h R') {A : Wave ι}
    (ha : ∀ x ∈ S, a < p.ρ x → A x = 0) {x} (hx : x ∈ S) (hx' : a < p.ρ x) :
    A =ᶠ[𝓝 x]0 := by
  filter_upwards [ho.mem_nhds hx, g.ρ x ⟨(sub hx).1.le, (sub hx).2.le⟩ (lt_mem_nhds hx')] with y hy hy'
  exact ha _ hy hy'

lemma load_mute [UIdx] {A : Wave ι} (ha : ∀ x ∈ collar h R, a < p.ρ x → A x = 0) :
    ∀ x ∈ mute p h R' a, load p l h A x = 0 := by
  rintro x ⟨hx, lo|wide⟩
  · exact load_off (.inl ⟨_, g.μ_zero lo⟩)
  by_cases lo : h x < 0
  · exact load_off (.inr (mask_germ g g.openCollar (fun _ hy => g.wider hy.1) ha (low g hx lo) wide))
  exact load_off (.inl ⟨_, g.μ_one (by linarith)⟩)

omit g in
lemma ui {t b : ℝ} (ht : t ∈ uIcc 0 b) : t - b ∈ uIcc 0 (-b) := by
  rcases mem_uIcc.mp ht with ⟨h₁, h₂⟩|⟨h₁, h₂⟩
  · exact mem_uIcc.mpr (.inr ⟨by linarith, by linarith⟩)
  · exact mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩)

lemma path (hk : k ≤ roof) :
    ∃ r : Route ι, r.U = lane h R' p.ρ ∧ r.φ = p.φ ∧ r.l = l ∧
      r.OK k ∧ r.Back (mute p h R' a) ∧ r.Repeat (shift P) := by
  obtain ⟨lip, _, tag, f⟩ := g.climb
  let F := flight p l h P R' lip tag
  have hk' : (k : ℕ∞ω) ≤ roof := by exact_mod_cast hk
  have sub {x} (hx : x ∈ F.zone) : x ∈ belt h R' := ⟨hx.1.1.le, hx.1.2.le⟩
  refine ⟨⟨F.zone, p.φ, l, F.age, fun x t => F.line x (t - F.age x)⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨f.open_zone,
      fun x hx => ((g.φ x (sub hx)).of_le hk').contDiffWithinAt,
      fun x hx => ((g.reg x (sub hx)).of_le hk').contDiffWithinAt,
      fun x hx => (g.wave x hx).1, fun x hx => (g.wave x hx).2,
      fun _ hx => ((f.cd_age hx).of_le hk').contDiffWithinAt,
      fun _ hx => f.rate hx, ?_, ?_⟩
    · intro x _
      change F.line x (F.age x - F.age x) = x
      rw [sub_self, F.start]
    · intro x hx t ht
      have hb := f.life_launch hx (ui ht)
      refine ⟨f.finish hb, ?_⟩
      apply HasDerivAt.hasDerivWithinAt
      have d := (f.deriv hb).scomp t ((hasDerivAt_id' t).sub_const _)
      rw [one_smul] at d
      exact d
  · refine ⟨mute_open g, fun _ hx => hx.1, ?_⟩
    rintro x ⟨hx, hm⟩ t ht
    have hb := f.life_launch hx (ui ht)
    refine ⟨f.finish hb, ?_⟩
    rcases hm with lo | wide
    · exact .inl (f.kept_low hx (ui ht) (by norm_num [Flight.launch]) (by norm_num) lo)
    · exact .inr (wide.trans_eq (f.aperture hb).symm)
  · exact ⟨fun x => by simpa only [one_smul] using! f.per_zone 1 x,
      fun x _ => g.per_φ x, fun x hx => g.per_l x hx, fun x _ => f.per_age x⟩

omit g in
lemma load_error [UIdx] (A b : Wave ι) :
    modulate p.φ (accelerator p.φ l b - K • load p l h A) =
      emit l (modulate p.φ b) - raw p l h A := by
  rw [load, smul_inv_smul₀ K_pos.ne', accelerator]
  have e (b c : Wave ι) : demod p.φ b - demod p.φ c = demod p.φ (b - c) :=
    funext fun x => (smul_sub _ _ _).symm
  rw [e, modulate_demod]

lemma thin [SolverAPI] {f : Hy (Field ι)} {A : Hy (Wave ι)} {m : ℕ}
    (ha : Fit p P a (collar h R) m f A) (hk : 5 * k + 12 ≤ m) (hm : m ≤ roof) :
    ∃ b : Hy (Wave ι), Thin p l h P R' a k A b := by
  obtain ⟨r, u, eφ, el, ok, back, rep⟩ := path g (a := a) (k := 5 * k + 10) (by omega)
  have j : LocalJet r.U (5 * k + 10) 1 (load p l h A) := by
    rw [u]
    exact load_jet g (by omega) (fun _ _ hz hx => weaken (ha.amp hz hx) hk)
  obtain ⟨b, c⟩ := SolverAPI.solve (k + 2) (k + k) (by omega) ok j
  refine ⟨b, ?_, ?_, ?_, c.back back (ha.mask.mono fun h => load_mute g h)⟩
  · rw [← u]; exact c.jet
  · have w := c.error
    rw [u, eφ, el] at w
    intro z hz x hn
    have js := weaken (w z hz x hn) (Nat.le_add_right k 2)
    have ph : J k 1 p.φ x :=
      weaken (JetAt.of_near (g.φ _ ⟨hz.1.1.le, hz.1.2.le⟩) hn) (by omega)
    have err := (modulate_jet ph js).mono (gap_cost (j := k) le_rfl)
    simpa only [load_error] using err
  · apply c.periodic rep
    rw [u]
    exact ha.per.mono fun e _ hx => load_period g e hx

end

end Correct

/-! ## A radial cut -/

@[expose] public section

structure Cut (R R' : ℝ) where
  f : V 4 → ℝ
  radius : ℝ
  room : radius < R'
  one : ∀ x, r x < R → f x = 1
  zero : ∀ x, radius < r x → f x = 0
  cd : ContDiff ℝ ∞ f
  per (P : ℝ) : Per P f

lemma cut (hr : 0 < R) (h : R < R') : Nonempty (Cut R R') := by
  obtain ⟨s, hl, hu⟩ := exists_between h
  let f := fun x => Real.smoothTransition ((s - r x) / (s - R))
  have hp := sub_pos.mpr hl
  have one x (hx : r x < R) : f x = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div hp).mpr (sub_le_sub_left hx.le _))
  refine ⟨f, s, hu, one, fun _ hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) hp.le), ?_,
    fun _ => per_r.comp (fun t => Real.smoothTransition ((s - t) / (s - R)))⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases lo : r x < R
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((continuous_r.continuousAt.eventually (gt_mem_nhds lo)).mono one)
  exact Real.smoothTransition.contDiff.contDiffAt.comp x
    ((contDiffAt_const.sub (cd_r (hr.trans_le (not_lt.mp lo)))).div_const _)

lemma Passage.rad (g : Passage p l h P R R') : 0 < R := by
  obtain ⟨_, hr, _, f⟩ := g.climb
  exact f.rim.1.trans hr

end

namespace Correct

/-! ## Globalize the correction

We only use the amplitude on a slightly smaller layer than the
one on which we solve. There exist margins (mute sections) at both
the bottom edge (height) and the aperture edge.
-/

structure Global (p : Ray) (l : Coeff ι) (h : V 4 → ℝ) (P R a : ℝ) (k : ℕ)
    (A b : Hy (Wave ι)) : Prop where
  jet : Through (layer h R) (k + 2) 1 b
  error : Through (layer h R) k (gap k) (emit l (modulate p.φ b) - raw p l h A)
  per : Ev (Per P b)
  cd : Ev (ContDiff ℝ (k + 2 : ℕ) (modulate p.φ b))
  mask : Ev (∀ x, h x < -0.7 ∨ a < p.ρ x → b x = 0)

section
open Ultra.Extensions
variable (p h a) (c : Cut R R')

def core := {x | (r x ≤ c.radius ∧ -0.7 ≤ h x) ∧ p.ρ x ≤ a}

def extend (b : Wave ι) := (lane h R' p.ρ).indicator (c.f • b)

variable {p h a}

lemma limit {x} (hx : r x ≤ c.radius ∧ -0.7 ≤ h x) : x ∈ layer h R' :=
  ⟨(by norm_num : (-1 : ℝ) < -0.7).trans_le hx.2, hx.1.trans_lt c.room⟩

lemma sub (ha : a < 2) : core p a h c ⊆ lane h R' p.ρ :=
  fun _ hx => ⟨limit c hx.1, hx.2.trans_lt ha⟩

lemma closed (g : Passage p l h P R R') : IsClosed (core p a h c) := by
  have hc := (isClosed_le continuous_r (continuous_const (y := c.radius))).inter
    (isClosed_le (continuous_const (y := -0.7)) g.cd.continuous)
  exact ContinuousOn.preimage_isClosed_of_isClosed
    (fun _ hx => (g.ρ _ ⟨(limit c hx).1.le, (limit c hx).2.le⟩).continuousWithinAt) hc isClosed_Iic

variable {A b : Hy (Wave ι)} (t : Thin p l h P R' a k A b)
include t

lemma support : Ev (∀ x∉core p a h c, extend p h c b x = 0) := by
  filter_upwards [t.off] with _ off
  intro x hx
  by_cases e : x ∈ lane h R' p.ρ
  · rw [extend, indicator_of_mem e]
    change c.f x • b x = 0
    by_cases high : c.radius < r x
    · rw [c.zero _ high, zero_smul]
    have low : h x < -0.7 ∨ a < p.ρ x := by
      by_contra! hn
      exact hx ⟨⟨not_lt.mp high, hn.1⟩, hn.2⟩
    rw [off x ⟨e, low⟩, smul_zero]
  · rw [extend, indicator_of_notMem e]

variable (g : Passage p l h P R R')
include g

lemma periodic : Ev (Per P (extend p h c b)) := by
  obtain ⟨_, _, _, f⟩ := g.climb
  filter_upwards [t.per] with _ pb
  intro x
  have e : x + shift P ∈ lane h R' p.ρ ↔ x ∈ lane h R' p.ρ := by
    simpa only [one_smul] using! f.per_zone 1 x
  by_cases hx : x ∈ lane h R' p.ρ
  · rw [extend, indicator_of_mem (e.mpr hx), indicator_of_mem hx]; exact per_smul (c.per _) pb x
  · rw [extend, indicator_of_notMem (e.not.mpr hx), indicator_of_notMem hx]

lemma cut_jet (ha : a < 2) {x : Hy (V 4)} {z} (hn : Near (𝓝 z) x) :
    J (k + 2) 1 (extend p h c b) x := by
  by_cases hx : z ∈ core p a h c
  · have hz := sub c ha hx
    apply (by_scalar (JetAt.of_near (c.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hn)
      (t.jet z hz x hn)).congr
    filter_upwards [hn.mem ((openZ g).mem_nhds hz)] with _ hx
    exact ((openZ g).eventually_mem hx).mono fun _ hy => indicator_of_mem hy _
  · apply JetAt.zero.congr
    filter_upwards [support c t, hn.mem ((closed c g).isOpen_compl.mem_nhds hx)] with _ sup hx
    exact (((closed c g).isOpen_compl).eventually_mem hx).mono sup

lemma cd (ha : a < 2) (hk : k + 2 ≤ roof) :
    Ev (ContDiff ℝ (k + 2 : ℕ) (modulate p.φ (extend p h c b))) := by
  let S := {x ∈ core p a h c | x 0 ∈ Icc 0 P}
  have hc : IsCompact S := (compact_box P c.radius).of_isClosed_subset
    ((closed c g).inter (isClosed_Icc.preimage (continuous_apply 0))) (fun _ hx => ⟨hx.2, hx.1.1.1⟩)
  have reg : Ev (∀ x ∈ S, ContDiffAt ℝ (k + 2 : ℕ) (extend p h c b) x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_, _, hn⟩ := hc.exists_near hx
    exact (cut_jet c t g ha hn).cd
  filter_upwards [reg, periodic c t g, support c t] with _ reg per sup
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨i, hi⟩ := on_period g.pos x
  have cy : ContDiffAt ℝ (k + 2 : ℕ) (modulate p.φ (extend p h c b)) (x + i • shift P) := by
    by_cases hx : x + i • shift P ∈ core p a h c
    · have h' := (sub c ha hx).1
      exact modulate_cd ((g.φ _ ⟨h'.1.le, h'.2.le⟩).of_le (by exact_mod_cast hk))
        (reg _ ⟨hx, hi⟩)
    · apply contDiffAt_const (c := 0) |>.congr_of_eventuallyEq
      filter_upwards [(closed c g).isOpen_compl.mem_nhds hx] with _ he
      rw [modulate, sup _ he, smul_zero]
  have cy' := cy.comp x (contDiffAt_id.add (contDiffAt_const (c := i • shift P)))
  exact cy'.congr_of_eventuallyEq (.of_forall fun y => ((per_mod g.per_φ per).zsmul i y).symm)

omit g t in
lemma emit_congr (l : Coeff ι) {A b : Wave ι} {x} (h : A =ᶠ[𝓝 x] b) : emit l A x = emit l b x :=
  by rw [emit, emit, j2_congr h]

lemma error (ha : a < 2)
    (mask : Ev (∀ x ∈ collar h R, a < p.ρ x → A x = 0)) :
    Through (layer h R) k (gap k) (emit l (modulate p.φ (extend p h c b)) - raw p l h A) := by
  intro z x hn hx
  by_cases hz : z ∈ lane h R' p.ρ
  · apply (t.error z hz x hn).congr
    filter_upwards [hn.mem ((openZ g).mem_nhds hz), hx] with _ hz hx
    have em : modulate p.φ (extend p h c b) =ᶠ[𝓝 x] modulate p.φ b := by
      filter_upwards [(openZ g).mem_nhds hz, g.openLayer.mem_nhds hx] with y hy hy'
      rw [modulate, extend, indicator_of_mem hy]
      change _ • (c.f y • b y) = _
      rw [c.one _ hy'.2, one_smul]; rfl
    filter_upwards [em.eventually_nhds] with _ em
    exact sub_left_inj.mpr (emit_congr l em)
  have bw := g.near_belt hn (hx.mono fun h => g.wider h)
  have r0 : r z ≤ R := (hn.map_nhds continuous_r.continuousAt).le (Near.const _) (hx.mono fun h => h.2.le)
  have off : z∉core p a h c := fun h => hz (sub c ha h)
  have hd : ∀ᶠ y in 𝓝 z, h y < -0.7 ∨ a < p.ρ y := by
    by_cases low : h z < -0.7
    · exact (g.cd.continuous.continuousAt.eventually (gt_mem_nhds low)).mono fun _ => Or.inl
    have wide : 2 ≤ p.ρ z := not_lt.mp fun ht => hz ⟨⟨by linarith, r0.trans_lt g.room⟩, ht⟩
    exact ((g.ρ _ bw).eventually (lt_mem_nhds (ha.trans_le wide))).mono fun _ => Or.inr
  apply JetAt.zero.congr
  filter_upwards [hx, hn.mem ((closed c g).isOpen_compl.mem_nhds off), hn.eventually hd.eventually_nhds,
    mask, support c t] with _ hx off hd mask sup
  have em : modulate p.φ (extend p h c b) =ᶠ[𝓝 x]0 := by
    filter_upwards [(closed c g).isOpen_compl.mem_nhds off] with _ hy
    rw [modulate, sup _ hy, smul_zero]; rfl
  filter_upwards [em.eventually_nhds, hd, g.openLayer.mem_nhds hx] with y em hy hy'
  have ew : emit l (modulate p.φ (extend p h c b)) y = 0 :=
    (emit_congr l em).trans (wc_zero (fun y => (l y).toComplex))
  refine sub_eq_zero.mpr (ew.trans (raw_off ?_).symm)
  rcases hy with lo | wide
  · exact .inl ⟨_, g.μ_zero lo⟩
  by_cases lo : h y < 0
  · exact .inr (mask_germ g g.openCollar (fun _ hz => g.wider hz.1) mask ⟨hy', lo⟩ wide)
  exact .inl ⟨_, g.μ_one (by linarith)⟩

end

lemma global [SolverAPI] (g : Passage p l h P R R') (ha : a < 2)
    {f : Hy (Field ι)} {A : Hy (Wave ι)} {m : ℕ}
    (hq : Fit p P a (collar h R) m f A) (hk : 5 * k + 12 ≤ m) (hm : m ≤ roof) :
    ∃ b : Hy (Wave ι), Global p l h P R a k A b := by
  obtain ⟨b, t⟩ := thin g hq hk hm
  obtain ⟨c⟩ := cut g.rad g.room
  refine ⟨extend p h c b, fun _ _ hn _ => cut_jet c t g ha hn, error c t g ha hq.mask,
    periodic c t g, cd c t g ha (by omega), ?_⟩
  filter_upwards [support c t] with _ sup
  intro x hx
  apply sup
  rintro ⟨⟨_, hi⟩, hw⟩
  exact hx.elim (·.not_ge hi) (·.not_ge hw)

/-! ## Return to real coefficients -/

section
variable {c : V 4 → ℝ} {A b : Wave ι}

def comm (l : Coeff ι) (c : V 4 → ℝ) (f : Field ι) :=
  wc l (c • f) - c • wc l f

lemma read_wc {x} (d : ContDiffAt ℝ 2 A x) :
    wc l (readout ∘ A) x = readout (emit l A x) := by
  have e := wc_real l Complex.reCLM d
  exact e

lemma read_raw [UIdx] {x} (d : ContDiffAt ℝ 2 (modulate p.φ A) x)
    (hc : ContDiffAt ℝ 2 (μ h) x) :
    readout (raw p l h A x) = comm l (μ h) (pulse p A) x := by
  have eq : μ h • pulse p A = readout ∘ (μ h • modulate p.φ A) :=
    funext fun x => (map_smul readout (μ h x) _).symm
  unfold raw comm
  rw [eq, Pi.sub_apply, Pi.sub_apply, map_sub, read_wc (hc.smul d)]
  exact sub_right_inj.mpr ((map_smul readout (μ h x) _).trans
    (congrArg ((μ h x) • ·) (read_wc d (l := l)).symm))

variable {x : V 4} {f f' : Field ι}

lemma comm_sub (d : ContDiffAt ℝ 2 f x) (d' : ContDiffAt ℝ 2 f' x)
    (hc : ContDiffAt ℝ 2 c x) :
    comm l c (f - f') x = comm l c f x - comm l c f' x := by
  unfold comm
  rw [smul_sub, Pi.sub_apply, wc_sub _ (hc.smul d) (hc.smul d')]
  change _ - c x • wc l (f - f') x = _
  rw [wc_sub _ d d', smul_sub, sub_sub_sub_comm]; rfl

lemma comm_zero (hc : c =ᶠ[𝓝 x] fun _ => 1) : comm l c f x = 0 := by
  have e : c • f =ᶠ[𝓝 x] f := hc.mono fun y hy => by
    change c y • f y = _
    rw [hy, one_smul]
  change wc l (c • f) x - c x • wc l f x = _
  rw [hc.self_of_nhds, one_smul, wc_congr rfl e, sub_self]

end

section
variable {c : V 4 → ℝ} {A b : Hy (Wave ι)} {f : Hy (Field ι)} {m : ℕ}

lemma comm_bound {x : Hy (V 4)} (hl : J k 1 l x) (hc : J (k + 2) 1 c x)
    (hf : J (k + 2) (gap k) f x) :
    J k (gap k) (comm l c f) x :=
  (wc_bound hl (by_scalar hc hf)).sub (by_scalar (weaken hc (by omega)) (wc_bound hl hf))

variable (g : Passage p l h P R R')
include g

lemma residual (hf : Fit p P a (collar h R) m f A)
    (cd : Ev (ContDiff ℝ (k + 2 : ℕ) f))
    (hk : k + 2 ≤ m) (hm : m ≤ roof) (t : Global p l h P R a k A b) :
    Through (layer h R) k (gap k)
      (wc l (μ h • f - pulse p b) - μ h • wc l f) := by
  intro z x hn hx
  have hc : ContDiff ℝ (k + 2 : ℕ) (μ h) := g.cd_μ.of_le (by exact_mod_cast hk.trans hm)
  have k₂ : (2 : ℕ∞ω) ≤ ↑(k + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 k
  have read :
      J k (gap k) (comm l (μ h) f - readout ∘ raw p l h A) x := by
    by_cases lo : h z < 0
    · have hcol : Ev (x ∈ collar h R) := by
        filter_upwards [hx, hn.mem (g.cd.continuous.continuousAt (gt_mem_nhds lo))] with _ hx lo using ⟨hx, lo⟩
      apply (comm_bound (weaken (g.coeff hn hx) (by omega))
        (JetAt.of_near hc.contDiffAt hn)
        ((weaken (hf.error hn hcol) hk).mono (gap_le (by omega)))).congr
      filter_upwards [cd, germ2 (weaken (g.phase hn hx) (hk.trans hm)), germ2 (weaken (hf.amp hn hcol) hk)]
        with _ cd p' q'
      filter_upwards [p', q'] with y ph amp
      have d := modulate_cd ph amp
      have r : ContDiffAt ℝ 2 (pulse p A) y := (readout (ι := ι)).contDiff.contDiffAt.comp y d
      rw [comm_sub (cd.of_le k₂).contDiffAt r (hc.of_le k₂).contDiffAt,
        Pi.sub_apply, Function.comp_apply, read_raw d (hc.of_le k₂).contDiffAt]
    · apply JetAt.zero.congr
      filter_upwards [hn.eventually ((g.μ_one (x := z) (by linarith)).eventually_nhds.eventually_nhds)]
        with _ e
      filter_upwards [e] with y hy
      rw [Pi.sub_apply, Function.comp_apply, comm_zero hy, raw_off (.inl ⟨_, hy⟩), map_zero, sub_self]
  apply (read.sub ((t.error hn hx).map readout)).congr
  filter_upwards [cd, t.cd] with _ cd bcd
  apply Filter.Eventually.of_forall
  intro y
  have d := (bcd.of_le k₂).contDiffAt (x := y)
  have r : ContDiffAt ℝ 2 (pulse p b) y := (readout (ι := ι)).contDiff.contDiffAt.comp y d
  have df : ContDiffAt ℝ 2 (μ h • f) y := ((hc.smul cd).of_le k₂).contDiffAt
  simp only [Pi.sub_apply, Function.comp_apply, map_sub]
  rw [wc_sub _ df r, ← read_wc d, sub_sub_sub_cancel_right, sub_right_comm]
  rfl

lemma complement {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Hy (V 4 → E)} {C : Hy ℝ} (hv : Through (collar h R) k C v) (hk : k ≤ roof) :
    Through (layer h R) k C ((1 - μ h) • v) := by
  intro z x hn hx
  by_cases lo : h z < 0
  · have hc : ContDiff ℝ k (1 - μ h) := (contDiff_const.sub g.cd_μ).of_le (by exact_mod_cast hk)
    apply by_scalar (JetAt.of_near hc.contDiffAt hn) (hv hn ?_)
    filter_upwards [hx, hn.mem (g.cd.continuous.continuousAt (gt_mem_nhds lo))] with _ hx lo using ⟨hx, lo⟩
  apply JetAt.zero.congr
  filter_upwards [hn.eventually ((g.μ_one (x := z) (by linarith)).eventually_nhds)] with _ e
  filter_upwards [e] with y hy
  change (1 - μ h y) • v y = 0
  rw [hy, sub_self, zero_smul]

omit g in
lemma meld [UIdx] (f : Field ι) (c : V 4 → ℝ) (A b : Wave ι) :
    f - (c • f - pulse p b) - pulse p ((1 - c) • A + b) = (1 - c) • (f - pulse p A) := by
  have e : pulse p ((1 - c) • A + b) = (1 - c) • pulse p A + pulse p b := by
    funext x
    change readout (tone (p.φ x) • ((1 - c x) • A x + b x)) = _
    rw [smul_add, smul_comm _ (1 - c x), map_add, map_smul]
    rfl
  rw [e, smul_sub, sub_smul 1 c f, one_smul]
  abel

lemma merge (hf : Fit p P a (collar h R) m f A) (hk : k ≤ m) (hm : m ≤ roof)
    (t : Global p l h P R a k A b) :
    Represented p P a (layer h R) k (f - (μ h • f - pulse p b)) := by
  refine ⟨(1 - μ h) • A + b, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hf.per, t.per] with _ ha hb
    exact (per_smul ((show Per P (1 : V 4 → ℝ) from fun _ => rfl).sub g.per_μ) ha).add hb
  · filter_upwards [hf.mask, t.mask] with _ ma mb
    intro x hx wide
    change (1 - μ h x) • A x + b x = 0
    rw [mb _ (.inr wide), add_zero]
    by_cases lo : h x < 0
    · rw [ma _ ⟨hx, lo⟩ wide, smul_zero]
    · rw [(g.μ_one (x := x) (by linarith)).self_of_nhds, sub_self, zero_smul]
  · exact fun _ _ hn hx => (weaken (complement g hf.amp hm hn hx) hk).add
      (weaken (t.jet hn hx) (by omega))
  · simp only [meld]
    exact fun _ _ hn hx => (weaken (complement g hf.error hm hn hx) hk).mono (gap_le hk)

end

end Correct

/-- The correction step. Subtract the continuing signal from the switched-on
coefficient to obtain `y`. Then `f-y` has a wave representation globally
on the layer; and the commutator error has been removed (the estimate for
`wc l y`). The wave equation's stability will be applied to `y`. -/
public theorem Passage.correct [SolverAPI] (g : Passage p l h P R R')
    {f : Hy (Field ι)} {m : ℕ}
    (hf : Represented p P a (collar h R) m f)
    (cd : Ev (ContDiff ℝ (k + 2 : ℕ) f))
    (pf : Ev (Per P f))
    (ha : a < 2)
    (hk : 5 * k + 12 ≤ m)
    (hm : m ≤ roof) :
    ∃ y : Hy (Field ι), Ev (Per P y) ∧ Ev (ContDiff ℝ (k + 2 : ℕ) y) ∧
      Ev (∀ x, h x < -0.7 → y x = 0) ∧
      Represented p P a (layer h R) k (f - y) ∧
      Through (layer h R) k (gap k) (wc l y - μ h • wc l f) := by
  obtain ⟨A, hf⟩ := hf
  obtain ⟨b, t⟩ := Correct.global g ha hf hk hm
  refine ⟨μ h • f - pulse p b, ?_, ?_, ?_, Correct.merge g hf (by omega) hm t,
    Correct.residual g hf cd (by omega) hm t⟩
  · filter_upwards [pf, t.per] with _ pf pb
    exact (per_smul g.per_μ pf).sub (per_pulse g.per_φ pb)
  · filter_upwards [cd, t.cd] with _ cd hb
    have kn : (k + 2 : ℕ) ≤ roof := by omega
    have d := (readout (ι := ι)).contDiff.comp hb
    exact ((g.cd_μ.of_le (by exact_mod_cast kn)).smul cd).sub d
  · filter_upwards [t.mask] with _ mb
    intro x lo
    change μ h x • f x - readout (tone (p.φ x) • b x) = 0
    rw [(g.μ_zero lo).self_of_nhds, zero_smul, mb x (.inl lo), smul_zero, map_zero, sub_self]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension
