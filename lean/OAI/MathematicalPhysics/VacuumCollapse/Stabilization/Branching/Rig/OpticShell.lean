module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Shell assumptions for optical estimates

Ms, Mt. In addition to size bounds, we use:
* inner region model (in terms of an already constructed flat packet);
* in the strong case: away from sites, labels for detecting glancing.
  A patch carries potentially many labels.

Here the assertions about sites concern only the **big** sites (all sites
in a strong array). We use the relative radius
`Kit.rel` (distance to the nearest site or puncture, plus the core scale,
in units of local cylinder radius). Tested independently at each spacetime
point. Half phases will be treated separately.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl Set Metric
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Kit

variable (d : Kit)

def sites : Set (V 4) := insert 0 {z | ∃ i, d.big i ∧ z = (d.vertex i).x}

lemma sites_nonempty : d.sites.Nonempty := ⟨0, Or.inl rfl⟩

def distTo (z : V 4) : ℝ := infDist z d.sites

def rel (r : ℝ) (z : V 4) : ℝ := r + d.distTo z / rad z

lemma distTo_nonneg (z : V 4) : 0 ≤ d.distTo z := infDist_nonneg

lemma distTo_le (z : V 4) : d.distTo z ≤ ‖z‖ := by
  simpa [distTo] using infDist_le_dist_of_mem (x := z) (show 0 ∈ d.sites from Or.inl rfl)

lemma distTo_le_vertex {i : Lift} (hi : d.big i) (z : V 4) :
    d.distTo z ≤ ‖z - (d.vertex i).x‖ :=
  (infDist_le_dist_of_mem (x := z) (Or.inr ⟨_, hi, rfl⟩ : (d.vertex i).x ∈ d.sites)).trans
    (dist_eq_norm z _).le

lemma distTo_approx {z : V 4} {r : ℝ} (hr : d.distTo z < r) :
    ‖z‖ < r ∨ ∃ i, d.big i ∧ ‖z - (d.vertex i).x‖ < r := by
  obtain ⟨y, hy, he⟩ := (infDist_lt_iff d.sites_nonempty).mp hr
  rcases hy with rfl | ⟨i, hi, rfl⟩
  · left; simpa using he
  · exact Or.inr ⟨_, hi, by rwa [← dist_eq_norm]⟩

lemma abs_distTo_sub_le (z y : V 4) : |d.distTo z - d.distTo y| ≤ ‖z - y‖ := by
  simpa only [Real.norm_eq_abs, dist_eq_norm, NNReal.coe_one, one_mul, distTo] using
    (lipschitz_infDist_pt d.sites).dist_le_mul z y

private lemma sites_dy (l : ℤ) {z} (hz : z ∈ d.sites) :
    dy (l * d.period) z ∈ d.sites := by
  rcases hz with rfl | ⟨i, hi, rfl⟩
  · exact Or.inl (dy_of_zero _)
  refine Or.inr ⟨(i.1,l+i.2), hi, ?_⟩
  change dy _ (dy (i.2 * _) _) = dy ((l+i.2) * _) _
  rw [add_mul, dy_add]

private lemma distTo_dy_mul_le (l : ℤ) (z : V 4) :
    2 ^ (l * d.period) * d.distTo z ≤ d.distTo (dy (l * d.period) z) := by
  refine (le_infDist d.sites_nonempty).mpr fun y hy => ?_
  refine (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (x := z) (d.sites_dy (-l) hy))
    (by positivity)).trans ?_
  conv_rhs => rw [← dy_dy_neg (l * d.period) y]
  rw [neg_mul, dist_eq_norm, dist_eq_norm]
  generalize dy (-(l * d.period)) y = y'
  rw [dy, dy, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma distTo_dy_mul (l : ℤ) (z : V 4) :
    d.distTo (dy (l * d.period) z) = 2 ^ (l * d.period) * d.distTo z := by
  apply le_antisymm _ (d.distTo_dy_mul_le l z)
  have h := d.distTo_dy_mul_le (-l) (dy (l * d.period) z)
  rw [neg_mul, dy_neg_dy, zpow_neg] at h
  exact (inv_mul_le_iff₀ (by positivity)).mp h

lemma rel_echo (r : ℝ) : Echo d.period (d.rel r) := by
  intro z
  rw [rel, rel, ← one_mul (d.period : ℤ), d.distTo_dy_mul, rad_dy,
    mul_div_mul_left _ _ (by positivity)]

lemma scale_le_rel (r : ℝ) (z : V 4) : r ≤ d.rel r z :=
  le_add_of_nonneg_right (div_nonneg (d.distTo_nonneg z) (rad_nonneg z))

end Kit

namespace Optic
open scoped SmoothBranching.Ultra.Grow

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom

variable {E : Type*}

def Raw (scale : ℝ) (f : V 4 → E) (z : V 4) : V 4 → E :=
  fun y => f (z + (scale * rad z) • y)

abbrev RawJet [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : Budget) (A scale : Hy ℝ) (f : Hy (V 4 → E)) (z : Hy (V 4)) :=
  AllJetAt β A (Raw scale f z) 0

def inFrame (r : ℝ) (v : Vertex) (h : Fabric) : Fabric :=
  fun y => Pulse.action v.E *ᵥ h (v.x + (v.L * r) • (v.E *ᵥ y))

section
variable [Zoom] [Depth]

/-- Shell size through boosts and inner-scale model, strong array. -/
structure StrongShell (d : Hy Kit) (h : Hy Fabric) (k : Hy (ℕ → Fabric)) : Prop where
  size (z : Hy (V 4)) : Ev (z ∈ X) →
    RawJet subp (Real.sqrt b * r / d.rel r z) r h z
  inner (i : Hy Lift) : Ev (d.big i) → ∀ y : Hy (V 4), ‖y‖ ≲[poly] 1 →
    AllJetAt poly r (inFrame r (d.vertex i) h - k i.1) y

/-- Optical labels, evaluated at a point in a grazing patch. All non-negligible
first derivatives are confined to the union of their shells. -/
structure Marked (d : Hy Kit) (h : Hy Fabric) (I : Hy (Finset Lift))
    (s : Hy (Lift → V 4 → ℝ)) (z : Hy (V 4)) : Prop where
  label : ∀ i : Hy Lift, Ev (i ∈ I) →
    AllJetAt poly 1 (s i) z ∧ ‖grad (s i) z‖ ≐[poly] 1 ∧
      Ev (Bichar.Wav (met d.g z) (grad (s i) z))
  off : (∀ i : Hy Lift, Ev (i ∈ I) → r ≺[poly] s i z) →
    ‖fderiv ℝ (met h) z‖ ≺[poly] 1
  graze (L : Hy (V 4)) :
    Ev (L 0 = 1 ∧ bil (met d.g z) L L = 0) →
    (∀ i : Hy Lift, Ev (i ∈ I) → r ≺[poly] s i z ∨ fderiv ℝ (s i) z L ≺[poly] 1) →
    ∀ V : Hy (V 4), ‖V‖ ≲[poly] 1 →
      ‖fderiv ℝ (met h) z V *ᵥ L‖ ≺[poly] 1 ∧
      (bil (met d.g z) L V ≺[poly] 1 → ‖fderiv ℝ (met h) z V‖ ≺[poly] 1)

def StrongGraze (d : Hy Kit) (h : Hy Fabric) : Prop :=
  ∀ z : Hy (V 4), rad z ≐[mac] 1 → d.rel r z ≐[poly] 1 →
    ∃ (I : Hy (Finset Lift)) (s : Hy (Lift → V 4 → ℝ)), Nat.cast I.card ≲[poly] 1 ∧
      ∀ y : Hy (V 4), ‖y - z‖ ≺[poly] 1 → Marked d h I s y

/-- Weak shell chart on a matching region much larger than r. Scaled pullback
of the Minkowski metric and flat perturbation, errors with respective scales
(chart radius R and pulse width r). -/
structure Flattened (g h : Hy Fabric) (v : Hy Vertex) (k : Hy Fabric)
    (Z : Hy (V 4 → V 4)) (z : Hy (V 4)) (R : Hy ℝ) : Prop where
  chart : RawJet poly (R^2) R (fun y => Z y - v.L⁻¹ • (v.E⁻¹ *ᵥ (y - v.x))) z
  base : RawJet poly (R^2) R (fun y => g y - Pulse.bg (v.L • jacmat Z y)) z
  incr : RawJet poly (r ^ (1.495 : ℝ) * R + r ^ (1.995 : ℝ)) r
    (fun y => h y - Pulse.action (v.L • jacmat Z y) *ᵥ k (r⁻¹ • Z y)) z

structure WeakShell (d : Hy Kit) (h : Hy Fabric) (k : Hy (ℕ → Fabric)) : Prop where
  size (z : Hy (V 4)) : Ev (z ∈ X) →
    RawJet poly (r ^ (1.495 : ℝ) / d.rel r z) r h z
  inner (i : Hy Lift) : Ev (d.big i) → rad (d.vertex i).x ≐[mac] 1 →
    ∃ Z : Hy (V 4 → V 4), ∀ z : Hy (V 4),
      ‖z - (d.vertex i).x‖ ≲[poly] r ^ (0.30 : ℝ) →
      Flattened d.g h (d.vertex i) (k i.1) Z z (r + ‖z - (d.vertex i).x‖)

end

/-! ## Time charges -/

open SmoothBranching.Gauge MeasureTheory

/-- Recentered time majorants, L¹ or L² with respect to q. -/
def Dose (β : Budget) (p : OneTwo) (A : Hy ℝ) (U : Hy (ℤ → V 4 → ℝ)) : Prop :=
  ∀ j : Hy ℤ, ∃ f : Hy (ℝ → ℝ),
    Ev (Continuous f ∧ ∀ z, rad z ∈ Icc (1/128) (1/5) → U j z ≤ f (z 0)) ∧
    f ≲g[β, L p (volume.restrict (Icc (-1) 1))] A

def Load [Zoom] [Depth] (β : Budget) (A : Hy ℝ) (w : Hy Fabric) : Prop :=
  ∀ k : ℕ, Dose β .two A (fun j z => jnorm k (fun u => w (dy j (z + r • u))) 0)

variable {β β' : Budget} {p : OneTwo} {A A' : Hy ℝ}
  {U V' : Hy (ℤ → V 4 → ℝ)}

lemma Dose.add (hu : Dose β p A U) (hv : Dose β p A V') :
    Dose β p A (fun j z => U j z + V' j z) := by
  intro j
  obtain ⟨f, hf, h⟩ := hu j
  obtain ⟨g, hg, h'⟩ := hv j
  refine ⟨_, ?_, h.ladd h'⟩
  filter_upwards [hf, hg] with i hf hg using
    ⟨hf.1.add hg.1, fun z hz => add_le_add (hf.2 z hz) (hg.2 z hz)⟩

lemma Dose.of_le (hu : Dose β p A U)
    (h : Ev (∀ j z, rad z ∈ Icc (1/128) (1/5) → V' j z ≤ U j z)) :
    Dose β p A V' := by
  intro j
  obtain ⟨f, hf, hg⟩ := hu j
  refine ⟨_, ?_, hg⟩
  filter_upwards [hf, h] with i hf h using
    ⟨hf.1, fun z hz => (h _ z hz).trans (hf.2 z hz)⟩

lemma Dose.mono_budget (hu : Dose β p A U) (h : β ≤ β') :
    Dose β' p A U := by
  intro j
  obtain ⟨f, hf, hg⟩ := hu j
  exact ⟨_, hf, hg.mono h⟩

lemma Dose.mono (hu : Dose β p A U) (h : A ≲[β] A') :
    Dose β p A' U := by
  intro j
  obtain ⟨f, hf, hg⟩ := hu j
  exact ⟨_, hf, hg.trans h⟩

lemma Dose.of_bounded
    (h : ∀ (j : Hy ℤ) (z : Hy (V 4)), Ev (rad z ∈ Icc (1/128) (1/5)) →
      U j z ≲[β] A) :
    Dose β p A U := by
  intro j
  obtain ⟨C, hc, hp, h⟩ :=
    β.uniform (fun z => rad z ∈ Icc (1/128) (1/5)) (U j) (fun _ => A) (h j)
  refine ⟨fun _ => C * |A|, ?_, ?_⟩
  · filter_upwards [h] with i h using
      ⟨continuous_const, fun z hz => (le_abs_self _).trans (h z hz)⟩
  · refine (GBound.lbound (r := A) ?_ ?_).trans ?_
    · exact .of_forall inferInstance
    · intro
      simp only [Real.norm_eq_abs]; ugrow [β.bound_one.mpr hc]
    · ugrow []

/-- Sup and integrated error scale, respectively (A, B). -/
structure Remainder [Zoom] [Depth] (β : Budget) (A B : Hy ℝ) (w : Hy Fabric) : Prop where
  jet (z : Hy (V 4)) : Ev (z ∈ X) → RawJet β A r w z
  load : Load β B w

variable [Zoom] [Depth] {B B' : Hy ℝ} {w w' : Hy Fabric}

lemma Remainder.mono_budget (h : Remainder β A B w) (hβ : β ≤ β') :
    Remainder β' A B w :=
  ⟨fun _ hz => (h.jet _ hz).mono_budget hβ, fun k => (h.load k).mono_budget hβ⟩

lemma Remainder.mono (h : Remainder β A B w)
    (hA : A ≲[β] A') (hB : B ≲[β] B') : Remainder β A' B' w :=
  ⟨fun _ hz => (h.jet _ hz).mono hA, fun k => (h.load k).mono hB⟩

omit [Zoom] [Depth] in
lemma RawJet.cd [NormedAddCommGroup E] [NormedSpace ℝ E] {scale : Hy ℝ}
    {z : Hy (V 4)} {f : Hy (V 4 → E)}
    (h : RawJet β A scale f z) (hz : Ev (z ∈ X)) (hs : Ev (scale ≠ 0)) (k : ℕ) :
    Ev (ContDiffAt ℝ k f z) := by
  filter_upwards [hz, hs, (h k).cd] with i hz hs hd
  let g y := (scale * rad z)⁻¹ • (y - z)
  have hg : g z = 0 := by simp [g]
  rw [← hg] at hd
  have e : Raw scale f z ∘ g = f := by
    funext y
    unfold g
    rw [Function.comp_apply, Raw,
      smul_inv_smul₀ (mul_ne_zero hs (rad_pos_iff.mpr hz).ne'), add_sub_cancel]
  rw [← e]
  exact hd.comp z (by unfold g; fun_prop)

lemma Remainder.cd [Early] (h : Remainder β A B w) (k : ℕ) :
    Ev (∀ z ∈ X, ContDiffAt ℝ k w z) := by
  rw [ev_forall]; intro z
  rw [ev_imp]; intro hz
  exact (h.jet z hz).cd hz (r_pos.mono fun h => h.ne') k

lemma Remainder.add [Early] (h : Remainder β A B w) (h' : Remainder β A B w') :
    Remainder β A B (w + w') := by
  refine ⟨fun _ hz => (h.jet _ hz).add (h'.jet _ hz), fun k => ?_⟩
  refine ((h.load k).add (h'.load k)).of_le ?_
  filter_upwards [h.cd k, h'.cd k] with i h h' j z hz
  let m u := dy j (z + r • u)
  have hx : m 0 ∈ X := by
    have hz' : 0 < rad z := (by norm_num : (0:ℝ) < 1/128).trans_le hz.1
    have hz'' := rad_pos_iff.mp hz'
    change m 0 ≠ 0
    simpa [m] using hz''
  have hd : ContDiffAt ℝ k m 0 := by unfold m dy; fun_prop
  exact jnorm_add ((h _ hx).comp _ hd) ((h' _ hx).comp _ hd)

end Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
