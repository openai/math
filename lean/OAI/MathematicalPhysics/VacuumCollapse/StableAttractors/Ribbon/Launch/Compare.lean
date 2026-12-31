module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoxDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Smooth

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Bounded
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoundedProp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODERhythm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

/-!
# Low trajectory estimates: comparison implementation

Internal module. See `Bounds`, `Low` for input, output.

1. Tools: pairs of nearby jets, and pairs of IVPs (`Twin`, `Parallel`).
2. Integrate the deep leg in comoving coordinates. Also with a small
   shift of label — thus also off the reference trajectory.
3. Master segment:
   * Check the same IVP criteria and geometric regularity in master.
   * Match at the seam.
   * Integrate, and again get the off-trajectory estimates.
   * Transport.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch

set_option autoImplicit false

open Ray (Phase)
open Set Filter Topology Function Gauge Ode
open MeasureTheory
open scoped Accelerate

variable {K : Scale} {ε t s r : ℋ ℝ}

section
variable {n k : ℕ∞} {G : Gauge}
  {P E F ι J : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  {p : ℋ P} {x y z : ℋ E}

/-! ## Halo estimates -/

abbrev Thin (K : Scale) (ε : ℋ ℝ) : Prop := ¬ K.g.Dom (1 : ℋ ℝ) ε

lemma Thin.zero : Thin K 0 := by
  intro h
  have ne := h.ne_of_ne (by evt []; simp)
  simp at ne

namespace Halo

lemma c_of (h : Thin K ε) (hx : K.g.Dom (x - y) ε) : Halo K x y :=
  fun he => h (he.trans hx.norm)

lemma c_eq (he : Ev (x = y)) : Halo K x y :=
  c_of Thin.zero <| Dom.zero.congr (by evt [he]; rw [he, sub_self])

lemma c_self : Halo K x x := c_eq (Ev.all rfl)

lemma c_trans (h : Halo K x y) (g : Halo K y z) : Halo K x z := by
  rcases Dom.total (G := K.g) ‖x - y‖ ‖y - z‖ with l | l
  · exact c_of g <| (l.of_norm.add .self_norm).congr (Ev.all <| sub_add_sub_cancel ..)
  · exact c_of h <| (Dom.self_norm.add l.of_norm).congr (Ev.all <| sub_add_sub_cancel ..)

lemma c_cv (h : Halo K x y) : Cv (x - y) 0 :=
  cv_zero_iff.mpr fun hb => h hb.of_ordinary

lemma c_limit {a : E} (h : Halo K x y) (hy : Cv y a) : Cv x a := by
  have hz := h.c_cv.add hy
  rw [zero_add] at hz
  exact Cv.congr_ev hz (Ev.all <| sub_add_cancel ..)

lemma c_ord (h : Halo K x y) (hy : ordinary.Dom y 1) : ordinary.Dom x 1 :=
  (h.c_cv.dom.add hy).congr (Ev.all <| sub_add_cancel ..)

lemma c_fst {x y : ℋ (E × F)} (h : Halo K x y) : Halo K x.1 y.1 :=
  c_of h (.of_le (by evt []; exact (norm_fst_le (x - y)).trans (le_abs_self _)))

end Halo

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma Halo.c_seg (h : Halo K x y) (hz : Ev (z ∈ segment ℝ y x)) :
    Halo K z y := by
  refine Halo.c_of h (Dom.of_le ?_)
  evt [hz]
  rw [abs_norm, ← dist_eq_norm, ← dist_eq_norm]
  apply (convex_closedBall y (dist x y)).segment_subset ?_ ?_ hz
  · exact Metric.mem_closedBall_self dist_nonneg
  · exact Metric.mem_closedBall.mpr le_rfl

variable [Axes P ι] {f g : ℋ (P → E)}

lemma thin_sym (h : Thin K ε) (hf : K.g.Sym k f p (fun _ => 1) ε)
    (hs : K.g.Dom (1 : ℋ ℝ) s) :
    ordinary.Sym k f p (fun _ => 1) s := by
  refine ⟨hf.uc, fun w hw _ => ?_⟩
  have hb := hf.bound w hw
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one] at hb ⊢
  apply Dom.of_norm
  exact (Dom.total ‖_‖ s).resolve_right (fun h' => h (hs.trans (h'.of_ordinary.trans hb.norm)))

-- Identity substitution (with convenient parameter passing).

lemma diag_drift (G : Gauge) (k : ℕ∞) (p : ℋ P) :
    G.Drift k id p (fun _ => 1) 1 :=
  Drift.id

lemma sym_sub_self (f : ℋ (P → E)) :
    G.Sym k (fun x => f x - f x) p (fun _ => 1) ε := by
  simp only [sub_self]
  exact .zero

/-! ## Low jet comparison -/

/-- Paired fields bounded ordinarily through order n; compared at cost ε through k.
We'll lose one derivative of comparison at each integration. -/
structure Twin (K : Scale) (n k : ℕ∞) (ε : ℋ ℝ) (f g : ℋ (P → E)) (p : ℋ P) : Prop where
  ref : ordinary.Sym n f p (fun _ => 1) 1
  actual : ordinary.Sym n g p (fun _ => 1) 1
  diff : K.g.Sym k (fun x => g x - f x) p (fun _ => 1) ε

namespace Twin

lemma halo (h : Twin K n k ε f g p) (he : Thin K ε) : Halo K (g p) (f p) :=
  Halo.c_of he h.diff.val

lemma lower {n' k' : ℕ∞} (h : Twin K n k ε f g p) (hn : n' ≤ n) (hk : k' ≤ k) :
    Twin K n' k' ε f g p :=
  ⟨h.ref.lower hn, h.actual.lower hn, h.diff.lower hk⟩

lemma start (hf : ordinary.Sym n f p (fun _ => 1) 1)
    (hd : K.g.Sym n (fun x => g x - f x) p (fun _ => 1) ε) (he : Thin K ε) :
    Twin K n n ε f g p :=
  ⟨hf, by simpa only [sub_add_cancel] using (thin_sym he hd .refl).add hf, hd⟩

lemma refl (hf : ordinary.Sym n f p (fun _ => 1) 1) : Twin K n k ε f f p :=
  ⟨hf, hf, sym_sub_self _⟩

lemma congr {f' g' : ℋ (P → E)} (h : Twin K n k ε f g p)
    (hf : Ev (f' =ᶠ[𝓝 p] f)) (hg : Ev (g' =ᶠ[𝓝 p] g)) :
    Twin K n k ε f' g' p :=
  ⟨h.ref.congr hf, h.actual.congr hg, h.diff.congr (by evt [hf, hg]; exact hg.sub hf)⟩

lemma prod {f' g' : ℋ (P → F)} (h : Twin K n k ε f g p) (h' : Twin K n k ε f' g' p) :
    Twin K n k ε (fun x => (f x, f' x)) (fun x => (g x, g' x)) p :=
  ⟨h.ref.prodMk h'.ref, h.actual.prodMk h'.actual, h.diff.prodMk h'.diff⟩

lemma fst {f g : ℋ (P → E × F)} (h : Twin K n k ε f g p) :
    Twin K n k ε (fun x => (f x).1) (fun x => (g x).1) p :=
  ⟨h.ref.fst, h.actual.fst, h.diff.fst⟩

lemma snd {f g : ℋ (P → E × F)} (h : Twin K n k ε f g p) :
    Twin K n k ε (fun x => (f x).2) (fun x => (g x).2) p :=
  ⟨h.ref.snd, h.actual.snd, h.diff.snd⟩

lemma pi [Fintype J] {f g : ℋ (P → J → E)}
    (h : ∀ i, Twin K n k ε (fun x => f x i) (fun x => g x i) p) :
    Twin K n k ε f g p :=
  ⟨.pi fun i => (h i).ref, .pi fun i => (h i).actual, .pi fun i => (h i).diff⟩

lemma apply [Fintype J] {f g : ℋ (P → J → E)} (h : Twin K n k ε f g p) (i : J) :
    Twin K n k ε (fun x => f x i) (fun x => g x i) p :=
  ⟨h.ref.apply i, h.actual.apply i, h.diff.apply i⟩

lemma partial_pair (h : Twin K (n + 1) (k + 1) ε f g p) (i : ι) :
    Twin K n k ε (pd i f) (pd i g) p := by
  refine ⟨by simpa using h.ref.pd i le_rfl, by simpa using h.actual.pd i le_rfl, ?_⟩
  have H := h.diff.pd i le_rfl
  simp only [mul_one] at H
  apply H.congr
  have hl : 1 ≤ n + 1 := le_add_self
  evt [h.ref.uc.ev_one hl, h.actual.uc.ev_one hl] with a b
  filter_upwards [a.eventually (by simp), b.eventually (by simp)] with y ay by'
  exact (pd_sub i (by'.differentiableAt (by simp)) (ay.differentiableAt (by simp))).symm

section
variable [Axes E J] [Fintype J] {a b : ℋ (E → F)}

lemma pre (h : Twin K n k ε a b (f p)) (hk : k ≤ n)
    (hf : ordinary.Drift n f p (fun _ => 1) 1) :
    Twin K n k ε (fun x => a (f x)) (fun x => b (f x)) p :=
  ⟨h.ref.comp hf.fits_one, h.actual.comp hf.fits_one,
    h.diff.comp (hf.lower hk).of_ordinary.fits_one⟩

/-- Pairwise composition when the outer pair works in the halo. -/
lemma comp [Fintype ι] (h : Twin K n k ε f g p) (he : Thin K ε) (hk : k + 1 ≤ n)
    (ho : ∀ z : ℋ E, Halo K z (f p) → Twin K n k ε a b z) :
    Twin K n k ε (fun x => a (f x)) (fun x => b (g x)) p := by
  have l : k ≤ n := le_self_add.trans hk
  have hg := (ho _ (h.halo he)).pre l h.actual.drift
  refine ⟨((ho _ .c_self).pre l h.ref.drift).ref, hg.actual, ?_⟩
  have hstep := h.diff.comp_sub_one (g := a) (h.actual.lower l).drift.of_ordinary
    (h.ref.lower l).drift.of_ordinary
    (fun z hz => ((ho z ((h.halo he).c_seg hz)).ref.lower hk).drift.of_ordinary)
  simpa only [sub_add_sub_cancel] using hg.diff.add hstep

end

lemma smooth [Fintype ι] [FiniteDimensional ℝ E] (h : Twin K n k ε f g p)
    (he : Thin K ε) (hk : k + 1 ≤ n) {a : E → F} {z : E} (hz : Cv (f p) z) (ha : CAt n a z) :
    Twin K n k ε (fun x => a (f x)) (fun x => a (g x)) p := by
  let := Axes.ofBasis (Module.finBasis ℝ E)
  exact h.comp he hk fun _ hw => refl (CvJet.fixed ha (hw.c_limit hz)).sym

end Twin

/-- Mean-value estimate along a halo. -/
lemma Halo.c_map [Axes E J] [Fintype J] (h : Halo K x y) {a : ℋ (E → F)}
    (ha : ∀ z : ℋ E, Halo K z y → ordinary.Sym 1 a z (fun _ => 1) 1) :
    Halo K (a x) (a y) := by
  -- Use symbol MVT at order zero (on constant inputs).
  have hd : K.g.Sym 0 (fun _ : ℝ => x - y) 0 (fun _ => 1) ‖x - y‖ := Sym.const .self_norm
  exact Halo.c_of h (hd.comp_sub_one (g := a) (.const x) (.const y)
    (fun z hz => (ha z (h.c_seg hz)).drift.of_ordinary)).val

/-! ## Pair of IVPs

Along intervals of possibly unbounded duration we need an integrable majorant, to
get ordinary bounds. -/

def Majorant (b : ℋ (ℝ → ℝ)) (s t : ℋ ℝ) : Prop :=
  Mass ordinary b s t ∧ ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ordinary.Dom (b r) 1

lemma majorant_one (h : ordinary.Dom (t - s) 1) : Majorant (fun _ => 1) s t :=
  ⟨Mass.one h, fun _ _ => .refl⟩

variable [Axes E J] {v w : ℋ (ℝ → E → E)} {Z : ℋ (ℝ → E)}

/-- Low field bounds with integrable envelope along a path. -/
def Calm (v : ℋ (ℝ → E → E)) (Z : ℋ (ℝ → E)) (s t : ℋ ℝ) : Prop :=
  ∃ b : ℋ (ℝ → ℝ), Majorant b s t ∧ ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
    ordinary.Sym 3 (uncurry v) (r, Z r) (fun _ => 1) (b r)

namespace Calm
variable [Fintype J]

lemma exp (h : Calm v Z s t) :
    ordinary.Dom (Real.exp (∫ r in uIcc s t, ‖fderiv ℝ (v r) (Z r)‖)) 1 := by
  obtain ⟨b, hb, hf⟩ := h
  apply hb.1.gronwall
  intro r hr
  have hv : ordinary.Drift 3 (v r) (Z r) (fun _ => 1) (b r) := (hf r hr).curryR.drift
  exact (hv.fderiv_iso (l := 2) le_rfl).val.norm.congr_right (Ev.all <| mul_one _)

private lemma prop_bound (h : Calm v (fun r => flow v s r x) s t) (hf : Ev (Flows v s t x)) :
    PropSmall G (jacPath v s x) s t := by
  let : CompleteSpace E := Ode.axes_complete
  intro r hr u hu
  refine dom_prop ?_ h.exp.of_ordinary (mem_of_prefix hr hu) hr
  obtain ⟨b, -, hv⟩ := h
  exact (jacPath_variation hf (fun r hr => (hv r hr).uc.joint_one (by decide))).1

/-- Actual drift bounds with ordinary constants via the box method and bounded Gronwall. -/
lemma drift [Fintype ι] (h : Calm v (fun r => flow v s r (f p)) s t)
    (hv : Ev (Flows v s t (f p))) (hf : ordinary.Drift 3 f p (fun _ => 1) 1) :
    ordinary.Drift 3 (fun q => flow v s q.1 (f q.2)) (t, p) (fun _ => 1) 1 := by
  have hp := h.prop_bound (G := ordinary) hv
  obtain ⟨b, hb, hs⟩ := h
  have f₀ := drift_of_prop (k := 3) (τ := 1) (by decide) hv (Ev.all one_ne_zero) hb.1
    (fun r hr => by
      simp only [div_one, Sum.elim_lam_const_lam_const]
      exact ⟨(hs r hr).mono (hb.2 r hr), (hs r hr).curryR.drift⟩)
    hp t (Ev.all right_mem_uIcc)
  simp only [inv_one, Sum.elim_lam_const_lam_const] at f₀
  have d := diag_drift ordinary 3 (t, p)
  exact ((Drift.const s).prodMk (d.fst.prodMk (d.snd.fits_one.postDrift hf))).fits_one.postDrift f₀

end Calm

/-- Near pair of vector fields, tested around one reference path. -/
structure Parallel (K : Scale) (k : ℕ∞) (ε : ℋ ℝ) (v w : ℋ (ℝ → E → E)) (Z : ℋ (ℝ → E))
    (s t : ℋ ℝ) : Prop where
  thin : Thin K ε
  duration : K.g.Dom (t - s) 1
  bound : ∃ b : ℋ (ℝ → ℝ), Majorant b s t ∧
    ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ z : ℋ E, Halo K z (Z r) →
      ordinary.Sym 3 (uncurry v) (r, z) (fun _ => 1) (b r) ∧
      ordinary.Sym 3 (uncurry w) (r, z) (fun _ => 1) (b r) ∧
      K.g.Sym (k + 1) (fun q => w q.1 q.2 - v q.1 q.2) (r, z) (fun _ => 1) ε

lemma shorter (hr : Ev (r ∈ uIcc s t)) : G.Dom (r - s) (t - s) :=
  .of_le (hr.mono fun h => abs_sub_left_of_mem_uIcc h)

namespace Parallel

variable (h : Parallel K k ε v w Z s t)
include h

lemma actual {Y : ℋ (ℝ → E)} (hY : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Halo K (Y r) (Z r)) :
    Calm w Y s t := by
  obtain ⟨b, hb, H⟩ := h.bound
  exact ⟨b, hb, fun r hr => (H r hr _ (hY r hr)).2.1⟩

/-- Integrate a pair of nearby IVPs with varying initial data f and g.
The reference path Z is actually a trajectory. Then we also get existence
for the second IVP, and near twins as a function of (endpoint time, data). -/
lemma compare [Fintype ι] [Fintype J]
    (hk : 1 ≤ k) (hk' : k + 1 ≤ 3)
    (init : Twin K 3 (k + 1) ε f g p)
    (hf : Ev (Flows v s t (f p)))
    (hz : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → Ev (flow v s r (f p) = Z r))
    (hcompact : ordinary.Dom (Z t) 1) :
    Ev (Flows w s t (g p)) ∧
    Twin K 3 k ε (fun q => flow v s q.1 (f q.2)) (fun q => flow w s q.1 (g q.2)) (t, p) := by
  obtain ⟨b, hb, H⟩ := h.bound
  have left : Calm v (fun r => flow v s r (f p)) s t :=
    ⟨b, hb, fun r hr => (H r hr _ (Halo.c_eq (hz r hr))).1⟩
  -- Comparison throughout. Propagator bounds come from the reference Calm.
  obtain ⟨hg, near, diff⟩ :=
    compare_ivp (w := w) h.thin hk hf h.duration
      (init.ref.lower hk').drift.of_ordinary init.diff (left.prop_bound hf) fun r hr z hzl => by
        obtain ⟨L, -, d⟩ := H r hr z (Halo.c_trans hzl (Halo.c_eq (hz r hr)))
        exact ⟨((L.mono (hb.2 r hr)).lower hk').of_ordinary, d⟩
  -- Thus we also have Calm on the second trajectory: upgrade to ordinary bounds.
  have halos (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) : Halo K (flow w s r (g p)) (Z r) :=
    Halo.c_trans (near r hr) (Halo.c_eq (hz r hr))
  have right := h.actual (Y := fun r => flow w s r (g p)) halos
  have ht : Ev (t ∈ uIcc s t) := Ev.all right_mem_uIcc
  exact ⟨hg,
    (left.drift hf init.ref.drift).sym ((Halo.c_eq (K := K) (hz t ht)).c_ord hcompact),
    (right.drift hg init.actual.drift).sym ((halos t ht).c_ord hcompact), diff⟩

end Parallel
end

lemma unit_limit {x : ℋ ℝ} {a : ℝ} (hx : Cv x a) :
    ordinary.Dom (1 : ℋ ℝ) x ↔ a ≠ 0 := by
  have h : Cv x 0 ↔ a = 0 := ⟨fun hz => tendsto_nhds_unique hx hz, fun e => e ▸ hx⟩
  rw [Ne, ← h, cv_zero_iff, not_not]
  exact ⟨fun hl => hl.abs_right, fun hl => hl.mono (by evt []; simp)⟩

/-! ## The deep leg -/

/-- Exponential majorant with a pedestal for perturbations over a long
interval; the ordinary integral and the subpower reciprocal are bounded. -/
lemma deep_majorant {a : ℝ} (ha : 0 < a) (ht : Ev (s ⊔ t ≤ 0))
    (hd : K.g.Dom (t - s) 1) :
    ∃ b : ℋ (ℝ → ℝ), Majorant b s t ∧
      ∀ r : ℋ ℝ, ordinary.Dom (Real.exp (a * r)) (b r) ∧ K.g.Dom (1 : ℋ ℝ) (b r) := by
  let c : ℋ ℝ := (1 + |t - s|)⁻¹
  have pos [Cur] : 0 < c := by unfold c; positivity
  let b : ℋ (ℝ → ℝ) := fun r => Real.exp (a * r) + c
  have cont [Cur] : Continuous b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
  have posb [Cur] (r : ℝ) : 0 < b r := add_pos (Real.exp_pos _) pos
  refine ⟨b, ⟨⟨Ev.all (cont.intervalIntegrable ..), ?_⟩, ?_⟩, ?_⟩
  · refine ⟨1 / a + 1, ?_⟩
    evt [ht]
    rw [abs_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    let f := fun r : ℝ => Real.exp (a * r) / a + r * c
    have df (r : ℝ) : HasDerivAt f (b r) r := by
      have d := (((hasDerivAt_id' r).const_mul a).exp.div_const a).add
        ((hasDerivAt_id' r).mul_const c)
      rw [mul_one, mul_div_cancel_right₀ _ ha.ne', one_mul] at d
      exact d
    rw [show (fun r => |b r|) = b from funext fun r => abs_of_pos (posb r),
      uIcc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le inf_le_sup,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => df r) (cont.intervalIntegrable ..)]
    unfold f
    rw [add_sub_add_comm, ← sub_mul, sup_sub_inf_eq_abs_sub]
    refine add_le_add ((sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le ht)) ha.le)) ?_
    unfold c
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_add_of_nonneg_left zero_le_one
  · intro r hr
    refine ⟨1 + 1, ?_⟩
    evt [ht, hr]
    rw [abs_one, mul_one, Real.norm_eq_abs, abs_of_pos (posb r)]
    exact add_le_add
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (hr.2.trans ht)))
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _)))
  · intro r
    have h := ((Dom.const (1 : ℝ)).add hd.abs_left).inv_real (by evt []; positivity)
    simp only [inv_one] at h
    constructor
    · apply Dom.of_le
      evt []
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (posb r)]
      exact le_add_of_nonneg_right pos.le
    · apply h.mono
      evt []
      rw [abs_of_pos pos, abs_of_pos (posb r)]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

variable {L M : ℋ Launch} {w w' : ℋ (Phase 3)} {α : ℋ (Phase 3 → Phase 3)}

abbrev shellVF (L : Launch) := Ray.rhs L.moving 0

lemma NearDeep.parallel (h : NearDeep K L s w M ε) :
    Parallel K 2 ε L.shellVF M.shellVF (fun r => L.Z r w) L.lo s := by
  obtain ⟨a, ha, hf⟩ := h.field
  obtain ⟨b, hb, hb'⟩ := deep_majorant ha
    (h.time.mono fun e => sup_le e.2.2 e.2.1) h.duration
  refine ⟨h.tiny, h.duration, b, hb, fun r hr z hz => ?_⟩
  have hv := (hf r hr z hz).mono (hb' r).1
  have hd := (h.geomet r hr z hz).2
  exact ⟨hv, by simpa only [sub_add_cancel] using (thin_sym h.tiny hd (hb' r).2).add hv, hd⟩

lemma DeepRef.cut (h : DeepRef K L s w) (hr : Ev (r ∈ uIcc L.lo s)) :
    DeepRef K L r w := by
  obtain ⟨a, ha, hf⟩ := h.field
  refine ⟨?_, (shorter hr).trans h.duration,
    by evt [h.deep, hr] with hd hr; exact hd.mono hr,
    fun t ht => h.compact t (mem_of_prefix hr ht),
    fun t ht => h.chart t (mem_of_prefix hr ht),
    a, ha, fun t ht => hf t (mem_of_prefix hr ht)⟩
  evt [h.time, hr] with e hr
  refine ⟨?_, hr.2.trans (sup_le e.2.2 e.2.1), e.2.2⟩
  rcases mem_uIcc.mp hr with l | l
  · exact l.1.trans (le_add_of_nonneg_right zero_le_one)
  · exact e.1.trans (add_le_add_left l.1 _)

lemma NearDeep.cut (h : NearDeep K L s w M ε) (hr : Ev (r ∈ uIcc L.lo s)) :
    NearDeep K L r w M ε :=
  ⟨h.toDeepRef.cut hr, h.tiny, h.same, fun t ht =>
    h.geomet t (mem_of_prefix hr ht)⟩

lemma DeepRef.self_near (h : DeepRef K L s w) (he : Thin K ε) :
    NearDeep K L s w L ε :=
  ⟨h, he, Ev.all rfl, fun r hr z hz => ⟨h.chart r hr z hz, sym_sub_self _⟩⟩

/-- Comparison allows shifting even the launch label for the second solution.
In particular we can compare to *itself* after a power-small translation,
and prove all the recentering results. -/
abbrev Shift (K : Scale) (ε : ℋ ℝ) (α : ℋ (Phase 3 → Phase 3)) (w : ℋ (Phase 3)) :=
  Twin K 3 3 ε id α w

lemma DeepRef.label (h : DeepRef K L s w) : ordinary.Sym 3 id w (fun _ => 1) 1 :=
  (diag_drift ..).sym <| (h.compact _ (Ev.all left_mem_uIcc)).1.congr
    (h.deep.mono fun hd => hd.start)

lemma DeepRef.no_shift (h : DeepRef K L s w) : Shift K ε id w := Twin.refl h.label

lemma DeepRef.shift (h : DeepRef K L s w) (hw : Halo K w' w) :
    ∃ (ε : ℋ ℝ) (α : ℋ (Phase 3 → Phase 3)),
      Thin K ε ∧ Shift K ε α w ∧ @w' = (fun [Cur] => α w) := by
  refine ⟨‖w' - w‖, fun x => (w' - w) + x, hw, Twin.start h.label ?_ hw,
    funext fun _ => (sub_add_cancel ..).symm⟩
  simp only [id_eq, add_sub_cancel_right]
  exact Sym.const .self_norm

namespace NearDeep

variable (h : NearDeep K L s w M ε) (hα : Shift K ε α w)
include h hα

/-- First integration: ordinary through 3, comparison through 2. -/
lemma pair :
    Ev (Flows M.shellVF M.lo s (α w)) ∧
    Twin K 3 2 ε (uncurry L.Z) (fun q => M.Z q.1 (α q.2)) (s, w) := by
  obtain ⟨hf, hp⟩ := h.parallel.compare (by decide) le_rfl hα
    (h.deep.mono fun hd => hd.flows.ode) (fun _ _ => Ev.all rfl)
    (h.compact _ (Ev.all right_mem_uIcc)).1
  refine ⟨?_, hp.congr (Ev.all <| EventuallyEq.refl ..) ?_⟩
  · evt [hf, h.same] with hf hm
    exact hm.symm ▸ hf
  · evt [h.same] with e
    rw [← e]
    rfl

lemma z_halo : Halo K (M.Z s (α w)) (L.Z s w) :=
  (h.pair hα).2.halo h.tiny

lemma nz : ordinary.Dom (1 : ℋ ℝ) ‖(M.Z s (α w)).2‖ := by
  obtain ⟨hb, hn⟩ := h.compact _ (Ev.all right_mem_uIcc)
  obtain ⟨z, hz⟩ := hb.exists_cv
  exact (unit_limit ((h.z_halo hα).c_limit hz).snd_nhds.norm).mpr
    ((unit_limit hz.snd_nhds.norm).mp hn)

lemma realize : Ev (M.Deep s (α w)) := by
  have ha : Ev (∀ r ∈ uIcc M.lo s,
      M.Chart (Ray.event r (M.Z r (α w))) ∧ (M.Z r (α w)).2 ≠ 0) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    have hr' : Ev (r ∈ uIcc L.lo s) :=
      by evt [hr, h.same] with hr e; rwa [← e]
    have hr := h.cut hr'
    exact (h.geomet r hr' _ (hr.z_halo hα)).1.and
      (((hr.nz hα).ne_of_ne (Ev.all one_ne_zero)).mono fun hz => norm_ne_zero_iff.mp hz)
  evt [(h.pair hα).1, ha] with hf ha
  refine ⟨⟨fun r => M.Z r (α w), ⟨?_, fun r hr => (hf.sol r hr).2⟩, flow_self⟩,
    fun r hr => (ha r hr).1⟩
  exact fun r hr => (ha r hr).1.good (ha r hr).2

end NearDeep

/-! ### Deep recentering -/

lemma DeepRef.z_halo (h : DeepRef K L s w) (hw : Halo K w' w) : Halo K (L.Z s w') (L.Z s w) := by
  obtain ⟨_, _, he, hα, rfl⟩ := h.shift hw
  exact (h.self_near he).z_halo hα

lemma DTest.relabel {P} (h : DTest K L s w P) (hd : DeepRef K L s w) (hw : Halo K w' w) :
    DTest K L s w' P :=
  fun r hr z hz => h r hr z (hz.c_trans ((hd.cut hr).z_halo hw))

lemma DeepRef.relabel (h : DeepRef K L s w) (hw : Halo K w' w) : DeepRef K L s w' := by
  obtain ⟨_, _, he, hα, rfl⟩ := h.shift hw
  obtain ⟨a, ha, hf⟩ := h.field
  have hn := h.self_near he
  refine ⟨h.time, h.duration, hn.realize hα, fun r hr => ?_, h.chart.relabel h hw,
    a, ha, hf.relabel h hw⟩
  exact ⟨((hn.cut hr).pair hα).2.actual.val, (hn.cut hr).nz hα⟩

lemma NearDeep.relabel (h : NearDeep K L s w M ε) (hw : Halo K w' w) :
    NearDeep K L s w' M ε :=
  ⟨h.toDeepRef.relabel hw, h.tiny, h.same, h.geomet.relabel h.toDeepRef hw⟩

/-! ## Master field tests

Work systematically with adjustable endpoint (`cut`).
-/

lemma ArcRef.last (h : ArcRef K L s w) : Ev (s ∈ Icc L.mid s) :=
  h.time.mono fun ht => ⟨ht.2, le_rfl⟩

lemma ArcRef.first (h : ArcRef K L s w) : Ev (L.mid ∈ Icc L.mid s) :=
  h.time.mono fun ht => ⟨le_rfl, ht.2⟩

lemma ArcRef.length (h : ArcRef K L s w) : ordinary.Dom (s - L.mid) 1 :=
  h.duration.2.sub h.duration.1

lemma ArcRef.forward (h : ArcRef K L s w) (hr : Ev (r ∈ uIcc L.mid s)) :
    Ev (r ∈ Icc L.mid s) := by
  evt [hr, h.time] with hr ht
  rwa [← uIcc_of_le ht.2]

lemma ArcRef.cut (h : ArcRef K L s w) (hr : Ev (r ∈ Icc L.mid s)) : ArcRef K L r w := by
  have sub (t : ℋ ℝ) (ht : Ev (t ∈ Icc L.mid r)) : Ev (t ∈ Icc L.mid s) :=
    by evt [ht, hr]; exact ⟨ht.1, ht.2.trans hr.2⟩
  refine ⟨h.deep, ?_, ⟨h.duration.1, ?_⟩, ?_, fun t ht => h.compact t (sub t ht),
    h.seam, fun t ht => h.field t (sub t ht)⟩
  · evt [h.time, hr] with ht hr
    exact ⟨ht.1, hr.1⟩
  · have hl := shorter (hr.mono fun ht => Icc_subset_uIcc ht) |>.trans h.length
    exact (hl.add h.duration.1).congr (Ev.all <| sub_add_cancel ..)
  · evt [h.time, hr, h.runs] with ht hr hs
    exact hs.restrict (Icc_subset_uIcc ⟨ht.1.trans hr.1, hr.2⟩)

lemma NearArc.cut (h : NearArc K L s w M ε) (hr : Ev (r ∈ Icc L.mid s)) :
    NearArc K L r w M ε :=
  ⟨h.toArcRef.cut hr, h.nearDeep, h.same, h.nearSeam,
    fun t ht => h.geomet t (by evt [ht, hr]; exact ⟨ht.1, ht.2.trans hr.2⟩)⟩

lemma ArcRef.self_near (h : ArcRef K L s w) (he : Thin K ε) :
    NearArc K L s w L ε :=
  ⟨h, h.deep.self_near he, Ev.all rfl, fun _ _ => sym_sub_self _, fun r hr x hx =>
    ⟨(h.field r hr x hx).1.mono fun hw => hw.1.symm, sym_sub_self _, sym_sub_self _⟩⟩

namespace NearArc
open scoped Est

variable (h : NearArc K L s w M ε)
include h

lemma thin : Thin K ε := h.nearDeep.tiny

variable {x : ℋ (X 4)} {z : ℋ (Phase 4)}

/-! ### Master fiber control

Phase → jet fiber data → ODE coefficients.

First estimate fiber data directly at any point in the halo (`fiber_pair`).
At the center on the reference, deduce convergence of fiber data; check
nondegeneracy in the limit (`reference_cv`). Thus also for actual data in the halo.
This means not only readiness there but also that we can estimate the
coefficients by composing with functions smooth at that limit.
-/

lemma g_pair (hx : Halo K x (L.E s w)) : Twin K 4 4 ε L.G M.G x :=
  .start (h.field s h.last x hx).2.1 (h.geomet s h.last x hx).2.1 h.thin

lemma clock_pair (hx : Halo K x (L.E s w)) : Twin K 3 3 ε L.T M.T x :=
  .start (h.field s h.last x hx).2.2.1 (h.geomet s h.last x hx).2.2 h.thin

open Fiber

lemma fiber_pair (hz : Halo K z (L.state s w)) : Twin K 3 3 ε (data L) (data M) z := by
  have d := diag_drift ordinary 3 z
  have hb := hz.c_ord (h.compact s h.last).1
  have hj : Twin K 3 3 ε (fun x => ((L.G x, fun i => pd i L.G x), L.T x))
      (fun x => ((M.G x, fun i => pd i M.G x), M.T x)) z.1 := by
    have g := h.g_pair hz.c_fst
    refine (Twin.prod (g.lower (by decide) (by decide)) ?_).prod (h.clock_pair hz.c_fst)
    exact Twin.pi (g.partial_pair (n := 3) (k := 3))
  exact (Twin.refl (d.sym hb)).prod (hj.pre (f := Prod.fst) le_rfl d.fst)

omit h in
lemma limit_det {A : ℋ (Mat 4)} {a : Mat 4} (ha : Cv A a)
    (hd : ordinary.Dom (1 : ℋ ℝ) A.det) : a.det ≠ 0 :=
  (unit_limit (ha.post (CAt.det (k := 0) contDiffAt_id).continuousAt)).mp hd

lemma reference_cv :
    ∃ q : Input, Cv (data L (L.state s w)) q ∧ Good q ∧ Oriented q.2.1.1 q.2.2 := by
  obtain ⟨q, hq⟩ := (h.fiber_pair .c_self).ref.val.exists_cv
  have cg : Cv (L.G (L.E s w)) q.2.1.1 := hq.snd_nhds.fst_nhds.fst_nhds
  obtain ⟨he, -, -, hd, hn⟩ := h.field s h.last _ .c_self
  have hd := limit_det cg hd
  refine ⟨q, hq, ⟨hd, ?_⟩, ⟨isLorentz_of_tendsto cg hd
    (he.mono fun e => e.2.lorentz), ?_⟩⟩
  · have cs : Cv (L.rate (L.state s w)) (speed q) :=
      hq.post (f := speed) (speed_reg hd).continuousAt
    exact lt_of_le_of_ne
      (cs.mem_closed isClosed_Ici (h.runs.mono fun hr => (hr.ready s right_mem_uIcc).rate.le))
      (((unit_limit cs).mp (h.compact s h.last).2).symm)
  · have r : CAt 0 (fun z => z.2.1.1.inv.bil z.2.2 z.2.2) q := by est; exact hd
    have cc := hq.post r.continuousAt
    exact lt_of_le_of_ne (cc.mem_closed isClosed_Iic (he.mono fun e => e.2.neg.le))
      ((unit_limit cc).mp hn)

lemma stable_cv (hz : Halo K z (L.state s w)) :
    ∃ q : Input, Cv (data L z) q ∧ Cv (data M z) q ∧ Good q ∧ Oriented q.2.1.1 q.2.2 := by
  obtain ⟨q, hq, hgood, ho⟩ := h.reference_cv
  have cl := (hz.c_map (a := data L)
    (fun _ hy => (h.fiber_pair hy).ref.lower (by decide))).c_limit hq
  exact ⟨q, cl, ((h.fiber_pair hz).halo h.thin).c_limit cl, hgood, ho⟩

lemma ready_zone (hz : Halo K z (L.state s w)) :
    Ev (M.Ready z) ∧ ordinary.Dom (1 : ℋ ℝ) (M.rate z) := by
  obtain ⟨q, -, cm, hg, ho⟩ := h.stable_cv hz
  have cs : Cv (M.rate z) (speed q) := cm.post (f := speed) (speed_reg hg.det).continuousAt
  have cp : Cv (M.G z.1, M.T z.1) (q.2.1.1, q.2.2) :=
    cm.snd_nhds.fst_nhds.fst_nhds.prodMk_nhds cm.snd_nhds.snd_nhds
  refine ⟨?_, (unit_limit cs).mpr hg.speed.ne'⟩
  evt [cp.ev ho.eventually, cs.ev (lt_mem_nhds hg.speed),
    (h.geomet s h.last _ hz.c_fst).1,
    (h.g_pair hz.c_fst).actual.uc 3 (by decide),
    (h.clock_pair hz.c_fst).actual.uc 2 (by decide)] with hor pos sym g c
  have o := hor sym.self_of_nhds
  exact ⟨⟨g, sym, o.lorentz.det⟩, o, c, pos⟩

lemma coefficients (hz : Halo K z (L.state s w)) :
    Twin K 3 2 ε L.vf M.vf z ∧ ordinary.Sym 3 M.A z (fun _ => 1) 1 := by
  obtain ⟨q, cl, -, hg, -⟩ := h.stable_cv hz
  have hp := ((h.fiber_pair hz).lower le_rfl (by decide)).smooth (k := 2)
    h.thin le_rfl cl
    (CAt.lower ((Fiber.field_reg hg).prodMk (Fiber.coeff_reg hg)) le_top)
  refine ⟨hp.fst, hp.snd.actual.congr ?_⟩
  evt [(h.g_pair hz.c_fst).actual.uc.ev_one (by decide)] with hg
  filter_upwards [continuous_fst.continuousAt.eventually (hg.eventually (by simp))] with y hy
  exact (Fiber.coeff_data hy).symm

lemma parallel :
    Parallel K 1 ε (fun _ => L.vf) (fun _ => M.vf) (fun r => L.state r w) L.mid s := by
  refine ⟨h.thin, h.length.of_ordinary, _, majorant_one h.length, ?_⟩
  intro r hr z hz
  have hv := ((h.cut (h.forward hr)).coefficients hz).1.pre (f := Prod.snd)
    (by decide) (diag_drift ordinary 3 (r, z)).snd
  exact ⟨hv.ref, hv.actual, hv.diff⟩

end NearArc

/-! ## Matching across the seam

To start the master IVP, we need paired initial states at mid, as
functions of label. Use that `state` there agrees in a neighborhood
with pushing from `Z`. We'll keep the same order of comparison as
for `Z` (two derivatives). Again we assemble data first, see that
it's regular in the limit, then compose.
-/

abbrev splice (L : Launch) (t : ℝ) (y : Phase 3) := Ray.event t (L.Z t y)

namespace NearArc

variable (h : NearArc K L s w M ε) (hα : Shift K ε α w)
include h

lemma seam_eq : Ev (L.C (splice L L.mid w) = L.E L.mid w) :=
  h.deep.deep.mono fun hd => congrArg Prod.fst hd.push.symm

include hα

lemma z_pair : Twin K 3 2 ε (L.Z L.mid) (fun y => M.Z L.mid (α y)) w :=
  (h.nearDeep.pair hα).2.pre (f := fun y => (L.mid, y)) (by decide)
    ((Drift.const _).prodMk (diag_drift ..))

lemma c_pair :
    Twin K 3 2 ε
      (fun y => (L.C (splice L L.mid y), jac L.C (splice L L.mid y)))
      (fun y => (M.C (splice M L.mid (α y)), jac M.C (splice M L.mid (α y)))) w := by
  let b : ℋ (Phase 3 → X 4) := Ray.event L.mid
  refine (h.z_pair hα).comp
    (a := fun z => (L.C (b z), jac L.C (b z)))
    (b := fun z => (M.C (b z), jac M.C (b z))) h.thin le_rfl ?_
  intro z hz
  have hb : ordinary.Drift 3 b z (fun _ => 1) 1 := by
    apply Drift.pi
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [b, Ray.event, X.cons_zero]
      exact Drift.const _
    · intro j
      simp only [b, Ray.event, X.cons_succ]
      exact (diag_drift ordinary 3 z).fst.apply j
  have hc := Twin.start (h.seam z hz).1 (h.nearSeam z hz) h.thin
  have hj : Twin K 3 3 ε (jac L.C) (jac M.C) (b z) :=
    Twin.pi fun i => Twin.pi fun j => (hc.partial_pair (n := 3) (k := 3) j).apply i
  have hpair := (hc.lower (by decide) (by decide)).prod hj
  exact (hpair.pre le_rfl hb).lower le_rfl (by decide)

lemma seam_pair :
    Twin K 3 2 ε
      (fun y => Seam.data L L.mid (L.Z L.mid y))
      (fun y => Seam.data M L.mid (M.Z L.mid (α y))) w := by
  have hc := h.c_pair hα
  have hg := hc.fst.comp (a := L.G) (b := M.G) h.thin le_rfl (fun x hx =>
    ((h.cut h.first).g_pair (hx.c_trans (Halo.c_eq h.seam_eq))).lower (by decide) (by decide))
  exact hc.snd.prod (hg.prod (h.z_pair hα).snd)

lemma seam_cv :
    ∃ q : Seam.Input, Cv (Seam.data L L.mid (L.Z L.mid w)) q ∧
      Cv (Seam.data M L.mid (M.Z L.mid (α w))) q ∧ CAt ⊤ Seam.cov q := by
  have hp := h.seam_pair hα
  obtain ⟨q, hq⟩ := hp.ref.val.exists_cv
  have hc : Ev (L.Chart (splice L L.mid w)) :=
    h.deep.deep.mono fun hd => hd.chart _ right_mem_uIcc
  have ca : Cv (jac L.C (splice L L.mid w)) q.1 := hq.fst_nhds
  have hd := limit_det ca (h.seam _ .c_self).2
  have cn : Cv (L.Z L.mid w).2 q.2.2 := hq.snd_nhds.snd_nhds
  have hn := (unit_limit cn.norm).mp (h.deep.compact _ (Ev.all right_mem_uIcc)).2
  refine ⟨q, hq, (hp.halo h.thin).c_limit hq, Seam.reg hd ?_ (norm_ne_zero_iff.mp hn)⟩
  -- Temporality also passes to the limit. Overlap with master fiber data.
  obtain ⟨b, hb, -, ho⟩ := (h.cut h.first).reference_cv
  have cb : Cv (L.G (L.E L.mid w)) q.2.1 :=
    Cv.congr_ev hq.snd_nhds.fst_nhds (h.seam_eq.mono fun e => congrArg L.G e)
  have ge := tendsto_nhds_unique cb hb.snd_nhds.fst_nhds.fst_nhds
  have ct : Cv (L.T (L.E L.mid w)) dtCov := by
    refine cv_const.congr_ev ?_
    evt [hc, h.seam_eq] with hc e
    rw [← e]
    exact hc.clock.self_of_nhds.symm
  have te := tendsto_nhds_unique ct hb.snd_nhds.snd_nhds
  have ht : Temporal q.2.1 := by
    change Oriented _ dtCov
    rwa [ge, te]
  exact ht.pull_time hd (tendsto_nhds_unique
    (ca.post (continuous_apply 0).continuousAt)
    (cv_const.congr_ev (hc.mono fun hh => hh.row.symm)))

lemma init_pair : Twin K 3 2 ε (L.state L.mid) (fun x => M.state L.mid (α x)) w := by
  obtain ⟨q, cl, -, hr⟩ := h.seam_cv hα
  have hp : Twin K 3 2 ε
      (fun x => L.push L.mid (L.Z L.mid x))
      (fun x => M.push L.mid (M.Z L.mid (α x))) w :=
    (h.c_pair hα).fst.prod
      ((h.seam_pair hα).smooth h.thin le_rfl cl (hr.lower le_top))
  refine hp.congr ?_ ?_
  · evt [h.deep.deep] with hd
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hd.eventually |>.mono
      fun _ he => he.push
  · evt [h.nearDeep.realize hα, hα.actual.uc.continuous] with hd ha
    exact (tendsto_const_nhds.prodMk_nhds ha).eventually hd.eventually |>.mono
      fun _ he => he.push

/-! ## Master leg

Run the IVP from mid; it stays in the corridor, so we can extend
the master run to the endpoint. Thus the estimates we got for the
IVP solution hold for `state`.
-/

omit h hα in
lemma runs_germ {L : Launch} {a s : ℝ} {w : Phase 3}
    (ha : L.Runs a w) (hs : L.Runs s w) :
    uncurry L.state =ᶠ[𝓝 (s, w)]
      fun q => flow (fun _ => L.vf) a q.1 (L.state a q.2) := by
  filter_upwards [hs.eventually,
    (tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt).eventually
      ha.eventually] with q hq hqa
  exact (hqa.from_eq hq).symm

lemma mid_runs : Ev (M.Runs L.mid (α w)) :=
  (h.nearDeep.realize hα).mono fun hd => hd.runs

lemma ivp_pair :
    Ev (Flows (fun _ => M.vf) L.mid s (M.state L.mid (α w))) ∧
    Twin K 3 1 ε (uncurry L.state)
      (fun q => flow (fun _ => M.vf) L.mid q.1 (M.state L.mid (α q.2))) (s, w) := by
  have hm := (h.cut h.first).runs
  have hf : Ev (Flows (fun _ => L.vf) L.mid s (L.state L.mid w)) :=
    by evt [hm, h.runs] with hm hs; exact hm.flows.change hs.flows
  have eq (r : ℋ ℝ) (hr : Ev (r ∈ uIcc L.mid s)) :
      Ev (flow (fun _ => L.vf) L.mid r (L.state L.mid w) = L.state r w) :=
    by evt [hm, (h.cut (h.forward hr)).runs] with hm hs; exact hm.from_eq hs
  obtain ⟨hf, hp⟩ :=
    h.parallel.compare le_rfl (by decide) (h.init_pair hα) hf eq (h.compact s h.last).1
  refine ⟨hf, hp.congr ?_ (Ev.all <| EventuallyEq.refl ..)⟩
  evt [hm, h.runs] with hm hs
  exact runs_germ hm hs

lemma realize : Ev (M.Runs s (α w)) := by
  have hz : Ev (∀ r ∈ uIcc L.mid s,
      M.Ready (flow (fun _ => M.vf) L.mid r (M.state L.mid (α w)))) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    have h' := h.cut (h.forward hr)
    exact (h'.ready_zone ((h'.ivp_pair hα).2.halo h.thin)).1
  evt [h.mid_runs hα, (h.ivp_pair hα).1, hz] with hm hf hz
  exact hm.extend hf hz

lemma pair : Twin K 3 1 ε (uncurry L.state) (fun q => M.state q.1 (α q.2)) (s, w) := by
  refine (h.ivp_pair hα).2.congr (Ev.all <| EventuallyEq.refl ..) ?_
  evt [h.mid_runs hα, h.realize hα, hα.actual.uc.continuous] with hm hs ha
  have hh : Tendsto (fun q => (q.1, α q.2)) (𝓝 (s, w)) (𝓝 (s, α w)) :=
    Tendsto.prodMk_nhds continuous_fst.continuousAt (ha.tendsto.comp continuous_snd.continuousAt)
  exact hh.eventually (runs_germ hm hs)

lemma state_halo : Halo K (M.state s (α w)) (L.state s w) :=
  (h.pair hα).halo h.thin

lemma rate_unit : ordinary.Dom (1 : ℋ ℝ) (M.rate (M.state s (α w))) :=
  (h.ready_zone (h.state_halo hα)).2

end NearArc

/-! ### Arc recentering -/

lemma ArcRef.state_halo (h : ArcRef K L s w) (hw : Halo K w' w) :
    Halo K (L.state s w') (L.state s w) := by
  obtain ⟨_, _, he, hα, rfl⟩ := h.deep.shift hw
  exact (h.self_near he).state_halo hα

lemma SeamTest.relabel {P} (h : SeamTest K L w P) (ha : ArcRef K L s w) (hw : Halo K w' w) :
    SeamTest K L w' P :=
  fun z hz => h z (hz.c_trans (ha.deep.z_halo hw))

lemma MTest.relabel {P} (h : MTest K L s w P) (ha : ArcRef K L s w) (hw : Halo K w' w) :
    MTest K L s w' P :=
  fun r hr x hx => h r hr x (hx.c_trans ((ha.cut hr).state_halo hw).c_fst)

lemma ArcRef.relabel (h : ArcRef K L s w) (hw : Halo K w' w) : ArcRef K L s w' := by
  obtain ⟨_, _, he, hα, rfl⟩ := h.deep.shift hw
  have hn := h.self_near he
  refine ⟨h.deep.relabel hw, h.time, h.duration, hn.realize hα, ?_,
    h.seam.relabel h hw, h.field.relabel h hw⟩
  intro r hr
  exact ⟨((hn.cut hr).pair hα).actual.val, (hn.cut hr).rate_unit hα⟩

lemma NearArc.relabel (h : NearArc K L s w M ε) (hw : Halo K w' w) :
    NearArc K L s w' M ε :=
  ⟨h.toArcRef.relabel hw, h.nearDeep.relabel hw, h.same,
    h.nearSeam.relabel h.toArcRef hw, h.geomet.relabel h.toArcRef hw⟩

/-! ## Transport: bounds only, no comparison needed -/

abbrev driver (L : Launch) (w : Phase 3) (s : ℝ) := L.A (L.state s w)

namespace NearArc

variable (h : NearArc K L s w M ε)
include h

lemma trim (hr : Ev (r ∈ uIcc M.mid s)) : Ev (r ∈ Icc L.mid s) :=
  h.forward (by evt [hr, h.same] with hr e; rwa [← e])

lemma transport_length : ordinary.Dom (s - M.mid) 1 :=
  h.length.congr (by evt [h.same] with e; rw [e])

lemma transport_bound :
    ordinary.Sym 3 (uncurry M.driver) (w, s) (fun _ => 1) 1 := by
  have hs : ordinary.Sym 3 (uncurry M.state) (s, w) (fun _ => 1) 1 :=
    (h.pair h.deep.no_shift).actual
  have ha : ordinary.Sym 3 M.A (M.state s w) (fun _ => 1) 1 :=
    (h.coefficients (h.state_halo (α := id) h.deep.no_shift)).2
  have d := diag_drift ordinary 3 (w, s)
  exact (d.snd.prodMk d.fst).fits_one.postSym (hs.drift.fits_one.postSym ha)

private lemma coeff_ok : Ev (Coeff (M.driver w) M.mid s) :=
  Ev.forall_imp.mpr fun r hr =>
    ((h.cut (h.trim hr)).transport_bound.uc 0 bot_le).mono fun hx =>
      hx.comp r (contDiffAt_const.prodMk contDiffAt_id)

lemma prop_bound (hr : Ev (r ∈ uIcc M.mid s)) (ht : Ev (t ∈ uIcc M.mid s)) :
    ordinary.Dom (prop (M.driver w) r t) 1 :=
  (Mass.one h.transport_length).dom_prop h.coeff_ok
    (fun _ hr => (h.cut (h.trim hr)).transport_bound.val) hr ht

lemma invert : ∃ c : ℝ, Ev (∀ v, ‖v‖ ≤ c * ‖M.B s w v‖) := by
  obtain ⟨c, hc⟩ := h.prop_bound (Ev.all right_mem_uIcc) (Ev.all left_mem_uIcc)
  refine ⟨c, ?_⟩
  evt [h.coeff_ok, hc] with ok hc
  intro v
  rw [abs_one, mul_one] at hc
  have e := ok.prop_trans ok.symm
  rw [prop_self] at e
  have ev : prop (M.driver w) s M.mid (M.B s w v) = v :=
    congrArg (fun f : X 4 →L[ℝ] X 4 => f v) e
  exact (congrArg norm ev).ge.trans <| (prop (M.driver w) s M.mid).le_of_opNorm_le hc _

lemma transport : ordinary.Sym 3 (uncurry M.B) (s, w) (fun _ => 1) 1 := by
  have hp := sym_prop_bounded (p := w) (A := M.driver) (c := 1)
    (k := 3) (G := ordinary) h.transport_length
    (fun r hr => by rw [Sum.elim_one_one]; exact (h.cut (h.trim hr)).transport_bound)
    (fun r hr => (h.cut (h.trim hr)).transport_bound.val)
  rw [Sum.elim_one_one] at hp
  have d := diag_drift ordinary 3 (s, w)
  exact (d.snd.prodMk ((Drift.const M.mid).prodMk d.fst)).fits_one.postSym hp

end NearArc

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch
