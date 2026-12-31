module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareTube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# One price for all parameter derivatives

`Rhythm` fields can vibrate at probe frequency in spacetime, but have an
incidental scalar parameter in which they should not vibrate at all. We
impose these requirements via a single tower of isotropic estimates. There
is some polynomial cost overall and a frequency cost per space-time
derivative, but parameter derivatives are *free*. All bounds allow the
usual sub-power loss.

`Tempo` is the corresponding condition for scalar (or vector) functions:
all parameter derivatives come with the same polynomial bound.
-/

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Rig SmoothBranching.Rig.Zoom
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances

sb_fix_matrix

section

variable [Zoom]

@[expose] def bar : Set ℝ := Ioo (-2) 2

@[expose] def Tempo {E : Type} [NormedAddCommGroup E]
    (f : Hy (ℝ → E)) : Prop :=
  ∃ A : Hy ℝ, A ≲[poly] 1 ∧ ∀ n : ℕ, f ≲g[subp, Gauge.ofNorm.cube n bar] A

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Hy ℝ}

@[expose] def Rhythm (P : Hy ℝ) (u : Hy (ℝ → Ground E)) : Prop :=
  ∃ A : Hy ℝ, A ≲[poly] 1 ∧ ∀ k n : ℕ, u ≲g[subp, (Cyclic P k).cube n bar] (A * b⁻¹ ^ k)

omit [Zoom] in
theorem cyclic_evValid (P : Hy ℝ) (k : ℕ) :
    EvValid (Cyclic (E := E) P k) := .of_forall cyclic_valid

omit [Zoom] in
theorem bar_zero : (0 : ℝ) ∈ bar := by constructor <;> norm_num

theorem pitch_cost [Early] (k : ℕ) : b⁻¹ ^ k ≲[poly] 1 := by
  simpa only [one_pow] using (show b⁻¹ ≲[poly] 1 by ugrow [b_poly]).pow k

namespace Rhythm

variable {u v : Hy (ℝ → Ground E)}

omit [NormedSpace ℝ E] in
theorem congr (hu : Rhythm P u) (he : Ev (EqOn u v bar)) : Rhythm P v := by
  obtain ⟨A, a, h⟩ := hu
  exact ⟨_, a, fun k n => (h k n).map (he.mono fun e _ h => Gauge.cube_congr h e)⟩

theorem zero : Rhythm (E := E) P (fun _ => 0) :=
  ⟨1, .rfl, fun _ _ => ((cyclic_evValid ..).cube ..).zero⟩

theorem add (hu : Rhythm P u) (hv : Rhythm P v) : Rhythm P (u + v) := by
  obtain ⟨A, a, h⟩ := hu
  obtain ⟨B, c, g⟩ := hv
  refine ⟨|A| + |B|, by ugrow [a, c], fun k n =>
    ((cyclic_evValid ..).cube ..).add ((h k n).trans ?_) ((g k n).trans ?_)⟩ <;> ugrow []

theorem neg (hu : Rhythm P u) : Rhythm P (-u) :=
  let ⟨_, a, h⟩ := hu
  ⟨_, a, fun k n => ((cyclic_evValid ..).cube ..).neg (h k n)⟩

theorem sub (hu : Rhythm P u) (hv : Rhythm P v) : Rhythm P (u - v) :=
  (hu.add hv.neg).congr (.of_forall (by intro; rw [sub_eq_add_neg]; exact fun _ _ => rfl))

theorem sum {ι : Type} (s : Finset ι) {v : Hy (ι → ℝ → Ground E)}
    (h : ∀ i ∈ s, Rhythm P (v i)) : Rhythm P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem const {u : Hy (Ground E)} {A : Hy ℝ} (ha : A ≲[poly] 1)
    (h : ∀ k : ℕ, u ≲g[subp, Cyclic P k] (A * b⁻¹ ^ k)) :
    Rhythm P (fun _ => u) := by
  refine ⟨_, ha, fun k n => (h k).map ?_⟩
  exact .of_forall fun _ h => cyclic_valid.cube_const h ..

omit [NormedSpace ℝ E] in
theorem mem (hu : Rhythm P u) (k : ℕ) {x : Hy ℝ} (hx : Ev (x ∈ bar)) :
    Ev ((Cyclic P k).mem (u x)) := by
  obtain ⟨_, _, h⟩ := hu
  filter_upwards [hx, (h k 0).mem] with i hx ⟨_, h⟩ using ⟨_, Gauge.cube_apply h hx⟩

variable [Early]

omit [NormedSpace ℝ E] in
theorem bound (hu : Rhythm P u) (k : ℕ) {x : Hy ℝ} (hx : Ev (x ∈ bar)) :
    u x ≲g[poly, Cyclic P k] 1 := by
  obtain ⟨A, a, h⟩ := hu
  refine (((h k 0).mono subp_poly).trans (a.mul_right (pitch_cost _))).map ?_
  exact hx.mono fun hx _ h => Gauge.cube_apply h hx

theorem map {L : Hy (Ground E → Ground F)} (hu : Rhythm P u)
    (loss : ℕ)
    (hL : ∀ (k : ℕ) (B : Hy Box) (A : Hy ℝ) (v : HC (Ground E)),
      v ≲g[subp, (Cyclic P (k + loss)).box B] A →
        L v ≲g[subp, (Cyclic P k).box B] A) :
    Rhythm P (fun x => L (u x)) := by
  obtain ⟨A, a, h⟩ := hu
  refine ⟨A * b⁻¹ ^ loss, a.mul_right (pitch_cost _),
    fun k n => (cyclic_evValid ..).cube_box_iff.mpr fun B hd x ha hx => ?_⟩
  have v := (h (k + loss) n).cube_box (cyclic_evValid ..) hd ha hx
  exact (hL k B _ _ v).trans (by simp only [pow_add]; ugrow [])

end Rhythm

end

/-!
## Pointwise products

To control parameter cubes after bilinear operations, apply the
difference Leibniz rule to the cube coefficients. Each pair of
coefficient fields has ordinary spatial (including time) estimates
to every order. Thus we can use ordinary derivative estimates at
this last step, adding the powers of inverse wavelength with no loss.
-/

section

open scoped SmoothBranching.FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section

variable [Zoom]
  {P : Hy ℝ} {u : Hy (Ground E)} {v : Hy (Ground F)}

private theorem cost_sum {ι : Type} {s : Finset ι} {f : Hy (ι → ℝ)} {A : Hy ℝ}
    (h : ∀ i ∈ s, f i ≲[subp] A) : ∑ i ∈ s, f i ≲[subp] A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h _ (Finset.mem_insert_of_mem hj))

variable {A : Hy ℝ}

private theorem from_cyclic [CompleteSpace E]
    (h : ∀ k : ℕ, u ≲g[subp, Cyclic P k] (A * b⁻¹ ^ k)) (k : ℕ) (x : Hy (V 4)) :
    Ev (ContDiff ℝ k u.uncurry) ∧
      ‖iteratedFDeriv ℝ k u.uncurry x‖ ≲[subp] A * b⁻¹ ^ k := by
  have hc : Ev (u.Class k univ) := (h (k + 1)).mem.mono fun hm =>
    Iso_class hm.choose_spec.2 isOpen_univ
  have hi : u ≲g[subp, Iso k univ] (A * b⁻¹ ^ k) :=
    (h k).map (.of_forall fun _ h => h.2)
  exact ⟨hc.mono fun h => contDiff_iff_contDiffAt.mpr fun _ => h.at trivial,
    (hi.iso_jet_class (.of_forall .univ) hc (.of_forall trivial)).iter (.of_forall le_rfl)⟩

variable [Early]

private theorem to_iso
    (h : ∀ (k : ℕ) (x : Hy (V 4)), Ev (ContDiff ℝ k u.uncurry) ∧
      ‖iteratedFDeriv ℝ k u.uncurry x‖ ≲[subp] A * b⁻¹ ^ k)
    (k : ℕ) : u ≲g[subp, Iso k univ] (A * b⁻¹ ^ k) := by
  refine GBound.iso_univ_of_jet fun x =>
    JetAt.of_iter ((h k x).1.mono fun h => h.contDiffAt) fun n hn => ?_
  obtain ⟨m, e⟩ := std_zero_iff.mp ((Std.const k).of_le hn)
  refine (Budget.Bound.of_abs_le ?_).trans <| ((h m x).2).trans (.mul .rfl ?_)
  · exact e.mono fun e => by rw [e]
  · apply Budget.Bound.of_abs_le
    filter_upwards [b_huge.one_lt, hn, e] with i hb h he
    rw [← he, abs_pow, abs_pow]
    exact pow_le_pow_right₀ (hb.le.trans (le_abs_self _)) h

private theorem cyclic_pair [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F →L[ℝ] G) {D : Hy ℝ}
    (h : ∀ k : ℕ, u ≲g[subp, Cyclic P k] (A * b⁻¹ ^ k))
    (g : ∀ k : ℕ, v ≲g[subp, Cyclic P k] (D * b⁻¹ ^ k)) (k : ℕ) :
    (fun t x => L (u t x) (v t x)) ≲g[subp, Cyclic P k] (A * D * b⁻¹ ^ k) := by
  refine (to_iso (u := fun t x => L (u t x) (v t x)) ?_ k).map ?_
  · intro n x
    have hu := from_cyclic h
    have hv := from_cyclic g
    constructor
    · filter_upwards [(hu n x).1, (hv n x).1] with _ h g using
        (L.contDiff.comp h).clm_apply g
    · refine (Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (filter_all i => L.norm_iteratedFDeriv_le_of_bilinear
          (¡(hu n x).1) (¡(hv n x).1) x le_rfl)).trans ?_
      refine Budget.Bound.mul_left (by ugrow []) (cost_sum fun i hi => ?_)
      have ei : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine ((Budget.Bound.mul_left (by ugrow []) (hu i x).2).mul (hv (n - i) x).2).trans ?_
      exact .of_abs_le (.of_forall (by intro; rw [mul_mul_mul_comm, ← pow_add,
        Nat.add_sub_of_le ei]))
  · filter_upwards [(h 0).mem, (g 0).mem] with _ hu hv _ h
    obtain ⟨⟨a, b⟩, _⟩ := hu.choose_spec
    obtain ⟨⟨c, d⟩, _⟩ := hv.choose_spec
    refine ⟨⟨fun t ht x k => ?_, fun t => ?_⟩, h⟩
    · simp only [a t ht x k, c t ht x k]
    · simp only [b t, d t]

theorem Rhythm.bilin [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F →L[ℝ] G) {u : Hy (ℝ → Ground E)} {v : Hy (ℝ → Ground F)}
    (hu : Rhythm P u) (hv : Rhythm P v) :
    Rhythm P (fun z t x => L (u z t x) (v z t x)) := by
  obtain ⟨A, a, h⟩ := hu
  obtain ⟨D, d, g⟩ := hv
  refine ⟨A * D, a.mul_right d, fun k n =>
    (cyclic_evValid ..).cube_box_iff.mpr fun B hn z ha hz => ?_⟩
  refine (cyclic_evValid ..).box_bilinear_coeff
    (L := fun (u : Ground E) (v : Ground F) t x => L (u t x) (v t x))
    (x := u z) (y := v z)
    ((Budget.PowClosed.const n).of_le hn) ?_ ?_ ?_
  · exact .of_forall ⟨fun u v w => funext fun t => funext fun x =>
      L.map_add₂ (u t x) (v t x) (w t x),
      fun u v w => funext fun t => funext fun x =>
        (L (u t x)).map_add (v t x) (w t x)⟩
  · refine .of_forall fun a b u v => funext fun t => funext fun x => ?_
    change L (a • u t x) (b • v t x) = (a * b) • L (u t x) (v t x)
    rw [L.map_smul₂, map_smul, mul_smul]
  · intro s t hs ht _ m n' hm hn'
    refine cyclic_pair L ?_ ?_ k
    · exact fun j => (((h j n).cube_box (cyclic_evValid ..) hn ha hz).box_shift
        (cyclic_evValid ..) hm).coeff hs
    · exact fun j => (((g j n).cube_box (cyclic_evValid ..) hn ha hz).box_shift
        (cyclic_evValid ..) hn').coeff ht

end

namespace Rhythm

variable [Zoom] [Early] {P : Hy ℝ}
  {u : Hy (ℝ → Ground E)} {v : Hy (ℝ → Ground F)}
  [CompleteSpace E] [CompleteSpace F]

private theorem scalar_one : Rhythm P (fun _ _ _ => (1 : ℝ)) := by
  refine const (A := 1) .rfl fun k =>
    ⟨1, .of_forall ?_, .of_abs_le ?_⟩
  · exact ⟨⟨fun _ _ _ _ => rfl, fun _ => rfl⟩,
      Gauge.ofNorm_valid.cube_const (show ‖(1 : ℝ)‖ ≤ 1 from le_of_eq norm_one)⟩
  · filter_upwards [b_huge.one_lt] with _ h
    rw [one_mul, abs_one, abs_pow]
    exact one_le_pow₀ (h.le.trans (le_abs_self _))

omit [CompleteSpace F] in
theorem clm (hu : Rhythm P u) (L : E →L[ℝ] F) :
    Rhythm P (fun x t y => L (u x t y)) :=
  (scalar_one.bilin ((ContinuousLinearMap.id ℝ ℝ).smulRight L) hu).congr
    (.of_forall fun _ => by ext; simp)

theorem pair (hu : Rhythm P u) (hv : Rhythm P v) :
    Rhythm P (fun x t y => (u x t y, v x t y)) :=
  ((hu.clm (ContinuousLinearMap.inl ℝ E F)).add
    (hv.clm (ContinuousLinearMap.inr ℝ E F))).congr
    (.of_forall fun _ => by ext <;> simp)

theorem app {l : Hy (ℝ → Ground (E →L[ℝ] F))} (hl : Rhythm P l) (hu : Rhythm P u) :
    Rhythm P (fun x t y => l x t y (u x t y)) :=
  hl.bilin (ContinuousLinearMap.id ..) hu

theorem multi {n : ℕ}
    {l : Hy (ℝ → Ground (E [×n]→L[ℝ] F))}
    {w : Hy (Fin n → ℝ → Ground E)}
    (hl : Rhythm P l) (hw : ∀ i : Fin n, Rhythm P (w i)) :
    Rhythm P (fun x t y => l x t y (fun i => w i x t y)) := by
  induction n with
  | zero =>
    refine (hl.clm (continuousMultilinearCurryFin0 ℝ E F).toLinearIsometry.toContinuousLinearMap).congr
      (.of_forall fun _ => ?_)
    ext t y
    simp
    exact congrArg _ (Subsingleton.elim ..)
  | succ n ih =>
    let I := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
    let L := I.toLinearIsometry.toContinuousLinearMap
    refine (ih (w := fun i => w i.succ)
      ((hl.clm L).app (hw 0)) (fun i => hw i.succ)).congr (.of_forall fun _ => ?_)
    ext t y
    simp [L, I]
    apply congrArg
    funext i
    cases i using Fin.cases <;> rfl

end Rhythm

end

/-!
## Fields with tame parametric dependence

These fields depend smoothly on a parameter on some macroscopic
neighborhood of zero. Only later do we rescale the parameter, taking
$x \mapsto bx$. Then we get uniform bounds on a fixed interval
and even the variation in the parameter is $O(b)$ to all orders.

This is the base type for coefficient fields such as detecting
modes or the coefficients of the wave operator; it would not suit
fields already carrying the high frequencies.
-/

section

theorem bar_abs {x : ℝ} (h : x ∈ bar) : |x| ≤ 2 := (abs_lt.mpr h).le

section
variable [Zoom] [Early]

theorem near_scale : NearAt 2 (𝓝 0) b := by
  rw [nearAt_nhds_iff (.const _)]
  simp only [dist_zero_right, Real.norm_eq_abs]
  ugrow [b_small, mac_subp]

theorem near_tick {x : Hy ℝ} (hx : Ev (x ∈ bar)) : NearAt 2 (𝓝 0) (b * x) := by
  rw [nearAt_nhds_iff (.const _)]
  simp only [dist_zero_right, Real.norm_eq_abs]
  ugrow [hx.mono fun h => bar_abs h, b_small, mac_subp]

end

theorem local_test {x : Hy ℝ} (hx : NearAt 2 (𝓝 0) x) {p : Hy (ℝ → ℝ → Prop)}
    (sp : Std 2 p) (h : Ev (∃ C, ∀ᶠ x in 𝓝 0, p C x)) :
    ∃ C : Hy ℝ, Std 2 C ∧ Ev (p C x) := by
  obtain ⟨C, sC, h⟩ := (sp.map fun p' C => ∀ᶠ x in 𝓝 0, p' C x).ev_exists.mp h
  exact ⟨_, sC, hx (p C) (sp.app sC) h⟩

section

variable {F : Type} [AddCommGroup F] [Module ℝ F]

private theorem rescale_aux {q : Gauge F} {n : ℕ} {f : ℝ → F}
    (h : Gauge.ofNorm.SmoothNear q (n + 1) f 0) :
    ∃ C : ℝ, ∀ᶠ a : ℝ in 𝓝 0, q.cube n bar (fun x => f (a * x) - f 0) (C * (|a| * 2)) := by
  obtain ⟨δ, d, C, c, H⟩ := h.lip_boxes 1
  refine ⟨C, ?_⟩
  have v : ContinuousAt (fun a : ℝ => |a| * 2) 0 := by fun_prop
  filter_upwards [v.eventually (ge_mem_nhds (a := min δ 1) (by simpa using d))] with a ha
  obtain ⟨ad, a1⟩ := le_min_iff.mp ha
  refine h.tgt.cube_box_iff.mpr ⟨by positivity, fun B hd x aff hx => ?_⟩
  have V := (Gauge.ofNorm_valid (E := ℝ)).box B
  have nx : Gauge.ofNorm.box B (a * x) (|a| * 2) :=
    V.smul a ((aff.mono (by norm_num)).box fun _ i => by
      simpa only [Real.norm_eq_abs] using bar_abs (hx i))
  apply H B (Nat.lt_succ_of_le hd) 0 (a * x)
  · simp only [sub_zero]; exact Gauge.box_at (V.mono V.zero d.le)
  · simpa only [sub_zero] using Gauge.box_at (V.mono nx ad)
  · exact V.mono V.zero zero_le_one
  · exact V.mono nx a1
  · simpa only [sub_zero] using nx

variable [Zoom] [Early] {q : Hy (Gauge F)}

theorem rescale {n : ℕ} {f : Hy (ℝ → F)} (sq : Std 2 q) (sf : Std 2 f)
    (h : Ev (Gauge.ofNorm.SmoothNear q (n + 1) f 0)) :
    (fun x => f (b * x) - f 0) ≲g[subp, q.cube n bar] b := by
  obtain ⟨C, sC, H⟩ := local_test near_scale (sq.map₂ sf fun q f C a =>
      q.cube n bar (fun x => f (a * x) - f 0) (C * (|a| * 2)))
    (h.mono fun h => rescale_aux h)
  exact ⟨_, H, by ugrow [mac_subp, sC.level_bound]⟩

omit [AddCommGroup F] [Module ℝ F] in
theorem std_mem_bound {y : Hy F} (sq : Std 2 q) (sy : Std 2 y) (h : Ev (q.mem y)) :
    y ≲g[subp, q] 1 := by
  obtain ⟨C, sC, H⟩ := (sq.map₂ sy fun q y C => q y C).ev_exists.mp h
  exact ⟨_, H, sC.level_bound.mono mac_subp⟩

end

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Hy ℝ} {f : Hy (ℝ → Ground E)}

/-- A smooth macroscopic field, before rescaling. -/
structure Roll (P : Hy ℝ) (f : Hy (ℝ → Ground E)) : Prop where
  period : Std 2 P
  std : Std 2 f
  smooth (k n : ℕ) : Ev (Gauge.ofNorm.SmoothNear (Cyclic P k) n f 0)

namespace Roll

theorem const {y : Hy (Ground E)} (sP : Std 2 P) (sy : Std 2 y)
    (h : ∀ k : ℕ, Ev ((Cyclic P k).mem y)) :
    Roll P (fun _ => y) := by
  refine ⟨sP, sy.map (fun y _ => y), fun k n => (h k).mono fun hy => ?_⟩
  exact .const Gauge.ofNorm_valid cyclic_valid ⟨_, Gauge.ofNorm_valid.zero⟩ hy

theorem mem (hf : Roll P f) (k : ℕ) : Ev ((Cyclic P k).mem (f 0)) :=
  (hf.smooth k 1).mono fun h => h.apply_mem

theorem map {L : Hy (Ground E → Ground F)} (hf : Roll P f)
    (sL : Std 2 L)
    (h : ∀ k : ℕ, ∃ j : ℕ, ∀ n : ℕ,
      Ev ((Cyclic P j).SmoothNear (Cyclic P k) n L (f 0))) :
    Roll P (fun x => L (f x)) := by
  refine ⟨hf.period, sL.map₂ hf.std (fun L f x => L (f x)), fun k n => ?_⟩
  obtain ⟨j, h⟩ := h k
  exact filter_all i => ((¡(h (n + 1))).comp ¡(hf.smooth _ _) (by omega)).of_le (by omega)

variable [Zoom] [Early]

theorem diff (hf : Roll P f) (k n : ℕ) :
    (fun x => f (b * x) - f 0) ≲g[subp, (Cyclic P k).cube n bar] b :=
  rescale (hf.period.map (fun P => Cyclic P k)) hf.std (hf.smooth ..)

theorem base (hf : Roll P f) (k : ℕ) :
    f 0 ≲g[subp, Cyclic P k] 1 :=
  std_mem_bound (hf.period.map (fun P => Cyclic P k))
    (hf.std.map fun f => f 0) (hf.mem k)

theorem bound (hf : Roll P f) (k n : ℕ) :
    (fun x => f (b * x)) ≲g[subp, (Cyclic P k).cube n bar] 1 := by
  have c : (fun _ => f 0) ≲g[subp, (Cyclic P k).cube n bar] 1 :=
    (hf.base k).map (.of_forall fun _ h => cyclic_valid.cube_const h)
  exact (((cyclic_evValid ..).cube ..).add ((hf.diff k n).trans b_small.bound) c).congr
    (.of_forall (by intro; funext x; simp))

theorem diff_at (hf : Roll P f) (k : ℕ) {x : Hy ℝ} (hx : Ev (x ∈ bar)) :
    f (b * x) - f 0 ≲g[subp, Cyclic P k] b :=
  (hf.diff k 0).map (hx.mono fun hx _ h => Gauge.cube_apply h hx)

theorem at_bar (hf : Roll P f) (k : ℕ) {x : Hy ℝ} (hx : Ev (x ∈ bar)) :
    f (b * x) ≲g[subp, Cyclic P k] 1 :=
  (hf.bound k 0).map (hx.mono fun hx _ h => Gauge.cube_apply h hx)

theorem rhythm (hf : Roll P f) : Rhythm P (fun x => f (b * x)) := by
  refine ⟨1, .rfl, fun k n => (hf.bound k n).trans (.of_abs_le ?_)⟩
  filter_upwards [b_huge.one_lt] with _ h
  rw [one_mul, abs_one, abs_pow]
  exact one_le_pow₀ (h.le.trans (le_abs_self _))

end Roll

end

/-!
## Parameter boxes with one top vertex
-/

section

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {p : Gauge E} {q : Gauge F} {B : Box} {x : Cu E} {r s : ℝ}

theorem box_map_on (L : E → F) (D : E → Prop)
    (add : ∀ a b, D a → D b → D (a + b) ∧ L (a + b) = L a + L b)
    (smul : ∀ (c : ℝ) a, D a → D (c • a) ∧ L (c • a) = c • L a)
    (bound : ∀ a, D a → p a r → q (L a) s)
    (dom : B.At (D x)) (h : p.box B x r) : q.box B (L x) s := by
  intro f hf
  let sub : ∀ a b, D a → D b → D (a - b) ∧ L (a - b) = L a - L b := by
    intro a b ha hb
    obtain ⟨d, k⟩ := smul (-1) _ hb
    have h := add _ _ ha d
    rw [k] at h
    simpa only [sub_eq_add_neg, neg_one_smul] using h
  obtain ⟨d, e⟩ := hf.coeff_rel (x := x) (y := L x)
    (fun a b => D a ∧ L a = b)
    (by rintro _ _ _ _ ⟨ha, rfl⟩ ⟨hb, rfl⟩; exact sub _ _ ha hb)
    (by rintro _ _ ⟨ha, rfl⟩ c; exact smul c _ ha)
    (fun _ i => ⟨dom i, rfl⟩)
  exact e ▸ bound _ d (h _ hf)

theorem box_map_mem (hp : p.Valid) (L : E → F)
    (add : ∀ a b, p.mem a → p.mem b → L (a + b) = L a + L b)
    (smul : ∀ (c : ℝ) a, p.mem a → L (c • a) = c • L a)
    (bound : ∀ a, p a r → q (L a) s)
    (h : p.box B x r) : q.box B (L x) s :=
  box_map_on L p.mem
    (fun _ _ ha hb => ⟨hp.add_mem ha hb, add _ _ ha hb⟩)
    (fun c _ ha => ⟨hp.smul_mem c ha, smul _ _ ha⟩)
    (fun _ _ => bound _)
    (fun _ i => ⟨_, Gauge.box_at h i⟩) h

end

/-- An allowable parameter box; the natural number is a bound
(exclusive) on its dimension. -/
structure Tap (d : ℕ) (B : Hy Box) (x : HC ℝ) : Prop where
  dim : Ev (B.dim < d)
  aff : Ev (B.Aff 1 x)
  domain : Ev (B.At (x ∈ bar))

namespace Tap

variable {d : ℕ} {B : Hy Box} {x : HC ℝ}

theorem not_zero (h : Tap 0 B x) : False :=
  let ⟨_, h⟩ := h.dim.exists
  Nat.not_lt_zero _ h

theorem dim_le (h : Tap d B x) : Ev (B.dim ≤ d) :=
  h.dim.mono fun h => h.le

theorem powClosed (h : Tap d B x) (D : Budget) : D.PowClosed B.dim :=
  (Budget.PowClosed.const d).of_le h.dim_le

theorem top (h : Tap d B x) : Ev (vertex B.axes x ∈ bar) :=
  h.domain.mono fun h => h.vertex (by exact le_rfl)

theorem restrict (h : Tap (d + 1) B x) {s : Hy (Finset ℕ)} (hs : Ev (s ⊂ B.axes)) :
    Tap d (B.withAxes s) x := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.dim, hs] with _ hd hs
    exact lt_of_lt_of_le (Finset.card_lt_card hs) (Nat.lt_succ_iff.mp hd)
  · exact filter_all _ => (¡h.aff).withAxes (¡hs).1
  · filter_upwards [h.domain, hs] with _ g hs using
      fun _ hi => g (Finset.Subset.trans hi hs.1)

variable [Zoom]

/-- The induction hypothesis on boxes of lower dimension controls
the amputated cube (including all coefficients of the current box).
Compare `Ha.Reactor.box_cfill`. -/
theorem cfill_bound (h : Tap (d + 1) B x)
    {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Hy (Gauge E)} {w : HC E} {r : Hy ℝ}
    (hp : EvValid p)
    (ih : ∀ B' : Hy Box, Tap d B' x → w ≲g[subp, p.box B'] r) :
    cfill B.axes w ≲g[subp, p.box B] r := by
  refine hp.box_of_coeff (h.powClosed _) fun s hs => ?_
  rcases ev_or.mp (hs.mono fun h => lt_or_eq_of_le h) with l|e
  · have v : B.coeff s w ≲g[subp, p] r :=
      (ih _ (h.restrict l)).coeff (.of_forall fun z => z)
    refine v.congr ?_
    filter_upwards [l] with _ l
    rw [Box.coeff, Box.coeff, cdif_congr ((exceptTop_cfill _ _).subset l)]
  · refine hp.zero.congr ?_
    filter_upwards [e] with _ e
    rw [e, Box.coeff, cdif_cfill, smul_zero]

variable [Early]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Hy ℝ} {f : Hy (ℝ → Ground E)}

theorem roll (h : Tap d B x) (hf : Roll P f) (k : ℕ) :
    f (b * x) ≲g[subp, (Cyclic P k).box B] 1 :=
  (hf.bound k d).cube_box (cyclic_evValid ..) h.dim_le h.aff h.domain

theorem roll_top (h : Tap d B x) (hf : Roll P f) (k : ℕ) :
    f (b * vertex B.axes x) ≲g[subp, (Cyclic P k).box B] 1 :=
  (hf.at_bar k h.top).map (.of_forall fun _ y => cyclic_valid.box_const y _)

theorem roll_diff (h : Tap d B x) (hf : Roll P f) (k : ℕ) :
    f (b * vertex B.axes x) - f (b * x) ≲g[subp, (Cyclic P k).box B] b := by
  have t : f (b * vertex B.axes x) - f 0 ≲g[subp, (Cyclic P k).box B] b :=
    (hf.diff_at k h.top).map (.of_forall fun _ y => cyclic_valid.box_const y _)
  have u := (hf.diff k d).cube_box (cyclic_evValid ..) h.dim_le h.aff h.domain
  exact (((cyclic_evValid ..).box B).sub t u).box_congr
    (.of_forall fun _ => sub_sub_sub_cancel_right ..)

end Tap

end

/-!
# A ladder of sharp field estimates

For parameter boxes of fields we use a ladder indexed by a single
natural number. This corresponds to the anisotropic Sobolev spaces
`Tri`, with an offset in spatial derivatives compared with time
derivatives. In particular, at each level the fields have enough time
regularity for a few classical derivatives, and at top temporal order
they still have enough spatial regularity for products.

Taking a derivative costs one rung; the wave estimate will gain
one rung. Conversion with isotropic estimates costs a constant number
of rungs.
-/

open scoped SmoothBranching.FastInstances.Elementwise

variable [Zoom] {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Rung (P : Hy ℝ) (B : Hy Box) (n : ℕ) (u : HC (Ground E)) (r : Hy ℝ) : Prop where
  periodic : Ev (B.At (Function.Periodic u P))
  tri : u ≲g[subp, (Tri (n + 127) (n + 100) univ).box B] r

variable {P : Hy ℝ} {B : Hy Box} {n : ℕ} {r s : Hy ℝ}
  {u v : HC (Ground E)} {w : HC (Ground F)}

namespace Rung

theorem cost (hu : Rung P B n u r) (h : r ≲[subp] s) : Rung P B n u s :=
  ⟨hu.periodic, hu.tri.trans h⟩

theorem congr (hu : Rung P B n u r) (h : Ev (B.At (u = v))) : Rung P B n v r := by
  refine ⟨?_, hu.tri.box_congr h⟩
  filter_upwards [hu.periodic, h] with _ p e _ i
  change Function.Periodic v P
  rw [← show u = v from e i]
  exact p i

theorem lower (hu : Rung P B n u r) {k : ℕ} (h : k ≤ n) : Rung P B k u r :=
  ⟨hu.periodic, hu.tri.box_tri_of_le (by gcongr) (by omega)⟩

theorem zero : Rung (E := E) P B n 0 r :=
  ⟨.of_forall (by intros _ _ _ t; rfl), (Tri_valid.evValid.box B).zero⟩

theorem add (hu : Rung P B n u r) (hv : Rung P B n v r) :
    Rung P B n (u + v) r :=
  ⟨(filter_all _ => fun _ i => ((¡hu.periodic) i).add ((¡hv.periodic) i)),
   (Tri_valid.evValid.box B).add hu.tri hv.tri⟩

theorem pair (hu : Rung P B n u r) (hw : Rung P B n w r) :
    Rung P B n (fun t x => (u t x, w t x)) r := by
  refine ⟨?_, hu.tri.box_tri_prod hw.tri⟩
  filter_upwards [hu.periodic, hw.periodic] with _ p q _ i t
  simp only [p i t, q i t]

section

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
variable [Micro.TorBoxAPI]

theorem bilin (L : E →L[ℝ] F →L[ℝ] G)
    (hu : Rung P B n u r) (hw : Rung P B n w s)
    (hd : subp.PowClosed B.dim) :
    Rung P B n (fun t x => L (u t x) (w t x)) (r * s) := by
  refine ⟨?_, GBound.box_tri_of_ws fun i hi => ?_⟩
  · filter_upwards [hu.periodic, hw.periodic] with _ p q _ i t
    simp only [p i t, q i t]
  · apply (hu.tri.box_tri_ws le_rfl hi).box_ws_bilin (hw.tri.box_tri_ws le_rfl hi) L _ hd
    have : (i : ℝ) ≤ n + 100 := by exact_mod_cast hi
    exact Or.inl ⟨by linarith, le_rfl, le_rfl, by push_cast; linarith⟩

theorem app {l : HC (Ground (E →L[ℝ] F))}
    (hl : Rung P B n l s) (hu : Rung P B n u r) (hd : subp.PowClosed B.dim) :
    Rung P B n (fun t x => l t x (u t x)) (s * r) :=
  hl.bilin (ContinuousLinearMap.id ..) hu hd

end

variable [RegAPI] [FiniteDimensional ℝ E]

theorem of_cyclic (h : u ≲g[subp, (Cyclic P (n + 128)).box B] r) : Rung P B n u r := by
  have i : u ≲g[subp, (Iso (n + 127 + 1) univ).box B] r :=
    h.map (.of_forall fun _ H f hf => (H f hf).2)
  refine ⟨?_, (i.box_iso_tri ?_).box_tri_of_le (by push_cast; exact le_rfl) (by omega)⟩
  · exact h.mem.mono fun ⟨_, H⟩ _ v => (Gauge.box_at H v).1.2
  · exact h.mem.mono fun ⟨_, H⟩ _ v => (Gauge.box_at H v).1.1

theorem cyclic (h : Rung P B n u r) {k : ℕ} (hk : k ≤ n + 100) :
    u ≲g[subp, (Cyclic P k).box B] r := by
  have hs : (k : ℝ) + 2 ≤ n + 127 := by exact_mod_cast (show k + 2 ≤ n + 127 by omega)
  refine (h.tri.box_tri_of_le hs hk).box_tri_iso.map ?_
  filter_upwards [h.tri.mem, h.periodic] with _ ⟨_, tr⟩ p _ i f hf
  refine ⟨⟨Tri_per (tr f hf), ?_⟩, i f hf⟩
  exact hf.coeff_mem (fun v : Ground E => Function.Periodic v P)
    (fun x y => x.sub y)
    (fun x a t => congrArg (a • ·) (x t)) p

theorem box_class (h : Rung P B n u r) {k : ℕ} (hk : k < n + 100) :
    Ev (B.At (u.Class k univ)) :=
  (h.cyclic hk).mem.mono fun ⟨_, H⟩ _ v => Iso_class (Gauge.box_at H v).2 isOpen_univ

theorem j1 (h : Rung P B (n + 1) u r) : Rung P B n u.j1 r :=
  ⟨h.periodic.mono fun p _ i => Ha.periodic_j1 (p i),
   (h.tri.box_tri_j1 (h.box_class (by omega)) (.of_forall .univ)).box_tri_of_le
    (by push_cast; linarith) le_rfl⟩

theorem j2 (h : Rung P B (n + 2) u r) : Rung P B n u.j2 r :=
  ⟨h.periodic.mono fun p _ i => Ha.periodic_j2 (p i),
   (h.tri.box_tri_j2 (h.box_class (by omega)) (.of_forall .univ)).box_tri_of_le
    (by push_cast; linarith) le_rfl⟩

end Rung

theorem Tap.cfill_rung {d : ℕ} {x : HC ℝ} (h : Tap (d + 1) B x)
    (hp : Ev (B.At (Function.Periodic u P)))
    (ih : ∀ B' : Hy Box, Tap d B' x → Rung P B' n u r) :
    Rung P B n (cfill B.axes u) r := by
  refine ⟨?_, h.cfill_bound Tri_valid.evValid (fun B' h => (ih B' h).tri)⟩
  filter_upwards [hp] with _ p _ i
  change Function.Periodic (cfill B.axes u) P
  rw [cfill]
  split
  · refine (p i).sub fun t => ?_
    let ev : ℝ → Ground E →+ (V 3 → E) := fun t =>
      { toFun := (· t), map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev (t + P) (cdif B.axes u) = ev t (cdif B.axes u)
    rw [map_cdif, map_cdif]
    exact cdif_congr fun _ j => p j t
  · exact p i

omit [Zoom] [NormedSpace ℝ E] in
/-- The coefficient variation vanishes on the top vertex, so it
cannot see whether the field cube has been amputated. -/
private theorem drift_amputate (B : Box) (x : Cu ℝ) (L : ℝ → Ground E → Ground E)
    (w : Cu (Ground E)) :
    B.At (L (vertex B.axes x) (cfill B.axes w) - L x (cfill B.axes w) =
      L (vertex B.axes x) w - L x w) := by
  intro i _
  by_cases e : bits = B.axes
  · simp only [← e, vertex_bits, sub_self]
  · simp only [cfill, ite_eq_right e]

variable [Early] [RegAPI] [FiniteDimensional ℝ E]

/--
Sharp solver principle. Suppose `w` solves a varying equation
`L x (w x) = f x` modulo actor terms with coefficients `a x`. We
assume:

* `drift`: the operator variation is bounded on parameter cubes,
  of order wavelength and losing two rungs;
* `gain`: the estimate for the frozen equation. To bound the
  solution on a box, it suffices to bound the source corrected by
  operator variation from the top vertex applied to the solution.
  Here we gain one rung.

Then the free-parameter-derivative bound on `f` propagates to
`w` and `a`. In particular actor derivatives to all orders have
just one polynomial cost.

The proof is an induction in parameter order for the whole ladder
at once. The drift correction costs two rungs but supplies a factor
of wavelength. Since it vanishes at the top vertex, we can remove
the top cube coefficient of the solution when estimating it.
-/
theorem propagate
    (L : Hy (ℝ → Ground E → Ground E))
    {f w : Hy (ℝ → Ground E)} {a : Hy (ℝ → F)}
    (hf : Rhythm P f)
    (per : Ev (∀ x ∈ bar, Function.Periodic (w x) P))
    (drift : ∀ {d : ℕ} {B : Hy Box} {x : HC ℝ}, Tap d B x →
      ∀ {r : Hy ℝ} {n : ℕ} {v : HC (Ground E)}, Rung P B (n + 2) v r →
      Rung P B n (L (vertex B.axes x) v - L x v) (b * r))
    (gain : ∀ {d : ℕ} {B : Hy Box} {x : HC ℝ}, Tap d B x →
      ∀ {r : Hy ℝ} {n : ℕ},
      Rung P B n (f x + (L (vertex B.axes x) (w x) - L x (w x))) r →
      Rung P B (n + 1) (w x) r ∧ a x ≲g[subp, Gauge.ofNorm.box B] r) :
    Rhythm P w ∧ Tempo a := by
  obtain ⟨A, hA, hf⟩ := hf
  have step (d : ℕ) (B : Hy Box) (x : HC ℝ) (h : Tap d B x) (n : ℕ) :
      Rung P B (n + 1) (w x) (A * b⁻¹ ^ (n + 128)) ∧
      a x ≲g[subp, Gauge.ofNorm.box B] (A * b⁻¹ ^ (n + 128)) := by
    induction d generalizing n B with
    | zero => exact h.not_zero.elim
    | succ d ih =>
      have hp : Ev (B.At (Function.Periodic (w x) P)) := by
        filter_upwards [h.domain, per] with _ hx p _ i using p _ (hx i)
      have cv := h.cfill_rung hp (fun B' h' => (ih B' h' (n + 1)).1)
      refine gain h ((Rung.of_cyclic
        ((hf _ (d + 1)).cube_box (cyclic_evValid ..) h.dim_le h.aff h.domain)).add ?_)
      refine ((drift h cv).congr (.of_forall fun i => drift_amputate B x L (w x) i)).cost ?_
      change b * (A * b⁻¹ ^ ((n + 128) + 1)) ≲[subp] (A * b⁻¹ ^ (n + 128))
      simp only [pow_succ (n := n + 128)]
      ugrow [b_pos]

  have p := hA.mul_right (pitch_cost 128)
  refine ⟨⟨_, p, fun k d => ?_⟩, ⟨_, p, fun d => ?_⟩⟩
  · refine (cyclic_evValid ..).cube_box_iff.mpr fun B hd x aff hx => ?_
    have h := (step (d + 1) B x ⟨hd.mono fun h => Nat.lt_succ_of_le h, aff, hx⟩ k).1
    exact (h.cyclic (by omega)).trans (by simp only [pow_add]; ugrow [])
  · refine Gauge.ofNorm_valid.evValid.cube_box_iff.mpr fun B hd x aff hx => ?_
    exact (step (d + 1) B x ⟨hd.mono fun h => Nat.lt_succ_of_le h, aff, hx⟩ 0).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots
