module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Norm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit

/-!
# Shifted profiles for synchronization

We use label-space displacements to see the three-fold smoothing of
Beam.4: compensate by shifting ray times to hold a rough input fixed,
and estimate by product rules without constructing a kernel.

Here: the estimate types and some general calculus. `Path` μ
describes the shift, with parameter δ varying in the unit ball;
`Shift` only needs regularity along μ, reducing to the usual
weighted estimates (`Decay`) for the identity path, and requiring
no smoothness at all for μ = 0.

For reuse, work with either ordinary estimates or estimates in
powers with a fixed derivative cost c.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

open Gauge
open scoped Accelerate FastAdditive

variable {G : Gauge} {a b c : ℋ ℝ} {m n : ℕ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem dom_wgt (x : ℋ E) : G.Dom x (1 + ‖x‖) :=
  .of_le (.all ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)))

theorem one_plus (x : ℋ E) : G.Dom (1 : ℋ ℝ) (1 + ‖x‖) :=
  dom_nn (.all zero_le_one) (.all (le_add_of_nonneg_right (norm_nonneg _)))

theorem wgti {x : ℋ E} {y : ℋ F} (h : G.Dom x (1 + ‖y‖)) (n : ℕ) :
    G.Dom (wgt n y)⁻¹ (wgt n x)⁻¹ :=
  ((one_plus y |>.add h.norm).pow n).inv_real (.all (wgt_ne _ _))

theorem wgt_limited {x : ℋ E} (h : G.Dom x 1) (n : ℕ) : G.Dom (wgt n x) 1 := by
  simpa only [wgt, one_pow] using (Dom.refl.add h.norm).pow n

theorem one_to_mul (h : G.Dom (1 : ℋ ℝ) a) (b : ℋ ℝ) : G.Dom b (a*b) := by
  simpa only [one_mul] using h.mul_right b

theorem one_to_mul' (h : G.Dom (1 : ℋ ℝ) a) (b : ℋ ℝ) : G.Dom b (b*a) := by
  simpa only [mul_one] using h.mul_left b

abbrev Move (F : Type) := X 3 → F

variable [NormedSpace ℝ F]

variable {δ : ℋ (X 3)}

theorem fits {ι : Type} [Axes F ι] (hc : G.Dom (1 : ℋ ℝ) c) {f : ℋ (Move F)}
    (h : G.Drift m f δ (fun _ => 1) 1) :
    G.Fits m f δ (fun _ => c) (fun _ => c) :=
  (h.raise_unit hc).fits_inv

theorem phase (hc : G.Dom (1 : ℋ ℝ) c) {f : ℋ (Move ℝ)} (ha : G.Dom (1 : ℋ ℝ) a)
    (h : G.Drift m f δ (fun _ => 1) a) :
    G.Sym m (fun δ => Complex.exp (Complex.I * f δ)) δ (fun _ => c) (a ^ m) := by
  have h' : G.Drift m f δ (fun _ => a) 1 :=
    h.reprice (fun _ => ha) (fun _ => by simpa only [mul_one, one_mul] using Dom.refl (a := a))
  simp_rw [mul_comm Complex.I]
  refine ⟨h'.phase.uc, fun w hw _ => (h'.phase.bound w hw).trans ?_⟩
  simp only [List.map_const', List.prod_replicate, one_mul]
  have hw' : w.length ≤ m := by exact_mod_cast hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw'
  have hb : G.Dom (1 : ℋ ℝ) (a^k * c^w.length) := by
    simpa only [one_pow, one_mul] using (ha.pow k).mul (hc.pow w.length)
  simpa only [pow_add, mul_assoc] using one_to_mul' hb (a^w.length)

/-- Uniformly Cᵐ-bounded shift. -/
structure Path (G : Gauge) (m : ℕ) (μ : ℋ (Move F)) : Prop where
  sym (δ : ℋ (X 3)) (_ : Ev (‖δ‖ < 1)) : G.Sym m μ δ (fun _ => 1) 1

/-- Order m, decay n, derivative cost c, size O(a). -/
structure Decay (G : Gauge) (m n : ℕ) (c : ℋ ℝ) (f : ℋ Signal) (a : ℋ ℝ) : Prop where
  sym (y : ℋ (X 3)) : G.Sym m f y (fun _ => c) (a * (wgt n y)⁻¹)

/-- Estimate in the shifted direction only. -/
structure Shift (G : Gauge) (m n : ℕ) (c : ℋ ℝ)
    (μ : ℋ (Move (X 3))) (f : ℋ Signal) (a : ℋ ℝ) : Prop where
  sym (y δ : ℋ (X 3)) (_ : Ev (‖δ‖ < 1)) :
    G.Sym m (fun δ => f (y + μ δ)) δ (fun _ => c) (a * (wgt n y)⁻¹)

theorem drift_id : G.Drift m id δ (fun _ => 1) 1 :=
  Drift.of_linear (ContinuousLinearMap.id ℝ (X 3)) fun i => by
    simp only [mul_one]; exact .const _

theorem Path.identity : Path G m id := ⟨fun _ h => drift_id.sym
    (.of_le (h.mono fun h => h.le.trans (le_abs_self _)))⟩

theorem Path.zero : Path G m (fun _ => (0 : F)) := ⟨fun _ _ => Sym.const (.const _)⟩

variable {f g : ℋ Signal} {μ : ℋ (Move (X 3))}

theorem Decay.shift (h : Decay G m n c f a) (hc : G.Dom (1 : ℋ ℝ) c)
    (hμ : Path G m μ) : Shift G m n c μ f a := by
  refine ⟨fun y δ hδ => ?_⟩
  have hm := hμ.sym δ hδ
  have hx : G.Dom y (1 + ‖y + μ δ‖) :=
    ((dom_wgt (y + μ δ)).sub (hm.val.trans (one_plus _))).congr (.all (add_sub_cancel_right ..))
  exact ((h.sym _).comp (fits hc ((Drift.const y).add hm.drift))).mono ((wgti hx n).mul_left _)

theorem Shift.decay (h : Shift G m n c id f a) (hc : G.Dom (1 : ℋ ℝ) c) :
    Decay G m n c f a := by
  refine ⟨fun y => ?_⟩
  simpa only [Function.comp_def, id, add_sub_cancel] using
    (h.sym y (y-y) (by evt []; simp)).comp (f := fun x => x - y)
      (fits hc (drift_id.sub (Drift.const y)))

theorem Decay.continuous (h : Decay G m n c f a) : Ev (Continuous f) := by
  simp_rw [continuous_iff_continuousAt]
  exact Ev.forall_iff.mpr fun y => (h.sym y).uc.continuous

theorem Decay.stationary (h : Decay G m n c f a) (k : ℕ) :
    Shift G k n c (fun _ => 0) f a := by
  refine ⟨fun y δ _ => ?_⟩
  simp only [add_zero]
  exact Sym.const (h.sym y).val

theorem Decay.mono (h : Decay G m n c f a) (h' : G.Dom a b) : Decay G m n c f b :=
  ⟨fun y => (h.sym y).mono (h'.mul_right _)⟩

theorem Decay.lower (h : Decay G m n c f a) {j k : ℕ} (hj : j ≤ m) (hk : k ≤ n) :
    Decay G j k c f a :=
  ⟨fun y => ((h.sym y).lower (by exact_mod_cast hj)).mono ((wgti_dom _ hk).mul_left _)⟩

theorem Disc.O.decay (h : (Xm m).O f a) : Decay ordinary m (4+m) 1 f a :=
  ⟨h.xm_sym⟩

theorem Decay.xm (h : Decay ordinary m (4+m) 1 f a) : (Xm m).O f a :=
  .xm_of_sym h.sym

theorem Shift.mono (h : Shift G m n c μ f a) (h' : G.Dom a b) : Shift G m n c μ f b :=
  ⟨fun y δ hδ => (h.sym y δ hδ).mono (h'.mul_right _)⟩

open Ep (K)

variable {d p q : ℝ}

/-- Cap-regular rapidity viewed as decay with a derivative cost. -/
theorem rapid_decay (hd : 0 ≤ d) (hf : K.Rapid d p f) (m n : ℕ) :
    Decay K.g m n (K.val ^ d) f (K.val ^ (-p)) := by
  constructor
  intro y
  apply (((hf.decay n).sym hd y trivial).lower le_top).mono
  exact Dom.refl.congr_right (.all (mul_comm ..))

theorem rapid_of_decay
    (hf : ∀ m n, Decay K.g m n (K.val ^ d) f (K.val ^ (-p))) :
    K.Rapid d p f := by
  apply Scale.Rapid.of_decay
  intro n
  apply View.Band.of_sym
  intro y _
  refine Sym.mono (s := K.val ^ (-p) * (wgt n y)⁻¹) ?_
    (Dom.refl.congr_right (.all (mul_comm ..)))
  exact ⟨fun k _ => ((hf k n).sym y).1 _ le_rfl,
    fun w _ _ => ((hf w.length n).sym y).bound _ le_rfl⟩

theorem rapid_ordinary (hf : ordinary.Rapid f a) (ha : K.Bd (-p) a) :
    K.Rapid 0 p f := by
  apply rapid_of_decay
  intro m n
  simp only [Real.rpow_zero]
  exact ⟨fun y => (((rapid_iff.mp hf y n).lower le_top).of_ordinary.mono
    (ha.dom.mul_right _))⟩

theorem rapid_xzero (hd : 0 ≤ d) (hf : K.Rapid d p f) (hq : q < p) :
    (Xm 0).O f (K.val ^ (-q)) := by
  apply Disc.O.xm_of
  · intro y
    exact ((rapid_decay hd hf 0 4).sym y).1 _ le_rfl
  rintro y (_|⟨_, _⟩) hw
  · have ht := (Scale.decayView_bd.mp (hf.decay 4).bd y) _ (neg_lt_neg hq)
    apply Dom.of_le
    evt [ht]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1+‖y‖)^4)] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wgt_pos ..).le (norm_nonneg _))]
    exact ht.trans (le_abs_self _)
  · simp at hw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
