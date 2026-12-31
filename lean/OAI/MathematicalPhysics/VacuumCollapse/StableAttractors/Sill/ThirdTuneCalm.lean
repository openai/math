module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeatFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Jacobi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice

/-!
# Calculus on infinitesimal neighborhoods

Helpers particularly for `NormalAPI`. We often work in an ordinary
infinitesimal neighborhood of a gate, i.e. displacements tending to zero
with no rate required. Coordinates need not themselves converge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance

section

open scoped Accelerate

/-! ### Proximity, ordinary -/

variable {E F G ι κ : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {x y z : ℋ E}

abbrev Near (x y : ℋ E) : Prop := Cv (x - y) 0

lemma Near.refl : Near x x := by simp only [Near, sub_self]; exact cv_const

lemma Near.symm (h : Near x y) : Near y x := by simpa [Near] using h.neg

lemma Near.trans (h : Near x y) (h' : Near y z) : Near x z := by simpa [Near] using h.add h'

lemma near_zero : Near x 0 ↔ Cv x 0 := by simp [Near]

lemma Near.of_eq (h : Ev (x = y)) : Near x y :=
  Cv.congr_ev cv_const (h.mono fun h => (sub_eq_zero.mpr h).symm)

variable [NormedSpace ℝ E]

lemma Near.segment (h : Near y x) (hz : Ev (z ∈ segment ℝ x y)) : Near z x := by
  have hn : Ev (‖z - x‖ ≤ ‖y - x‖) := hz.mono fun h => norm_sub_le_of_mem_segment h
  exact squeeze_zero_norm' hn (by simpa using h.norm)

omit [NormedSpace ℝ E] in
lemma near_radius (h : Near y x) :
    ∃ r : ℋ ℝ, Cv r 0 ∧ Ev (r ≠ 0) ∧ ordinary.Dom (y - x) r := by
  have hc : Cv (1 / ((Cur.n : ℝ) + 1)) 0 := tendsto_one_div_add_atTop_nhds_zero_nat.comp follows_n
  refine ⟨‖y - x‖ + 1 / ((Cur.n : ℝ) + 1), by simpa using h.norm.add hc,
    Ev.all (by intro; positivity), .of_le ?_⟩
  exact Ev.all (by intro; exact le_trans (le_add_of_nonneg_right (by positivity)) (le_abs_self _))

variable [NormedSpace ℝ F] [NormedSpace ℝ G] [Axes E ι]
  {f f' : ℋ (E → F)} {r : ℋ ℝ}

/-- Drift bounds on an infinitesimal neighborhood. -/
def Calm (f : ℋ (E → F)) (x : ℋ E) :=
  ∀ ⦃y : ℋ E⦄, Near y x → ordinary.Drift ⊤ f y 1 1

lemma Calm.here (h : Calm f x) : ordinary.Drift ⊤ f x 1 1 := h .refl

lemma Calm.shift (h : Calm f x) (hy : Near y x) : Calm f y :=
  fun _ hz => h (hz.trans hy)

variable [Fintype ι]

lemma Calm.lip (h : Calm f x) (hy : Near y x)
    (d : ordinary.Dom (y - x) r) :
    ordinary.Dom (f y - f x) r :=
  d.one_segment fun _ hz => (h (hy.segment hz)).lower le_top

lemma Calm.near (h : Calm f x) (hy : Near y x) : Near (f y) (f x) :=
  (h.lip hy (r := ‖y - x‖) (by dominance only)).cv_zero (by simpa using hy.norm)

variable [Axes F κ] [Fintype κ] {g : ℋ (F → G)}

lemma Calm.comp (hg : Calm g (f x)) (hf : Calm f x) : Calm (g ∘ f) x :=
  fun _ hy => (hg (hf.near hy)).comp (hf hy).fits_one

lemma Calm.comp_sub (hg : Calm g (f x))
    (hf : ordinary.Drift ⊤ f x 1 1)
    (hf' : ordinary.Drift ⊤ f' x 1 1)
    (hd : ordinary.Sym ⊤ (f - f') x 1 r) (hr : Cv r 0) :
    ordinary.Sym ⊤ (g ∘ f - g ∘ f') x 1 r := by
  have hv : Near (f x) (f' x) := hd.val.cv_zero hr
  exact hd.comp_sub_one hf hf' (fun _ hz =>
    hg ((hv.segment hz).trans hv.symm))

section Jacobian
variable {m n : ℕ} {x : ℋ (X n)} {f f' : ℋ (X n → X m)}

lemma sym_jac (hf : ordinary.Drift ⊤ f x 1 r) :
    ordinary.Sym ⊤ (jac f) x 1 r :=
  hf.along_jac le_top

lemma Calm.jac (hf : Calm f x) : Calm (StableAttractors.jac f) x :=
  fun _ hy => (sym_jac (hf hy)).drift

lemma Calm.jac_val (hf : Calm f x) : ordinary.Dom (StableAttractors.jac f x) 1 :=
  (sym_jac hf.here).val

-- Take the two regularity assumptions symmetrically (first redundant).

lemma sym_jac_sub (_hf : ordinary.Drift ⊤ f x 1 1)
    (hf' : ordinary.Drift ⊤ f' x 1 1)
    (hd : ordinary.Sym ⊤ (f - f') x 1 r) :
    ordinary.Sym ⊤ (jac f - jac f') x 1 r :=
  hd.drift.along_jac_sub hf'.uc le_top

end Jacobian

/-! ### Matrix bounds -/

variable {n : ℕ} {A B : ℋ (Mat n)}

lemma mat_inverse (ha : ordinary.Dom A 1) (hd : ordinary.Dom (1 : ℋ ℝ) A.det) :
    ordinary.Dom A.inv 1 := by
  simpa using ha.mat_inv (b := (1 : ℋ ℝ)) (by dominance only [hd])

lemma det_near (ha : ordinary.Dom A 1) (hb : ordinary.Dom B 1)
    (h : Near B A) (hd : ordinary.Dom (1 : ℋ ℝ) A.det) :
    ordinary.Dom (1 : ℋ ℝ) B.det := by
  have v : ordinary.Dom (B.det - A.det) ‖B - A‖ := by
    simpa using hb.det_sub ha (b := ‖B - A‖) (by dominance only)
  dominance only [v, hd, cv_zero_iff.mp h]

lemma det_left_inv (hb : ordinary.Dom B 1) (h : Ev (B.mm A = Mat.one n)) :
    ordinary.Dom (1 : ℋ ℝ) A.det := by
  have e : Ev (B.det * A.det = 1) := h.mono fun h => by rw [← Mat.det_mm, h, Mat.det_one]
  have v : ordinary.Dom B.det 1 := by simpa using hb.det
  dominance only [e, v]

end

open scoped Accelerate

/-! ### Limits -/

variable {d e : ℕ}

lemma lower_cv {r : ℋ ℝ} {r₀ : ℝ} (hr : Cv r r₀) (h0 : r₀ ≠ 0) :
    ordinary.Dom (1 : ℋ ℝ) r := by
  apply of_not_not; intro hn
  have w : Cv r 0 := cv_zero_iff.mpr (by dominance only [hn])
  exact h0 (tendsto_nhds_unique hr w)

lemma cv_at {α β : Type} [TopologicalSpace β] {x : ℋ (α → β)} {x₀ : α → β}
    (hx : Cv x x₀) (i : α) : Cv (x i) (x₀ i) := tendsto_pi_nhds.mp hx i

lemma cv_det {A : ℋ (Mat d)} {A₀ : Mat d}
    (ha : Cv A A₀) :
    Cv A.det A₀.det :=
  Cv.post ha Mat.smooth_det.continuous.continuousAt

/-! ### Restricting to a slice -/

def asSeat (s : Sill) : Kit.Seat := ⟨s.x, s.coframe⟩

section Exact

variable (s : Sill) (l : Label) {x : X 3}

lemma slice_center : s.slice (X.tail s.x) = s.x := X.cons_tail _

lemma diff_slice (x : X 3) : DifferentiableAt ℝ s.slice x := by
  unfold slice
  change DifferentiableAt ℝ (fun y => X.cons s.time y) x
  exact X.differentiable_cons.differentiableAt.comp x
    ((differentiableAt_const _).prodMk differentiableAt_id)

lemma pd_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} (hf : DifferentiableAt ℝ f (s.slice x)) (i : Fin 3) :
    pd i (f ∘ s.slice) x = pd i.succ f (s.slice x) :=
  StableAttractors.pd_slice i hf

lemma jac_plane {z : X 4} (hs : DifferentiableAt ℝ s.coords z) :
    jac (s.plane l) z = l.proj.mm (jac s.coords z) := by
  simpa only [jac_mat] using! jac_comp (G := l.proj.mv) (by exact l.proj.clm.differentiableAt) hs

lemma jac_wall (hs : DifferentiableAt ℝ s.coords (s.slice x)) (i j : Fin 3) :
    jac (s.plane l ∘ s.slice) x i j =
      l.proj.mm (jac s.coords (s.slice x)) i j.succ := by
  have hp : DifferentiableAt ℝ (s.plane l) (s.slice x) := l.proj.clm.differentiableAt.comp _ hs
  rw [← jac_plane _ _ hs, jac_apply, jac_apply, pd_slice _ hp]

def projectLast : Mat 4 →L[ℝ] X 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M i => l.proj.mm M 2 i.succ
    map_add' := by intro; intros; ext; simp [Mat.mm_add]
    map_smul' := by intro; intros; ext; simp [Mat.mm_smul]
  }

variable {s l} {g : X 4 → Mat 4}
variable (hs : s.Normal g) (hl : l.Ok)
include hs hl

lemma jac_wall_center :
    jac (s.plane l ∘ s.slice) (X.tail s.x) = Ray.jbase (s.asSeat.frame l) := by
  funext i j
  rw [jac_wall, slice_center]
  · exact congrFun (s.asSeat.proj_eq hs.frame hl i) _
  · rw [slice_center]; exact hs.coords.diff (by decide)

/-- Unchirped phase Hessian on the wall (actual time slice through the center).
This uses first-order normality. -/
lemma hess_wall_center :
    jac (fun x => jac (s.plane l ∘ s.slice) x 2) (X.tail s.x) =
      Ray.Γdot g 0 s.time (s.center l) := by
  have ho : CAt (2 : ℕ) s.coords (s.slice (X.tail s.x)) := by rw [slice_center]; exact hs.coords
  have hv : DifferentiableAt ℝ (jac s.coords) (s.slice (X.tail s.x)) :=
    (jac_reg (k := 1) ho).diff le_rfl
  have he : (fun x => jac (s.plane l ∘ s.slice) x 2) =ᶠ[nhds (X.tail s.x)]
      (fun x => projectLast l ((jac s.coords ∘ s.slice) x)) := by
    filter_upwards [(s.diff_slice _).continuousAt ho.ev_nat] with x hx
    funext i; exact jac_wall _ _ (hx.diff (by decide)) _ _
  funext i j
  rw [jac_apply, pd_congr _ he, pd_clm _ _ (hv.comp _ (s.diff_slice _)),
    pd_slice _ hv, slice_center]
  have e : Ray.event s.time (s.center l) = s.x := slice_center s
  have p : Ray.momentum g 0 s.time (s.center l) = l.proj.mm s.coframe 2 := by
    change _ = s.asSeat.proj l 2
    rw [Ray.momentum, e, s.asSeat.proj_last, s.asSeat.cov_eq hs.frame hl]
    rfl
  change l.proj.mm (pd j.succ (jac s.coords) s.x) 2 i.succ = _
  simp only [Ray.Γdot, p, e, Mat.mm_apply, hs.hess, Finset.mul_sum,
    Finset.sum_mul, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [christ_symm hs.temporal.metricAt b _ _]

end Exact

variable {s : ℋ Sill} {x : ℋ (X 3)}

lemma drift_slice : ordinary.Drift ⊤ s.slice x 1 1 :=
  ((Gauge.Drift.const s.time).prodMk .id).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

lemma near_slice (hx : Near x (X.tail s.x)) : Near (s.slice x) s.x := by
  have cal : Calm s.slice (X.tail s.x) := fun _ _ => drift_slice
  simpa only [slice_center] using cal.near hx

lemma sym_mv {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {A : ℋ (Mat d e)} {F : ℋ (E → X e)} {y : ℋ E} {r : ℋ ℝ}
    (ha : ordinary.Dom A 1) (hf : ordinary.Sym ⊤ F y 1 r) :
    ordinary.Sym ⊤ (A.mv ∘ F) y 1 r := by
  simpa using! (Gauge.Sym.const (ha.clm Mat.clmEquiv.toContinuousLinearMap)).eval hf

/-! ### Chirp perturbation -/

open Ep (K H)

def correction [Epoch] [Cur] (c : Chirp) (x : X 3) : X 3 :=
  Pi.single 2 (K.val⁻¹ * c.eval (H.val • x))

variable [Epoch] {c : ℋ Chirp}

lemma Weak.correction (h : Weak c) (hx : ordinary.Dom x 1) :
    ordinary.Sym ⊤ (Sill.correction c) x 1 (K.val ^ (-0.999 : ℝ)) :=
  (h hx).clm (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 2)

omit [Epoch] in
lemma tiny : Cv (K.val ^ (-0.999 : ℝ)) 0 := by
  exact (tendsto_rpow_neg_atTop (by norm_num)).comp (Filter.tendsto_atTop.mpr K.large)

lemma Weak.calm (h : Weak c) (hx : ordinary.Dom x 1) :
    Calm (Sill.correction c) x := by
  intro y hy
  exact ((h.correction (by dominance only [hx, hy.dom])).mono tiny.dom).drift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill
