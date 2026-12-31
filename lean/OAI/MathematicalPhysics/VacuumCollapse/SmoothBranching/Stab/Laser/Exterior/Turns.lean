module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Twisted echoes in two real channels

For the linearized constructions in Hl, we use real pairs; continuing by
one period mixes the two components by an ordinary `2×2` real matrix,
given by the chosen complex multiplier.

`Turns z a b` says `b` is obtained from `a` by this action; we give an
interface to prove these relations compositionally, as well as to
translate to and from `Cx` notation.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Ultra
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

abbrev Duo (E : Type*) := Bool → E

def Duo.key : Bool → ℂ
  | false => 1
  | true => -Complex.I

variable {E F G : Type*}

section
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F]
variable [AddCommGroup G] [Module ℝ G]

namespace Duo

def cx (x : Duo E) : Cx E := Cx.pair (x false) (x true)

def ofCx (z : Cx E) : Duo E := fun j => z (key j)

theorem cx_apply (x : Duo E) (w : ℂ) :
    x.cx w = w.re • x false - w.im • x true := rfl

@[simp] theorem cx_key (x : Duo E) (j) : x.cx (key j) = x j := by
  cases j <;> simp [key, cx_apply]

@[simp] theorem ofCx_cx (x : Duo E) : ofCx x.cx = x := funext (cx_key x)

@[simp] theorem cx_ofCx (x : Cx E) : (ofCx x).cx = x := Cx.pair_self x

end Duo

def zMix (z : ℂ) (j : Bool) (x : Duo E) : E := x.cx (Duo.key j * z)

def Turns (z : ℂ) (x y : Duo E) : Prop := ∀ j, y j = zMix z j x

theorem zMix_def (z : ℂ) (j : Bool) (x : Duo E) :
    zMix z j x = (Duo.key j * z).re • x false - (Duo.key j * z).im • x true := rfl

variable {z w : ℂ} {x y x' y' : Duo E}

theorem turns_iff : Turns z x y ↔ y.cx = z • x.cx := by
  rw [show Turns z x y ↔ y = Duo.ofCx (z • x.cx) from funext_iff.symm]
  exact ⟨fun h => by rw [h, Duo.cx_ofCx], fun h => by rw [← h, Duo.ofCx_cx]⟩

theorem turns_ofCx {x y : Cx E} :
    Turns z (Duo.ofCx x) (Duo.ofCx y) ↔ y = z • x := by
  rw [turns_iff, Duo.cx_ofCx, Duo.cx_ofCx]

theorem turns_one : Turns 1 x y ↔ ∀ j, y j = x j := by
  simp [Turns, zMix]

namespace Turns

theorem probe (h : Turns z x y) (u : ℂ) : y.cx u = x.cx (u * z) := by
  rw [turns_iff.mp h, Cx.smul_apply]

theorem of_probe (h : ∀ u : ℂ, y.cx u = x.cx (u * z)) : Turns z x y :=
  turns_iff.mpr <| Cx.ext h

theorem trans (h : Turns z x y) (k : Turns w y x') : Turns (z * w) x x' :=
  turns_iff.mpr <| by rw [turns_iff.mp k, turns_iff.mp h, smul_smul, mul_comm]

theorem symm (h : Turns z x y) (hn : z ≠ 0) : Turns z⁻¹ y x :=
  turns_iff.mpr <| by rw [turns_iff.mp h, inv_smul_smul₀ hn]

theorem congr (h : Turns z x y) (hx : ∀ j, x j = x' j) (hy : ∀ j, y j = y' j) :
    Turns z x' y' := (funext hy ▸ funext hx ▸ h)

theorem zero : Turns z (fun _ => (0 : E)) (fun _ => 0) := fun j => by simp [zMix_def]

theorem map (h : Turns z x y) (f : E →ₗ[ℝ] F) :
    Turns z (fun j => f (x j)) (fun j => f (y j)) := by
  intro j
  simp only [h j, zMix_def, map_sub, map_smul]

theorem add (h : Turns z x y) (k : Turns z x' y') :
    Turns z (fun j => x j + x' j) (fun j => y j + y' j) := by
  intro j
  simp only [h j, k j, zMix_def, smul_add]
  abel

theorem neg (h : Turns z x y) :
    Turns z (fun j => -x j) (fun j => -y j) :=
  h.map (-LinearMap.id)

theorem sub (h : Turns z x y) (k : Turns z x' y') :
    Turns z (fun j => x j - x' j) (fun j => y j - y' j) := by
  simp_rw [sub_eq_add_neg]
  exact h.add k.neg

theorem smul (h : Turns z x y) (c : ℝ) :
    Turns z (fun j => c • x j) (fun j => c • y j) := by
  intro j
  simp only [h j, zMix_def, smul_sub, smul_comm c]

theorem smul_const {a b : Duo ℝ} (h : Turns z a b) (x : E) :
    Turns z (fun j => a j • x) (fun j => b j • x) :=
  h.map (LinearMap.id.smulRight x)

theorem prodMk {u v : Duo F} (h : Turns z x y) (k : Turns z u v) :
    Turns z (fun j => (x j, u j)) (fun j => (y j, v j)) :=
  fun j => Prod.ext (h j) (k j)

theorem fst {x y : Duo (E × F)} (h : Turns z x y) :
    Turns z (fun j => (x j).1) (fun j => (y j).1) :=
  h.map (LinearMap.fst ..)

theorem snd {x y : Duo (E × F)} (h : Turns z x y) :
    Turns z (fun j => (x j).2) (fun j => (y j).2) :=
  h.map (LinearMap.snd ..)

theorem pi {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {x y : Duo (∀ i, E i)}
    (h : ∀ i, Turns z (fun j => x j i) (fun j => y j i)) : Turns z x y :=
  fun j => funext fun i => h i j

theorem apply {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {x y : Duo (∀ i, E i)} (h : Turns z x y) (i : ι) :
    Turns z (fun j => x j i) (fun j => y j i) :=
  h.map (LinearMap.proj i)

theorem sum {ι : Type*} {s : Finset ι} {x y : Bool → ι → E}
    (h : ∀ i ∈ s, Turns z (fun j => x j i) (fun j => y j i)) :
    Turns z (fun j => ∑ i ∈ s, x j i) (fun j => ∑ i ∈ s, y j i) := by
  intro j
  simp only [zMix_def, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi j

theorem via {p : E → Prop} {f : E → F}
    (h : Turns z x y) (hx : ∀ j, p (x j))
    (hs : ∀ ⦃u v⦄, p u → p v → f (u-v) = f u - f v)
    (hm : ∀ r : ℝ, ∀ ⦃u⦄, p u → p (r • u) ∧ f (r • u) = r • f u) :
    Turns z (fun j => f (x j)) (fun j => f (y j)) := by
  intro j
  change f (y j) = _
  rw [h j, zMix_def, zMix_def, hs (hm _ (hx _)).1 (hm _ (hx _)).1,
    (hm _ (hx _)).2, (hm _ (hx _)).2]

end Turns
end

section Analysis
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {z : ℂ} {x y : Duo E}

theorem Turns.clm (h : Turns z x y) (L : E →L[ℝ] F) :
    Turns z (fun j => L (x j)) (fun j => L (y j)) :=
  h.map L.toLinearMap

variable {f g : Bool → E → F} {u : E}

omit [NormedSpace ℝ E] in
private theorem mix_germ
    (h : ∀ᶠ x in 𝓝 u, Turns z (fun j => f j x) (fun j => g j x)) (j : Bool) :
    g j =ᶠ[𝓝 u] (Duo.key j * z).re • f false - (Duo.key j * z).im • f true :=
  h.mono fun _ hx => hx j

theorem turns_fderiv
    (h : ∀ᶠ x in 𝓝 u, Turns z (fun j => f j x) (fun j => g j x))
    (hf : ∀ j, DifferentiableAt ℝ (f j) u) :
    Turns z (fun j => fderiv ℝ (f j) u) (fun j => fderiv ℝ (g j) u) := by
  intro j
  simp only [(mix_germ h j).fderiv_eq, fderiv_sub ((hf _).const_smul _) ((hf _).const_smul _),
    fderiv_const_smul, hf, zMix_def]

theorem turns_iteratedFDeriv {n : ℕ}
    (h : ∀ᶠ x in 𝓝 u, Turns z (fun j => f j x) (fun j => g j x))
    (hf : ∀ j, ContDiffAt ℝ n (f j) u) :
    Turns z (fun j => iteratedFDeriv ℝ n (f j) u) (fun j => iteratedFDeriv ℝ n (g j) u) := by
  intro j
  simp only [((mix_germ h j).iteratedFDeriv ℝ n).eq_of_nhds, zMix_def]
  rw [iteratedFDeriv_sub_apply _ _,
    iteratedFDeriv_const_smul_apply (hf _), iteratedFDeriv_const_smul_apply (hf _)]
  all_goals exact (hf _).const_smul (_ : ℝ)

theorem Turns.norm_le (h : Turns z x y) (j : Bool) :
    ‖y j‖ ≤ ‖z‖ * (‖x false‖ + ‖x true‖) := by
  have hn : ‖Duo.key j * z‖ = ‖z‖ := by cases j <;> simp [Duo.key]
  rw [h j, zMix_def, mul_add, ← hn]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (norm_nonneg _)

end Analysis

/-! ## Exponential weight -/

def rate (P : ℝ) (z : ℂ) : ℝ := Real.log ‖z‖ / P
def fare (P : ℝ) (z : ℂ) (t : ℝ) : ℝ := Real.exp (rate P z * t)

variable {P : ℝ} {z : ℂ}

theorem fare_pos (P : ℝ) (z : ℂ) (t : ℝ) : 0 < fare P z t := Real.exp_pos _

theorem fare_self (hP : P ≠ 0) (hz : z ≠ 0) : fare P z P = ‖z‖ := by
  rw [fare, rate, div_mul_cancel₀ _ hP, Real.exp_log (norm_pos_iff.mpr hz)]

theorem fare_add (P : ℝ) (z : ℂ) (t u : ℝ) :
    fare P z (t+u) = fare P z t * fare P z u := by
  simp [fare, mul_add, Real.exp_add]

theorem fare_step (hP : P ≠ 0) (hz : z ≠ 0) (k : ℤ) (t : ℝ) :
    fare P z (t + k * P) = fare P z t * ‖z ^ k‖ := by
  rw [fare_add, norm_zpow, ← fare_self hP hz]
  have key (x : ℝ) : Real.exp (k*x) = Real.exp x ^ k := by
    rw [mul_comm, Real.exp_mul, Real.rpow_intCast]
  simp only [fare, mul_left_comm (rate P z), key]

theorem rate_of_unit (P : ℝ) (hz : ‖z‖ = 1) : rate P z = 0 := by simp [rate, hz]

theorem fare_of_unit (P : ℝ) (hz : ‖z‖ = 1) (t : ℝ) : fare P z t = 1 := by
  simp [fare, rate_of_unit _ hz]

@[simp] theorem fare_one (P t : ℝ) : fare P 1 t = 1 := fare_of_unit _ (norm_one) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior
