module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Twisted repeats
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {X Y E F : Type}

section
variable [Add X] [Add Y]
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F]

variable {z : ℂ} {v : X} {U : Set X}

lemma repeats_one {f : Duo (X → E)} :
    Repeats 1 v U f ↔ ∀ x ∈ U, ∀ j, f j (x + v) = f j x :=
  forall₂_congr fun _ _ => turns_one

lemma repeats_one_diag {f : X → E} :
    Repeats 1 v U (fun _ => f) ↔ ∀ x ∈ U, f (x + v) = f x := by
  simp [repeats_one]

lemma repeats_univ {f : Duo (X → E)} :
    Repeats z v univ f ↔ Turns z f (fun j x => f j (x + v)) :=
  ⟨fun h => Turns.pi (fun x => h x trivial), fun h x _ => h.apply x⟩

lemma repeats_one_univ_diag {f : X → E} :
    Repeats 1 v univ (fun _ => f) ↔ Function.Periodic f v := by
  simp [repeats_one_diag, Function.Periodic]

namespace Repeats

variable {f g : Duo (X → E)}

lemma probe (h : Repeats z v U f) (w : ℂ) (x : X) (hx : x ∈ U) :
    f.cx w (x + v) = f.cx (w * z) x :=
  (h x hx).probe w

lemma of_probe (h : ∀ w x, x ∈ U → f.cx w (x + v) = f.cx (w * z) x) :
    Repeats z v U f :=
  fun x hx => Turns.of_probe fun w => h w x hx

lemma mono (h : Repeats z v U f) {V : Set X} (hV : V ⊆ U) : Repeats z v V f :=
  fun x hx => h x (hV hx)

lemma congr (hf : Repeats z v U f) (hU : ∀ x ∈ U, x + v ∈ U)
    (h : ∀ j, EqOn (g j) (f j) U) :
    Repeats z v U g :=
  fun x hx => (hf x hx).congr (fun _ => (h _ hx).symm) (fun _ => (h _ (hU _ hx)).symm)

lemma comp (hf : Repeats z v U f) {V : Set Y} {e : Y → X} {w : Y}
    (hm : MapsTo e V U)
    (he : ∀ y ∈ V, e (y + w) = e y + v) :
    Repeats z w V (fun j y => f j (e y)) := by
  intro y hy
  simp_rw [he y hy]
  exact hf _ (hm hy)

lemma zero : Repeats z v U (fun _ _ => (0 : E)) :=
  fun _ _ => Turns.zero

lemma add (hf : Repeats z v U f) (hg : Repeats z v U g) :
    Repeats z v U (fun j x => f j x + g j x) :=
  fun x hx => (hf x hx).add (hg x hx)

lemma sub (hf : Repeats z v U f) (hg : Repeats z v U g) :
    Repeats z v U (fun j x => f j x - g j x) :=
  fun x hx => (hf x hx).sub (hg x hx)

lemma neg (hf : Repeats z v U f) :
    Repeats z v U (fun j x => -f j x) :=
  fun x hx => (hf x hx).neg

lemma map (hf : Repeats z v U f) (L : E →ₗ[ℝ] F) :
    Repeats z v U (fun j x => L (f j x)) :=
  fun x hx => (hf x hx).map _

lemma const_smul (hf : Repeats z v U f) (c : ℝ) :
    Repeats z v U (fun j x => c • f j x) :=
  fun x hx => (hf x hx).smul _

lemma smul (hf : Repeats z v U f) {c : X → ℝ} (hc : ∀ x ∈ U, c (x + v) = c x) :
    Repeats z v U (fun j x => c x • f j x) := by
  intro x hx
  simp_rw [hc x hx]
  exact (hf x hx).smul _

lemma smul_right {c : Duo (X → ℝ)} (hc : Repeats z v U c)
    {g : X → E} (hg : ∀ x ∈ U, g (x + v) = g x) :
    Repeats z v U (fun j x => c j x • g x) := by
  intro x hx
  simp_rw [hg x hx]
  exact (hc x hx).smul_const _

lemma prodMk (hf : Repeats z v U f) {g : Duo (X → F)} (hg : Repeats z v U g) :
    Repeats z v U (fun j x => (f j x, g j x)) :=
  fun x hx => (hf x hx).prodMk (hg x hx)

lemma fst {f : Duo (X → E × F)} (hf : Repeats z v U f) :
    Repeats z v U (fun j x => (f j x).1) :=
  fun x hx => (hf x hx).fst

lemma snd {f : Duo (X → E × F)} (hf : Repeats z v U f) :
    Repeats z v U (fun j x => (f j x).2) :=
  fun x hx => (hf x hx).snd

variable {ι : Type} {G : ι → Type}
  [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]
  {f : Duo (X → ∀ i, G i)}

lemma pi (h : ∀ i, Repeats z v U (fun j x => f j x i)) :
    Repeats z v U f :=
  fun x hx => Turns.pi fun i => h i x hx

lemma apply (h : Repeats z v U f) (i : ι) :
    Repeats z v U (fun j x => f j x i) :=
  fun x hx => (h x hx).apply i

lemma sum {s : Finset ι} {f : ι → Duo (X → E)}
    (h : ∀ i ∈ s, Repeats z v U (f i)) :
    Repeats z v U (fun j x => ∑ i ∈ s, f i j x) :=
  fun x hx => Turns.sum (fun i hi => h i hi x hx)

end Repeats
end

section
variable [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
variable {z : ℂ} {v : X} {U : Set X} {f : Duo (X → E)}

lemma zsmul_shift (hU : ∀ x, x + v ∈ U ↔ x ∈ U) (n : ℤ) (x : X) :
    x + n • v ∈ U ↔ x ∈ U :=
  Iff.of_eq ((show Function.Periodic (fun x => x ∈ U) v from
    fun x => propext (hU x)).zsmul n x)

lemma Repeats.zsmul (h : Repeats z v U f) (hz : z ≠ 0)
    (hU : ∀ x, x + v ∈ U ↔ x ∈ U) (n : ℤ) :
    Repeats (z ^ n) (n • v) U f := by
  intro x hx
  have e (k : ℤ) := h (x + k • v) ((zsmul_shift hU k x).mpr hx)
  induction n using Int.induction_on with
  | zero => simp [turns_one]
  | succ k ih =>
    rw [add_smul, one_smul, ← add_assoc, zpow_add₀ hz, zpow_one]
    exact ih.trans (e k)
  | pred k ih =>
    rw [zpow_sub₀ hz, zpow_one, div_eq_mul_inv]
    refine ih.trans ?_
    have g := (e (-k - 1)).symm hz
    rw [sub_smul, one_smul, add_assoc, sub_add_cancel] at g
    rwa [sub_smul, one_smul]

end

section
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {z : ℂ} {v : X} {U : Set X} {f : Duo (X → E)}

omit [NormedSpace ℝ X] in
lemma Repeats.clm (h : Repeats z v U f) (L : E →L[ℝ] F) :
    Repeats z v U (fun j x => L (f j x)) :=
  h.map L.toLinearMap

lemma Repeats.fderiv (h : Repeats z v U f) (hu : IsOpen U)
    (hf : ∀ j, ∀ x ∈ U, DifferentiableAt ℝ (f j) x) :
    Repeats z v U (fun j => fderiv ℝ (f j)) := by
  intro x hx
  simp_rw [← fderiv_comp_add_right]
  exact turns_fderiv ((hu.eventually_mem hx).mono h) (fun j => hf j x hx)

lemma Repeats.iteratedFDeriv (h : Repeats z v U f) (hu : IsOpen U) {n : ℕ}
    (hf : ∀ j, ∀ x ∈ U, ContDiffAt ℝ n (f j) x) :
    Repeats z v U (fun j => iteratedFDeriv ℝ n (f j)) := by
  intro x hx
  simp_rw [← iteratedFDeriv_comp_add_right]
  exact turns_iteratedFDeriv ((hu.eventually_mem hx).mono h) (fun j => hf j x hx)

omit [NormedSpace ℝ X] in
lemma Repeats.apply_clm (hf : Repeats z v U f)
    {L : X → E →L[ℝ] F} (hL : ∀ x ∈ U, L (x + v) = L x) :
    Repeats z v U (fun j x => L x (f j x)) := by
  intro x hx
  simp_rw [hL x hx]
  exact (hf x hx).clm _

omit [NormedSpace ℝ X] in
lemma Repeats.clm_apply {L : Duo (X → E →L[ℝ] F)} (hL : Repeats z v U L)
    {f : X → E} (hf : ∀ x ∈ U, f (x + v) = f x) :
    Repeats z v U (fun j x => L j x (f x)) := by
  intro x hx
  simp_rw [hf x hx]
  exact (hL x hx).clm (ContinuousLinearMap.apply ℝ F (f x))

lemma fderiv_periodicOn (hu : IsOpen U) {g : X → E} (h : ∀ x ∈ U, g (x + v) = g x) :
    ∀ x ∈ U, fderiv ℝ g (x + v) = fderiv ℝ g x := by
  intro x hx
  rw [← fderiv_comp_add_right]
  exact (show (fun x => g (x + v)) =ᶠ[𝓝 x] g from (hu.eventually_mem hx).mono h).fderiv_eq

open MeasureTheory

lemma Turns.integral [MeasurableSpace Y] {μ : Measure Y} {f g : Duo (Y → E)}
    (h : ∀ᵐ y ∂μ, Turns z (fun j => f j y) (fun j => g j y))
    (hf : ∀ j, Integrable (f j) μ) :
    Turns z (fun j => ∫ y, f j y ∂μ) (fun j => ∫ y, g j y ∂μ) := by
  intro j
  rw [zMix_def, ← integral_smul, ← integral_smul, ← integral_sub]
  · exact integral_congr_ae (h.mono fun _ hy => hy j)
  · exact (hf false).smul _
  · exact (hf true).smul _

lemma Turns.intervalIntegral {f g : Duo (ℝ → E)} {μ : Measure ℝ} {a b : ℝ}
    (h : ∀ y ∈ uIoc a b, Turns z (fun j => f j y) (fun j => g j y))
    (hf : ∀ j, IntervalIntegrable (f j) μ a b) :
    Turns z (fun j => ∫ y in a..b, f j y ∂μ) (fun j => ∫ y in a..b, g j y ∂μ) := by
  intro j
  rw [zMix_def, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr_ae (.of_forall fun y hy => h y hy j)
  · exact (hf false).smul _
  · exact (hf true).smul _

end

section
variable [AddCommGroup E] [Module ℝ E]
variable {z : ℂ}

/-- Continue a pair of initial data to a twisted run list. -/
def Duo.loop (z : ℂ) (x : Duo E) : Duo (ℤ → E) :=
  fun j k => zMix (z ^ k) j x

lemma Duo.loop_zero (z : ℂ) (x : Duo E) (j : Bool) :
    Duo.loop z x j 0 = x j := by
  simp [Duo.loop, zMix]

lemma Duo.loop_turns (z : ℂ) (x : Duo E) (k : ℤ) :
    Turns (z ^ k) x (fun j => Duo.loop z x j k) :=
  fun _ => rfl

lemma Duo.loop_repeats (hz : z ≠ 0) (x : Duo E) :
    Repeats z 1 univ (Duo.loop z x) := by
  intro k _
  have g := ((loop_turns z x k).symm (zpow_ne_zero _ hz)).trans (loop_turns z x (k+1))
  simpa [zpow_add₀ hz, inv_mul_cancel_left₀ (zpow_ne_zero _ hz)] using g

lemma Repeats.loop {f : Duo (ℤ → E)} (h : Repeats z 1 univ f) (hz : z ≠ 0) :
    Duo.loop z (fun j => f j 0) = f := by
  funext j k
  simpa [Duo.loop] using (h.zsmul hz (by simp) k 0 trivial j).symm

end
/-! ## Uniform estimates respecting absolute weights -/

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {β : Budget} {a : Hy ℝ} {z : Hy ℂ}

lemma turns_bound {x y : Hy (Duo E)} (h : Ev (Turns z x y))
    (hx : ∀ j : Bool, ‖x j‖ ≲[β] a) (j : Bool) :
    ‖y j‖ ≲[β] ‖z‖ * a :=
  Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (h.mono fun h => h.norm_le j))
    (.mul .rfl ((hx _).add (hx _)))

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma jet_zMix {f : Hy (Duo (X → E))} {x : Hy X}
    (hf : ∀ j : Bool, AllJetAt β a (f j) x) (j : Bool) :
    AllJetAt β (‖z‖ * a) (zMix z j f) x := by
  let k := Duo.key j
  have hb : ‖k * z‖ ≲[β] ‖z‖ := by
    simp only [norm_mul]
    exact (Budget.Bound.const ‖k‖).mul_left .rfl
  exact ((hf _).const_smul (Budget.Bound.trans
      (.of_abs_le (.of_forall ((Complex.abs_re_le_norm _).trans (le_abs_self _)))) hb)).sub
    ((hf _).const_smul (Budget.Bound.trans
      (.of_abs_le (.of_forall ((Complex.abs_im_le_norm _).trans (le_abs_self _)))) hb))

lemma turns_jet {f g : Hy (Duo (X → E))} {x : Hy X}
    (h : Ev (∀ᶠ y in 𝓝 x, Turns z (fun j => f j y) (fun j => g j y)))
    (hf : ∀ j : Bool, AllJetAt β a (f j) x) (j : Bool) :
    AllJetAt β (‖z‖ * a) (g j) x :=
  (jet_zMix hf j).congr (h.mono fun h => h.mono fun _ hy => hy j)

lemma repeats_jet {v : Hy X} {U : Hy (Set X)} {f : Hy (Duo (X → E))} {x : Hy X}
    (h : Ev (Repeats z v U f)) (hx : Ev (U ∈ 𝓝 x))
    (hf : ∀ j : Bool, AllJetAt β a (f j) x) (j : Bool) :
    AllJetAt β (‖z‖ * a) (f j) (x + v) := by
  have hb : AllJetAt β (‖z‖ * a) (fun y => f j (y + v)) x :=
    turns_jet (g := fun j y => f j (y + v)) ((h.and hx).mono fun h =>
      Filter.eventually_of_mem h.2 (fun _ hy => h.1 _ hy)) hf j
  have e := (hb.congr_point (y := -v + (x + v)) (.of_forall (by intro; abel))).comp_add_left (-v)
  have g (u y : X) : -u + y + u = y := by abel
  simpa only [g] using e

end

section
open SmoothBranching.Extensions
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : ℂ} {n : ℕ} {v : V n} {U : Set (V n)} {f : Duo (V n → E)}

lemma Repeats.pd (h : Repeats z v U f) (hu : IsOpen U)
    (hf : ∀ j, ∀ x ∈ U, DifferentiableAt ℝ (f j) x) (i : Fin n) :
    Repeats z v U (fun j => SmoothBranching.pd i (f j)) :=
  (h.fderiv hu hf).clm (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

lemma Repeats.grad (h : Repeats z v U f) (hu : IsOpen U)
    (hf : ∀ j, ∀ x ∈ U, DifferentiableAt ℝ (f j) x) :
    Repeats z v U (fun j => SmoothBranching.grad (f j)) :=
  .pi (h.pd hu hf)

variable {v : V 4} {U : Set (V 4)} {f : Duo (V 4 → E)}

lemma Repeats.j1 (h : Repeats z v U f) (hu : IsOpen U)
    (hf : ∀ j, ∀ x ∈ U, DifferentiableAt ℝ (f j) x) :
    Repeats z v U (fun j => WJ.j1 (f j)) :=
  h.prodMk (h.grad hu hf)

lemma Repeats.j2 (h : Repeats z v U f) (hu : IsOpen U)
    (hf : ∀ j, ∀ x ∈ U, ContDiffAt ℝ 2 (f j) x) :
    Repeats z v U (fun j => WJ.j2 (f j)) := by
  have hg j x hx := (hf j x hx).differentiableAt (by decide)
  change Repeats z v U (fun j x => (WJ.j1 (f j) x, WJ.hess (f j) x))
  refine (h.j1 hu hg).prodMk (.pi (fun i => .pi (fun k => ?_)))
  exact (h.pd hu hg k).pd hu
    (fun j x hx => ((hf j x hx).pd k (m := 1) le_rfl).differentiableAt one_ne_zero) i

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
