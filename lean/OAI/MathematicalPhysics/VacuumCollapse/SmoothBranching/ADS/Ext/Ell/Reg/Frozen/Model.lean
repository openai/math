module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Fatou
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Maximum

/-!
# Liouville theorem with mixed boundary conditions

For constant-coefficient systems in the full space or a half-space,
satisfying our algebraic tests. We prove: any solution whose Hessian
is globally α-Hölder is quadratic. Key steps:

* Any bounded solution (also with bounded Hessian) is constant.
  Recover the boundary condition throughout the half-space by the
  maximum principle, using finite differences to approximate the gradient.
  Then the algebraic test gives the vanishing of the normal second derivative
  in an appropriate quotient, reducing to a full-space problem.
* Returning to quadratic growth (plus α), triple tangential differences
  are bounded, hence constant. This forces the Hessian to be constant.

We need no boundary pseudo-differential calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Frozen

set_option autoImplicit false

noncomputable section

open Filter Set Metric
open scoped Topology FastInstances FastInstances.Normed

/-! ## Derivatives and domains -/

@[expose] public section
open SmoothBranching.Extensions

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u v : V n → E} {x y : V n} {ν i : Fin n} {s : Option (Fin n)}

abbrev e (i : Fin n) : V n := Pi.single i 1

theorem line (x w : V n) (t : ℝ) :
    HasDerivAt (fun z : ℝ => x + z • w) w t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x

theorem line_pd (h : DifferentiableAt ℝ u x) (i) :
    HasDerivAt (fun t : ℝ => u (x + t • e i)) (pd i u x) 0 := by
  have h' : HasFDerivAt u (fderiv ℝ u x) (x + (0:ℝ) • e i) := by
    rw [zero_smul, add_zero]; exact h.hasFDerivAt
  exact h'.comp_hasDerivAt 0 (line x (e i) 0)

theorem pd_limit (h : DifferentiableAt ℝ u x) (i) :
    Tendsto (fun t : ℝ => t⁻¹ • (u (x + t • e i) - u x)) (𝓝[>] 0) (𝓝 (pd i u x)) := by
  simpa only [zero_add, zero_smul, add_zero] using (line_pd h i).tendsto_slope_zero.mono_left
    (nhdsGT_le_nhdsNE 0)

theorem diff (h : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ u x :=
  h.differentiableAt (by simp)

theorem diff_pd (h : ContDiffAt ℝ 2 u x) (i) : DifferentiableAt ℝ (pd i u) x :=
  (h.pd (m:=1) i le_rfl).differentiableAt (by simp)

theorem diff_grad (h : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (grad u) x :=
  differentiableAt_pi.mpr (diff_pd h)

theorem pd_grad (h : ContDiffAt ℝ 2 u x) (i) : pd i (grad u) x = hess u x i :=
  pd_pi (diff_pd h)

theorem hess_symm (h : ContDiffAt ℝ 2 u x) (i j) :
    hess u x i j = hess u x j i := pd_comm h i j

/-! ## Linearity and zoom -/

theorem grad_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    grad (u - v) x = grad u x - grad v x :=
  funext fun _ => pd_sub (diff hu) (diff hv)

theorem hess_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hess (u - v) x = hess u x - hess v x :=
  funext fun i => funext fun j => pds_sub (l:=[i,j]) hu hv

theorem state_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    state (u - v) x = state u x - state v x :=
  Prod.ext rfl (Prod.ext (grad_sub hu hv) (hess_sub hu hv))

variable (u x)

theorem grad_smul (t : ℝ) :
    grad (t • u) x = t • grad u x :=
  funext fun _ => pd_const_smul _

theorem hess_smul (t : ℝ) :
    hess (t • u) x = t • hess u x :=
  funext fun i => funext fun j => pds_const_smul (l:=[i,j]) _

theorem state_smul (t : ℝ) :
    state (t • u) x = t • state u x :=
  Prod.ext rfl (Prod.ext (grad_smul ..) (hess_smul ..))

theorem grad_zoom (z : V n) (r : ℝ) :
    grad (u ∘ zoom z r) x = r • grad u (zoom z r x) :=
  funext fun _ => pd_zoom ..

theorem hess_zoom (z : V n) (r : ℝ) :
    hess (u ∘ zoom z r) x = r^2 • hess u (zoom z r x) :=
  funext fun i => funext fun j => pds_zoom _ _ _ [i,j] _

variable {u x}

theorem mvt {t : Set (V n)} {C : ℝ} (ht : Convex ℝ t)
    (h : ∀ x ∈ t, DifferentiableAt ℝ u x) (hb : ∀ x ∈ t, ∀ i, ‖pd i u x‖ ≤ C)
    (hx : x ∈ t) (hy : y ∈ t) :
    ‖u x - u y‖ ≤ n * C * dist x y := by
  rw [dist_eq_norm]
  exact ht.norm_image_sub_le_of_norm_fderiv_le h (fun z hz => norm_clm_le _ (hb z hz)) hy hx

theorem mvt_zero {t : Set (V n)} (ht : Convex ℝ t)
    (h : ∀ x ∈ t, DifferentiableAt ℝ u x) (hb : ∀ x ∈ t, ∀ i, pd i u x = 0)
    (hx : x ∈ t) (hy : y ∈ t) : u x = u y := by
  simpa [sub_eq_zero] using mvt (C:=0) ht h (fun _ hz i => by rw [hb _ hz i, norm_zero]) hx hy

/-! ## Domains -/

theorem dom_convex (s : Option (Fin n)) : Convex ℝ (domain s) := by
  cases s with
  | none => exact convex_univ
  | some ν => exact convex_half _

theorem dom_uniq (s : Option (Fin n)) : UniqueDiffOn ℝ (domain s) := by
  cases s with
  | none => exact uniqueDiffOn_univ
  | some ν => exact uniqueDiffOn_half _

theorem dom_closed (s : Option (Fin n)) : IsClosed (domain s) := by
  cases s with
  | none => exact isClosed_univ
  | some ν => exact isClosed_le continuous_const (continuous_apply ν)

theorem dom_zero (s : Option (Fin n)) : (0 : V n) ∈ domain s := by
  cases s with
  | none => exact trivial
  | some ν => exact le_refl (0:ℝ)

theorem dom_line (hx : x ∈ domain s) {t : ℝ} (ht : 0 ≤ t) (i) :
    x + t • e i ∈ domain s := by
  cases s with
  | none => exact trivial
  | some ν => exact add_nonneg hx (mul_nonneg ht (by simp [e, Pi.single_apply]; split <;> norm_num))

theorem edge_subset (s : Option (Fin n)) : edge s ⊆ domain s := by
  cases s with
  | none => exact empty_subset _
  | some ν => exact fun _ hx => le_of_eq (Eq.symm hx)

theorem patch_convex (s : Option (Fin n)) (R) : Convex ℝ (patch s R) :=
  (convex_ball ..).inter (dom_convex s)

theorem patch_mono {R R' : ℝ} (h : R ≤ R') : patch s R ⊆ patch s R' :=
  inter_subset_inter_left _ (ball_subset_ball h)

/-- A direction parallel to the boundary (or all directions for full space). -/
def Tan (s : Option (Fin n)) (z : V n) : Prop := ∀ ν, s = some ν → z ν = 0

theorem Tan.zero (s : Option (Fin n)) : Tan s 0 := fun _ _ => rfl

theorem Tan.mem (h : Tan s x) : x ∈ domain s := by
  cases s with
  | none => exact trivial
  | some ν => exact (h _ rfl).ge

theorem Tan.add_dom (h : Tan s y) (hx : x ∈ domain s) : x + y ∈ domain s := by
  cases s with
  | none => exact trivial
  | some ν => exact add_nonneg hx (h _ rfl).ge

theorem Tan.add_edge (h : Tan s y) (hx : x ∈ edge s) : x + y ∈ edge s := by
  cases s with
  | none => exact hx.elim
  | some ν =>
    change x ν + y ν = 0
    rw [h _ rfl, add_zero]
    exact hx

theorem tan_single (hi : some i ≠ s) (t : ℝ) : Tan s (t • e i) := by
  intro ν h
  have hne : ν ≠ i := by rintro rfl; exact hi h.symm
  simp [e, hne]

theorem Tan.dom_zoom (h : Tan s x) {r : ℝ} (hr : 0 < r) (y : V n) :
    zoom x r y ∈ domain s ↔ y ∈ domain s := by
  cases s with
  | none => exact Iff.rfl
  | some ν =>
    change 0 ≤ x ν + r * y ν ↔ 0 ≤ y ν
    rw [h _ rfl, zero_add, mul_nonneg_iff_of_pos_left hr]

theorem Tan.edge_zoom (h : Tan s x) {r : ℝ} (hr : 0 < r) (y : V n) :
    zoom x r y ∈ edge s ↔ y ∈ edge s := by
  cases s with
  | none => exact Iff.rfl
  | some ν =>
    change x ν + r * y ν = 0 ↔ y ν = 0
    rw [h _ rfl, zero_add, mul_eq_zero, or_iff_right hr.ne']

/-! ## Extension -/

def extend : Option (Fin n) → (V n → E) → V n → E
  | none => id
  | some ν => halfExt ν

theorem extend_eq (s : Option (Fin n)) (u : V n → E) : EqOn (extend s u) u (domain s) := by
  cases s with
  | none => exact fun _ _ => rfl
  | some ν => exact halfExt_eq _ _

theorem cd_extend [Seeley.Theory] (hx : x ∈ domain s)
    (h : ContDiffWithinAt ℝ k u (domain s) x) :
    ContDiffAt ℝ k (extend s u) x := by
  cases s with
  | none => exact h.contDiffAt univ_mem
  | some ν => exact contDiffAt_halfExt (WithTop.coe_le_coe.mpr le_top) hx h

open Ultra

theorem fatou [Seeley.Theory] [FiniteDimensional ℝ E]
    {α C : ℝ} {t : Set (V n)} {v : Hy (V n → E)}
    (hα : 0 < α) (ht : Convex ℝ t) (ht' : IsOpen t)
    (h : Ev (HB α k (t ∩ domain s) v C)) :
    HB α k (t ∩ domain s) (extend s (shadow v)) C ∧
      JetShadow k (t ∩ domain s) v (extend s (shadow v)) := by
  cases s with
  | none =>
    simp only [domain, inter_univ] at h ⊢
    exact fatou_open hα ht ht' h
  | some ν => exact fatou_half hα ht ht' h

end

/-! ## Bounded solutions -/

variable {n : ℕ} {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s : Option (Fin n)} {g : Mat n n} {ν : Fin n}
  {A : BulkSym n E G} {B : BoundarySym n E F}
  {u v : V n → E} {x y z : V n}

def Bdd (s : Option (Fin n)) (u : V n → E) : Prop :=
  ∃ M : ℝ, ∀ x ∈ domain s, ‖u x‖ ≤ M

def ConstOn (s : Option (Fin n)) (u : V n → E) : Prop :=
  ∀ x ∈ domain s, ∀ y ∈ domain s, u x = u y

theorem Bdd.map (L : E →L[ℝ] F) (hb : Bdd s u) : Bdd s (L ∘ u) :=
  let ⟨_, h⟩ := hb
  ⟨_, fun x hx => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _))⟩

theorem ConstOn.pd_zero (h : ConstOn s u) (hx : x ∈ domain s)
    (hd : DifferentiableAt ℝ u x) (i) : pd i u x = 0 := by
  refine tendsto_nhds_unique (pd_limit hd i)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [h _ (dom_line hx (le_of_lt ht) i) _ hx, sub_self, smul_zero]

theorem ConstOn.hess_zero (h : ConstOn s u)
    (hd : ∀ x ∈ domain s, ContDiffAt ℝ 2 u x)
    (hx : x ∈ domain s) : hess u x = 0 := by
  ext i j
  have hp : ConstOn s (pd j u) := fun _ hy _ hz =>
    (h.pd_zero hy (diff (hd _ hy)) j).trans (h.pd_zero hz (diff (hd _ hz)) j).symm
  exact hp.pd_zero hx (diff_pd (hd _ hx) j) i

/-! ## Harmonicity -/

structure Harm (s : Option (Fin n)) (g : Mat n n) (u : V n → E) : Prop where
  cd : ∀ x ∈ domain s, ContDiffAt ℝ 2 u x
  tr : ∀ x ∈ domain s, trLap g u x = 0

theorem Harm.map (L : E →L[ℝ] F) (h : Harm s g u) : Harm s g (L ∘ u) where
  cd x hx := L.contDiff.contDiffAt.comp _ (h.cd x hx)
  tr x hx := by rw [trLap_map g L (h.cd x hx), h.tr x hx, map_zero]

theorem Harm.sub (h : Harm s g u) (h' : Harm s g v) : Harm s g (u - v) where
  cd x hx := (h.cd x hx).sub (h'.cd x hx)
  tr x hx := by rw [trLap_sub g (h.cd x hx) (h'.cd x hx), h.tr x hx, h'.tr x hx, sub_self]

theorem zero_pi (v : Grad n E) (h : ∀ i, (ContinuousLinearMap.proj i : Grad n E →L[ℝ] E) v = 0) :
    v = 0 := funext h

theorem harm_pi {w : V n → Grad n E} (h : ∀ i, Harm s g (fun x => w x i)) :
    Harm s g w := by
  have hd : ∀ x ∈ domain s, ContDiffAt ℝ 2 w x :=
    fun x hx => contDiffAt_pi.mpr fun i => (h i).cd x hx
  refine ⟨hd, fun x hx => zero_pi _ fun i => ?_⟩
  rw [← trLap_map g (.proj i) (hd x hx)]
  exact (h i).tr x hx

theorem Harm.const_full (hg : SPD g) (h : Harm none g u) (hb : Bdd none u) :
    ConstOn none u :=
  let ⟨_, hb⟩ := hb
  fun x _ y _ => liouville hg (fun z => hb z trivial)
    (contDiff_iff_contDiffAt.mpr fun z => h.cd z trivial) (fun z => h.tr z trivial) x y

theorem Harm.max_half (hg : SPD g) (h : Harm (some ν) g u) (hb : Bdd (some ν) u)
    {C : ℝ} (he : ∀ x ∈ edge (some ν), ‖u x‖ ≤ C)
    (hx : x ∈ domain (some ν)) : ‖u x‖ ≤ C := by
  let l : V n →L[ℝ] ℝ := .proj ν
  have hl : l ≠ 0 := fun e => one_ne_zero (α := ℝ) (DFunLike.congr_fun e (fun _ => 1))
  obtain ⟨_, hb⟩ := hb
  exact maximum_half_harmonic (a:=0) hl hg .empty
    (fun y hy => (h.cd y hy).continuousAt.continuousWithinAt) hb he
    (fun y hy => diff (h.cd y hy.le))
    (fun y hy _ => ⟨h.cd y hy.le, h.tr y hy.le⟩) hx

/-! ## Translation and differences -/

def shift (z : V n) (u : V n → E) (x : V n) := u (x + z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem shift_zoom (z : V n) (u : V n → E) :
    shift z u = u ∘ zoom z 1 := by
  ext x
  rw [shift, Function.comp_apply, zoom, one_smul, add_comm]

theorem cd_shift (h : ContDiffAt ℝ 2 u (x + z)) :
    ContDiffAt ℝ 2 (shift z u) x :=
  h.comp _ (f:=fun y => y + z) (by fun_prop)

theorem grad_shift : grad (shift z u) x = grad u (x + z) := by
  rw [shift_zoom, grad_zoom, one_smul, zoom, one_smul, add_comm]

theorem hess_shift : hess (shift z u) x = hess u (x + z) := by
  rw [shift_zoom, hess_zoom, one_pow, one_smul, zoom, one_smul, add_comm]

theorem tr_shift : trLap g (shift z u) x = trLap g u (x + z) := by
  simp only [trLap, hess_shift]

def inc (z : V n) (u : V n → E) := shift z u - u

theorem grad_inc (h : ContDiffAt ℝ 2 u (x + z)) (h' : ContDiffAt ℝ 2 u x) :
    grad (inc z u) x = grad u (x + z) - grad u x := by
  rw [inc, grad_sub (cd_shift h) h', grad_shift]

theorem hess_inc (h : ContDiffAt ℝ 2 u (x + z)) (h' : ContDiffAt ℝ 2 u x) :
    hess (inc z u) x = hess u (x + z) - hess u x := by
  rw [inc, hess_sub (cd_shift h) h', hess_shift]

theorem harm_inc (h : Harm s g u) (hz : ∀ x ∈ domain s, x + z ∈ domain s) :
    Harm s g (inc z u) :=
  Harm.sub ⟨fun _ hx => cd_shift (h.cd _ (hz _ hx)),
    fun _ hx => tr_shift.trans (h.tr _ (hz _ hx))⟩ h

/-! ## If the normal second derivative vanishes -/

theorem ray_zero {f : ℝ → E} (h : ∀ t, 0 ≤ t → HasDerivAt f 0 t)
    {t} (ht : 0 ≤ t) : f t = f 0 := by
  simpa [sub_eq_zero] using (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun _ => 0) (C:=0) (fun s hs => (h s hs).hasDerivWithinAt)
    (fun _ _ => by simp) (le_refl (0:ℝ)) ht

theorem ray {f f' : ℝ → E} {M : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (h : ∀ t, 0 ≤ t → HasDerivAt f' 0 t)
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ M)
    {t} (ht : 0 ≤ t) : f t = f 0 := by
  have he (s) (hs : 0 ≤ s) : s • f' 0 = f s - f 0 := by
    have hq := ray_zero (f:=fun s => f s - s • f' 0) (fun r hr => by
      simpa only [one_smul, ray_zero h hr, sub_self] using!
        (hf r hr).sub ((hasDerivAt_id' r).smul_const (f' 0))) hs
    rw [zero_smul, sub_zero] at hq
    rw [← hq, sub_sub_cancel]
  have hz : f' 0 = 0 := by
    by_contra hn
    obtain ⟨s, hs⟩ := exists_gt (max 0 ((M + M) / ‖f' 0‖))
    rw [max_lt_iff, div_lt_iff₀ (norm_pos_iff.mpr hn)] at hs
    have hb' : ‖f s - f 0‖ ≤ M + M :=
      (norm_sub_le ..).trans (add_le_add (hb s hs.1.le) (hb 0 le_rfl))
    rw [← he s hs.1.le, norm_smul, Real.norm_of_nonneg hs.1.le] at hb'
    exact hs.2.not_ge hb'
  rw [← sub_eq_zero, ← he t ht, hz, smul_zero]

theorem Harm.const_of_normal (hg : SPD g) (h : Harm (some ν) g u) (hb : Bdd (some ν) u)
    (hz : ∀ x ∈ domain (some ν), hess u x ν ν = 0) :
    ConstOn (some ν) u := by
  obtain ⟨M, hb⟩ := hb
  let foot (x : V n) := x - x ν • e ν
  have hm (x : V n) : foot x ∈ domain (some ν) := by
    change 0 ≤ x ν - x ν * e ν ν
    simp [e]
  let w (x) := u (foot x)
  have he (x : V n) (t : ℝ) (ht : x + t • e ν ∈ domain (some ν)) :
      shift (t • e ν) u x = w x := by
    have hm' {s : ℝ} (hs : 0 ≤ s) := dom_line (hm x) hs ν
    have ht' : 0 ≤ x ν + t := by
      change 0 ≤ x ν + t * e ν ν at ht
      simpa only [e, Pi.single_eq_same, mul_one] using ht
    have hr := ray (f:=fun s => u (foot x + s • e ν))
      (f':=fun s => pd ν u (foot x + s • e ν))
      (fun s hs => (diff (h.cd _ (hm' hs))).hasFDerivAt.comp_hasDerivAt s (line ..))
      (fun s hs => by
        rw [← hz _ (hm' hs)]
        exact (diff_pd (h.cd _ (hm' hs)) ν).hasFDerivAt.comp_hasDerivAt s (line ..))
      (fun _ hs => hb _ (hm' hs)) ht'
    simpa only [foot, zero_smul, add_zero, add_smul, ← add_assoc, sub_add_cancel] using! hr
  have hloc (x : V n) : ContDiffAt ℝ 2 w x ∧ trLap g w x = 0 := by
    obtain ⟨t, ht⟩ := exists_gt (-x ν)
    have ha : ∀ᶠ y in 𝓝 x, y + t • e ν ∈ domain (some ν) := by
      filter_upwards [(continuous_apply ν).continuousAt (le_mem_nhds (show -t < x ν by linarith))]
        with y (hy : -t ≤ y ν)
      change 0 ≤ y ν + t * e ν ν
      rw [e, Pi.single_eq_same, mul_one]
      linarith
    have heu : w =ᶠ[𝓝 x] shift (t • e ν) u := ha.mono fun y hy => (he y t hy).symm
    refine ⟨(cd_shift (h.cd _ ha.self_of_nhds)).congr_of_eventuallyEq heu, ?_⟩
    rw [trLap_congr _ heu, tr_shift, h.tr _ ha.self_of_nhds]
  have hw (x) (hx : x ∈ domain (some ν)) : u x = w x := by
    simpa [shift] using he x 0 (by simpa)
  intro x hx y hy
  rw [hw x hx, hw y hy]
  exact liouville hg (fun z => hb _ (hm z))
    (contDiff_iff_contDiffAt.mpr fun z => (hloc z).1) (fun z => (hloc z).2) x y

/-! ## The boundary condition holds everywhere -/

def increments (t : ℝ) (u : V n → E) (x : V n) : Grad n E :=
  fun i => inc (t • e i) u x

theorem Harm.incr (h : Harm s g u) {t : ℝ} (ht : 0 ≤ t) :
    Harm s g (increments t u) :=
  harm_pi fun i => harm_inc h (fun _ hx => dom_line hx ht i)

omit [NormedSpace ℝ E] in
theorem Bdd.incr (h : Bdd s u) {t : ℝ} (ht : 0 ≤ t) :
    Bdd s (increments t u) := by
  obtain ⟨M, h⟩ := h
  refine ⟨M+M, fun x hx =>
    (pi_norm_le_iff_of_nonneg (add_nonneg ?_ ?_)).mpr fun i =>
      (norm_sub_le ..).trans (add_le_add (h _ (dom_line hx ht i)) (h x hx))⟩ <;>
    exact (norm_nonneg _).trans (h x hx)

omit [NormedSpace ℝ E] in
theorem norm_hess_entry (H : Hess n E) (i j) :
    ‖H i j‖ ≤ ‖H‖ :=
  (norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i)

theorem increments_error (h : Harm s g u) (hb : Bdd s (hess u)) :
    ∃ C : ℝ, ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ domain s,
      ‖increments t u x - t • grad u x‖ ≤ C * t * t := by
  obtain ⟨M, hb⟩ := hb
  have hM := (norm_nonneg _).trans (hb _ (dom_zero s))
  refine ⟨n * (n * M), fun t ht x hx => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  have hd y hy := diff (h.cd y hy)
  have he := taylor_estimate zero_le_one (C:=n * M) (by positivity) (dom_convex s) hd
    (fun y hy j => by
      rw [Real.rpow_one]
      exact mvt (dom_convex s) (fun z hz => diff_pd (h.cd z hz) j)
        (fun z hz k => (norm_hess_entry _ k j).trans (hb z hz)) hy hx)
    hx (dom_line hx ht i)
  rw [Real.rpow_one, dist_eq_norm, add_sub_cancel_left, map_smul, norm_smul,
    Real.norm_of_nonneg ht, e, Pi.norm_single, norm_one, mul_one] at he
  exact he

theorem Harm.boundary (hg : SPD g) (h : Harm (some ν) g u)
    (hb : Bdd (some ν) u) (hb₂ : Bdd (some ν) (hess u))
    (hbd : ∀ x ∈ edge (some ν), B (grad u x) = 0)
    (hx : x ∈ domain (some ν)) :
    B (grad u x) = 0 := by
  obtain ⟨C,hC⟩ := increments_error h hb₂
  rw [← norm_le_zero_iff]
  have ht : Tendsto (fun t : ℝ => (2 * ‖B‖ * C) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id'.mpr (nhdsWithin_le_nhds
      (a:= (0:ℝ)) (s:=Ioi 0))).const_mul (2 * ‖B‖ * C)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hb' y hy := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hC t ht.le y hy) (norm_nonneg _))
  simp only [map_sub, map_smul] at hb'
  have hi : ‖B (increments t u x)‖ ≤ ‖B‖ * (C * t * t) := by
    refine ((h.incr ht.le).map B).max_half hg ((hb.incr ht.le).map B)
      (fun y hy => ?_) hx
    simpa only [hbd y hy, smul_zero, sub_zero, Function.comp_apply] using
      hb' y (edge_subset _ hy)
  have htri := (norm_sub_le ..).trans (add_le_add hi (hb' x hx))
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le] at htri
  apply le_of_mul_le_mul_left _ ht
  exact htri.trans_eq (by ring)

/-! ## Solutions -/

public structure Test (s : Option (Fin n)) (g : Mat n n)
    (A : BulkSym n E G) (B : BoundarySym n E F) : Prop where
  spd : SPD g
  bulk : BulkTest g A
  side : ∀ ν, s = some ν → BoundaryTest ν A B

public structure Sol (s : Option (Fin n))
    (A : BulkSym n E G) (B : BoundarySym n E F) (u : V n → E) : Prop where
  cd : ∀ x ∈ domain s, ContDiffAt ℝ 2 u x
  bulk : ∀ x ∈ domain s, A (hess u x) = 0
  side : ∀ x ∈ edge s, B (grad u x) = 0

theorem Sol.harm (h : Sol s A B u) (ht : Test s g A B) : Harm s g u :=
  ⟨h.cd, fun x hx => ht.bulk _ (hess_symm (h.cd x hx)) (h.bulk x hx)⟩

theorem Sol.bounded [FiniteDimensional ℝ E] (h : Sol s A B u) (ht : Test s g A B)
    (hb : Bdd s u) (hb₂ : Bdd s (hess u)) :
    ConstOn s u := by
  have hu := h.harm ht
  cases s with
  | none => exact hu.const_full ht.spd hb
  | some ν =>
    have he x (hx : x ∈ domain (some ν)) := hu.boundary ht.spd hb hb₂ h.side hx
    have hc : ConstOn (some ν) (fun x => B (grad u x)) :=
      fun _ hx _ hy => (he _ hx).trans (he _ hy).symm
    have he' x (hx : x ∈ domain (some ν)) i : B (hess u x i) = 0 := by
      rw [← pd_grad (h.cd x hx), ← pd_clm_comp B (diff_grad (h.cd x hx))]
      exact hc.pd_zero hx (B.differentiableAt.comp _ (diff_grad (h.cd x hx))) i
    obtain ⟨S, hS⟩ := ht.side ν rfl
    have hmem x hx := hS _ (hess_symm (h.cd x hx)) (h.bulk x hx) (he' x hx)
    -- Project with kernel S and apply the normal criterion.
    obtain ⟨T, hT⟩ := S.exists_isCompl
    let L := (T.projection S hT.symm).toContinuousLinearMap
    have hm x (hx : x ∈ domain (some ν)) i j : hess (L ∘ u) x i j = 0 ↔ hess u x i j ∈ S := by
      rw [show hess (L ∘ u) x i j = L (hess u x i j) from
        pds_clm_comp (l:=[i,j]) L (h.cd x hx)]
      exact Submodule.projection_apply_eq_zero_iff hT.symm
    have hu' := hu.map L
    have hc' := hu'.const_of_normal ht.spd (hb.map L)
      (fun x hx => (hm x hx ν ν).mpr (hmem x hx).1)
    -- And again on u itself.
    refine hu.const_of_normal ht.spd hb fun x hx =>
      (hmem x hx).2 fun i j => (hm x hx i j).mp ?_
    rw [hc'.hess_zero hu'.cd hx]
    rfl

theorem Sol.step (h : Sol s A B u) (hz : Tan s z) : Sol s A B (inc z u) where
  cd x hx := (cd_shift (h.cd _ (hz.add_dom hx))).sub (h.cd x hx)
  bulk x hx := by
    have hx' := hz.add_dom hx
    rw [hess_inc (h.cd _ hx') (h.cd x hx), map_sub, h.bulk _ hx', h.bulk x hx, sub_self]
  side x hx := by
    have hx' := hz.add_edge hx
    rw [grad_inc (h.cd _ (edge_subset _ hx')) (h.cd _ (edge_subset _ hx)),
      map_sub, h.side _ hx', h.side _ hx, sub_self]

/-! ## Descent through differences -/

variable {α : ℝ}

def Ho (α : ℝ) (s : Option (Fin n)) (u : V n → E) : Prop :=
  ∃ C : ℝ, ∀ x ∈ domain s, ∀ y ∈ domain s,
    ‖hess u x - hess u y‖ ≤ C * dist x y ^ α

theorem Sol.step_ho (h : Sol s A B u) (hc : Ho α s u) (hz : Tan s z) :
    Ho α s (inc z u) := by
  obtain ⟨C, hc⟩ := hc
  refine ⟨C+C, fun x hx y hy => ?_⟩
  have hx' := hz.add_dom hx
  have hy' := hz.add_dom hy
  rw [hess_inc (h.cd _ hx') (h.cd _ hx), hess_inc (h.cd _ hy') (h.cd _ hy),
    sub_sub_sub_comm, add_mul]
  simpa only [dist_add_right] using (norm_sub_le ..).trans
    (add_le_add (hc _ hx' _ hy') (hc _ hx _ hy))

theorem Sol.step_bdd (h : Sol s A B u) (hc : Ho α s u) (hz : Tan s z) :
    Bdd s (hess (inc z u)) := by
  obtain ⟨C, hc⟩ := hc
  refine ⟨C * ‖z‖ ^ α, fun x hx => ?_⟩
  rw [hess_inc (h.cd _ (hz.add_dom hx)) (h.cd _ hx)]
  simpa only [dist_eq_norm, add_sub_cancel_left] using hc _ (hz.add_dom hx) _ hx

theorem Sol.step_grad (h : Sol s A B u) (hb : Bdd s (hess u)) (hz : Tan s z) :
    Bdd s (grad (inc z u)) := by
  obtain ⟨C, hb⟩ := hb
  refine ⟨n * C * ‖z‖, fun x hx => ?_⟩
  rw [grad_inc (h.cd _ (hz.add_dom hx)) (h.cd _ hx)]
  simpa only [dist_eq_norm, add_sub_cancel_left] using mvt (C:=C) (dom_convex s)
    (fun y hy => diff_grad (h.cd y hy)) (fun y hy i => by
      rw [pd_grad (h.cd y hy)]
      exact (norm_le_pi_norm _ _).trans (hb y hy)) (hz.add_dom hx) hx

theorem Sol.step_val (h : Sol s A B u) (hb : Bdd s (grad u)) (hz : Tan s z) :
    Bdd s (inc z u) := by
  obtain ⟨C, hb⟩ := hb
  refine ⟨n * C * ‖z‖, fun x hx => ?_⟩
  simpa only [dist_eq_norm, add_sub_cancel_left] using! mvt (dom_convex s)
    (fun y hy => diff (h.cd y hy))
    (fun y hy i => (norm_le_pi_norm (grad u y) i).trans (hb y hy))
    (hz.add_dom hx) hx

theorem Sol.step_zero (h : Sol s A B u) (hc : Ho α s u) (hα : α < 1)
    (hc' : ∀ z, Tan s z → ConstOn s (hess (inc z u)))
    (hx : x ∈ domain s) (hz : Tan s z) :
    hess (inc z u) x = 0 := by
  obtain ⟨C, hc⟩ := hc
  have hlt : (2:ℝ) ^ α / 2 < 1 := by
    rw [div_lt_one (by norm_num)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x:=2) (by norm_num) hα
  rw [← norm_le_zero_iff, ← mul_zero (C * ‖z‖ ^ α)]
  refine ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity) hlt).const_mul _) ?_
  intro k
  induction k generalizing z with
  | zero =>
    rw [pow_zero, mul_one, hess_inc (h.cd _ (hz.add_dom hx)) (h.cd x hx)]
    simpa only [dist_eq_norm, add_sub_cancel_left] using hc _ (hz.add_dom hx) _ hx
  | succ k ih =>
    have ht : Tan s ((2:ℝ) • z) := by
      intro ν hν
      rw [Pi.smul_apply, hz ν hν, smul_zero]
    have he : hess (inc ((2:ℝ) • z) u) x = (2:ℝ) • hess (inc z u) x := by
      have y := hz.add_dom hx
      rw [two_smul ℝ (hess _ _)]
      nth_rw 1 [← hc' z hz _ y _ hx]
      rw [hess_inc (h.cd _ (ht.add_dom hx)) (h.cd _ hx),
        hess_inc (h.cd _ (hz.add_dom y)) (h.cd _ y),
        hess_inc (h.cd _ y) (h.cd _ hx), sub_add_sub_cancel, two_smul, add_assoc]
    have hi := ih ht
    rw [he, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.mul_rpow (by norm_num) (by positivity)] at hi
    rw [pow_succ]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
    exact hi.trans_eq (by ring)

theorem Sol.descend (h : Sol s A B u) (ht : Test s g A B) (hc : Ho α s u) (hα : α < 1)
    (hc' : ∀ z, Tan s z → ConstOn s (hess (inc z u))) :
    ConstOn s (hess u) := by
  intro x hx y hy
  have he (z) (hz : Tan s z) :
      grad u (x+z) - grad u x = grad u (y+z) - grad u y := by
    rw [← grad_inc (h.cd _ (hz.add_dom hx)) (h.cd _ hx),
      ← grad_inc (h.cd _ (hz.add_dom hy)) (h.cd _ hy)]
    exact mvt_zero (dom_convex s) (fun _ hu => diff_grad ((h.step hz).cd _ hu))
      (fun _ hu i => by rw [pd_grad ((h.step hz).cd _ hu), h.step_zero hc hα hc' hu hz]; rfl)
      hx hy
  have hrow (i) (hi : some i ≠ s) : hess u x i = hess u y i := by
    rw [← pd_grad (h.cd x hx), ← pd_grad (h.cd y hy)]
    exact tendsto_nhds_unique_of_eventuallyEq
      (pd_limit (diff_grad (h.cd x hx)) i) (pd_limit (diff_grad (h.cd y hy)) i)
      (Eventually.of_forall fun t => congrArg _ (he _ (tan_single hi t)))
  let H := hess u x - hess u y
  have hs (i j) : H i j = H j i :=
    congrArg₂ (· - ·) (hess_symm (h.cd x hx) i j) (hess_symm (h.cd y hy) i j)
  have ha : A H = 0 := by unfold H; rw [map_sub, h.bulk x hx, h.bulk y hy, sub_self]
  have hz (i j) (hj : some j ≠ s) : H i j = 0 := by
    rw [hs]
    exact sub_eq_zero.mpr (congrFun (hrow j hj) i)
  suffices H = 0 from sub_eq_zero.mp this
  ext i j
  by_cases hj : some j = s
  · by_cases hi : some i = s
    · obtain rfl : i = j := Option.some.inj (hi.trans hj.symm)
      exact ht.bulk.normal_zero ht.spd hs ha
        (fun a b hb => hz a b (fun e => hb (Option.some.inj (e.trans hi.symm))))
    rw [hs]; exact hz j i hi
  exact hz i j hj

public theorem Sol.hess_constant [FiniteDimensional ℝ E]
    (h : Sol s A B u) (ht : Test s g A B) (hα : α < 1)
    (hc : ∀ x ∈ domain s, ∀ y ∈ domain s, ‖hess u x - hess u y‖ ≤ dist x y ^ α) :
    ∀ x ∈ domain s, ∀ y ∈ domain s, hess u x = hess u y := by
  have hc' : Ho α s u := ⟨1, by simpa only [one_mul]⟩
  refine h.descend ht hc' hα fun z hz => ?_
  have h₁ := h.step hz
  have hc₁ := h.step_ho hc' hz
  refine h₁.descend ht hc₁ hα fun w hw => ?_
  have h₂ := h₁.step hw
  have hc₂ := h₁.step_ho hc₁ hw
  refine h₂.descend ht hc₂ hα fun v hv => ?_
  have h₃ := h₂.step hv
  have hb := h₂.step_val (h₁.step_grad (h.step_bdd hc' hz) hw) hv
  have hh := h₃.bounded ht hb (h₂.step_bdd hc₂ hv)
  intro x hx y hy
  rw [hh.hess_zero h₃.cd hx, hh.hess_zero h₃.cd hy]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Frozen
