module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.FillVelocity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

/-!
# Periodic patches and their equations

Auxiliary lemmas about cutting and pasting with fixed time periodicity.
Calculus of the local wave residual and its linearization.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
open SmoothBranching.Ultra.Extensions

/-! ## Smooth periodic shutter -/

private theorem phase {P : ℝ} (hP : 0 < P) :
    ∃ w : ℝ → ℂ, ContDiff ℝ ∞ w ∧ Function.Periodic w P ∧
      ∀ t t', w t' = w t → ∃ n : ℤ, t' = t + n • P := by
  let k := 2 * (Real.pi : ℂ) * Complex.I
  have k0 : k ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  refine ⟨fun t => Complex.exp (↑(t / P) * k), ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun t => Complex.exp (Complex.ofRealCLM (t / P) * k))
    fun_prop
  · intro t
    dsimp
    rw [add_div, div_self hP.ne', Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]
    exact Complex.exp_periodic _
  · intro t t' e
    obtain ⟨n, h⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    change _ = _ + _ * k at h
    rw [← add_mul] at h
    have h' : t' / P = t / P + n := by exact_mod_cast mul_right_cancel₀ k0 h
    exact ⟨n, by rw [(div_eq_iff hP.ne').mp h', add_mul, div_mul_cancel₀ _ hP.ne', zsmul_eq_mul]⟩

lemma tx_shift (x : V 4) (P : ℝ) (i : ℤ) :
    tx (x 0 + i • P) (sp x) = x + i • tx P 0 := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [sp_apply]

lemma periodic_zero_set {P : ℝ} (hP : 0 < P) {s : Set (V 4)} (hs : IsClosed s)
    (hp : Function.Periodic (fun x => x ∈ s) (tx P 0)) :
    ∃ f : V 4 → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f (tx P 0) ∧
      (∀ x, 0 ≤ f x) ∧ ∀ x, f x = 0 ↔ x ∈ s := by
  obtain ⟨w, wc, wp, hw⟩ := phase hP
  -- Closed projection of s onto cylinder
  let S := Prod.snd '' {z : Icc 0 P × (ℂ × V 3) |
    w z.1 = z.2.1 ∧ tx z.1 z.2.2 ∈ s}
  have hc : IsClosed S := by
    refine isClosedMap_snd_of_compactSpace _ ((isClosed_eq
      (wc.continuous.comp (continuous_subtype_val.comp continuous_fst))
      continuous_snd.fst).inter ?_)
    exact hs.preimage ((txCLE 3).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd))
  obtain ⟨f, sup, fc, pos⟩ := hc.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  refine ⟨fun x => f (w (x 0), sp x),
    fc.comp ((wc.comp (txCLE 3).symm.contDiff.fst).prodMk (txCLE 3).symm.contDiff.snd),
    ?_, fun x => (pos (mem_range_self _)).1, fun x => ?_⟩
  · intro x
    change f (w (x 0 + P), sp x + sp (tx P 0)) = _
    rw [wp, sp_tx, add_zero]
  · have : (w (x 0), sp x) ∈ S ↔ x ∈ s := by
      constructor
      · rintro ⟨⟨t, z⟩, hz, e⟩
        change z = _ at e
        subst z
        obtain ⟨i, hi⟩ := hw _ _ hz.1
        have : tx t.1 (sp x) ∈ s := hz.2
        rw [hi, tx_shift] at this
        exact (hp.zsmul i x).mp this
      · intro hx
        obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hP (x 0) 0).exists
        rw [zero_add] at hi
        refine ⟨(⟨_, Ico_subset_Icc_self hi⟩, _), ⟨wp.zsmul i _, ?_⟩, rfl⟩
        change tx (x 0 + i • P) (sp x) ∈ s
        rw [tx_shift]
        exact (hp.zsmul i x).mpr hx
    simpa [← Function.notMem_support, sup] using this

/-- Separate two closed periodic sets by a smooth periodic function. -/
theorem shutter {P : ℝ} (hP : 0 < P) {s t : Set (V 4)}
    (hs : IsClosed s) (ht : IsClosed t)
    (ps : Function.Periodic (fun x => x ∈ s) (tx P 0))
    (pt : Function.Periodic (fun x => x ∈ t) (tx P 0)) (d : Disjoint s t) :
    ∃ f : V 4 → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f (tx P 0) ∧
      EqOn f 0 s ∧ EqOn f 1 t := by
  obtain ⟨f, fc, fp, f0, hf⟩ := periodic_zero_set hP hs ps
  obtain ⟨g, gc, gp, g0, hg⟩ := periodic_zero_set hP ht pt
  have h x : f x + g x ≠ 0 := by
    intro e
    obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (f0 x) (g0 x)).mp e
    exact disjoint_left.mp d ((hf _).mp a) ((hg _).mp b)
  refine ⟨fun x => f x / (f x + g x), fc.div (fc.add gc) h,
    fp.div (fp.add gp), fun x hx => ?_, fun x hx => ?_⟩
  · simp [(hf x).mpr hx]
  · exact (div_eq_one_iff_eq (h x)).mpr (by rw [(hg x).mpr hx, add_zero])

/-! ## Spatial tiles -/

/-- Spatial period generator. -/
def shift (i : Λ 3) := tx 0 (grid i)

/-- Spatial periodicity. -/
def Tiled {E : Type} (f : V 4 → E) := ∀ i, Function.Periodic f (shift i)

theorem tiled_iff {E : Type} {f : V 4 → E} :
    Tiled f ↔ ∀ t, TPer (fun x => f (tx t x)) := by
  have eq (t : ℝ) (x : V 3) i : tx t x + shift i = tx t (x + grid i) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [shift]
  constructor
  · intro h t x i
    simpa only [eq] using h i (tx t x)
  · intro h i x
    rw [← tx_sp x, eq]
    exact h _ _ _

lemma grid_zero {i : Λ 3} (h : ‖grid i‖ < 1) : i = 0 := by
  funext k
  have h' : |i k| < 1 := by
    have : |(i k : ℝ)| < 1 := (pi_norm_lt_iff one_pos).mp h k
    exact_mod_cast this
  rw [abs_lt] at h'
  exact show i k = 0 by omega

/-- A choice of representative in the central spatial cube. -/
def tile (x : V 4) : V 4 :=
  tx (x 0) (fun i => sp x i - (round (sp x i) : ℝ))

lemma tiled_tile : Tiled tile := by
  rw [tiled_iff]
  intro t x i
  simp only [tile, tx_zero, sp_tx, Pi.add_apply, grid, round_add_intCast,
    Int.cast_add, add_sub_add_right_eq_sub]

lemma tile_time (x : V 4) (t : ℝ) : tile (x + tx t 0) = tile x + tx t 0 := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [tile, sp_apply]

lemma tile_shift (x : V 4) : ∃ i, tile x = x + shift i := by
  refine ⟨fun j => - round (sp x j), ?_⟩
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [tile, shift, grid, sub_eq_add_neg, sp_apply]

lemma norm_sp_tile (x : V 4) : ‖sp (tile x)‖ ≤ 1 / 2 := by
  rw [tile, sp_tx, pi_norm_le_iff_of_nonneg (by norm_num)]
  exact fun i => abs_sub_round _

private lemma tile_unique {x : V 4} (h : ‖sp (tile x)‖ + ‖sp x‖ < 1) : tile x = x := by
  obtain ⟨i,e⟩ := tile_shift x
  have e' : sp (tile x) = sp x + grid i := by
    rw [e]
    change sp x + sp (tx _ _) = _
    rw [sp_tx]
  have : i = 0 := grid_zero (by
    rw [← show sp (tile x) - sp x = grid i from by rw [e', add_sub_cancel_left]]
    exact (norm_sub_le ..).trans_lt h)
  subst i
  rw [e]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [shift, grid]

lemma tile_eq {x : V 4} (h : ‖sp x‖ < 1 / 2) : tile x = x :=
  tile_unique (by linarith [norm_sp_tile x])

/-- Even through the cell boundary we need no gluing lemma. -/
lemma comp_tile_eq {E : Type} [Zero E] {f : V 4 → E}
    (h : ∀ y, 1 / 3 ≤ ‖sp y‖ → f y = 0) {x : V 4}
    (hx : ‖sp x‖ < 2 / 3) : f (tile x) = f x := by
  by_cases he : tile x = x
  · rw [he]
  have : 1 ≤ ‖sp (tile x)‖ + ‖sp x‖ := not_lt.mp fun h => he (tile_unique h)
  rw [h _ (by linarith), h _ (by linarith [norm_sp_tile x])]

/-! ## Echoes -/

section

variable {X E : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : Hy X} {b : Budget} {k : ℕ} {A : Hy ℝ}

lemma jet_echo {f : Hy (X → E)} (d : Hy X) (h : JetAt b k A f (x + d))
    (he : Ev (f =ᶠ[𝓝 x] (fun y => f (y + d)))) : JetAt b k A f x := by
  apply (JetAt.comp_add_left d (h.congr_point (.of_forall (add_comm x d)))).congr
  exact he.mono fun he => he.trans (.of_forall fun y => congrArg f (add_comm y _))

/-- Reduce to the central spatial cube. -/
lemma tiled_jet {f : Hy (V 4 → E)} (z : Hy (V 4)) (per : Ev (Tiled f))
    (h : JetAt b k A f (tile z)) : JetAt b k A f z := by
  obtain ⟨i,e⟩ := ev_exists.mp (Ev.of_forall (tile_shift z))
  exact jet_echo (shift i) (h.congr_point e)
    (per.mono fun hp => .of_forall fun y => (hp i _).symm)

lemma tiled_joint {f : Hy (X × V 4 → E)} (p : Hy X) (z : Hy (V 4))
    (per : Ev (∀ᶠ q in 𝓝 p, Tiled (fun y => f (q,y))))
    (h : JetAt b k A f (p, tile z)) : JetAt b k A f (p, z) := by
  obtain ⟨i,e⟩ := ev_exists.mp (Ev.of_forall (tile_shift z))
  apply jet_echo (0, shift i)
  · exact h.congr_point (e.mono fun e => by simp [e])
  · refine per.mono fun hp => ?_
    filter_upwards [continuousAt_fst.eventually hp] with a ha
    change f a = f (a.1 + 0, a.2 + shift i)
    rw [add_zero]
    exact (ha i a.2).symm

end

variable {P : ℝ} {a : V 4} {x : Hy (V 4)}

/-- Reduction to a compact time interval (or halo) for echoing objects. -/
def Echo (P : ℝ) (x : Hy (V 4)) (a : V 4) :=
  ∃ i : Hy ℤ, Near (𝓝 a) (x + i • tx P 0)

theorem echo (hP : 0 < P) (h : ‖sp x‖ ≲ 1) : ∃ a, Echo P x a := by
  obtain ⟨i,hi⟩ : ∃ i : Hy ℤ, Ev (x 0 + i • P ∈ Icc 0 P) := by
    refine (ev_exists (P := fun i : ℤ => x 0 + i • P ∈ Icc 0 P)).mp (.of_forall ?_)
    intro
    obtain ⟨i,hi⟩ := (existsUnique_add_zsmul_mem_Ico hP (x 0) 0).exists
    rw [zero_add] at hi
    exact ⟨i, Ico_subset_Icc_self hi⟩
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_near hi
  obtain ⟨C,hC⟩ := bound_one_iff.mp h
  obtain ⟨y,hy⟩ := exists_near_of_norm_le (hC.mono fun h => (le_abs_self _).trans h)
  exact ⟨_, i, ((ht.prodMk hy).map_nhds (txCLE 3).continuous.continuousAt).congr
    (.of_forall (tx_shift ..))⟩

namespace Echo

theorem of_near (h : Near (𝓝 a) x) : Echo P x a :=
  ⟨0, h.congr (.of_forall (by simp))⟩

theorem add {v : Hy (V 4)} (h : Echo P x a) (hv : Near (𝓝 0) v) :
    Echo P (x + v) a := by
  obtain ⟨i,h⟩ := h
  exact ⟨i, (show Near (𝓝 a) (x + i • tx P 0 + v) by simpa using h.add hv).congr
    (.of_forall (add_right_comm ..))⟩

theorem map {E : Type} [TopologicalSpace E] {f : V 4 → E}
    (h : Echo P x a) (hp : Function.Periodic f (tx P 0))
    (hf : ContinuousAt f a) : Near (𝓝 (f a)) (f x) := by
  obtain ⟨i,h⟩ := h
  exact (h.map_nhds hf).congr (.of_forall (hp.zsmul i x))

theorem space (h : Echo P x a) : Near (𝓝 (sp a)) (sp x) :=
  h.map (by intro; simp only [show ∀ x : V 4, sp (x + tx P 0) = sp x + sp (tx P 0)
    from fun _ => rfl, sp_tx, add_zero]) (txCLE 3).symm.continuous.snd.continuousAt

theorem ev {f : V 4 → Prop} (h : Echo P x a)
    (hp : Function.Periodic f (tx P 0)) (hf : ∀ᶠ x in 𝓝 a, f x) : Ev (f x) := by
  obtain ⟨i,h⟩ := h
  exact (h.ev hf).mono fun hf => (hp.zsmul i x).mp hf

theorem closed {s : Set (V 4)} (h : Echo P x a)
    (hp : Function.Periodic (fun x => x ∈ s) (tx P 0)) (hs : IsClosed s)
    (hx : Ev (x ∈ s)) : a ∈ s := by
  obtain ⟨i,h⟩ := h
  exact h.closed hs (hx.mono fun hx => (hp.zsmul i x).mpr hx)

theorem jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {k : ℕ} {f : V 4 → E}
    (h : Echo P x a) (hp : Function.Periodic f (tx P 0))
    (hf : ContDiffAt ℝ k f a) : JetAt b k 1 f x := by
  obtain ⟨i,h⟩ := h
  exact jet_echo (i • tx P 0) (.of_near hf h)
    (.of_forall (.of_forall fun y => (hp.zsmul i y).symm))

end Echo

end

/-! ## High estimates -/

variable {X Y E : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform jets. -/
def High (k : ℕ) (A : Hy ℝ) (f : Hy (X → E)) :=
  ∀ x : Hy X, JetAt .base k A f x

variable {k : ℕ} {A B : Hy ℝ}

namespace High

variable {f g : Hy (X → E)}

theorem cd (hf : High k A f) : Ev (ContDiff ℝ k f) := by
  simpa only [contDiff_iff_contDiffAt] using
    (show Ev (∀ x, ContDiffAt ℝ k f x) from ev_forall.mpr fun x => (hf x).cd)

theorem of_le (hf : High k A f) {m : ℕ} (hm : m ≤ k) : High m A f :=
  fun x => (hf x).of_le (.of_forall hm)

theorem mono (hf : High k A f) (h : A ≲ B) : High k B f :=
  fun x => (hf x).mono (Budget.bound_base.mpr h)

theorem add (hf : High k A f) (hg : High k A g) : High k A (f + g) :=
  fun x => (hf x).add (hg x)

theorem sub (hf : High k A f) (hg : High k A g) : High k A (f - g) :=
  fun x => (hf x).sub (hg x)

theorem congr (hf : High k A f) (h : Ev (g = f)) : High k A g :=
  fun x => (hf x).congr (h.mono fun h => by rw [h])

theorem smul (hf : High k A f) (t : Hy ℝ) : High k (t * A) (t • f) :=
  fun x => (hf x).const_smul (.refl _)

end High

/-! ## Linear jets -/
open Branching.WJ SmoothBranching.WJ

lemma Osc.snd {b : Budget} {f : Hy (X → Y × E)} {x : Hy X}
    (h : Osc b k f x) : Osc b k (fun z => (f z).2) x :=
  JetAt.map (ContinuousLinearMap.snd ℝ Y E) h

lemma Osc.fst {b : Budget} {f : Hy (X → Y × E)} {x : Hy X}
    (h : Osc b k f x) : Osc b k (fun z => (f z).1) x :=
  JetAt.map (ContinuousLinearMap.fst ℝ Y E) h

lemma j2_zero_exists :
    ∃ L : (V 4 → E) →ₗ[ℝ] Jet2 E, ∀ u, ContDiffAt ℝ 2 u 0 → L u = j2 u 0 := by
  let s : Submodule ℝ (V 4 → E) :=
    { carrier := {u | ContDiffAt ℝ 2 u 0}
      zero_mem' := show ContDiffAt ℝ 2 (fun _ : V 4 => (0:E)) 0 from contDiffAt_const
      add_mem' := by simp only [mem_ofPred]; exact fun hu hv => hu.add hv
      smul_mem' := by simp only [mem_ofPred]; exact fun r _ hu => contDiffAt_const.smul hu }
  let f : s →ₗ[ℝ] Jet2 E :=
    { toFun := fun u => j2 (u : V 4 → E) 0
      map_add' := fun u v => j2_add u.2 v.2
      map_smul' := fun c _ => j2_const_smul c }
  obtain ⟨L,e⟩ := f.exists_extend
  exact ⟨L, fun u hu => DFunLike.congr_fun e ⟨u,hu⟩⟩

def j2L (x : V 4) : (V 4 → E) →ₗ[ℝ] Jet2 E :=
  j2_zero_exists.choose ∘ₗ (LinearMap.pi fun y => LinearMap.proj (y + x))

lemma j2L_shift (u : V 4 → E) (x d : V 4) :
    j2L (x + d) u = j2L x (fun y => u (y + d)) := by
  change j2_zero_exists.choose (fun y => u (y + (x + d))) =
    j2_zero_exists.choose (fun y => u ((y + x) + d))
  simp only [add_assoc]

lemma pd_shift (u : V 4 → E) (d : V 4) (i : Fin 4) :
    pd i (fun y => u (y + d)) = fun y => pd i u (y + d) := by
  funext
  rw [pd, fderiv_comp_add_right]
  rfl

lemma j2_shift (u : V 4 → E) (x d : V 4) :
    j2 u (x + d) = j2 (fun y => u (y + d)) x := by
  unfold j2 j1 grad hess
  simp only [pd_shift]

lemma j2L_eq {u : V 4 → E} {x : V 4} (h : ContDiffAt ℝ 2 u x) :
    j2L x u = j2 u x := by
  have h' : ContDiffAt ℝ 2 (fun y => u (y + x)) 0 :=
    ContDiffAt.comp (g := u) (f := fun y => y + x) _ (by simpa) (by fun_prop)
  simpa only [← j2_shift, zero_add] using! j2_zero_exists.choose_spec _ h'

lemma j2L_congr {u v : V 4 → E} {x : V 4} (h : u =ᶠ[𝓝 x] v) :
    j2L x u = j2L x v := by
  rw [← sub_eq_zero, ← map_sub]
  have e : (u - v) =ᶠ[𝓝 x] 0 := h.mono fun _ h => sub_eq_zero.mpr h
  have h' : ContDiffAt ℝ 2 (u - v) x :=
    contDiffAt_const.congr_of_eventuallyEq e
  rw [j2L_eq h', j2_congr e, j2_zero]

/-! ## A local equation -/

/-- We use a version of the wave operator with actuators off and coefficients
regularized. This is just a smooth function of the field second jet and the
local environment. For the analytic estimates these maps are standard. -/
structure Rule (Y E : Type) where
  env : V 4 → Y
  expr : Y × Jet2 E → E

namespace Rule

variable (R : Rule Y E)

def state (u : V 4 → E) (x : V 4) :=
  (R.env x, j2 u x)

def eval (u : V 4 → E) (x : V 4) :=
  R.expr (R.state u x)

/-- Linear map even on arbitrary fields. -/
def lin (u : V 4 → E) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  LinearMap.pi fun x =>
    (fderiv ℝ R.expr (R.state u x)).toLinearMap ∘ₗ LinearMap.prod 0 (j2L x)

section

variable {u v : V 4 → E} {x : V 4}

lemma lin_eq {v : V 4 → E} (hv : ContDiffAt ℝ 2 v x) :
    R.lin u v x = fderiv ℝ R.expr (R.state u x) (0, j2 v x) := by
  rw [← j2L_eq hv]
  rfl

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma eval_congr (h : u =ᶠ[𝓝 x] v) : R.eval u x = R.eval v x := by
  simp only [eval, state, j2_congr h]

lemma lin_congr {g h : V 4 → E} (hu : u =ᶠ[𝓝 x] v) (hg : g =ᶠ[𝓝 x] h) :
    R.lin u g x = R.lin v h x := by
  simp [lin, state, j2_congr hu, j2L_congr hg]

variable {d : V 4}

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma state_period (hp : Function.Periodic R.env d) (hu : Function.Periodic u d) :
    Function.Periodic (R.state u) d := by
  intro x
  simp only [state, hp x, j2_shift u x d, show (fun y => u (y + d)) = u from funext hu]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma eval_period (hp : Function.Periodic R.env d) (hu : Function.Periodic u d) :
    Function.Periodic (R.eval u) d :=
  fun _ => congrArg R.expr (R.state_period hp hu _)

lemma lin_shift (hp : Function.Periodic R.env d) (hu : Function.Periodic u d) :
    R.lin u v (x + d) = R.lin u (fun y => v (y + d)) x := by
  simp [lin, R.state_period hp hu x, j2L_shift v]

lemma lin_period (hp : Function.Periodic R.env d) (hu : Function.Periodic u d)
    (hv : Function.Periodic v d) :
    Function.Periodic (R.lin u v) d := fun x =>
  (R.lin_shift hp hu).trans (by rw [show (fun y => v (y + d)) = v from funext hv])

end

/-- Compatibility of a parameter velocity with the residual. -/
lemma velocity_eval {p : X} {x : V 4} {u : X → V 4 → E}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (p,x))
    (henv : DifferentiableAt ℝ R.env x)
    (hex : Differentiable ℝ R.expr)
    (v : X)
    (hvel : ContDiffAt ℝ 2 (velocity (Function.uncurry u) p v) x) :
    velocity (fun z : X × V 4 => R.eval (u z.1) z.2) p v x =
      R.lin (u p) (velocity (Function.uncurry u) p v) x := by
  have hs : Push (p,x) (v,0) Prod.snd 0 :=
    ⟨by fun_prop, by rw [fderiv_snd]; rfl⟩
  have h := hs.comp henv
  rw [map_zero] at h
  rw [R.lin_eq hvel]
  exact ((h.pair (push_pj hu v)).comp (hex _)).val

/-- A standard equation with periodic, high regularity environment. -/
structure Nice (P : ℝ) (k : ℕ) : Prop where
  time : Function.Periodic R.env (tx P 0)
  tiled : Tiled R.env
  high : High k 1 R.env
  smooth : ContDiff ℝ ∞ R.expr

variable {R} {P : ℝ}

namespace Nice

lemma of_le (h : R.Nice P k) {m : ℕ} (hm : m ≤ k) : R.Nice P m :=
  { h with high := h.high.of_le hm }

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E]
variable {x : Hy (V 4)} {u v w : Hy (V 4 → E)} {d : Spacing .base}

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E] in
private lemma lin_ev (R : Rule Y E) (u : Hy (V 4 → E))
    (hv : JetAt .base (k+2) A v x) :
    Ev ((R.lin u v) =ᶠ[𝓝 x] (fun y => fderiv ℝ R.expr (R.state u y) (0, j2 v y))) :=
  hv.cd.mono fun hc => (hc.eventually (by generalize k+2 = n; simp)).mono fun _ hc' =>
    R.lin_eq (hc'.of_le (by norm_cast; omega))

lemma fit (h : R.Nice P k)
    (hs : Fit d (k+2) u v w x) :
    Fit d k (R.eval u) (R.eval v) (R.lin u w) x := by
  have e := (Fit.same (h.high x)).pair hs.j2_fit
  have f := e.comp (segment_jet h.smooth e.finish.val e.start.val)
  exact f.congr (.of_forall .rfl) (.of_forall .rfl) (lin_ev R _ hs.vel)

lemma fit_joint (h : R.Nice P k)
    {p : Hy X} {f g r : Hy (X → V 4 → E)}
    (hs : Fit d (k+2) (Function.uncurry f) (Function.uncurry g) (Function.uncurry r) (p,x)) :
    Fit d k (fun z : X × V 4 => R.eval (f z.1) z.2)
      (fun z => R.eval (g z.1) z.2) (fun z => R.lin (f z.1) (r z.1) z.2) (p,x) := by
  have he : JetAt .base k 1 (fun z : X × V 4 => R.env z.2) (p,x) :=
    Osc.id.snd.into (h.high _)
  have e := (Fit.same he).pair hs.pj_fit
  refine (e.comp (segment_jet h.smooth e.finish.val e.start.val)).congr
    (.of_forall .rfl) (.of_forall .rfl) (hs.vel.cd.mono fun hc => ?_)
  exact (hc.eventually (by generalize k+2 = n; simp)).mono fun (q,y) h =>
    R.lin_eq ((h.of_le (by norm_cast; omega)).comp _ (contDiffAt_const.prodMk contDiffAt_id))

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E] in
lemma state_jet (h : R.Nice P k) (hu : JetAt .base (k+2) 1 u x) :
    JetAt .base k 1 (R.state u) x :=
  (h.high x).prodMk (jet_j2 hu)

lemma eval_jet (h : R.Nice P k) (hu : JetAt .base (k+2) 1 u x) :
    JetAt .base k 1 (R.eval u) x :=
  let hs := h.state_jet hu
  (Osc.of_jet hs).into (segment_jet h.smooth hs.val hs.val _ (.of_forall (left_mem_segment ..)))

lemma lin_jet (h : R.Nice P k) (hu : JetAt .base (k+2) 1 u x) (hv : JetAt .base (k+2) A v x) :
    JetAt .base k A (R.lin u v) x := by
  have hs := h.state_jet hu
  have de := (Osc.of_jet hs).into
    (segment_jet (k := k+1) h.smooth hs.val hs.val _ (.of_forall (left_mem_segment ..))).fderiv
  exact ((de.clm_apply (.prodMk .zero (jet_j2 hv)) (.const _)).mono
    (.mul_left (.refl _) (.refl _))).congr (lin_ev R _ hv)

lemma dlin_jet (h : R.Nice P k)
    (hu : JetAt .base (k+2) 1 u x) (hw : JetAt .base (k+2) 1 w x)
    (hΔ : JetAt .base (k+2) A (u - w) x)
    (hv : JetAt .base (k+2) B v x) :
    JetAt .base k (A * B) (R.lin u v - R.lin w v) x := by
  have u' := h.state_jet hu
  have w' := h.state_jet hw
  have s : JetAt .base k A (fun y => R.state u y - R.state w y) x := by
    simp only [state, Prod.mk_sub_mk, sub_self]
    refine .prodMk .zero ((jet_j2 hΔ).congr ?_)
    filter_upwards [hu.cd, hw.cd] with i u2 w2
    have e : (2 : ℕ∞ω) ≤ ↑(k+2) := by norm_cast; omega
    filter_upwards [(u2.of_le e).eventually (by decide), (w2.of_le e).eventually (by decide)]
      with y hu hw using (j2_sub hu hw).symm
  have de := (Osc.of_jet u').comp_sub (Osc.of_jet w') s (fun y hy =>
    (segment_jet (k := k+2) h.smooth u'.val w'.val y hy).fderiv)
  simp only [one_mul] at de
  apply (de.clm_apply (.prodMk .zero (jet_j2 hv)) (.const _)).congr
  simp only [sub_apply]
  filter_upwards [lin_ev R u hv, lin_ev R w hv] with i e f using e.sub f

end Nice
end Rule

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
