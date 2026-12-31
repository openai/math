module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scaled estimates and time compression
-/

/-!
# The instantaneous estimate for the scaled Hamiltonian

Taylor expansion along a single small parameter. We use the aligned
Hamiltonian cancellations (InstantAPI); this gives room for many
momentum derivatives as well. See `ZoomAPI.scaled_est` and Hb2.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Zoom

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
section

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Filter ι} {k : ℕ} {x : E}

/-! ## Taylor division -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {fi : ι → E × ℝ → F} {f : E × ℝ → F}

private lemma dslope_seg {fi : ι → E × ℝ → F}
    (hf : TendsCAt 1 L fi f (x, 0)) :
    ∀ᶠ y in L ×ˢ 𝓝 (x, (0 : ℝ)), dslope (fun t => fi y.1 (y.2.1, t)) 0 y.2.2 =
      segDeriv (fi y.1) (y.2.1, 0) y.2 (0, 1) := by
  let p (z : E × ℝ) := (z.fst, (0 : ℝ))
  have hp : ContinuousAt p (x, 0) := continuousAt_fst.prodMk_nhds continuousAt_const
  filter_upwards [(tendsto_fst.prodMk ((hp.prodMk_nhds continuousAt_id).comp tendsto_snd)).eventually
      hf.eventually_segDeriv, hf.eventually_contDiffAt le_rfl (by simp)]
    with ⟨i, y, t⟩ e c
  change segDeriv (fi i) (y, 0) (y, t) ((y, t) - (y, 0)) = _ at e
  change dslope (fun t' => fi i (y, t')) 0 t = segDeriv (fi i) (y, 0) (y, t) _
  by_cases ht : t = 0
  · subst t
    rw [dslope_same, segDeriv_self]
    exact ((c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ y).prodMk (hasDerivAt_id _))).deriv
  apply smul_right_injective _ ht
  dsimp only
  rw [← map_smul (segDeriv _ _ _), show t • ((0, 1) : E × ℝ) = (y, t) - (y, 0) by ext <;> simp, e]
  simpa only [sub_zero, p, id_eq, Function.comp_apply] using sub_smul_dslope (fun t => fi i (y, t)) 0 t

lemma tends_dslope (hf : TendsCAt (k + 1 : ℕ) L fi f (x, 0)) :
    TendsCAt k L (fun i y => dslope (fun t => fi i (y.1, t)) 0 y.2)
      (fun y => dslope (fun t => f (y.1, t)) 0 y.2) (x, 0) := by
  have h := hf.of_le (show 1 ≤ _ by simp)
  refine (((tendsCAt_fst.prodMk (contDiffAt_const (c := (0 : ℝ))).tendsCAt).segDeriv (Φ₀ := f)
    tendsCAt_id ?_ (show (k : ℕ∞ω) + 1 ≤ ↑(k+1 : ℕ) by simp) (by simp)).clm_apply
    ((contDiffAt_const (c := (0, 1))).tendsCAt)).congr
    ((dslope_seg h).mono fun _ e => e.symm) ?_
  · simpa only [segment_same, TendsCOn, mem_singleton_iff, forall_eq] using hf
  · exact ((tendsto_const_nhds (x := ())).prodMk tendsto_id).eventually
      ((dslope_seg h.contDiffAt.tendsCAt).mono fun _ e => e.symm)

def rem (n : ℕ) : (ℝ → F) → ℝ → F :=
  (fun g => dslope g 0)^[n]

lemma tends_rem (n : ℕ) (hf : TendsCAt (k + n : ℕ) L fi f (x, 0)) :
    TendsCAt k L (fun i y => rem n (fun t => fi i (y.1, t)) y.2)
      (fun y => rem n (fun t => f (y.1, t)) y.2) (x, 0) := by
  induction n generalizing fi f with
  | zero => exact hf
  | succ n ih => exact ih (tends_dslope hf)

lemma cd_rem (n : ℕ) (hf : ContDiffAt ℝ (k + n : ℕ) f (x, 0)) :
    ContDiffAt ℝ k (fun y => rem n (fun t => f (y.1, t)) y.2) (x, 0) :=
  (tends_rem n (L := 𝓝 ()) hf.tendsCAt).contDiffAt

lemma cd_dslope {g : ℝ → F} (h : ContDiffAt ℝ (k + 1 : ℕ) g 0) :
    ContDiffAt ℝ k (dslope g 0) 0 := by
  have h' : ContDiffAt ℝ (k + 1 : ℕ) (fun y : ℝ × ℝ => g y.2) (0, 0) :=
    h.comp ((0 : ℝ), 0) (f := Prod.snd) contDiffAt_snd
  exact (cd_rem 1 h').comp 0 (f := fun t => (0, t)) (contDiffAt_const.prodMk contDiffAt_id)

omit [CompleteSpace F] in
private lemma rem_eq_aux {g : ℝ → F} (hc : ContDiffAt ℝ k g 0)
    (h : Tendsto (fun t => (t ^ k)⁻¹ • g t) (𝓝[>] 0) (𝓝 0)) :
    g 0 = 0 := by
  refine tendsto_nhds_unique (hc.continuousAt.continuousWithinAt (s := Ioi 0)) ?_
  have a : Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  rw [← smul_zero (A := F) ((0 : ℝ)^k)]
  refine ((a.pow _).smul h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact smul_inv_smul₀ (pow_ne_zero k ht.ne') (g t)

lemma rem_eq {g : ℝ → F} (hc : ContDiffAt ℝ k g 0)
    (h : Tendsto (fun t => (t ^ k)⁻¹ • g t) (𝓝[>] 0) (𝓝 0)) (t : ℝ) :
    t ^ (k+1) • rem (k+1) g t = g t := by
  induction k generalizing g with
  | zero =>
    rw [zero_add, pow_one]
    change t • dslope g 0 t = _
    simpa [rem_eq_aux hc h] using sub_smul_dslope g 0 t
  | succ k ih =>
    have v := rem_eq_aux hc h
    rw [pow_succ', mul_smul]
    change t • t ^ (k+1) • rem (k+1) (dslope g 0) t = _
    rw [ih (cd_dslope hc)]
    · simpa [v] using sub_smul_dslope g 0 t
    · refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      rw [dslope_of_ne _ hu.ne', slope_def_module, v, sub_zero, sub_zero,
        pow_succ', mul_inv_rev, mul_smul]

lemma scaled_diff {g : E → F} (h : ContDiffAt ℝ 1 g x)
    {u v : ι → E} (hu : Tendsto u L (𝓝 x)) (hv : Tendsto v L (𝓝 x))
    {c : ι → ℝ} {d : E} (hd : Tendsto (fun i => c i • (v i - u i)) L (𝓝 d)) :
    Tendsto (fun i => c i • (g (v i) - g (u i))) L (𝓝 (fderiv ℝ g x d)) :=
  ((tendsCAt_const (n := 0) (x := x) hu).smul_sub_post (tendsCAt_const hv) (c := c)
    (tendsCAt_const hd) h.tendsCAt (by simp) (by simp)).tendsto.comp
      (tendsto_id.prodMk tendsto_const_nhds)

/-! ## Cancellations -/

def path (a : ℕ) (X : V 3) (h : ℝ) : V 3 :=
  tx (h^a * X 0) (h • sp X)

variable {a : ℕ}

lemma path_zero (ha : 2 ≤ a) (X : V 3) : path a X 0 = 0 := by
  simp [path, show a ≠ 0 by omega]

lemma cd_path {n : ℕ∞ω} : ContDiff ℝ n (fun y : V 3 × ℝ => path a y.1 y.2) :=
  ((contDiff_snd.pow _).mul (contDiff_pi.mp contDiff_fst _)).tx
    (contDiff_snd.smul contDiff_fst.sp)

lemma path_A {H : V 3 → ℝ} (ha : 2 ≤ a) (hc : ContDiffAt ℝ a H 0)
    (hp : Taylor.cut a (fun θ => H (tx 0 θ)) = 0)
    (v : ℝ) (hv : pd 0 H 0 = v) (X : V 3) (t : ℝ) :
    t^(a+1) • rem (a+1) (fun h => H (path a X h) - v * path a X h 0) t =
      H (path a X t) - v * path a X t 0 := by
  have cp : ContDiffAt ℝ a (path a X) 0 :=
    (cd_path.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have ch : ContDiffAt ℝ a (fun θ => H (tx 0 θ)) 0 := by
    apply ContDiffAt.comp _ _ (contDiffAt_const.tx contDiffAt_id)
    rwa [id_eq, tx_zero_zero]
  refine rem_eq ((ContDiffAt.comp _ (by rwa [path_zero ha]) cp).sub
    (contDiffAt_const.mul (contDiffAt_pi.mp cp _))) ?_ t
  have ej := hp ▸ EqJet.cut ch
  have ell : Tendsto (fun h => (h^a)⁻¹ * H (tx 0 (h • sp X))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, Pi.zero_apply, sub_zero, smul_eq_mul] using ej.tendsto_scale (sp X)
  have ty : Tendsto (path a X) (𝓝[>] 0) (𝓝 0) :=
    path_zero ha X ▸ cp.continuousAt.continuousWithinAt
  have ta : Tendsto (fun h : ℝ => tx 0 (h • sp X)) (𝓝[>] 0) (𝓝 0) := by
    have c : ContDiffAt ℝ a (fun h : ℝ => tx 0 (h • sp X)) 0 :=
      contDiffAt_const.tx (contDiffAt_id.smul contDiffAt_const)
    simpa [ContinuousWithinAt] using c.continuousAt.continuousWithinAt (s := Ioi 0)
  have d := scaled_diff (hc.of_le (by exact_mod_cast show 1 ≤ a by omega)) ta ty
    (c := fun h => (h^a)⁻¹) (d := X 0 • Pi.single 0 1) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [path, ← tx_sub, ← tx_smul, sub_zero, sub_self, smul_zero,
        inv_mul_cancel_left₀ (pow_ne_zero a hh.ne')]
      ext i; cases i using Fin.cases <;> simp)
  rw [map_smul, show fderiv ℝ H 0 (Pi.single 0 1) = v from hv, smul_eq_mul] at d
  have m := (d.add ell).sub (tendsto_const_nhds (x := X 0 * v))
  rw [add_zero, sub_self] at m
  refine m.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [smul_eq_mul, show path a X h 0 = h^a * X 0 from rfl]
  simp only [Function.comp_apply, smul_eq_mul]
  rarith [inv_mul_cancel₀ (pow_ne_zero a hh.ne') * (X 0 * v)]

omit [CompleteSpace F] in
lemma rem_two {g : ℝ → F} {v : F} (dg : HasDerivAt g v 0) (t : ℝ) :
    t^2 • rem 2 g t = g t - g 0 - t • v := by
  rw [sq, mul_smul]
  change t • t • dslope (dslope g 0) 0 t = _
  have e (f : ℝ → F) : t • dslope f 0 t = f t - f 0 := by
    simpa using sub_smul_dslope f 0 t
  rw [e, dslope_same, dg.deriv, smul_sub, e]

lemma path_B {B : V 3 → V 2} (ha : 2 ≤ a) (hc : DifferentiableAt ℝ B 0) (hz : B 0 = 0)
    {b : V 2} (hj : jacmat (fun θ => B (tx 0 θ)) 0 = Matrix.diagonal b)
    (X : V 3) (t : ℝ) :
    t^2 • rem 2 (fun h => B (path a X h)) t =
      B (path a X t) - b * sp (path a X t) := by
  have p : HasDerivAt (path a X) (tx 0 (sp X)) 0 := by
    refine HasDerivAt.tx ?_ ?_
    · simpa [show a-1 ≠ 0 by omega] using (hasDerivAt_pow a (0 : ℝ)).mul_const (X 0)
    · simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (sp X)
  let T := (txCLE 2).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (V 2))
  have dt : HasFDerivAt B (fderiv ℝ B 0) (T 0) := by rw [map_zero]; exact hc.hasFDerivAt
  have dθ := (dt.comp 0 T.hasFDerivAt).fderiv
  have e := jacmat_mulVec (fun θ => B (tx 0 θ)) 0 (sp X)
  change fderiv ℝ (fun θ => B (tx 0 θ)) 0 = _ at dθ
  rw [hj, dθ] at e
  change _ = fderiv ℝ B 0 (tx 0 (sp X)) at e
  have d : HasDerivAt (fun h => B (path a X h)) _ 0 :=
    hc.hasFDerivAt.comp_hasDerivAt_of_eq 0 p (path_zero ha X).symm
  rw [rem_two d, path_zero ha, hz, sub_zero, ← e]
  congr 1
  ext i
  simp [Matrix.mulVec_diagonal, path, mul_left_comm]

/-! ## Finite functions -/

abbrev Leaf := Mat 4 4 × ℝ × V 2

def leaf (g : Met) (r : Rates) (t : ℝ) (s u : Slot a) (X : V 3) (h : ℝ) : Leaf :=
  let y := path a X
  (s.metric u g t (y h),
   rem (a+1) (fun h => s.H u g t (y h) 0 - r.κ * y h 0) h,
   rem 2 (fun h => s.Hp u g t (y h)) h)

/-- Remaining second-order term of a momentum expansion. -/
def quad (G : Mat 4 4) (p : V 2) (c : ℝ) :=
  rem 2 (fun r => ham G (tx 1 (r • p))) c

/-- Sum : constant term + first-order + second-order, after division. -/
def fiber (a : ℕ) (h : ℝ) (d : Leaf) (p : V 2) :=
  d.2.1 + p ⬝ᵥ d.2.2 + h^(a-3) * quad d.1 p (h^(a-1))

lemma one_ne (x : V 2) : tx 1 x ≠ 0 := by
  intro e; exact one_ne_zero (congrFun e 0)

attribute [local irreducible] rem ham ContDiffAt

lemma Extensions.ContDiffAt.followZ {n : ℕ∞ω}
    {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : E → A} {g : A → B}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) :
    ContDiffAt ℝ n (fun y => g (f y)) x := hg.comp _ hf

open Zoom.Extensions

lemma cd_quad {G : Mat 4 4} (hg : Sliced G) (p : V 2) :
    ContDiffAt ℝ k (fun y => quad y.1.1 y.1.2 y.2) ((G, p), 0) := by
  unfold quad
  refine cd_rem 2 (x := (G, p)) (f := fun y => ham y.1.1 (tx 1 (y.2 • y.1.2))) ?_
  exact (contDiffAt_fst.fst.prodMk (contDiffAt_const.tx
    (contDiffAt_snd.smul contDiffAt_fst.snd))).followZ (cd_ham hg (one_ne _))

lemma quad_eq {G : Mat 4 4} (hg : Sliced G) (p : V 2) (c : ℝ) :
    c^2 * quad G p c = ham G (tx 1 (c • p)) - ham G (tx 1 0) -
      c * (p ⬝ᵥ sp (Bichar.vel G (tx 1 0))) := by
  have e (v : V 3) : tx 0 p ⬝ᵥ v = p ⬝ᵥ sp v := by
    rw [dotProduct, Fin.sum_univ_succ, show tx 0 p 0 = 0 from rfl, zero_mul, zero_add]
    rfl
  have d := deriv_ham (hasDerivAt_const (0 : ℝ) G)
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).tx ((hasDerivAt_id' _).smul_const p))
    (.of_forall fun _ => hg) (one_ne _)
  rw [hamVar_zero, zero_add, one_smul, e] at d
  simpa only [smul_eq_mul, zero_smul, quad] using rem_two d c

lemma cd_fiber (ha : 2 ≤ a) {d : Leaf} (hg : Sliced d.1) (p : V 2) :
    ContDiffAt ℝ k (fun y => fiber a y.1 y.2.1 y.2.2) (0, d, p) := by
  unfold fiber
  refine (contDiffAt_snd.fst.snd.fst.add
      (contDiffAt_snd.snd.dotProduct contDiffAt_snd.fst.snd.snd)).add
    ((contDiffAt_fst.pow _).mul ?_)
  refine (((contDiffAt_snd.fst.fst.prodMk contDiffAt_snd.snd).prodMk
    (contDiffAt_fst.pow (a-1)))).followZ (x := (0, d, p))
      (g := fun y => quad y.1.1 y.1.2 y.2) ?_
  rw [zero_pow (by omega : a-1 ≠ 0)]
  exact cd_quad hg p

section
variable {g : Met} {r : Rates} {s u : Slot a} {t : ℝ}

lemma sliced_metric (hs : s.OK) {x : V 3} (hg : Sliced (g (tx t (s.X x)))) :
    Sliced (s.metric u g t x) := by
  refine hg.pull_of_zero (hs.det_Xjet_pos _ _).ne' ?_
  intro v hv
  rw [Slot.Xjet_mulVec]
  exact hv

lemma cd_metric (hg : ContDiffAt ℝ k g (s.pt t)) :
    ContDiffAt ℝ k (s.metric u g t) 0 :=
  ((contDiffAt_const.tx s.contDiff_X.contDiffAt).followZ hg).pull
    (Slot.cd_Xjet contDiffAt_const contDiffAt_const contDiffAt_id)

lemma expansion [InstantAPI] (ha : 3 ≤ a) (hg : Good g t s)
    (hu : u.X = (field g r t s).X)
    (X : V 3) (h : ℝ) (p : V 2)
    (hs : Sliced (s.metric u g t (path a X h))) :
    let y := path a X h
    let c := h^(a-1)
    h^(a+1) * fiber a h (leaf g r t s u X h) p =
      s.H u g t y (c • p) - tx 1 (c • p) ⬝ᵥ (r.speed * y) := by
  intro y c
  let d := leaf g r t s u X h
  have ha' : 2 ≤ a := by omega
  have G := field_HGood ha' hg hu
  have s₀ : Sliced (s.metric u g t 0) := sliced_metric hg.ok hg.reg.sliced
  have C : ContDiffAt ℝ a (s.metric u g t) 0 :=
    cd_metric (hg.cd.of_le (Nat.cast_le.mpr (by omega)))
  have H : ContDiffAt ℝ a (fun y => s.H u g t y 0) 0 :=
    (C.prodMk contDiffAt_const).followZ (cd_ham s₀ (one_ne _))
  have Hp : ContDiffAt ℝ a (s.Hp u g t) 0 :=
    ((C.prodMk contDiffAt_const).followZ (cd_vel s₀ (one_ne _))).sp
  have A : h^(a+1) * d.2.1 = s.H u g t y 0 - r.κ * y 0 :=
    path_A ha' H G.pure _ G.radial X h
  have B : h^2 • d.2.2 = s.Hp u g t y - r.b * sp y :=
    path_B ha' (Hp.differentiableAt (by simp; omega)) G.vel G.jac X h
  have B' := congrArg (fun v => p ⬝ᵥ v) B
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sub] at B'
  have Q : c^2 * quad d.1 p c =
      s.H u g t y (c • p) - s.H u g t y 0 - c * (p ⬝ᵥ s.Hp u g t y) :=
    quad_eq hs p c
  have rhs : tx 1 (c • p) ⬝ᵥ (r.speed * y) =
      r.κ * y 0 + c * (p ⬝ᵥ (r.b * sp y)) := by
    rw [← smul_eq_mul c, ← smul_dotProduct, dotProduct, Fin.sum_univ_succ,
      show tx 1 (c • p) 0 = 1 from rfl, one_mul]
    rfl
  have e : h^(a+1) = c * h^2 := by unfold c; rw [← pow_add]; congr 1; omega
  have f : h^(a+1) * h^(a-3) = c^2 := by
    unfold c; rw [← pow_add, ← pow_mul]; congr 1; omega
  change _ * fiber a h d p = _
  rw [rhs, fiber, mul_add, mul_add, A, ← mul_assoc _ _ (quad ..), f]
  change _ + c^2 * quad d.1 p c = _
  rw [Q, e, mul_assoc c, B']
  rarith

end

lemma tends_pt {n : ℕ∞ω} {si : ι → E → Slot a} {s : E → Slot a}
    {ti : ι → E → ℝ} {t : E → ℝ} {Yi : ι → E → V 3} {Y : E → V 3}
    (hs : TendsCAt n L si s x) (ht : TendsCAt n L ti t x) (hy : TendsCAt n L Yi Y x) :
    TendsCAt n L (fun i y => tx (ti i y) ((si i y).X (Yi i y)))
      (fun y => tx (t y) ((s y).X (Y y))) x :=
  (ht.prodMk (hs.prodMk hy)).post
    (contDiffAt_fst.tx (Slot.cd_X contDiffAt_snd.fst contDiffAt_snd.snd))

lemma tends_metric {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {gi : ι → P → Met} {g : P → Met} {n : ℕ∞ω} {si ui : ι → E → Slot a} {s u : E → Slot a}
    {ti : ι → E → ℝ} {t : E → ℝ} {Yi : ι → E → V 3} {Y : E → V 3}
    {pi : ι → E → P} {p : E → P}
    (hs : TendsCAt n L si s x) (ht : TendsCAt n L ti t x) (hu : TendsCAt n L ui u x)
    (hy : TendsCAt n L Yi Y x) (hp : TendsCAt n L pi p x)
    (hg : TendsCAt n L (fun i y => gi i y.1 y.2) (fun y => g y.1 y.2)
        (p x, tx (t x) ((s x).X (Y x)))) :
    TendsCAt n L (fun i y => (si i y).metric (ui i y) (gi i (pi i y)) (ti i y) (Yi i y))
      (fun y => (s y).metric (u y) (g (p y)) (t y) (Y y)) x :=
  (((hp.prodMk (tends_pt hs ht hy)).andThen hg).prodMk (hs.prodMk (hu.prodMk hy))).post
    (contDiffAt_fst.pull
      (Slot.cd_Xjet contDiffAt_snd.fst contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd))

variable {gi : ι → E → Met} {g : E → Met}

def leafJoint (g : E → Met)
    (y : ((E × Rates × ℝ) × Slot a × Slot a × V 3) × ℝ) :=
  leaf (g y.1.1.1) y.1.1.2.1 y.1.1.2.2 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2

lemma tends_leaf {s : Slot a} {t : ℝ} (ha : 2 ≤ a) (ho : s.OK)
    (hg : PlotAt (k+a+2 : ℕ) L gi g (x, s.pt t)) (r : Rates) (u : Slot a) (X : V 3) :
    TendsCAt k L (fun i => leafJoint (gi i)) (leafJoint g) (((x, r, t), s, u, X), 0) := by
  have h := tendsCAt_id (l := L) (n := (k+a+2 : ℕ)) (x := (((x, r, t), s, u, X), (0 : ℝ)))
  have hy := (h.fst.snd.snd.snd.prodMk h.snd).post (cd_path (a := a)).contDiffAt
  have G := tends_metric (gi := gi) (g := g) h.fst.snd.fst h.fst.fst.snd.snd
    h.fst.snd.snd.fst hy h.fst.fst.fst (by rw [path_zero ha]; exact hg.tends)
  have S : Sliced (s.metric u (g x) t (path a X 0)) := by
    rw [path_zero ha]
    exact sliced_metric ho hg.regular.self_of_nhds.sliced
  have A := ((G.prodMk contDiffAt_const.tendsCAt).post (cd_ham S (one_ne 0))).sub
    ((h.fst.fst.snd.fst.post Rates.contDiff_κ.contDiffAt).mul (hy.apply 0))
  have B := (G.prodMk contDiffAt_const.tendsCAt).post (cd_vel S (one_ne 0)).sp
  exact (G.of_le (Nat.cast_le.mpr (by omega))).prodMk
    ((tends_rem (a+1) (k := k) (A.of_le (Nat.cast_le.mpr (by omega)))).prodMk
      (tends_rem 2 (k := k) (B.of_le (Nat.cast_le.mpr (by omega)))))

/-! ## Extra momentum derivatives through smooth outer functions -/

lemma cd_ifd {z : E × V 3} {φ : E × V 3 → ℝ} (h : ∀ j : ℕ, ContDiffAt ℝ j φ z)
    (m k : ℕ) :
    ContDiffAt ℝ k (fun y => iteratedFDeriv ℝ m (fun p => φ (y.1, p)) y.2) z := by
  induction m generalizing k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (h _).followZ (LinearIsometryEquiv.contDiff _).contDiffAt
  | succ m ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have c := ContDiffAt.fderiv (x₀ := z)
      (f := fun y => iteratedFDeriv ℝ m (fun p => φ (y.1, p)))
      ((ih (k+1)).comp (f := fun y => (y.1.1, y.2)) (z, z.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      (m := k) contDiffAt_snd (by simp)
    exact c.followZ (LinearIsometryEquiv.contDiff _).contDiffAt

variable {l : Phase}

lemma small_through {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {φ : A × V 3 → ℝ} {zi : ι → E × V 3 → A} {z : E × V 3 → A}
    {w T b : ι → E → ℝ} {H : ι → E → Phase → ℝ}
    (hw : TendsCAt k L w (fun _ => 0) x)
    (hz : TendsCAt k L zi z (x, l.1))
    (hc : ∀ j : ℕ, ContDiffAt ℝ j φ (z (x, l.1), l.2))
    (he : ∀ᶠ y in L ×ˢ 𝓝 (x, l), ∀ᶠ p in 𝓝 y.2.2.2,
      Real.exp (-T y.1 y.2.1 * b y.1 y.2.1) * H y.1 y.2.1 (y.2.2.1, p) =
        w y.1 y.2.1 * φ (zi y.1 (y.2.1, y.2.2.1), p)) :
    ScaledSmall k L H T b x l := by
  have hz' := (((tendsCAt_fst (p := (x, l))).prodMk tendsCAt_snd.fst).andThen hz).prodMk
    tendsCAt_snd.snd
  constructor
  · exact (hw.fst'.mul (hz'.post (hc k))).congr (he.mono fun _ e => e.self_of_nhds.symm)
      (.of_forall fun _ => zero_mul _)
  intro m
  refine (hw.fst'.smul (hz'.post (cd_ifd hc m k))).congr ?_ (.of_forall fun _ => zero_smul _ _)
  filter_upwards [he, hz'.tendsto.eventually ((hc m).eventually (by simp))]
    with ⟨i, y, v, p⟩ e c
  let f (q : V 3) := φ (zi i (y, v), q)
  let R := Real.exp (-T i y * b i y)
  have cf : ContDiffAt ℝ m f p := (contDiffAt_const.prodMk contDiffAt_id).followZ c
  have ef : (fun q => H i y (v, q)) =ᶠ[𝓝 p] (R⁻¹ * w i y) • f := by
    filter_upwards [e] with q eq
    change R * _ = w i y * f q at eq
    change _ = _ * f q
    rw [mul_assoc, ← eq, inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
  change _ = R • iteratedFDeriv ℝ m (fun q => H i y (v, q)) p
  rw [(ef.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_const_smul_apply cf,
    smul_smul, mul_inv_cancel_left₀ (Real.exp_ne_zero _)]

/-! ## Dilation factors -/

def bill (a : ℕ) (r : Rates) := (21 / 50) * common a * r.κ
def floorH (r : Rates) (T : ℝ) := Real.exp (T * r.b 0)
def wage (a : ℕ) (r : Rates) (T : ℝ) :=
  Real.exp (T * (((a+1 : ℕ) : ℝ) * r.b 0 - r.κ - bill a r))

def stretch (a : ℕ) (r : Rates) (T : ℝ) : V 3 :=
  tx (Real.exp (T * (r.κ - a * r.b 0)))
    (fun i => Real.exp (T * (r.b i - r.b 0)))

def liftP (a : ℕ) (r : Rates) (T : ℝ) : V 2 :=
  fun i => Real.exp (T * (r.κ - r.b i - ((a-1 : ℕ):ℝ) * r.b 0))

def kick (q : V 2) (p : V 3) := (p 0)⁻¹ • (q * sp p)

abbrev Seed := ℝ × Leaf × V 2

def outer (a : ℕ) (z : Seed × V 3) : ℝ :=
  z.2 0 * fiber a z.1.1 z.1.2.1 (kick z.1.2.2 z.2)

lemma path_eq (a : ℕ) (r : Rates) (T : ℝ) (v : V 3) :
    path a (stretch a r T * v) (floorH r T) = r.dil T * v := by
  ext i
  cases i using Fin.cases with
  | zero =>
    change Real.exp _ ^ _ * (Real.exp _ * _) = Real.exp _ * _
    rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    simp; rarith
  | succ i =>
    change Real.exp _ * (Real.exp _ * _) = Real.exp _ * _
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    simp; rarith

lemma kick_eq (a : ℕ) (r : Rates) (T : ℝ) (p : V 3) (hp : 0 < p 0) :
    (Real.exp (- (T * r.κ)) * p 0) •
      tx 1 ((floorH r T)^(a-1) • kick (liftP a r T) p) = (r.dil T)⁻¹ * p := by
  ext i
  cases i using Fin.cases with
  | zero => simp [Rates.dil, Real.exp_neg]
  | succ i =>
    let D := Real.exp (- (T * r.κ))
    let F := floorH r T ^ (a-1)
    have e : D * F * liftP a r T i = (Real.exp (T * r.b i))⁻¹ := by
      unfold D F floorH liftP
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
      congr 1; rarith
    change (D * p 0) * (F * ((p 0)⁻¹ * (liftP a r T i * p _))) =
      (Real.exp (T * r.b i))⁻¹ * p _
    rw [← e]
    rarith [mul_inv_cancel₀ hp.ne' * (D * F * liftP a r T i * p i.succ)]

lemma formula [InstantAPI] {r : Rates} {t : ℝ} {g : Met} {s u w : Slot a}
    (ha : 3 ≤ a) (hg : Good g t s)
    (hu : u.X = (field g r t s).X) (hw : w.X = u.X)
    (T : ℝ) (v : V 3) (hs : Sliced (s.metric u g t (r.dil T * v)))
    (p : V 3) (hp : 0 < p 0) :
    Real.exp (-T * bill a r) * scaledH g r t s w T (v, p) =
      wage a r T * outer a
        ((floorH r T, leaf g r t s u (stretch a r T * v) (floorH r T), liftP a r T), p) := by
  let h := floorH r T
  let D := Real.exp (- (T * r.κ))
  let R := D * p 0
  let Y := r.dil T * v
  let q := kick (liftP a r T) p
  let Q := tx 1 (h^(a-1) • q)
  have e : R • Q = _ := kick_eq a r T p hp
  have ex := expansion ha hg hu (stretch a r T * v) (floorH r T) q (by rwa [path_eq])
  dsimp only at ex
  rw [path_eq] at ex
  change _ = ham (s.metric u g t Y) Q - Q ⬝ᵥ (r.speed * Y) at ex
  have wage_eq : wage a r T = Real.exp (-T * bill a r) * D * (floorH r T)^(a+1) := by
    unfold wage D floorH
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; rarith
  have dot : (R • Q) ⬝ᵥ (r.speed * Y) = p ⬝ᵥ (r.speed * v) := by
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((r.dil T i)⁻¹ * p i) * (r.speed i * (r.dil T i * v i)) =
      p i * (r.speed i * v i)
    rarith [inv_mul_cancel₀ (r.dil_pos T i).ne' * (p i * (r.speed i * v i))]
  have me : s.metric w g t Y = s.metric u g t Y := by
    unfold Slot.metric Slot.Xjet; rw [hw]
  change _ * (ham (s.metric w g t Y) ((r.dil T)⁻¹ * p) - p ⬝ᵥ (r.speed * v)) =
    _ * (p 0 * fiber a (floorH r T) (leaf g r t s u _ _) q)
  rw [me, ← e, ← dot, smul_dotProduct, smul_eq_mul,
    ham_smul _ _ (mul_pos (Real.exp_pos _) hp).le, ← mul_sub, ← ex, wage_eq]
  unfold D
  rarith

variable {D : ι → ℝ} {T : ι → E → ℝ} {q : E → ℝ}

lemma tends_exp (hd : Tendsto D L atBot) (hq : 0 < q x)
    (ht : TendsCAt k L (fun i y => T i y / D i) q x)
    {fi : ι → E → ℝ} {f : E → ℝ} (hf : TendsCAt k L fi f x) (hp : 0 < f x) :
    TendsCAt k L (fun i y => Real.exp (T i y * fi i y)) (fun _ => 0) x := by
  have c : ContDiff ℝ k expNegInvGlue := expNegInvGlue.contDiff (n := k)
  refine (((tendsCAt_const (tendsto_inv_atBot_zero.comp hd)).neg.mul
      ((ht.mul hf).inv (mul_pos hq hp).ne')).post c.contDiffAt).congr ?_
      (.of_forall fun _ => by simp [expNegInvGlue.zero])
  filter_upwards [(hd.comp tendsto_fst).eventually (eventually_lt_atBot 0),
    (ht.mul hf).tendsto.eventually (lt_mem_nhds (mul_pos hq hp))]
    with ⟨i, y⟩ (hi : D i < 0) (he : 0 < T i y / D i * fi i y)
  change expNegInvGlue (-(D i)⁻¹ * _) = Real.exp (T i y * fi i y)
  rw [expNegInvGlue, ite_eq_right (not_le.mpr (mul_pos (neg_pos.mpr (inv_lt_zero.mpr hi))
    (inv_pos.mpr he)))]
  congr 1
  rw [mul_inv_rev, inv_inv, inv_neg, inv_inv]
  field_simp [hi.ne]

variable {ri : ι → E → Rates} {r : E → Rates}

def stretch₀ : V 3 := tx 0 (Pi.single 0 1)

lemma tends_factors (hd : Tendsto D L atBot) (hq : 0 < q x)
    (ht : TendsCAt k L (fun i y => T i y / D i) q x)
    (hr : TendsCAt k L ri r x) (hv : (r x).Valid a) :
    TendsCAt k L (fun i y => floorH (ri i y) (T i y)) (fun _ => 0) x ∧
    TendsCAt k L (fun i y => wage a (ri i y) (T i y)) (fun _ => 0) x ∧
    TendsCAt k L (fun i y => stretch a (ri i y) (T i y)) (fun _ => stretch₀) x ∧
    TendsCAt k L (fun i y => liftP a (ri i y) (T i y)) (fun _ => 0) x := by
  have B := (hr.post Rates.contDiff_b.contDiffAt).apply
  have K := hr.post Rates.contDiff_κ.contDiffAt
  have C := mul_pos (common_pos a) hv.κ_pos
  have ua := hv.α_mul_a 0
  have la := hv.α_mul_a_add_one 0
  have l := hv.α_lower' 0
  norm_num1 at ua la l
  refine ⟨tends_exp hd hq ht (B 0) (hv.b_pos 0), ?_, ?_, ?_⟩
  · unfold wage bill
    refine tends_exp hd hq ht ((((tendsCAt_const tendsto_const_nhds).mul (B 0)).sub K).sub
      ((tendsCAt_const tendsto_const_nhds).mul K)) ?_
    push_cast
    rw [← hv.κ_mul_α]
    rarith [la * hv.κ_pos, C]
  · apply TendsCAt.pi
    intro j
    cases j using Fin.cases with
    | zero =>
      refine tends_exp hd hq ht (K.sub
        ((tendsCAt_const (tendsto_const_nhds (x := (a : ℝ)))).mul (B 0))) ?_
      rw [← hv.κ_mul_α]
      rarith [ua * hv.κ_pos, C]
    | succ i =>
      fin_cases i
      · change TendsCAt _ _ (fun i y => Real.exp (_ * ((ri i y).b 0 - (ri i y).b 0)))
          (fun _ => 1) _
        simpa using
          (tendsCAt_const (x := x) (n := k) (l := L) (tendsto_const_nhds (x := (1 : ℝ))))
      · refine tends_exp hd hq ht ((B 1).sub (B 0)) ?_
        rw [← hv.κ_mul_α, ← hv.κ_mul_α]
        rarith [hv.κ_pos * hv.α_lt]
  · unfold liftP
    refine TendsCAt.pi fun i => tends_exp hd hq ht ((K.sub (B i)).sub
      ((tendsCAt_const tendsto_const_nhds).mul (B 0))) ?_
    rw [← hv.κ_mul_α, ← hv.κ_mul_α, Nat.cast_sub (by have := hv.large; omega),
      Nat.cast_one]
    have u := hv.α_upper' i
    norm_num1 at u
    rarith [ua * hv.κ_pos, C, u * hv.κ_pos, l * hv.κ_pos]

lemma cd_outer {d : Leaf} (ha : 2 ≤ a) (hg : Sliced d.1)
    {p : V 3} (hp : 0 < p 0) :
    ContDiffAt ℝ k (outer a) ((0, d, 0), p) := by
  have c : ContDiffAt ℝ k (fun y : Seed × V 3 => y.2 0) ((0, d, 0), p) :=
    contDiffAt_pi.mp contDiffAt_snd 0
  have kickC : ContDiffAt ℝ k (fun y : Seed × V 3 => kick y.1.2.2 y.2) ((0, d, 0), p) :=
    (c.inv hp.ne').smul (contDiffAt_fst.snd.snd.mul contDiffAt_snd.sp)
  exact c.mul ((contDiffAt_fst.fst.prodMk
    (contDiffAt_fst.snd.fst.prodMk kickC)).followZ (cd_fiber ha hg _))

variable {si : ι → E → Slot a} {s : E → Slot a} {ti : ι → E → ℝ} {t : E → ℝ}

lemma eventually_good (ho : (s x).OK)
    (hg : PlotAt (k+a+2 : ℕ) L gi g (x, (s x).pt (t x)))
    (hs : TendsCAt k L si s x) (ht : TendsCAt k L ti t x) :
    ∀ᶠ y in L ×ˢ 𝓝 x, Good (gi y.1 y.2) (ti y.1 y.2) (si y.1 y.2) := by
  have hp := tends_pt hs ht (contDiffAt_const (c := 0)).tendsCAt
  have h := tendsto_fst.prodMk (tendsCAt_id.prodMk hp).tendsto
  filter_upwards [hs.tendsto.eventually ho.eventually, h.eventually hg.eventually_regular,
    h.eventually (hg.tends.eventually_contDiffAt (k := (a+2 : ℕ))
      (Nat.cast_le.mpr (by omega)) (by generalize a+2 = n; simp))] with y ok reg cd
  exact ⟨ok, reg, (contDiffAt_const.prodMk contDiffAt_id).followZ cd⟩

theorem estimate [InstantAPI] {ui : ι → E → Slot a}
    (hv : (r x).Valid a) (ho : (s x).OK)
    (hg : PlotAt (k + a + 2 : ℕ) L gi g (x, (s x).pt (t x)))
    (ht : TendsCAt k L ti t x) (hs : TendsCAt k L si s x) (hr : TendsCAt k L ri r x)
    (hu : ∀ᶠ y in L ×ˢ 𝓝 x,
      (ui y.1 y.2).X = (field (gi y.1 y.2) (ri y.1 y.2) (ti y.1 y.2) (si y.1 y.2)).X)
    (hD : Tendsto D L atBot) (hq : 0 < q x)
    (hT : TendsCAt k L (fun i y => T i y / D i) q x)
    (hl : 0 < l.2 0) :
    ScaledSmall k L (fun i y => scaledH (gi i y) (ri i y) (ti i y)
      (si i y) (ui i y) (T i y)) T (fun i y => bill a (ri i y)) x l := by
  obtain ⟨H, W, S, K⟩ := tends_factors hD hq hT hr hv
  have ha : 2 ≤ a := by have := hv.large; omega
  have sg := hg.regular.self_of_nhds.sliced
  have F := tendsCAt_field ha ht hr hs
    (hg.tends.of_le (Nat.cast_le.mpr (by omega))) sg ho
  have X := (S.fst' (y := l.1)).mul tendsCAt_snd
  have Dta := ((((tendsCAt_fst.prodMk (hr.fst'.prodMk ht.fst')).prodMk
    (hs.fst'.prodMk (F.fst'.prodMk X))).prodMk H.fst').andThen (tends_leaf ha ho hg _ _ _))
  refine small_through (φ := outer a) W (H.fst'.prodMk (Dta.prodMk K.fst')) ?_ ?_
  · intro j
    refine cd_outer ha ?_ hl
    unfold leafJoint leaf
    dsimp only
    rw [path_zero ha]
    exact sliced_metric ho sg
  have O := tendsCAt_id (n := k) (l := L) (x := (x, l))
  have Y := (X.prodMk H.fst').post cd_path.contDiffAt (g := fun y => path a y.1 y.2)
  have M := (O.fst.prodMk (tends_pt hs.fst' ht.fst'
    ((O.fst.prodMk O.snd.fst).andThen Y))).tendsto
  rw [path_zero ha] at M
  have pos : ∀ᶠ p in 𝓝 (l.2), 0 < p 0 :=
    (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hl)
  filter_upwards [(tendsto_fst.prodMk O.fst.tendsto).eventually
      ((eventually_good ho hg hs ht).and hu),
    (tendsto_fst.prodMk M).eventually hg.eventually_regular,
    O.snd.snd.tendsto.eventually pos.eventually_nhds] with ⟨i, y, v, p⟩ ⟨good, u⟩ reg hp
  filter_upwards [hp] with p' pp
  refine formula (by have := hv.large; omega) good rfl u _ _ ?_ p' pp
  apply sliced_metric good.ok
  rw [← path_eq a]
  exact reg.sliced

end

/-!
# Logarithmic time compression

General convergence lemma at the compressed origin; application to
the comoving Hamiltonians, including parameters.
-/

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Filter ι} {x : E} {k : ℕ}

/-! ## Extension lemma -/

def right (x : E) := 𝓝[ {z : ℝ × E | 0 < z.1} ] (0, x)

def burst (k : ℕ) (f : ℝ × E → F) (z v : ℝ × E) :=
  (z.1^(k+1))⁻¹ • f (z + z.1 • v)

structure Dry (k : ℕ) (L : Filter ι) (f : ι → ℝ × E → F) (x : E) : Prop where
  left : ∀ᶠ y in L ×ˢ 𝓝 ((0 : ℝ), x), y.2.1 ≤ 0 → f y.1 y.2 = 0
  limit : TendsCAt k (L ×ˢ right x)
    (fun y => burst k (f y.1) y.2) (fun _ => 0) 0

lemma spread {Y : Type} [TopologicalSpace Y] {y : Y} {p : ι × Y → Prop}
    (h : ∀ᶠ z in L ×ˢ 𝓝 y, p z) :
    ∀ᶠ z in L ×ˢ 𝓝 y, ∀ᶠ w in 𝓝 z.2, p (z.1, w) := by
  obtain ⟨a, ha, b, hb, e⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr
    ⟨a, ha, _, hb.eventually_nhds, fun {_} i {_} j => j.mono fun _ k => e i k⟩

omit [NormedSpace ℝ E] in
lemma extend {p : ι × (ℝ × E) → Prop}
    (h : ∀ᶠ z in L ×ˢ right x, p z) :
    ∀ᶠ z in L ×ˢ 𝓝 ((0 : ℝ), x), 0 < z.2.1 → p z := by
  obtain ⟨a, ha, b, hb, e⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr
    ⟨a, ha, _, eventually_nhdsWithin_iff.mp hb, fun {_} i {_} j u => e i (j u)⟩

open Zoom.Extensions

section
variable {g : ℝ × E → F} {z : ℝ × E}

lemma cd_burst (hz : 0 < z.1) {v : ℝ × E}
    (h : ContDiffAt ℝ k (burst k g z) v) :
    ContDiffAt ℝ k g (z + z.1 • v) := by
  let A (w : ℝ × E) := z.1⁻¹ • (w - z)
  have c : ContDiffAt ℝ k A (z + z.1 • v) :=
    contDiffAt_const.fun_smul (contDiffAt_id.sub contDiffAt_const)
  have h' : ContDiffAt ℝ k (burst k g z) (A (z + z.1 • v)) := by
    unfold A; rwa [add_sub_cancel_left, inv_smul_smul₀ hz.ne']
  have d := (contDiffAt_const (c := z.1^(k+1))).fun_smul (c.followZ h')
  refine d.congr_of_eventuallyEq (.of_forall fun w => ?_)
  dsimp only [burst, A]
  rw [smul_inv_smul₀ (pow_ne_zero _ hz.ne'), smul_inv_smul₀ hz.ne', add_sub_cancel]

lemma derivative_burst (hz : 0 < z.1) {v : ℝ × E}
    (h : DifferentiableAt ℝ g (z + z.1 • v)) :
    fderiv ℝ (burst (k+1) g z) v = burst k (fderiv ℝ g) z v := by
  unfold burst
  refine ((h.hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul z.1 |>.const_add z)).const_smul
      ((z.1^(k+1+1))⁻¹)).fderiv.trans ?_
  apply ContinuousLinearMap.ext; intro w
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul]
  rw [pow_succ', mul_inv_rev, mul_smul, inv_smul_smul₀ hz.ne']

omit [NormedSpace ℝ F] [NormedSpace ℝ E] in
lemma from_bound (hz : z.1 ≤ 0) (y : ℝ × E)
    (h : ‖g y‖ ≤ (max y.1 0)^(k+1)) :
    ‖g y‖ ≤ ‖y-z‖^(k+1) :=
  h.trans (pow_le_pow_left₀ (le_max_right _ _) (max_le
    (((show y.1 ≤ y.1-z.1 by rarith [hz]).trans (le_abs_self (y.1-z.1))).trans
      (show ‖(y-z).1‖ ≤ ‖y-z‖ from le_max_left _ _))
    (norm_nonneg _)) _)

lemma at_left (hz : z.1 ≤ 0)
    (h : ∀ᶠ y in 𝓝 z, ‖g y‖ ≤ (max y.1 0)^(k+1)) :
    ContinuousAt g z ∧ (0 < k → HasFDerivAt g (0 : _ →L[ℝ] F) z) := by
  have b := h.mono (from_bound hz)
  have e : g z = 0 := by simpa using b.self_of_nhds
  have a : Tendsto (fun y => ‖y-z‖) (𝓝 z) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 z)).sub (tendsto_const_nhds (x := z)) |>.norm
  constructor
  · rw [ContinuousAt, e]
    exact squeeze_zero_norm' b (by simpa using a.pow (k+1))
  · intro hk
    rw [hasFDerivAt_iff_isLittleO]
    refine .of_bound fun c hc => ?_
    filter_upwards [b, (a.pow k).eventually (ge_mem_nhds (by rwa [zero_pow hk.ne'] : 0^k < c))]
      with y by' hy
    rw [e, zero_apply, sub_zero, sub_zero]
    exact by'.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))

end

namespace Dry

variable {f : ι → ℝ × E → F}

lemma bound (h : Dry k L f x) :
    ∀ᶠ y in L ×ˢ 𝓝 ((0 : ℝ), x), ‖f y.1 y.2‖ ≤ (max y.2.1 0)^(k+1) := by
  have b := (h.limit.tendsto_apply tendsto_const_nhds).norm
  filter_upwards [h.left, extend (b.eventually (ge_mem_nhds (show ‖(0 : F)‖ < 1 by simp)))]
    with ⟨i, y⟩ e d
  rcases le_or_gt y.1 0 with hy | hy
  · rw [e hy, norm_zero]; positivity
  · specialize d hy
    simpa [burst, norm_smul, abs_of_pos hy, inv_mul_le_iff₀ (pow_pos hy (k+1)), max_eq_left hy.le]
      using d

lemma tends (h : Dry k L f x) :
    Tendsto (fun y => f y.1 y.2) (L ×ˢ 𝓝 ((0 : ℝ), x)) (𝓝 0) := by
  refine squeeze_zero_norm' h.bound ?_
  have c : ContinuousAt (fun y => (max y.1 0)^(k+1)) ((0 : ℝ), x) :=
    (continuousAt_fst.max continuousAt_const).pow _
  have t : Tendsto _ (L ×ˢ 𝓝 ((0 : ℝ), x)) _ := c.tendsto.comp tendsto_snd
  simpa only [sup_idem, zero_pow (Nat.succ_ne_zero k), Function.comp_def] using t

lemma reg (h : Dry k L f x) :
    ∀ᶠ y in L ×ˢ 𝓝 ((0 : ℝ), x),
      ContinuousAt (f y.1) y.2 ∧ (0 < k → DifferentiableAt ℝ (f y.1) y.2) := by
  have c := h.limit.eventually_contDiffAt le_rfl (by simp)
  filter_upwards [spread h.bound, extend ((tendsto_id.prodMk tendsto_const_nhds).eventually c)]
    with ⟨i, y⟩ b d
  rcases le_or_gt y.1 0 with hy | hy
  · obtain ⟨p, q⟩ := at_left hy b
    exact ⟨p, fun hk => (q hk).differentiableAt⟩
  · have t : ContDiffAt ℝ k (f i) y := by simpa using cd_burst hy (d hy)
    exact ⟨t.continuousAt, fun hk => t.differentiableAt (by simpa using hk.ne')⟩

lemma derivative (h : Dry (k+1) L f x) :
    Dry k L (fun i => fderiv ℝ (f i)) x := by
  constructor
  · filter_upwards [spread h.bound] with y b hy
    exact ((at_left hy b).2 (by omega)).fderiv
  · refine (h.limit.fderiv_right (m := k) (by simp)).congr ?_ ?_
    · have p : ∀ᶠ y in right x, 0 < y.1 := self_mem_nhdsWithin
      filter_upwards [(tendsto_snd.comp tendsto_fst).eventually p,
        h.limit.eventually_contDiffAt le_rfl (by generalize k+1 = n; simp)]
        with ⟨⟨i, z⟩, v⟩ hz c
      exact derivative_burst hz ((cd_burst hz c).differentiableAt (by simp))
    · exact .of_forall fun _ => fderiv_const_apply ..

theorem converges (h : Dry k L f x) :
    TendsCAt k L f (fun _ => 0) (0, x) := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero]
    exact .zero h.tends (h.reg.mono fun _ g => g.1) (.of_forall fun _ => continuousAt_const)
  | succ k ih =>
    rw [Nat.cast_succ]
    exact .succ_of_hasFDerivAt h.tends
      (h.reg.mono fun _ g => (g.2 (by omega)).hasFDerivAt)
      (.of_forall fun _ => hasFDerivAt_const ..)
      (ih h.derivative)

end Dry

lemma replace_limit {fi : ι → E → F} {f g : E → F} (h : TendsCAt k L fi g x)
    (h' : TendsCAt k (𝓝 ()) (fun _ => f) g x) :
    TendsCAt k L fi f x := by
  have p : Tendsto (fun _ => ((), x)) (𝓝 ()) (𝓝 () ×ˢ 𝓝 x) :=
    tendsto_const_nhds.prodMk tendsto_const_nhds
  exact ⟨(p.eventually (h'.eventually_contDiffAt le_rfl (by simp))).self_of_nhds,
    fun hk => h.eventually_contDiffAt hk, fun n hn => by
      have e : _ = iteratedFDeriv ℝ n f x :=
        tendsto_nhds_unique ((h'.tendsto_jet n hn).comp p) tendsto_const_nhds
      exact e ▸ h.tendsto_jet n hn⟩

/-! ## Squeezing exponentially decaying functions -/

/-- Time change; includes the Jacobian, suitable for ODEs. -/
def squeeze (M : ℝ) (f : ℝ × E → F) (z : ℝ × E) : F :=
  if 0 < z.1 then (M / z.1) • f (M * Real.log z.1, z.2)
  else 0

def Fade (k : ℕ) (L : Filter ι) (fi : ι → ℝ × E → F) (c : ℝ) (x : E) : Prop :=
  TendsCAt k (L ×ˢ atBot)
    (fun i z => Real.exp (-i.2 * c) • fi i.1 (i.2 + z.1, z.2))
    (fun _ => 0) (0, x)

lemma burst_squeeze {z v : ℝ × E} (hz : 0 < z.1) (hv : 0 < 1 + v.1)
    (M c : ℝ) (f : ℝ × E → F) :
    burst k (squeeze M f) z v =
    Real.exp (Real.log z.1 * (M * c - (↑(k+1 : ℕ)+1))) •
      (M * (1 + v.1)⁻¹) • Real.exp (-(M * Real.log z.1) * c) •
      f (M * Real.log z.1 + M * Real.log (1 + v.1), z.2 + z.1 • v.2) := by
  have e : (z + z.1 • v).1 = z.1 * (1 + v.1) := by rw [mul_add, mul_one]; rfl
  rw [burst, squeeze, e, ite_eq_left (mul_pos hz hv), Real.log_mul hz.ne' hv.ne', mul_add M]
  simp only [smul_smul]
  congr 1
  calc
    _ = ((z.1 ^ (k+1))⁻¹ * z.1⁻¹) * (M * (1 + v.1)⁻¹) := by
      rw [div_eq_mul_inv, mul_inv_rev]; rarith
    _ = _ := by
      rw [mul_comm (M * _), ← mul_assoc (Real.exp _), ← Real.exp_add]
      rw [show Real.log z.1 * (M*c - (↑(k+1 : ℕ)+1)) + -(M * Real.log z.1)*c =
        -(↑(k+1 : ℕ) * Real.log z.1) + -Real.log z.1 by rarith]
      rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hz]

theorem Fade.origin {Mi : ι → ℝ} {M c : ℝ} {fi : ι → ℝ × E → F}
    (h : Fade k L fi c x) (hM : Tendsto Mi L (𝓝 M)) (hp : 0 < M)
    (hc : k + (2 : ℝ) < M * c) :
    TendsCAt k L (fun i => squeeze (Mi i) (fi i)) (fun _ => 0) (0, x) := by
  apply Dry.converges
  constructor
  · exact .of_forall fun _ h => ite_eq_right (not_lt.mpr h)
  let l := L ×ˢ right x
  have hm : Tendsto (fun z => Mi z.1) l (𝓝 M) := hM.comp tendsto_fst
  have hz : Tendsto Prod.snd l (𝓝 ((0 : ℝ), x)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have pz : ∀ᶠ z in l, 0 < z.2.1 := tendsto_snd.eventually self_mem_nhdsWithin
  have lg : Tendsto (fun z => Real.log z.2.1) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (continuousAt_fst.tendsto.comp hz) pz)
  have G := TendsCAt.reindex h (tendsto_fst.prodMk (Tendsto.pos_mul_atBot hp hm lg))
  have V : ContDiffAt ℝ k (fun v => 1 + v.1) (0 : ℝ × E) := contDiffAt_const.add contDiffAt_fst
  have mt := tendsCAt_const (n := k) (x := (0 : ℝ × E)) hm
  have u := mt.mul ((V.log (by simp)).tendsCAt)
  have z := tendsCAt_const (n := k) (x := (0 : ℝ × E)) hz
  have A := u.prodMk (z.snd.add (z.fst.smul tendsCAt_snd))
  have p : 0 < M * c - (↑(k+1 : ℕ) + 1) := by push_cast; rarith [hc]
  have B := Real.tendsto_exp_atBot.comp
    (Tendsto.atBot_mul_pos p lg ((hm.mul_const c).sub_const _))
  rw [show ((0 : ℝ), x) = (M * Real.log (1 + (0 : ℝ × E).1), x + (0 : ℝ) • (0 : ℝ × E).2)
    by simp] at G
  refine ((tendsCAt_const B).smul
    ((mt.mul (V.inv (by simp)).tendsCAt).smul (A.andThen G))).congr ?_
    (.of_forall fun _ => zero_smul _ _)
  filter_upwards [tendsto_fst.eventually pz,
    tendsto_snd.eventually (V.continuousAt.eventually (lt_mem_nhds (by simp :
      0 < 1 + (0 : ℝ × E).1)))] with y hz hv
  exact (burst_squeeze hz hv _ c _).symm

lemma patch {Y : Type} {p : ι × Y → Prop} {N : Filter Y}
    {f : ι → ℝ} {K : Set ℝ} (hk : IsCompact K) (hf : ∀ᶠ i in L, f i ∈ K)
    (h : ∀ r : ℝ, ∀ᶠ z in (L ⊓ comap f (𝓝 r)) ×ˢ N, p z) :
    ∀ᶠ z in L ×ˢ N, p z := by
  have a (r : ℝ) : ∃ S ∈ 𝓝 r, ∀ᶠ z in L ×ˢ N, f z.1 ∈ S → p z := by
    obtain ⟨A, hA, b, hb, e⟩ := eventually_prod_iff.mp (h r)
    obtain ⟨s, hs, t, ⟨S, hS, hsub⟩, e'⟩ := eventually_inf.mp hA
    refine ⟨S, hS, eventually_prod_iff.mpr ⟨_, hs, b, hb, ?_⟩⟩
    intro x hx y hy hxy
    exact e (e' x ⟨hx, hsub hxy⟩) hy
  choose S hS e using a
  obtain ⟨t, -, hcov⟩ := hk.elim_nhds_subcover S fun r _ => hS r
  filter_upwards [tendsto_fst.eventually hf,
    (eventually_all_finite t.finite_toSet).mpr (fun r _ => e r)] with z hz d
  obtain ⟨r, hr, u⟩ := mem_iUnion₂.mp (hcov hz)
  exact d r hr u

lemma patch_tends {gi : ι → E → F} {g : E → F}
    {f : ι → ℝ} {K : Set ℝ} (hk : IsCompact K) (hf : ∀ᶠ i in L, f i ∈ K)
    (h : ∀ r : ℝ, TendsCAt k (L ⊓ comap f (𝓝 r)) gi g x) :
    TendsCAt k L gi g x :=
  ⟨(h 0).contDiffAt,
   fun hm hn => patch hk hf fun r => (h r).eventually_contDiffAt hm hn,
   fun j hj _ hs => patch hk hf fun r => (h r).tendsto_jet j hj hs⟩

/-! ## Periodic offsets -/

variable {a : ℕ}

section
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}

lemma period (h : Ready P g r s) (n : ℤ) : Function.Periodic g (tx (n • P) 0) := by
  have e : tx (n • P) (0 : V 3) = n • (tx P 0) := by
    rw [zsmul_eq_mul P n]
    simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul P (0 : V 3) (n : ℝ)
  exact e.symm ▸ h.periodic_g.zsmul n

lemma regular_shift {z v : V 4} (h : Regular g z) (p : Function.Periodic g v) :
    Regular g (z+v) := by
  have c : ContDiffAt ℝ 2 (fun w => w-v) (z+v) :=
    contDiffAt_id.sub contDiffAt_const
  constructor
  · exact (c.followZ (g := g) (by rw [add_sub_cancel_right]; exact h.cd)).congr_of_eventuallyEq
      (.of_forall fun w => (p.sub_eq w).symm)
  · have d := c.continuousAt.tendsto
    simp only [add_sub_cancel_right] at d
    exact (d.eventually h.sliced_near).mono fun w h => (p.sub_eq w) ▸ h

lemma shifted_H (h : Ready P g r s) {t T : ℝ} {n : ℤ} (ht : T = t + n • P) (l : Phase) :
    movingH g r s T l = scaledH g r t (s t) (field g r t (s t)) T l := by
  subst T
  have d := h.hasDerivAt (t+n • P)
  have d' := d.scomp (h := fun t => t + n • P) t ((hasDerivAt_id' t).add_const (n • P))
  rw [one_smul, show s ∘ (fun u => u + n • P) = s from funext (h.periodic.zsmul n)] at d'
  have p (x : V 3) : g (tx (t + n • P) x) = g (tx t x) := by
    simpa only [← tx_add, add_zero] using period h n (tx t x)
  simp only [movingH, comovingHam, scaledH, d'.unique (h.hasDerivAt t), Slot.metric]
  rw [h.periodic.zsmul n t, p]

def safeSpot (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) (l : Phase) : Prop :=
  Regular g (tx t (ofComoving r s t l).1)

lemma shifted_safe (h : Ready P g r s) {t T : ℝ} {n : ℤ} (ht : T = t + n • P) {l : Phase}
    (hg : Regular g (tx t ((s t).X (r.dil T * l.1)))) :
    safeSpot g r s T l := by
  have d := regular_shift hg (period h n)
  rw [← tx_add, add_zero, ← ht] at d
  change Regular g (tx T ((s T).X (r.dil T * l.1)))
  rwa [show s T = s t by rw [ht, h.periodic.zsmul n t]]

end

variable {l : Phase}
    {Pi : ι → E → ℝ} {gi : ι → E → Met} {ri : ι → E → Rates} {si : ι → E → ℝ → Slot a}
    {P : E → ℝ} {g : E → Met} {r : E → Rates} {s : E → ℝ → Slot a}

namespace Window

variable (h : ZoomPlot k L Pi gi ri si P g r s x)
include h

lemma base : Ready (P x) (g x) (r x) (s x) := h.ready.self_of_nhds

lemma reidx {J : Type} {M : Filter J} {e : J → ι} (he : Tendsto e M L) :
    ZoomPlot k M (fun j => Pi (e j)) (fun j => gi (e j))
      (fun j => ri (e j)) (fun j => si (e j)) P g r s x :=
  ⟨h.ready, ((he.comp tendsto_fst).prodMk tendsto_snd).eventually h.eventually_ready,
   fun t => (h.plot t).reindex he, h.tends_P.reindex he, h.tends_r.reindex he,
   fun t => (h.tends_s t).reindex he⟩

lemma limit :
    ZoomPlot k (𝓝 ()) (fun _ => P) (fun _ => g) (fun _ => r) (fun _ => s) P g r s x :=
  ⟨h.ready, tendsto_snd.eventually h.ready,
   fun t => ⟨(h.plot t).tends.contDiffAt.tendsCAt, (h.plot t).regular,
     tendsto_snd.eventually (h.plot t).regular⟩, h.tends_P.contDiffAt.tendsCAt,
   h.tends_r.contDiffAt.tendsCAt, fun t => (h.tends_s t).contDiffAt.tendsCAt⟩

lemma periodC : TendsCAt (k+1 : ℕ) L Pi P x :=
  h.tends_P.of_le (Nat.cast_le.mpr (by omega))

variable [InstantAPI]

attribute [local irreducible] field movingH scaledH ofComoving

lemma fade_partial (hl : 0 < l.2 0)
    {D : ι → ℝ} (hd : Tendsto D L atBot)
    {T ti : ι → E → ℝ} {t : E → ℝ}
    (ht : TendsCAt (k+1 : ℕ) L ti t x)
    (hT : TendsCAt (k+1 : ℕ) L (fun i y => T i y / D i) P x)
    (he : ∀ i y, ∃ n : ℤ, T i y = ti i y + n • Pi i y)
    {c : ℝ} (hc : c < P x * bill a (r x)) :
    TendsCAt (k+1 : ℕ) L (fun i y => Real.exp (-D i * c) *
        movingH (gi i y.1) (ri i y.1) (si i y.1) (T i y.1) y.2)
        (fun _ => 0) (x, l) ∧
    ∀ᶠ y in L ×ˢ 𝓝 (x, l),
      safeSpot (gi y.1 y.2.1) (ri y.1 y.2.1) (si y.1 y.2.1) (T y.1 y.2.1) y.2.2 := by
  have slots := (tendsCAt_id.prodMk ht).andThen (h.tends_s _)
  have b := base h
  have z := (estimate (t := t) (s := fun y => s y (t y)) b.valid (b.good _).ok
    ((h.plot (t x)).of_le (Nat.cast_le.mpr (by omega))) ht slots h.tends_r
    (ui := fun i y => field (gi i y) (ri i y) (ti i y) (si i y (ti i y)))
    (.of_forall fun _ => rfl) hd b.pos hT hl).value
  have w : TendsCAt (k+1 : ℕ) L (fun i (_ : E) => D i / D i) (fun _ => 1) x :=
    tendsCAt_const (tendsto_const_nhds.congr'
      ((hd.eventually (eventually_lt_atBot 0)).mono fun _ h => (div_self h.ne).symm))
  have O := tendsCAt_id (x := (x, l)) (l := L) (n := (k+1 : ℕ))
  have ready := (tendsto_fst.prodMk O.fst.tendsto).eventually h.eventually_ready
  constructor
  · have Z := h.tends_r.post (g := bill a) (contDiffAt_const.mul Rates.contDiff_κ.contDiffAt)
    have z' := tends_exp (x := x) (T := fun i _ => D i) (q := fun _ => 1) hd zero_lt_one w
      ((hT.mul Z).sub (tendsCAt_fixed (c := c))) (sub_pos.mpr hc)
    refine (z'.fst'.mul z).congr ?_ (.of_forall fun _ => zero_mul _)
    filter_upwards [ready, (hd.comp tendsto_fst).eventually (eventually_lt_atBot 0)]
      with ⟨i, y, p⟩ rdy (hi : D i < 0)
    obtain ⟨n, hn⟩ := he i y
    dsimp only
    rw [shifted_H rdy hn, ← mul_assoc, ← Real.exp_add]
    congr 2
    rarith [div_mul_cancel₀ (T i y) hi.ne * bill a (ri i y)]
  · have y : TendsCAt (k+1 : ℕ) L (fun i y => (ri i y).dil (T i y)) (fun _ => 0) x :=
      TendsCAt.pi fun j => tends_exp hd b.pos hT
        ((h.tends_r.post Rates.contDiff_speed.contDiffAt).apply j) (b.valid.speed_pos j)
    have a := (O.fst.prodMk (tends_pt slots.fst' ht.fst' (y.fst'.mul O.snd.fst))).tendsto
    rw [zero_mul] at a
    filter_upwards [ready, (tendsto_fst.prodMk a).eventually
      (h.plot (t x)).eventually_regular] with ⟨i, y, p⟩ rdy reg
    obtain ⟨n, hn⟩ := he i y
    exact shifted_safe rdy hn reg

omit [InstantAPI] in
lemma augment :
    ZoomPlot k L (fun i (y : ℝ × E) => Pi i y.2) (fun i y => gi i y.2)
      (fun i y => ri i y.2) (fun i y => si i y.2)
      (fun y => P y.2) (fun y => g y.2) (fun y => r y.2) (fun y => s y.2) (0, x) := by
  have c := continuousAt_snd (p := ((0 : ℝ), x))
  refine ⟨c.eventually h.ready,
    (tendsto_fst.prodMk (c.tendsto.comp tendsto_snd)).eventually h.eventually_ready,
    fun t => (h.plot t).precomp (b := ((0 : ℝ), x)) (f := Prod.snd) tendsCAt_snd,
    h.tends_P.snd', h.tends_r.snd', fun t => ?_⟩
  exact ((tendsCAt_fst (p := (((0 : ℝ), x), t))).snd.prodMk tendsCAt_snd).andThen (h.tends_s t)

lemma slide (hl : 0 < l.2 0) {c : ℝ} (hc : c < P x * bill a (r x))
    {D : ι → ℝ} (hd : Tendsto D L atBot) :
    TendsCAt (k+1 : ℕ) L
      (fun i y => Real.exp (-D i * c) *
        movingH (gi i y.2.1) (ri i y.2.1) (si i y.2.1)
          (Pi i y.2.1 * (D i + y.1)) y.2.2)
      (fun _ => 0) (0, x, l) ∧
    ∀ᶠ y in L ×ˢ 𝓝 (x, l), safeSpot (gi y.1 y.2.1) (ri y.1 y.2.1)
      (si y.1 y.2.1) (Pi y.1 y.2.1 * D y.1) y.2.2 := by
  let f i := Int.fract (D i)
  have hf : ∀ᶠ i in L, f i ∈ Icc 0 1 :=
    .of_forall fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let T i (y : ℝ × E) := Pi i y.2 * (D i + y.1)
  have ht : TendsCAt (k+1 : ℕ) L (fun i y => T i y / D i) (fun y => P y.2) (0, x) := by
    refine (((periodC h).snd').mul ((tendsCAt_fixed (c := 1)).add
      (tendsCAt_fst.mul (tendsCAt_const (tendsto_inv_atBot_zero.comp hd))))).congr ?_
      (.of_forall fun _ => by simp)
    filter_upwards [(hd.comp tendsto_fst).eventually (eventually_lt_atBot 0)]
      with ⟨i, t, y⟩ (hi : D i < 0)
    rw [div_eq_mul_inv]
    dsimp only [T, Function.comp_apply]
    rarith [mul_inv_cancel₀ hi.ne * Pi i y]
  let M (r : ℝ) := L ⊓ comap f (𝓝 r)
  have hle (r : ℝ) : Tendsto (fun i => i) (M r) L := tendsto_id.mono_left inf_le_left
  have tf r : Tendsto f (M r) (𝓝 r) := tendsto_iff_comap.mpr inf_le_right
  have e r := fade_partial (T := T) (reidx (augment h) (hle r)) hl (D := D)
    (hd.comp (hle r))
    (((periodC h).snd'.reindex (hle r)).mul ((tendsCAt_const (tf r)).add tendsCAt_fst))
    (ht.reindex (hle r)) (fun i y => by
      refine ⟨⌊D i⌋, ?_⟩
      dsimp only [T, f, Int.fract]
      rw [zsmul_eq_mul]
      rarith) hc
  constructor
  · refine patch_tends isCompact_Icc hf fun r => ?_
    have O := tendsCAt_id (x := ((0 : ℝ), x, l)) (n := (k+1 : ℕ)) (l := M r)
    exact ((O.fst.prodMk O.snd.fst).prodMk O.snd.snd).andThen (e r).1
  · refine patch isCompact_Icc hf fun r => ?_
    have O := tendsCAt_id (x := (x, l)) (n := (k+1 : ℕ)) (l := M r)
    filter_upwards [(tendsto_fst.prodMk
      (((tendsCAt_fixed (c := (0 : ℝ))).prodMk O.fst).prodMk O.snd).tendsto).eventually (e r).2]
      with y h
    simpa only [T, add_zero] using h

end Window

/-! ## Compressed stage -/

structure Stage (a : ℕ) where
  g : Met
  r : Rates
  s : ℝ → Slot a
  N : ℝ
  T : ℝ

namespace Stage

def time (d : Stage a) (u : ℝ) : ℝ :=
  d.T + d.N * Real.log u
def knob (d : Stage a) (t : ℝ) : ℝ :=
  Real.exp ((t - d.T) / d.N)

def H (d : Stage a) (z : ℝ × Phase) : ℝ :=
  if 0 < z.1 then d.N / z.1 * movingH d.g d.r d.s (d.time z.1) z.2 else 0

structure Gate (d : Stage a) (z : ℝ × Phase) : Prop where
  momentum : z.2.2 ≠ 0
  positive : z.1 ≤ 0 → 0 < z.2.2 0
  safe : 0 < z.1 → safeSpot d.g d.r d.s (d.time z.1) z.2

structure Slide (k : ℕ) (L : Filter ι) (di : ι → E → Stage a) (d : E → Stage a)
    (x : E) (u : ℝ) (l : Phase) : Prop where
  ham : TendsCAt (k+1 : ℕ) L (fun i y => (di i y.1).H y.2)
    (fun y => (d y.1).H y.2) (x, u, l)
  gate : ∀ᶠ y in 𝓝 (x, u, l), (d y.1).Gate y.2
  gates : ∀ᶠ y in L ×ˢ 𝓝 (x, u, l), (di y.1 y.2.1).Gate y.2.2

end Stage

lemma pos_ne {p : V 3} (h : 0 < p 0) : p ≠ 0 :=
  fun e => h.ne' (congrFun e 0)

def scene (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) (M : ℝ) : Stage a :=
  ⟨g, r, s, P * M, 0⟩

lemma scene_time (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) (M u : ℝ) :
    (scene P g r s M).time u = P * (M * Real.log u) := by
  simp [Stage.time, scene, mul_assoc]

namespace Window

variable [InstantAPI] {Mi : ι → ℝ} {M c : ℝ}
variable (h : ZoomPlot k L Pi gi ri si P g r s x)
include h

lemma safe_end (hl : 0 < l.2 0) :
    ∀ᶠ y in (L ×ˢ (atBot : Filter ℝ)) ×ˢ 𝓝 (x, l),
      safeSpot (gi y.1.1 y.2.1) (ri y.1.1 y.2.1) (si y.1.1 y.2.1)
        (Pi y.1.1 y.2.1 * y.1.2) y.2.2 :=
  (slide (reidx h tendsto_fst) hl (sub_one_lt _) tendsto_snd).2

lemma origin_gate (hl : 0 < l.2 0) (hm : Tendsto Mi L (𝓝 M)) (hp : 0 < M) :
    ∀ᶠ y in L ×ˢ 𝓝 (x, (0 : ℝ), l),
      (scene (Pi y.1 y.2.1) (gi y.1 y.2.1) (ri y.1 y.2.1) (si y.1 y.2.1) (Mi y.1)).Gate y.2.2 := by
  let b := L ×ˢ 𝓝 (x, (0 : ℝ), l)
  let b' := b ⊓ 𝓟 {y | 0 < y.2.2.1}
  have z := tendsCAt_id (x := (x, (0 : ℝ), l)) (n := 0) (l := L)
  have i := (tendsto_fst.mono_left (show b' ≤ b from inf_le_left))
  have t : Tendsto (fun y => Mi y.1 * Real.log y.2.2.1) b' atBot :=
    Tendsto.pos_mul_atBot hp (hm.comp i) (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (z.snd.fst.tendsto.mono_left inf_le_left)
        (mem_inf_of_right (mem_principal_self _))))
  have q := ((i.prodMk t).prodMk ((z.fst.prodMk z.snd.snd).tendsto.mono_left inf_le_left))
  filter_upwards [eventually_inf_principal.mp (q.eventually (safe_end h hl)),
    (z.snd.snd.snd.apply 0).tendsto.eventually (lt_mem_nhds hl)] with y e p
  exact ⟨pos_ne p, fun _ => p, fun v => by rw [scene_time]; exact e v⟩

lemma origin_ham (hl : 0 < l.2 0) (hc : c < P x * bill a (r x))
    (hm : Tendsto Mi L (𝓝 M)) (hp : 0 < M) (hcm : ↑k + 3 < M * c) :
    TendsCAt (k+1 : ℕ) L
      (fun i y => (scene (Pi i y.1) (gi i y.1) (ri i y.1) (si i y.1) (Mi i)).H y.2)
      (fun _ => 0) (x, 0, l) := by
  have hf : Fade (k+1) L (fun i y => movingH (gi i y.2.1) (ri i y.2.1) (si i y.2.1)
      (Pi i y.2.1 * y.1) y.2.2) c (x, l) :=
    (slide (reidx h tendsto_fst) hl hc tendsto_snd).1
  have j := hf.origin hm hp (by push_cast; rarith [hcm])
  have Z := tendsCAt_id (x := (x, (0 : ℝ), l)) (n := (k+1 : ℕ)) (l := L)
  refine ((periodC h).fst'.mul
    ((Z.snd.fst.prodMk (Z.fst.prodMk Z.snd.snd)).andThen j)).congr
      (.of_forall fun y => ?_) (.of_forall fun _ => mul_zero _)
  rw [squeeze, Stage.H, scene_time]
  dsimp only [scene]
  split
  · rw [smul_eq_mul, mul_div_assoc, mul_assoc]
  · rw [mul_zero]

end Window

structure Deep (k a : ℕ) (P : ℝ) (r : Rates) (M : ℝ) : Prop where
  pos : 0 < M
  enough : ∃ c < P * bill a r, ↑k + 3 < M * c

lemma deep_exists {P : ℝ} {r : Rates} (hp : 0 < P) (hv : r.Valid a) (k : ℕ) :
    ∃ M, Deep k a P r M := by
  have t : 0 < P * bill a r :=
    mul_pos hp (mul_pos (mul_pos (by norm_num) (common_pos _)) hv.κ_pos)
  obtain ⟨c, c₀, c₁⟩ := exists_between t
  obtain ⟨M, m⟩ := exists_gt ((k + 3 : ℝ)/c)
  exact ⟨M, lt_trans (by positivity) m, c, c₁, (div_lt_iff₀ c₀).mp m⟩

namespace Window

variable [InstantAPI] {Mi : ι → ℝ} {M : ℝ}
variable (h : ZoomPlot k L Pi gi ri si P g r s x)
include h

theorem origin (hl : 0 < l.2 0) (hm : Tendsto Mi L (𝓝 M)) (d : Deep k a (P x) (r x) M) :
    Stage.Slide k L (fun i y => scene (Pi i y) (gi i y) (ri i y) (si i y) (Mi i))
      (fun y => scene (P y) (g y) (r y) (s y) M) x 0 l := by
  obtain ⟨_, c, m⟩ := d.enough
  exact ⟨replace_limit (origin_ham h hl c hm d.pos m)
      (origin_ham (limit h) hl c tendsto_const_nhds d.pos m),
    (tendsto_const_nhds.prodMk tendsto_id).eventually
      (origin_gate (limit h) hl tendsto_const_nhds d.pos),
    origin_gate h hl hm d.pos⟩

end Window

lemma cd_dil {n : ℕ∞ω} : ContDiff ℝ n (fun y : Rates × ℝ => y.1.dil y.2) :=
  contDiff_pi.mpr fun i =>
    (contDiff_snd.mul (contDiff_pi.mp (Rates.contDiff_speed.comp contDiff_fst) i)).exp

lemma cd_dilPhase {n : ℕ∞ω} :
    ContDiff ℝ n (fun y : Rates × ℝ × Phase => y.1.dilPhase y.2.1 y.2.2) := by
  unfold Rates.dilPhase
  simp_rw [← Rates.dil_neg]
  exact ((cd_dil.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul contDiff_snd.snd.fst).prodMk
    ((cd_dil.comp (contDiff_fst.prodMk contDiff_snd.fst.neg)).mul contDiff_snd.snd.snd)

lemma dilPhase_nonzero (hl : l.2 ≠ 0) (r : Rates) (t : ℝ) :
    (r.dilPhase t l).2 ≠ 0 := by
  intro e
  apply hl
  ext i
  have d : (r.dil t i)⁻¹ * l.2 i = 0 := congrFun e i
  exact (mul_eq_zero.mp d).resolve_left (inv_ne_zero (r.dil_pos t i).ne')

def scenePt (d : Stage a) (u : ℝ) (l : Phase) : V 4 :=
  tx (d.time u) (ofComoving d.r d.s (d.time u) l).1

namespace Window

variable [InstantAPI] {Mi : ι → ℝ} {M u : ℝ}
variable (h : ZoomPlot k L Pi gi ri si P g r s x)
include h

lemma velocity (t : ℝ) :
    TendsCAt (k+1 : ℕ) L
      (fun i y => field (gi i y.1) (ri i y.1) y.2 (si i y.1 y.2))
      (fun y => field (g y.1) (r y.1) y.2 (s y.1 y.2)) (x, t) := by
  have b := base h
  have a₂ : 2 ≤ a := by have := b.valid.large; omega
  have g' := (h.plot t).precomp (f := Prod.fst) (b := (x, t)) tendsCAt_fst
  exact tendsCAt_field a₂ tendsCAt_snd h.tends_r.fst' (h.tends_s t)
    (g'.tends.of_le (Nat.cast_le.mpr (by omega))) (b.good t).reg.sliced (b.good t).ok

theorem interior (hu : 0 < u) (hl : l.2 ≠ 0) (hm : Tendsto Mi L (𝓝 M))
    (hg : PlotAt (k+1 : ℕ) L gi g
      (x, scenePt (scene (P x) (g x) (r x) (s x) M) u l)) :
    Stage.Slide k L (fun i y => scene (Pi i y) (gi i y) (ri i y) (si i y) (Mi i))
      (fun y => scene (P y) (g y) (r y) (s y) M) x u l := by
  let t := (scene (P x) (g x) (r x) (s x) M).time u
  have Z := tendsCAt_id (x := (x, u, l)) (n := (k+1 : ℕ)) (l := L)
  have N := (Z.fst.andThen (periodC h)).mul (tendsCAt_const hm)
  have T := (tendsCAt_fixed (c := 0)).add (N.mul
    ((contDiffAt_snd.fst.log hu.ne').tendsCAt))
  have S := (Z.fst.prodMk T).andThen (h.tends_s t)
  have U := (Z.fst.prodMk T).andThen (velocity h t)
  have R := Z.fst.andThen h.tends_r
  have D := (R.prodMk (T.prodMk Z.snd.snd)).post cd_dilPhase.contDiffAt
  have pt := Z.fst.prodMk (tends_pt S T D.fst)
  have pos : ∀ᶠ y in 𝓝 (x, u, l), 0 < y.2.1 :=
    Z.snd.fst.contDiffAt.continuousAt.eventually (lt_mem_nhds hu)
  have nz : ∀ᶠ y in 𝓝 (x, u, l), y.2.2.2 ≠ 0 :=
    Z.snd.snd.snd.contDiffAt.continuousAt.eventually (eventually_ne_nhds hl)
  refine ⟨?_, ?_, ?_⟩
  · have G := tends_metric S T U D.fst Z.fst hg.tends
    have sg := sliced_metric ((base h).good t).ok hg.regular.self_of_nhds.sliced
      (u := field (g x) (r x) t (s x t))
      (x := ((r x).dilPhase t l).1)
    have H := (G.prodMk D.snd).post (cd_ham sg (dilPhase_nonzero hl _ _))
    have dot := (Z.snd.snd.snd.prodMk
      ((R.post Rates.contDiff_speed.contDiffAt).mul Z.snd.snd.fst)).post
      (contDiffAt_fst.dotProduct contDiffAt_snd)
    have w := (N.prodMk Z.snd.fst).post (contDiffAt_fst.div contDiffAt_snd hu.ne')
    refine (w.mul (H.sub dot)).congr ?_ ?_
    · filter_upwards [tendsto_snd.eventually pos] with y p
      exact (ite_eq_left p).symm
    · exact pos.mono fun _ p => (ite_eq_left p).symm
  · filter_upwards [pos, nz, pt.contDiffAt.continuousAt.eventually hg.regular] with y p n e
    exact ⟨n, fun h => (p.not_ge h).elim, fun _ => e⟩
  · filter_upwards [tendsto_snd.eventually pos, tendsto_snd.eventually nz,
      (tendsto_fst.prodMk pt.tendsto).eventually hg.eventually_regular] with y p n e
    exact ⟨n, fun h => (p.not_ge h).elim, fun _ => e⟩

end Window

/-! ## The two tail estimates via a common exponential fading criterion -/

structure Late (k : ℕ) (L : Filter ι)
    (Pi : ι → ℝ) (gi : ι → Met) (ri : ι → Rates) (si : ι → ℝ → Slot a)
    (c : ℝ) (l : Phase) : Prop where
  ready : ∀ᶠ i in L, Ready (Pi i) (gi i) (ri i) (si i)
  fade : Fade (k+1) L (fun i y => movingH (gi i) (ri i) (si i) y.1 y.2) c l
  safe : ∀ᶠ y in (L ×ˢ (atBot : Filter ℝ)) ×ˢ 𝓝 l,
    safeSpot (gi y.1.1) (ri y.1.1) (si y.1.1) y.1.2 y.2

namespace Window

variable [InstantAPI] (h : ZoomPlot k L Pi gi ri si P g r s x)
include h

lemma late (hl : 0 < l.2 0) {c : ℝ} (hc : c < bill a (r x)) :
    Late k L (fun i => Pi i x) (fun i => gi i x) (fun i => ri i x) (fun i => si i x) c l := by
  let l' := L ×ˢ (atBot : Filter ℝ)
  let D (i : ι × ℝ) := i.2 * (Pi i.1 x)⁻¹
  have p := (base h).pos
  have W : Tendsto (fun i => Pi i.1 x) l' (𝓝 (P x)) :=
    ((periodC h).tendsto_apply tendsto_const_nhds).comp tendsto_fst
  have hd : Tendsto D l' atBot :=
    tendsto_snd.atBot_mul_pos (inv_pos.mpr p) (W.inv₀ p.ne')
  have e : ∀ᶠ i in l', Pi i.1 x ≠ 0 ∧ Pi i.1 x * D i = i.2 := by
    filter_upwards [W.eventually (eventually_ne_nhds p.ne')] with i ne
    exact ⟨ne, by unfold D; rw [mul_left_comm, mul_inv_cancel₀ ne, mul_one]⟩
  obtain ⟨c', hc', hc''⟩ := exists_between (mul_lt_mul_of_pos_left hc p)
  obtain ⟨G, S⟩ := slide (reidx h tendsto_fst) hl hc'' hd
  refine ⟨(tendsto_id.prodMk tendsto_const_nhds).eventually h.eventually_ready, ?_, ?_⟩
  · have Z := tendsCAt_id (x := ((0 : ℝ), l)) (n := (k+1 : ℕ)) (l := l')
    have Y := (Z.fst.mul (tendsCAt_const (W.inv₀ p.ne'))).prodMk
      ((tendsCAt_fixed (c := x)).prodMk Z.snd)
    have C := Real.tendsto_exp_atBot.comp
      (hd.atBot_mul_pos (sub_pos.mpr hc') (tendsto_const_nhds.sub (W.mul_const c)))
    rw [show ((0 : ℝ), x, l) = (0*(P x)⁻¹, x, l) by rw [zero_mul]] at G
    refine ((tendsCAt_const C).mul (Y.andThen G)).congr ?_ (.of_forall fun _ => zero_mul _)
    filter_upwards [tendsto_fst.eventually e] with ⟨i, t, p⟩ ei
    simp only [Function.comp_apply, smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_add, mul_add, ei.2,
      mul_left_comm (Pi i.1 x), mul_inv_cancel₀ ei.1, mul_one]
    congr 2
    rarith [ei.2 * c]
  · filter_upwards [tendsto_fst.eventually e,
      (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)).eventually S]
      with ⟨i, p⟩ ei g
    simpa only [ei.2] using g

end Window

end

open Zoom.Extensions

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Filter ι} {x : E} {k : ℕ}
variable {a : ℕ} {l : Phase}
    {Pi : ι → ℝ} {gi : ι → Met} {ri : ι → Rates} {si : ι → ℝ → Slot a}
    {T bi : ι → ℝ} {b c : ℝ}

lemma fade_of_bound {fi : ι → ℝ × E → F} {C : ℝ} (hc : c < b)
    (h : ∀ᶠ y in L ×ˢ ((atBot : Filter ℝ) ×ˢ 𝓝 x),
      ContDiffAt ℝ k (fi y.1) y.2 ∧
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fi y.1) y.2‖ ≤ C * Real.exp (y.2.1 * b)) :
    Fade k L fi c x := by
  let v := (L ×ˢ (atBot : Filter ℝ)) ×ˢ 𝓝 ((0 : ℝ), x)
  have t : Tendsto (fun y => y.1.2) v atBot := tendsto_snd.comp tendsto_fst
  have z : Tendsto (fun y => y.2.1) v (𝓝 0) := continuousAt_fst.tendsto.comp tendsto_snd
  have g := ((tendsto_fst.comp tendsto_fst).prodMk
    ((t.atBot_add z).prodMk (continuousAt_snd.tendsto.comp tendsto_snd))).eventually h
  let shift (i : ι × ℝ) (u : ℝ × E) := fi i.1 (i.2+u.1, u.2)
  have S : ∀ᶠ y in v, ContDiffAt ℝ k (shift y.1) y.2 :=
    g.mono fun _ h =>
      ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd).followZ h.1
  refine ⟨contDiffAt_const, fun hm _ => S.mono fun _ h =>
    contDiffAt_const.fun_smul (h.of_le hm), fun j hj => ?_⟩
  have R := (Real.tendsto_exp_atBot.comp
    ((t.atBot_mul_pos (sub_pos.mpr hc) tendsto_const_nhds).atBot_add
      (z.mul_const b))).const_mul C
  rw [mul_zero] at R
  rw [iteratedFDeriv_fun_zero]
  refine squeeze_zero_norm' ?_ R
  filter_upwards [g, S] with ⟨i, u⟩ hi si
  change ‖iteratedFDeriv ℝ j (Real.exp (-i.2*c) • shift i) u‖ ≤ C * Real.exp _
  have ds : iteratedFDeriv ℝ j (shift i) u =
      iteratedFDeriv ℝ j (fi i.1) (i.2 + u.1, u.2) := by
    have p (w : ℝ × E) : (i.2, (0 : E)) + w = (i.2 + w.1, w.2) := Prod.ext rfl (zero_add _)
    simpa only [shift, p] using
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fi i.1) j (i.2, 0) u
  rw [iteratedFDeriv_const_smul_apply (si.of_le hj), norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ds]
  refine (mul_le_mul_of_nonneg_left (hi.2 _ (Nat.cast_le.mp hj)) (Real.exp_pos _).le).trans ?_
  dsimp only
  rw [mul_left_comm, ← Real.exp_add]
  exact le_of_eq (by congr 2; rarith)

lemma late_of_bounds (h : TailBounds k L Pi gi ri si b l) (hc : c < b) :
    Late k L Pi gi ri si c l :=
  ⟨h.ready, h.bound.elim fun C g => fade_of_bound
     (fi := fun i => Function.uncurry (movingH (gi i) (ri i) (si i))) (C := C) hc g,
   ((tendsto_fst.comp tendsto_fst).prodMk
    ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd)).eventually h.regular⟩

def lag (f : ℝ × E → F) (T b : ℝ) (z : ℝ × E) :=
  Real.exp (-T*b) • f (T+z.1, z.2)

lemma Fade.delay {fi : ι → ℝ × E → F} (h : Fade k L fi c x)
    (hc : b < c) (hb : Tendsto bi L (𝓝 b)) (ht : Tendsto T L atBot)
    {J : Type} {M : Filter J} {D : J → ℝ} {e : J → ι}
    (he : Tendsto e M L) (hd : Tendsto (fun j => T (e j)+D j) M atBot) :
    TendsCAt k M
      (fun j z => Real.exp (-D j*c) • lag (fi (e j)) (T (e j)) (bi (e j)) (D j+z.1, z.2))
      (fun _ => 0) (0, x) := by
  have g := TendsCAt.reindex h (he.prodMk hd)
  have w := (Real.tendsto_exp_atBot.comp (ht.atBot_mul_pos (sub_pos.mpr hc)
    (tendsto_const_nhds.sub hb))).comp he
  refine ((tendsCAt_const w).smul g).congr (.of_forall fun _ => ?_)
    (.of_forall fun _ => smul_zero _)
  simp only [lag, smul_smul, Function.comp_apply, ← Real.exp_add, add_assoc]
  congr 2; rarith

lemma Fade.squeezed {fi : ι → ℝ × E → F} (h : Fade k L fi c x)
    (hc : b < c) (hb : Tendsto bi L (𝓝 b)) (ht : Tendsto T L atBot)
    {N : ℝ} (hn : 0 < N) (hs : k + (2 : ℝ) < N*c) {u : ℝ} (hu : 0 ≤ u) :
    TendsCAt k L (fun i => squeeze N (lag (fi i) (T i) (bi i)))
      (fun _ => 0) (u, x) := by
  rcases eq_or_lt_of_le hu with rfl | hu
  · have hf : Fade k L (fun i => lag (fi i) (T i) (bi i)) c x :=
      h.delay hc hb ht tendsto_fst ((ht.comp tendsto_fst).atBot_add_atBot tendsto_snd)
    exact hf.origin tendsto_const_nhds hn hs
  let D := N * Real.log u
  have hf := h.delay hc hb ht (e := id) (D := fun _ => D) tendsto_id
    (ht.atBot_add tendsto_const_nhds)
  have U := tendsCAt_id (n := k) (x := (u, x)) (l := L)
  have a : ContDiffAt ℝ k (fun y : ℝ × E => N * Real.log y.1 - D) (u, x) :=
    (contDiffAt_const.mul (contDiffAt_fst.log hu.ne')).sub contDiffAt_const
  rw [show ((0 : ℝ), x) = (N * Real.log u - D, x) by rw [show N * Real.log u = D from rfl, sub_self]]
    at hf
  have g := ((tendsCAt_fixed (c := (Real.exp (-D*c))⁻¹))).smul
    ((a.tendsCAt.prodMk U.snd).andThen hf)
  have B : ContDiffAt ℝ k (fun y : ℝ × E => N / y.1) (u, x) :=
    contDiffAt_const.div contDiffAt_fst hu.ne'
  refine (B.tendsCAt.smul g).congr ?_ (.of_forall fun _ => by simp)
  filter_upwards [U.fst.tendsto.eventually (lt_mem_nhds hu)] with z hz
  dsimp only [id]
  rw [inv_smul_smul₀ (Real.exp_ne_zero _), add_sub_cancel, squeeze, ite_eq_left hz]

theorem Late.weighted (h : Late k L Pi gi ri si c l)
    (hc : b < c) (hb : Tendsto bi L (𝓝 b)) (ht : Tendsto T L atBot)
    {N : ℝ} (hn : 0 < N) (hs : k + (3 : ℝ) < N*c) {u : ℝ} (hu : 0 ≤ u) :
    TendsCAt (k+1 : ℕ) L
      (fun i z => Real.exp (-T i*bi i) * Stage.H ⟨gi i, ri i, si i, N, T i⟩ z)
      (fun _ => 0) (u, l) := by
  refine (h.fade.squeezed hc hb ht hn (by push_cast; rarith [hs]) hu).congr
    (.of_forall fun _ => ?_) (.refl ..)
  simp only [squeeze, Stage.H, Stage.time, lag, smul_eq_mul]
  split
  · exact mul_left_comm ..
  · exact (mul_zero _).symm

theorem Late.gate (h : Late k L Pi gi ri si c l)
    (hl : 0 < l.2 0) (ht : Tendsto T L atBot) {N : ℝ} (hn : 0 < N)
    {u : ℝ} :
    ∀ᶠ y in L ×ˢ 𝓝 (u, l), Stage.Gate ⟨gi y.1, ri y.1, si y.1, N, T y.1⟩ y.2 := by
  let V := L ×ˢ 𝓝 (u, l)
  let V' := V ⊓ 𝓟 {y | 0 < y.2.1}
  have i : Tendsto Prod.fst V' L := tendsto_fst.mono_left inf_le_left
  have Z := tendsCAt_id (n := 0) (x := (u, l)) (l := L)
  have t : Tendsto (fun y => T y.1 + N * Real.log y.2.1) V' atBot := by
    refine tendsto_atBot_mono' V' ?_ ((ht.comp i).atBot_add
      (tendsto_const_nhds (x := N * Real.log (u+1))))
    refine eventually_inf_principal.mpr ?_
    filter_upwards [Z.fst.tendsto.eventually (gt_mem_nhds (lt_add_one u))] with y d pos
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log pos d.le) hn.le)
  have p := (Z.snd.snd.apply 0).tendsto.eventually (lt_mem_nhds hl)
  have q := ((i.prodMk t).prodMk (Z.snd.tendsto.mono_left inf_le_left)).eventually h.safe
  filter_upwards [p, eventually_inf_principal.mp q] with y a b
  exact ⟨pos_ne a, fun _ => a, b⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Zoom
