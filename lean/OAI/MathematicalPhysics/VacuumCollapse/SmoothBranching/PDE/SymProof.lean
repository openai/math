module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.GalerkinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Perturbative solvability for symmetric systems

Apply the Galerkin existence theorem to a system recentered on the
comparison field. The Sobolev composition estimates yield the required
bounds on coefficients; bootstrapping the equation gives the time derivatives.

To prove persistence of smoothness:
Prolong to a system for the spatial gradient. The prolonged system is
semilinear (top coefficients independent of the unknown); prolonging a
semilinear system yields an inhomogeneous linear system.
Use existence and uniqueness to upgrade the regularity of the solution to
the linear system. This gives a one-derivative gain for the original system;
iterate.

This completes the proof of `SymAPI`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed

section
namespace SymSystem
open SmoothBranching.Extensions

local notation "Y" => Fin 4 → ℝ
local notation "X" => Fin 3 → ℝ

abbrev Triple (E : Type) := Fin 3 → E

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (S : SymSystem P E)

section Solve

/-! ## Recentring -/

section

/-- Right hand side, as a function of state and spatial gradient. -/
def rhs (z : (P × E) × Triple E) : E :=
  (∑ i, S.A i z.1 (z.2 i)) + S.F z.1

lemma rhs_zero (z : P × E) : S.rhs (z, 0) = S.F z := by
  simp [rhs]

lemma smooth_rhs : ContDiffOn ℝ ∞ S.rhs (Prod.fst ⁻¹' S.dom) := by
  refine ContDiffOn.add (ContDiffOn.sum fun i _ => ?_) (S.smooth_F.comp
    contDiffOn_fst (mapsTo_preimage _ _))
  exact ((S.smooth_A i).comp contDiffOn_fst (mapsTo_preimage _ _)).clm_apply
    ((contDiff_apply ℝ E i).comp_contDiffOn contDiffOn_snd)

/-- Shift the state by a comparison value. -/
def shift (z : ((P × E) × Triple E) × E) : P × E :=
  (z.1.1.1, z.1.1.2 + z.2)

lemma smooth_shift : ContDiff ℝ ∞ (shift (P := P) (E := E)) :=
  contDiff_fst.fst.fst.prodMk (contDiff_fst.fst.snd.add contDiff_snd)

/-- System centered on a comparison field, adding the comparison field and
its spatial gradient to the parameter slots. -/
def recenter : SymSystem ((P × E) × Triple E) E where
  dom := shift ⁻¹' S.dom
  A i z := S.A i (shift z)
  F z := S.rhs (shift z, z.1.2)
  open_dom := S.open_dom.preimage smooth_shift.continuous
  smooth_A i := (S.smooth_A i).comp smooth_shift.contDiffOn (mapsTo_preimage _ _)
  smooth_F := S.smooth_rhs.comp
    (smooth_shift.prodMk contDiff_fst.snd).contDiffOn (fun _ h => h)
  sym := by
    obtain ⟨B, hB, h⟩ := S.sym
    exact ⟨B, hB, fun i _ hz => h i _ hz⟩

def D (u : Y → E) (y : Y) : Triple E :=
  fun i => pd i.succ u y

/-- Residual normalized by subtracting the residual at zero state. -/
def lhs (S : SymSystem P E) (p : Y → P) (u : Y → E) (y : Y) : E :=
  S.resid p u y + S.F (p y, 0)

variable (p : Y → P) {u v : Y → E} {y : Y}

lemma resid_eq (u : Y → E) (y : Y) :
    S.resid p u y = pd 0 u y - S.rhs ((p y, u y), D u y) :=
  sub_sub _ _ _

lemma resid_add (hv : DifferentiableAt ℝ v y) (hu : DifferentiableAt ℝ u y) :
    S.resid p (v + u) y =
      S.recenter.lhs (fun z => ((p z, v z), D v z)) u y + S.resid p v y := by
  simp only [lhs, recenter, resid, rhs, shift, D, pd_add hv hu, Pi.add_apply, add_zero,
    map_add, Finset.sum_add_distrib]
  abel

end

/-! ## Spatial estimates and Galerkin -/

open Metric

variable {K : Set P} {m : ℕ} {a b τ : ℝ}

lemma nat_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma succ_le_infty (n : ℕ) : (n : ℕ∞ω) + 1 ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma tube (hK : IsCompact K) (hK₀ : ∀ p ∈ K, (p, 0) ∈ S.dom) :
    ∃ ε > 0, K ×ˢ closedBall 0 ε ⊆ S.dom := by
  have h : K ×ˢ ({0} : Set E) ⊆ S.dom := by
    rintro ⟨p, v⟩ ⟨hp, rfl : v = 0⟩
    exact hK₀ p hp
  obtain ⟨_, _, _, hv, hi, hj, hh⟩ := generalized_tube_lemma hK isCompact_singleton S.open_dom h
  obtain ⟨ε, hε, he⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hj (mem_singleton 0)))
  exact ⟨ε, hε, (prod_mono hi he).trans hh⟩

def phase (p : Y → P) (u : Y → E) (y : Y) : (P × E) × Triple E :=
  ((p y, u y), fun i => spd i u y)

/-- RHS for the forced equation, using spatial-only derivatives. -/
def drift (p : Y → P) (g u : Y → E) (y : Y) : E :=
  (S.rhs (phase p u y) - S.F (p y, 0)) + g y

lemma lhs_of_hasDeriv {p : Y → P} {u g : Y → E} {t : ℝ} {x : X}
    (hu : DifferentiableAt ℝ u (tx t x))
    (ht : HasDerivAt (fun s => slice u s x) (S.drift p g u (tx t x)) t) :
    S.lhs p u (tx t x) = g (tx t x) := by
  have he : phase p u (tx t x) = ((p (tx t x), u (tx t x)), D u (tx t x)) := by
    refine Prod.ext rfl (funext fun i => ?_)
    change spd i u (tx t x) = _
    rw [spd, sp_tx, tx_zero]
    exact pd_tx_right hu i
  rw [lhs, resid_eq, (hasDerivAt_tx_left hu).unique ht, drift, he]
  abel

section

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

lemma slice_estimates (hm : 4 ≤ m) (hK : IsCompact K)
    (hK₀ : ∀ p ∈ K, (p, 0) ∈ S.dom) (B : ℝ) :
    ∃ ρ > 0, ∃ M ≥ (1 : ℝ), ∀ p : X → P, HBall m p B → (∀ x, p x ∈ K) →
      ∀ r ≤ ρ, ∀ v : X → E, HBall m v r →
      (∀ x, (p x, v x) ∈ S.dom) ∧
      (∀ i, HBall m (fun x => S.A i (p x, v x)) M) ∧
      HBall m (fun x => S.F (p x, v x) - S.F (p x, 0)) (M * r) := by
  obtain ⟨ε, hε, hKε⟩ := S.tube hK hK₀
  let W := K ×ˢ closedBall (0 : E) ε
  have hW : IsCompact W := hK.prod (isCompact_closedBall _ _)
  let ρ := ε / embConst
  let R := max B ρ
  have hw z (hz : z ∈ W) := S.open_dom.mem_nhds (hKε hz)
  obtain ⟨C, -, hC⟩ := comp_lip_estimate hm hW
    (fun z hz => (S.smooth_F.contDiffAt (hw z hz)).of_le (succ_le_infty m)) R
  have h : ∀ᶠ M in atTop, ∀ i, ∀ f, HBall m f R → (∀ x, f x ∈ W) →
      HBall m (fun x => S.A i (f x)) M := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨d, -, hd⟩ := comp_compact_estimate hm hW
      (fun z hz => ((S.smooth_A i).contDiffAt (hw z hz)).of_le (nat_le_infty m)) R
    exact (eventually_ge_atTop d).mono fun _ hM _ hf hw' => (hd hf hw').mono hM
  obtain ⟨M, hM, hCM, hA⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop C).and h)).exists
  refine ⟨ρ, div_pos hε embConst_pos, M, hM, fun p hp hpK r hr v hv => ?_⟩
  have hvε x : v x ∈ closedBall 0 ε := by
    rw [mem_closedBall, dist_zero_right]
    exact (hv.norm_le (by omega) x).trans ((le_div_iff₀' embConst_pos).mp hr)
  have hpR := hp.mono (show B ≤ R from le_max_left ..)
  have hf := hpR.prodMk_same (hv.mono (hr.trans (le_max_right ..)))
  have hfW x : (p x, v x) ∈ W := ⟨hpK x, hvε x⟩
  refine ⟨fun x => hKε (hfW x), fun i => hA i _ hf hfW, ?_⟩
  refine (hC hf (hpR.prodMk_same (HBall.zero.mono hpR.nonneg)) hfW
    (fun x => ⟨hpK x, mem_closedBall_self hε.le⟩) ?_).mono
    (mul_le_mul_of_nonneg_right hCM hv.nonneg)
  rw [show (fun x => (p x, v x)) - (fun x => (p x, 0)) = fun x => (0, v x) by
    ext <;> simp]
  exact (HBall.zero.mono hv.nonneg).prodMk_same hv

/-- Solve with small data and forcing, with estimates at the level of spatial slices. -/
lemma solve_slices [GalerkinAPI] (hm : 8 ≤ m) (hτ : τ ∈ Ioo a b)
    (hK : IsCompact K) (hK₀ : ∀ p ∈ K, (p, 0) ∈ S.dom) (B : ℝ) :
    ∃ η > 0, ∃ C > 0, ∀ p : Y → P, HSlab m (Ioo a b) p B →
      MapsTo p (slab (Ioo a b)) K →
      ∀ δ ≤ η, ∀ (d : X → E) (g : Y → E),
      HBall m d δ → HSlab m (Ioo a b) g δ →
      ∃ u : Y → E, slice u τ = d ∧ ∀ t ∈ Ioo a b,
        HBall m (slice u t) (C * δ) ∧
        ∀ x, HasDerivAt (fun s => slice u s x) (S.drift p g u (tx t x)) t := by
  obtain ⟨ρ, hρ, M, hM, he⟩ := S.slice_estimates (by omega : 4 ≤ m) hK hK₀ B
  obtain ⟨Q, hQ, hs⟩ := S.sym
  obtain ⟨C, hC, solve⟩ := GalerkinAPI.galerkin Q hQ m hm (b - a) M
    (sub_nonneg.mpr (hτ.1.trans hτ.2).le) (zero_le_one.trans hM)
  refine ⟨ρ / C, div_pos hρ hC, C, hC, fun p hp hpK δ hδ d g hd hg => ?_⟩
  let A t (v : X → E) i x := S.A i (p (tx t x), v x)
  let F t (v : X → E) x :=
    S.F (p (tx t x), v x) - S.F (p (tx t x), 0) + g (tx t x)
  have est t (ht : t ∈ Ioo a b) :=
    he _ (hp.ball t ht) (fun x => hpK (x := tx t x) ht)
  -- Pointwise-topology continuity in time and state field.
  let R := Ioo a b ×ˢ {v : X → E | HBall m v ρ}
  have ct (x : X) : ContinuousOn (fun z => tx z.1 x) R :=
    (continuous_fst.tx continuous_const).continuousOn
  have cp x : ContinuousOn (fun z => p (tx z.1 x)) R :=
    hp.continuousOn.comp (ct x) fun _ hz => hz.1
  have cpv x : ContinuousOn (fun z => (p (tx z.1 x), z.2 x)) R :=
    (cp x).prodMk ((continuous_apply x).comp continuous_snd).continuousOn
  have mpv x : MapsTo (fun z => (p (tx z.1 x), z.2 x)) R S.dom :=
    fun z hz => (est z.1 hz.1 ρ le_rfl _ hz.2).1 x
  have cA : ContinuousOn (Function.uncurry A) R := continuousOn_pi.mpr fun i =>
    continuousOn_pi.mpr fun x => (S.smooth_A i).continuousOn.comp (cpv x) (mpv x)
  have cF : ContinuousOn (Function.uncurry F) R := by
    refine continuousOn_pi.mpr fun x => ?_
    have mp x : MapsTo (fun z => (p (tx z.1 x), 0)) R S.dom :=
      fun z hz => hK₀ _ (hpK (x := tx z.1 x) hz.1)
    have hc := S.smooth_F.continuousOn
    exact ((hc.comp (cpv x) (mpv x)).sub
      (hc.comp ((cp x).prodMk continuousOn_const) (mp x))).add
        (hg.continuousOn.comp (ct x) fun _ hz => hz.1)
  -- Existence; repackage in spacetime coordinates.
  obtain ⟨w, hwτ, hw⟩ := solve a τ b δ ρ hτ le_rfl hd.nonneg
    ((le_div_iff₀' hC).mp hδ) A F cA cF (by
      intro t ht r hr v hv
      obtain ⟨hdom, hA, hF⟩ := est t ht r hr v hv
      refine ⟨fun i x => hs i _ (hdom x), hA, (hF.add (hg.ball t ht)).mono ?_⟩
      rw [add_comm δ, mul_add]
      exact add_le_add le_rfl (le_mul_of_one_le_left hd.nonneg hM)) d hd
  let u (y : Y) := w (y 0) (sp y)
  have hu (t) : slice u t = w t := funext fun x => by
    simp only [slice_apply, u, tx_zero, sp_tx]
  refine ⟨u, (hu τ).trans hwτ, fun t ht => ?_⟩
  simp only [hu]
  refine ⟨(hw t ht).1, fun x => ?_⟩
  have hx : u (tx t x) = w t x := congrFun (hu t) x
  simp only [drift, rhs, phase, spd, sp_tx, tx_zero, hu, hx, add_sub_assoc, add_assoc]
  exact (hw t ht).2 x

end

/-! ## Full estimates -/

variable {ι : Type} {l : Filter ι} {δ : ι → ℝ}

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

lemma comp_perturb {k : ℕ} {I : Set ℝ} {u v : ι → Y → P}
    {U : Set P} {f : P → E}
    (hI : IsOpen I) (hm : k + 4 ≤ m)
    (hδ : Tendsto δ l (𝓝 0))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hv : Good (HMixed m k I) l v)
    (hvK : ∀ᶠ i in l, MapsTo (v i) (slab I) K)
    (huv : OK (HMixed m k I) l (fun i => u i - v i) δ) :
    OK (HMixed m k I) l (fun i y => f (u i y) - f (v i y)) δ := by
  obtain ⟨_, hL, hKL, hLU, huL⟩ := huv.m_mapsTo hδ (by omega) hK hU hKU hvK
  have hu : Good (HMixed m k I) l u :=
    ((huv.good hδ).add hv).congr (.of_forall fun _ => sub_add_cancel _ _)
  exact hu.m_comp_sub hv huv hI hm hL
    (fun _ hx => (hf.contDiffAt (hU.mem_nhds (hLU hx))).of_le (succ_le_infty _))
    huL (hvK.mono fun _ hi => fun _ hy => hKL (hi hy))

variable {p : ι → Y → P} {g : ι → Y → E}

lemma drift_estimate {k : ℕ} (hm : k + 7 ≤ m)
    (hδ : Tendsto δ l (𝓝 0)) (hK : IsCompact K)
    (hK₀ : ∀ p ∈ K, (p, 0) ∈ S.dom)
    (hp : Good (HFull m (Ioo a b)) l p)
    (hpK : ∀ᶠ i in l, MapsTo (p i) (slab (Ioo a b)) K)
    (hg : OK (HFull m (Ioo a b)) l g δ)
    {u : ι → Y → E} (hu : OK (HMixed m k (Ioo a b)) l u δ) :
    OK (HMixed (m - 1) k (Ioo a b)) l (fun i => S.drift (p i) (g i) (u i)) δ := by
  let v i y : (P × E) × Triple E := ((p i y, 0), 0)
  have hv : Good (HMixed (m - 1) k (Ioo a b)) l v :=
    ((hp.m_lower (by omega) (by omega)).m_prodMk OK.good_zero).m_prodMk OK.good_zero
  have hd : OK (HMixed (m - 1) k (Ioo a b)) l
      (fun i => phase (p i) (u i) - v i) δ := by
    change OK _ l (fun i y =>
      ((p i y - p i y, u i y - 0), (fun j => spd j (u i) y) - (0 : Triple E))) δ
    simp only [sub_self, sub_zero]
    exact ((OK.zero hu.nonneg).m_prodMk (hu.m_lower (by omega) le_rfl)).m_prodMk
      (OK.m_pi fun j => hu.m_spd isOpen_Ioo (by omega) j)
  let L := (K ×ˢ ({0} : Set E)) ×ˢ ({0} : Set (Triple E))
  have hL : IsCompact L := (hK.prod isCompact_singleton).prod isCompact_singleton
  have hLU : L ⊆ Prod.fst ⁻¹' S.dom := by
    rintro ⟨⟨z, w⟩, _⟩ ⟨⟨hz, rfl : w = 0⟩, -⟩
    exact hK₀ z hz
  have he := comp_perturb isOpen_Ioo (by omega) hδ hL
    (S.open_dom.preimage continuous_fst) hLU S.smooth_rhs hv
    (hpK.mono fun _ hi => fun _ hy => ⟨⟨hi hy, rfl⟩, rfl⟩) hd
  simp only [v, rhs_zero] at he
  exact he.add (hg.m_lower (by omega) (by omega))

variable {d : ι → X → E}

/-- Small data existence (perturbation of zero), with full estimates. -/
lemma solve_zero [GalerkinAPI] (hm : 8 ≤ m) (hτ : τ ∈ Ioo a b)
    (hK : IsCompact K) (hK₀ : ∀ p ∈ K, (p, 0) ∈ S.dom)
    (hp : Good (HFull m (Ioo a b)) l p)
    (hpK : ∀ᶠ i in l, MapsTo (p i) (slab (Ioo a b)) K)
    (hδ : Tendsto δ l (𝓝 0)) (hd : OK (HBall m) l d δ)
    (hg : OK (HFull m (Ioo a b)) l g δ) :
    ∃ u, OK (HFull m (Ioo a b)) l u δ ∧ ∀ᶠ i in l, slice (u i) τ = d i ∧
      EqOn (S.lhs (p i) (u i)) (g i) (slab (Ioo a b)) := by
  obtain ⟨B, -, hB⟩ := hp.bound
  obtain ⟨η, hη, C, hC, hc⟩ := S.solve_slices hm hτ hK hK₀ B
  obtain ⟨M, hM, hdg⟩ := hd.bound₂ hg
  have hsmall : ∀ᶠ i in l, M * δ i ≤ η :=
    (hδ.const_mul M).eventually (ge_mem_nhds (by rwa [mul_zero]))
  have hex : ∀ᶠ i in l, ∃ u, HSlab m (Ioo a b) u (C * M * δ i) ∧ slice u τ = d i ∧
      ∀ t ∈ Ioo a b, ∀ x,
        HasDerivAt (fun s => slice u s x) (S.drift (p i) (g i) u (tx t x)) t := by
    filter_upwards [hB, hpK, hsmall, hdg] with i hi hiK hiη hdgi
    obtain ⟨u, huτ, hu⟩ := hc _ hi.hSlab hiK _ hiη _ _ hdgi.1 hdgi.2.hSlab
    rw [mul_assoc]
    refine ⟨u, HSlab.of_slice (by omega) (hu τ hτ).1.nonneg (fun t ht => (hu t ht).1)
      (fun x t ht => ((hu t ht).2 x).continuousAt.continuousWithinAt),
      huτ, fun t ht => (hu t ht).2⟩
  obtain ⟨u, hu⟩ := Filter.skolem.mp hex
  have hu0 : OK (HSlab m (Ioo a b)) l u δ := ⟨_, mul_pos hC hM, hu.mono fun _ hi => hi.1⟩
  have hu1 := hu0.s_bootstrap (V := fun i => S.drift (p i) (g i) (u i)) isOpen_Ioo
    (hu.mono fun _ hi => hi.2.2) (fun _ hk => S.drift_estimate hk hδ hK hK₀ hp hpK hg)
  refine ⟨u, hu1, ?_⟩
  filter_upwards [hu, hu1.m_diff (by omega)] with i hi hdiff
  refine ⟨hi.2.1, eqOn_slab_iff.mpr fun t ht => funext fun x => ?_⟩
  exact S.lhs_of_hasDeriv (hdiff (tx t x) ht) (hi.2.2 t ht x)

lemma D_ok {u : ι → Y → E}
    (hu : OK (HFull (m + 1) (Ioo a b)) l u δ) (hm : 6 ≤ m) :
    OK (HFull m (Ioo a b)) l (fun i => D (u i)) δ :=
  OK.m_pi fun j => hu.f_pd isOpen_Ioo (by omega) j.succ

/-- Perturbative solvability about comparison fields with one more derivative. -/
theorem solve [GalerkinAPI] (hm : 8 ≤ m) (hτ : τ ∈ Ioo a b)
    {K : Set (P × E)} (hK : IsCompact K) (hK' : K ⊆ S.dom) {v : ι → Y → E}
    (hp : Good (HFull m (Ioo a b)) l p)
    (hv : Good (HFull (m + 1) (Ioo a b)) l v)
    (hpv : ∀ᶠ i in l, ∀ y ∈ slab (Ioo a b), (p i y, v i y) ∈ K)
    (hδ : Tendsto δ l (𝓝 0))
    (hd : OK (HBall m) l (fun i => d i - slice (v i) τ) δ)
    (hg : OK (HFull m (Ioo a b)) l (fun i => g i - S.resid (p i) (v i)) δ) :
    ∃ u : ι → Y → E, OK (HFull m (Ioo a b)) l (fun i => u i - v i) δ ∧
      ∀ᶠ i in l, slice (u i) τ = d i ∧
        EqOn (S.resid (p i) (u i)) (g i) (slab (Ioo a b)) := by
  let q i y := ((p i y, v i y), D (v i) y)
  have hD := D_ok hv (by omega)
  have hq : Good (HFull m (Ioo a b)) l q :=
    (hp.m_prodMk (hv.f_lower m.le_succ)).m_prodMk hD
  obtain ⟨L, hL, hDL⟩ := hD.m_compact (by omega)
  have hqK : ∀ᶠ i in l, MapsTo (q i) (slab (Ioo a b)) (K ×ˢ L) :=
    (hpv.and hDL).mono fun _ hi => fun _ hy => ⟨hi.1 _ hy, hi.2 hy⟩
  have hKL : ∀ z ∈ K ×ˢ L, (z, 0) ∈ S.recenter.dom := by
    intro z hz
    change (z.1.1, z.1.2 + 0) ∈ S.dom
    rw [add_zero]
    exact hK' hz.1
  obtain ⟨w, hw, he⟩ :=
    S.recenter.solve_zero hm hτ (hK.prod hL) hKL hq hqK hδ hd hg
  refine ⟨fun i => v i + w i, hw.congr (.of_forall fun _ => (add_sub_cancel_left ..).symm), ?_⟩
  filter_upwards [he, hv.m_diff (by omega), hw.m_diff (by omega)] with i hei hv' hw'
  constructor
  · change slice (v i) τ + slice (w i) τ = _
    rw [hei.1, add_sub_cancel]
  · intro y hy
    rw [S.resid_add _ (hv' y hy) (hw' y hy)]
    change S.recenter.lhs (q i) (w i) y + _ = _
    rw [hei.2 hy, Pi.sub_apply, sub_add_cancel]

end Solve

/-! ## Prolongation -/

section

variable (E) in
open ContinuousLinearMap in
def diagLift : (E →L[ℝ] E) →L[ℝ] Triple E →L[ℝ] Triple E :=
  (piEquivL ℝ (Triple E) (fun _ : Fin 3 => E)).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (compL ℝ (Triple E) E E).flip (proj i))

lemma diagLift_apply (A : E →L[ℝ] E) (v : Triple E) (i : Fin 3) :
    diagLift E A v i = A (v i) := rfl

lemma diagLift_sym {B : E →L[ℝ] E →L[ℝ] ℝ} {A : E →L[ℝ] E} (h : IsSym B A) :
    IsSym (piEnergy (Fin 3) B) (diagLift E A) := by
  intro v w
  simp only [piEnergy_apply, diagLift_apply, h _ _]

def prolongF (z : ((P × E) × Triple P) × Triple E) (j : Fin 3) : E :=
  (∑ i, fderiv ℝ (S.A i) z.1.1 (z.1.2 j, z.2 j) (z.2 i)) +
  fderiv ℝ S.F z.1.1 (z.1.2 j, z.2 j)

lemma smooth_prolongF :
    ContDiffOn ℝ ∞ S.prolongF ((fun z => z.1.1) ⁻¹' S.dom) := by
  let s := {z : ((P × E) × Triple P) × Triple E | z.1.1 ∈ S.dom}
  have hu : ContDiffOn ℝ ∞ (fun z => z.1.1) s := contDiffOn_fst.fst
  have hZ (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => z.2 i) s :=
    (contDiff_apply ℝ E i).comp_contDiffOn contDiffOn_snd
  refine contDiffOn_pi.2 fun j => ?_
  have hV : ContDiffOn ℝ ∞ (fun z => (z.1.2 j, z.2 j)) s :=
    ((contDiff_apply ℝ P j).comp_contDiffOn contDiffOn_fst.snd).prodMk (hZ j)
  have hi : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  refine ContDiffOn.add (ContDiffOn.sum fun i _ => ?_)
    (((S.smooth_F.fderiv_of_isOpen S.open_dom hi).comp hu (fun _ h => h)).clm_apply hV)
  exact ((((S.smooth_A i).fderiv_of_isOpen S.open_dom hi).comp hu
    (fun _ h => h)).clm_apply hV).clm_apply (hZ i)

/-- Prolonged system for the spatial gradient of a solution. Its parameter
slots are the old parameter, the old state and the spatial derivatives of
the old parameter. -/
def prolong : SymSystem ((P × E) × Triple P) (Triple E) where
  dom := (fun z => z.1.1) ⁻¹' S.dom
  A i z := diagLift E (S.A i z.1.1)
  F := S.prolongF
  open_dom := S.open_dom.preimage continuous_fst.fst
  smooth_A i := (diagLift E).contDiff.comp_contDiffOn
    ((S.smooth_A i).comp contDiffOn_fst.fst (fun _ h => h))
  smooth_F := S.smooth_prolongF
  sym := by
    obtain ⟨B, hB, h⟩ := S.sym
    exact ⟨_, hB.pi _, fun i _ hz => diagLift_sym (h i _ hz)⟩

structure Semilinear : Prop where
  mem {p : P} {u : E} : (p, u) ∈ S.dom → ∀ v : E, (p, v) ∈ S.dom
  A_eq (i : Fin 3) (p : P) (u v : E) : S.A i (p, u) = S.A i (p, v)

structure Linear : Prop extends S.Semilinear where
  affine {p : P} {u : E} (h : (p, u) ∈ S.dom) (r : ℝ) :
    S.F (p, r • u) - S.F (p, 0) = r • (S.F (p, u) - S.F (p, 0))

lemma prolong_semilinear : S.prolong.Semilinear :=
  ⟨fun h _ => h, fun _ _ _ _ => rfl⟩

lemma diff_A (i : Fin 3) {z : P × E} (hz : z ∈ S.dom) : DifferentiableAt ℝ (S.A i) z :=
  ((S.smooth_A i).contDiffAt (S.open_dom.mem_nhds hz)).differentiableAt (by simp)

lemma diff_F {z : P × E} (hz : z ∈ S.dom) : DifferentiableAt ℝ S.F z :=
  (S.smooth_F.contDiffAt (S.open_dom.mem_nhds hz)).differentiableAt (by simp)

variable {S}

lemma fderiv_horizontal {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : P × E → G} (h : ∀ a v w, g (a, v) = g (a, w)) {z : P × E}
    (hz : DifferentiableAt ℝ g z) (p : P) (v w : E) :
    fderiv ℝ g z (p, v) = fderiv ℝ g z (p, w) := by
  let f := fun x : P × E => (x.1, z.2)
  have hf : g ∘ f = g := funext fun x => h x.1 z.2 x.2
  have he := hz.hasFDerivAt.comp z (f := f)
    (hasFDerivAt_fst.prodMk (hasFDerivAt_const z.2 z))
  rw [hf] at he
  rw [he.fderiv]
  rfl

lemma Semilinear.prolong_linear (h : S.Semilinear) : S.prolong.Linear := by
  refine ⟨S.prolong_semilinear, ?_⟩
  intro q v hq r
  funext j
  have diff (w : Triple E) : S.prolong.F (q, w) j - S.prolong.F (q, 0) j =
      (∑ i, fderiv ℝ (S.A i) q.1 (q.2 j, w j) (w i)) +
        fderiv ℝ S.F q.1 (0, w j) := by
    change S.prolongF (q, w) j - S.prolongF (q, 0) j = _
    simp only [prolongF, Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add]
    rw [add_sub_assoc, ← map_sub]
    simp
  simp only [Pi.sub_apply, Pi.smul_apply, diff]
  rw [smul_add, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
  · intro i _
    rw [fderiv_horizontal (h.A_eq i) (S.diff_A i hq) _ _ (v j), map_smul]
  · rw [← map_smul]
    simp

variable (S) (p : Y → P) {u v : Y → E} {y : Y}

lemma Linear.lhs_smul {S : SymSystem P E} (h : S.Linear)
    (hy : (p y, u y) ∈ S.dom) (r : ℝ) : S.lhs p (r • u) y = r • S.lhs p u y := by
  have hA (i : Fin 3) := h.A_eq i (p y) (r • u y) (u y)
  simp only [lhs, resid, pd_const_smul, Pi.smul_apply, hA, map_smul, ← Finset.smul_sum]
  rw [sub_add, sub_add, h.affine hy, ← smul_sub, ← smul_sub]

lemma prolong_resid (hp : DifferentiableAt ℝ p y)
    (hu : ContDiffAt ℝ 2 u y) (hy : (p y, u y) ∈ S.dom) :
    S.prolong.resid (fun z => ((p z, u z), D p z)) (D u) y = D (S.resid p u) y := by
  have ud := hu.differentiableAt (by decide)
  have u' (i : Fin 4) := (hu.pd i (m := 1) le_rfl).differentiableAt one_ne_zero
  have pu := hp.prodMk ud
  have hF := (S.diff_F hy).comp y pu
  have hA i := (S.diff_A i hy).comp y pu
  simp only [Function.comp_def] at hF hA
  have hL (i : Fin 3) (_ : i ∈ Finset.univ) := (hA i).clm_apply (u' i.succ)
  funext j
  have c (i : Fin 4) : pd i (D u) y j = pd j.succ (pd i u) y := by
    unfold D
    rw [pd_pi (fun k : Fin 3 => u' k.succ)]
    exact pd_comm hu _ _
  change _ = pd j.succ (S.resid p u) y
  unfold resid
  simp only [Pi.sub_apply, prolong, Finset.sum_apply, diagLift_apply, prolongF, c]
  rw [pd_fun_sub ((u' 0).fun_sub (DifferentiableAt.fun_sum hL)) hF,
    pd_fun_sub (u' 0) (DifferentiableAt.fun_sum hL), pd_fun_sum hL]
  simp only [pd_clm_apply (hA _) (u' _), pd_fun_comp (S.diff_A _ hy) pu,
    pd_fun_comp (S.diff_F hy) pu, pd_prodMk hp ud, Finset.sum_add_distrib]
  have aux (x a b c : E) : x - a - (b + c) = x - (b + a) - c := by
    rw [sub_sub, sub_sub, ← add_assoc, add_comm a b]
  exact aux _ _ _ _

end

/-! ## Semilinear uniqueness -/

section

variable {S} {p : Y → P} {u v : Y → E} {y : Y}

lemma local_bound (hp : ContinuousAt p y) (hu : ContinuousAt u y) (hv : ContinuousAt v y)
    (hpu : (p y, u y) ∈ S.dom) (hpv : (p y, v y) ∈ S.dom) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, dist (S.F (p z, u z)) (S.F (p z, v z)) ≤ C * dist (u z) (v z) := by
  by_cases h : v y = u y
  · have hf : ContDiffAt ℝ 1 S.F (p y, u y) :=
      (S.smooth_F.contDiffAt (S.open_dom.mem_nhds hpu)).of_le (by simp)
    obtain ⟨C, s, hs, hl⟩ := hf.exists_lipschitzOnWith
    refine ⟨C, ?_⟩
    have gv : s ∈ 𝓝 (p y, v y) := h.symm ▸ hs
    filter_upwards [hp.prodMk hu hs, hp.prodMk hv gv] with z hz hz'
    simpa [Prod.dist_eq, dist_nonneg] using hl.dist_le_mul _ hz _ hz'
  · have hd := ((S.diff_F hpu).continuousAt.comp (x := y) (hp.prodMk hu)).dist
      ((S.diff_F hpv).continuousAt.comp (x := y) (hp.prodMk hv))
    have pos := dist_pos.mpr (Ne.symm h)
    obtain ⟨C, hC⟩ := exists_gt (dist (S.F (p y, u y)) (S.F (p y, v y)) / dist (u y) (v y))
    exact ⟨C, (hd.eventually_lt (continuousAt_const.mul (hu.dist hv))
      ((div_lt_iff₀ pos).mp hC)).mono fun _ => le_of_lt⟩

lemma Semilinear.resid_sub (h : S.Semilinear)
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y)
    (he : S.lhs p u y = S.lhs p v y) :
    pd 0 (u - v) y - ∑ i, S.A i (p y, u y) (pd i.succ (u - v) y) =
      S.F (p y, u y) - S.F (p y, v y) := by
  simp only [pd_sub hu hv, map_sub, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm]
  have hh := add_right_cancel (show S.resid p u y + S.F (p y, 0) = _ from he)
  unfold resid at hh
  simp only [h.A_eq _ (p y) (v y) (u y)] at hh
  exact (sub_eq_sub_iff_sub_eq_sub).mp hh

lemma Semilinear.unique [FiniteDimensional ℝ E] [GalerkinAPI]
    (h : S.Semilinear) {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    (hp : ContDiffOn ℝ 1 p (slab (Ioo a b)))
    (hu : ContDiffOn ℝ 1 u (slab (Ioo a b)))
    (hv : ContDiffOn ℝ 1 v (slab (Ioo a b)))
    (pp : PerOn (Ioo a b) p) (pu : PerOn (Ioo a b) u) (pv : PerOn (Ioo a b) v)
    (hpu : ∀ z ∈ slab (Ioo a b), (p z, u z) ∈ S.dom)
    (hd : slice u τ = slice v τ)
    (he : EqOn (S.lhs p u) (S.lhs p v) (slab (Ioo a b))) :
    EqOn u v (slab (Ioo a b)) := by
  obtain ⟨B, hB, hs⟩ := S.sym
  suffices ha : EqOn (u - v) 0 (slab (Ioo a b)) from fun _ hz => sub_eq_zero.mp (ha hz)
  let A (i : Fin 3) z := S.A i (p z, u z)
  refine GalerkinAPI.zero_of_energy hτ B hB A _ ?_ (hu.sub hv) ?_
    (pu.sub pv) (fun z hz i => hs i _ (hpu z hz))
    ?_ (show slice u τ - slice v τ = 0 from sub_eq_zero.mpr hd)
  · exact fun i => ((S.smooth_A i).of_le (by simp)).comp (hp.prodMk hu) (fun z => hpu z)
  · exact fun t ht i => ((pp t ht).prodMk (pu t ht)).comp (S.A i)
  · intro z hz
    have ho := isOpen_slab (isOpen_Ioo (a := a) (b := b))
    have hzn := ho.mem_nhds hz
    obtain ⟨C, hC⟩ := local_bound (hp.continuousOn.continuousAt hzn)
      (hu.continuousOn.continuousAt hzn) (hv.continuousOn.continuousAt hzn)
      (hpu z hz) (h.mem (hpu z hz) _)
    refine ⟨C, ?_⟩
    filter_upwards [hzn, hC] with x hx hx'
    have hxn := ho.mem_nhds hx
    dsimp only [A]
    rw [h.resid_sub ((hu.contDiffAt hxn).differentiableAt one_ne_zero)
      ((hv.contDiffAt hxn).differentiableAt one_ne_zero) (he hx), Pi.sub_apply,
      ← dist_eq_norm, ← dist_eq_norm]
    exact hx'

end

/-! ## Regularity gain -/

/-- One-order gain from improved regularity of data, parameter, and forcing. -/
def Gains (m : ℕ) : Prop :=
  ∀ {a b τ : ℝ}, τ ∈ Ioo a b →
    ∀ {K : Set (P × E)}, IsCompact K → K ⊆ S.dom →
    ∀ {p : Y → P} {u : Y → E}, (∀ y ∈ slab (Ioo a b), (p y, u y) ∈ K) →
    ∀ {bp bu bd bg : ℝ},
    HFull (m + 1) (Ioo a b) p bp → HFull m (Ioo a b) u bu →
    HBall (m + 1) (slice u τ) bd →
    HFull (m + 1) (Ioo a b) (S.resid p u) bg →
    ∃ r, HFull (m + 1) (Ioo a b) u r

variable {m : ℕ} {a b τ bp bu : ℝ} {p : Y → P} {u : Y → E}
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

lemma c_one (hu : HFull m (Ioo a b) u bu) (hm : 7 ≤ m) :
    ContDiffOn ℝ 1 u (slab (Ioo a b)) := by
  simpa only [Nat.cast_one] using HFull.contDiffOn hu isOpen_Ioo (k := 1) hm

lemma comp_full {K : Set P} {f : P → E}
    (hm : 6 ≤ m) (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z)
    (hp : HFull m (Ioo a b) p bp)
    (hpK : MapsTo p (slab (Ioo a b)) K) :
    ∃ r, HFull m (Ioo a b) (fun y => f (p y)) r := by
  obtain ⟨_, -, h⟩ := HMixed.comp_compact_estimate
    (by omega : m - 6 + 4 ≤ m) hK (fun _ hz => (hf _ hz).of_le (nat_le_infty _)) bp
  exact ⟨_, h hp hpK⟩

lemma solve_scaled [GalerkinAPI] (hm : 8 ≤ m) (hτ : τ ∈ Ioo a b)
    {K : Set P} (hK : IsCompact K) (hK₀ : ∀ p ∈ K, (p, 0) ∈ S.dom)
    (hp : HFull m (Ioo a b) p bp)
    (hpK : MapsTo p (slab (Ioo a b)) K)
    {d : X → E} {g : Y → E} {bd bg : ℝ}
    (hd : HBall m d bd) (hg : HFull m (Ioo a b) g bg) :
    ∃ ε > (0 : ℝ), ∃ v r, HFull m (Ioo a b) v r ∧ slice v τ = ε • d ∧
      EqOn (S.lhs p v) (ε • g) (slab (Ioo a b)) := by
  let l := 𝓝[>] (0 : ℝ)
  have hl : ∀ᶠ ε in l, 0 < ε := self_mem_nhdsWithin
  have hδ : Tendsto id l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have pref (b ε : ℝ) (hε : 0 < ε) : |ε| * b ≤ max b 1 * ε := by
    rw [abs_of_pos hε, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hε.le
  have hd' : OK (HBall m) l (fun ε => ε • d) id :=
    ⟨max bd 1, lt_max_of_lt_right zero_lt_one, hl.mono fun ε hε =>
      (hd.smul ε).mono (pref _ _ hε)⟩
  have hg' : OK (HFull m (Ioo a b)) l (fun ε => ε • g) id :=
    ⟨max bg 1, lt_max_of_lt_right zero_lt_one, hl.mono fun ε hε =>
      (hg.smul ε).mono (pref _ _ hε)⟩
  have hp' : Good (HFull m (Ioo a b)) l (fun _ => p) := OK.of_bound (.of_forall fun _ => hp)
  obtain ⟨v, ⟨_, -, hv⟩, he⟩ :=
    S.solve_zero hm hτ hK hK₀ hp' (.of_forall fun _ => hpK) hδ hd' hg'
  obtain ⟨ε, hε, hvε, heε⟩ := (hl.and (hv.and he)).exists
  exact ⟨ε, hε, v ε, _, hvε, heε⟩

lemma Linear.gains {S : SymSystem P E} [GalerkinAPI]
    (h : S.Linear) (hm : 7 ≤ m) : S.Gains m := by
  intro a b τ hτ K hK hK' p u hpu bp bu bd bg hp hu hd hg
  have hdmem y hy := hK' (hpu y hy)
  have hL := hK.image continuous_fst
  have hpL : MapsTo p (slab (Ioo a b)) (Prod.fst '' K) :=
    fun y hy => ⟨_, hpu y hy, rfl⟩
  have hL₀ : ∀ z ∈ Prod.fst '' K, (z, 0) ∈ S.dom := by
    rintro _ ⟨⟨z, w⟩, hz, rfl⟩
    exact h.mem (hK' hz) _
  have hlhs : ∃ r, HFull (m + 1) (Ioo a b) (S.lhs p u) r := by
    have hf z hz : ContDiffAt ℝ ∞ (fun x => S.F (x, 0)) z :=
      (S.smooth_F.contDiffAt (S.open_dom.mem_nhds (hL₀ z hz))).comp z
        (contDiffAt_id.prodMk contDiffAt_const)
    obtain ⟨_, hF⟩ := comp_full (by omega) hL hf hp hpL
    exact ⟨_, hg.add hF⟩
  obtain ⟨_, hlhs'⟩ := hlhs
  obtain ⟨ε, hε, v, _, hv, hvd, hve⟩ :=
    S.solve_scaled (by omega) hτ hL hL₀ hp hpL hd hlhs'
  have hus := hu.smul ε
  have he : EqOn (ε • u) v (slab (Ioo a b)) :=
    h.toSemilinear.unique hτ (c_one hp (by omega)) (c_one hus hm) (c_one hv (by omega))
      hp.perOn hus.perOn hv.perOn
      (fun y hy => h.mem (hdmem y hy) _) hvd.symm
      (fun y hy => (h.lhs_smul p (hdmem y hy) ε).trans (hve hy).symm)
  have hu' := (hv.congr isOpen_Ioo he).smul ε⁻¹
  rw [inv_smul_smul₀ hε.ne'] at hu'
  exact ⟨_, hu'⟩

lemma full_compact (hu : HFull m (Ioo a b) u bu) (hm : 2 ≤ m) :
    ∃ K, IsCompact K ∧ MapsTo u (slab (Ioo a b)) K := by
  refine ⟨_, isCompact_closedBall 0 (embConst * bu), fun _ hy => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hu.norm_le hm hy

lemma full_D (hu : HFull (m + 1) (Ioo a b) u bu) (hm : 6 ≤ m) :
    HFull m (Ioo a b) (D u) bu :=
  HMixed.pi fun i => HFull.pd hu isOpen_Ioo (by omega) i.succ

lemma slice_D {r : ℝ} (hd : HBall (m + 1) (slice u τ) r)
    (hu : ∀ x : X, DifferentiableAt ℝ u (tx τ x)) (hm : 2 ≤ m) :
    HBall m (slice (D u) τ) r := by
  refine HBall.pi fun i => ?_
  rw [show (fun x => slice (D u) τ x i) = pd i (slice u τ) from
    funext fun x => (pd_tx_right (hu x) i).symm]
  exact hd.pd (by omega) le_rfl i

/-- Recover one order on the field from estimates on its spatial gradient. -/
lemma recover (hm : 7 ≤ m) {K : Set (P × E)} (hK : IsCompact K) (hK' : K ⊆ S.dom)
    (hpu : ∀ y ∈ slab (Ioo a b), (p y, u y) ∈ K) {bg bD : ℝ}
    (hp : HFull m (Ioo a b) p bp) (hu : HFull m (Ioo a b) u bu)
    (hg : HFull m (Ioo a b) (S.resid p u) bg)
    (hD : HFull m (Ioo a b) (D u) bD) :
    ∃ r, HFull (m + 1) (Ioo a b) u r := by
  have ht : ∃ r, HFull m (Ioo a b) (pd 0 u) r := by
    obtain ⟨_, hL, hDL⟩ := full_compact hD (by omega)
    obtain ⟨_, hr⟩ := comp_full (by omega) (hK.prod hL)
      (fun _ hz => S.smooth_rhs.contDiffAt
        ((S.open_dom.preimage continuous_fst).mem_nhds (hK' hz.1)))
      ((hp.prodMk hu).prodMk hD) (fun y hy => ⟨hpu y hy, hDL hy⟩)
    refine ⟨_, (hg.add hr).congr isOpen_Ioo fun y _ => ?_⟩
    rw [Pi.add_apply, resid_eq, sub_add_cancel]
  obtain ⟨r, ht'⟩ := ht
  refine ⟨_, HFull.succ (hu.mono (le_max_left _ (max r bD))) isOpen_Ioo hm ?_⟩
  exact Fin.cases (ht'.mono (le_max_of_le_right (le_max_left ..)))
    (fun i => (hD.apply i).mono (le_max_of_le_right (le_max_right ..)))

lemma gains_of_prolong (hm : 7 ≤ m) (h : S.prolong.Gains m) : S.Gains (m + 1) := by
  intro a b τ hτ K hK hK' p u hpu bp bu bd bg hp hu hd hg
  let q y := ((p y, u y), D p y)
  have hp₁ := HFull.lower hp (Nat.le_succ _)
  have hDp := full_D hp (by omega)
  have hDu := full_D hu (by omega)
  have he : EqOn (S.prolong.resid q (D u)) (D (S.resid p u)) (slab (Ioo a b)) := by
    have c : ContDiffOn ℝ 2 u (slab (Ioo a b)) := by
      simpa only [Nat.cast_ofNat] using HFull.contDiffOn hu isOpen_Ioo (k := 2) (by omega)
    intro y hy
    have cy := c.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hy)
    exact S.prolong_resid p (hp.differentiableAt (by omega) hy) cy (hK' (hpu y hy))
  -- Gain for spatial gradient, with the differentiated data and forcing.
  obtain ⟨_, hP, hDpP⟩ := full_compact hDp (by omega)
  obtain ⟨_, hU, hDuU⟩ := full_compact hDu (by omega)
  obtain ⟨_, hD⟩ := h hτ ((hK.prod hP).prod hU)
    (fun _ hz => hK' hz.1.1) (p := q) (u := D u)
    (fun y hy => ⟨⟨hpu y hy, hDpP hy⟩, hDuU hy⟩)
    ((hp₁.prodMk hu).prodMk hDp) hDu
    (slice_D hd (fun _ => hu.differentiableAt (by omega) hτ) (by omega))
    ((full_D hg (by omega)).congr isOpen_Ioo he)
  exact S.recover (by omega) hK hK' hpu hp₁ hu (HFull.lower hg (Nat.le_succ _)) hD

lemma gains [GalerkinAPI] (hm : 9 ≤ m) : S.Gains m := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 7 ≤ k ∧ m = k + 1 + 1 := ⟨m - 2, by omega⟩
  exact S.gains_of_prolong (by omega) (S.prolong.gains_of_prolong hk
    (S.prolong_semilinear.prolong_linear.gains hk))

/-! ## Smoothness -/

omit [FiniteDimensional ℝ E] in
lemma bound (pu : PerOn (Ioo a b) u)
    (hu : ContDiffOn ℝ m u (slab (Ioo a b)))
    {c d : ℝ} (h : Icc c d ⊆ Ioo a b) :
    ∃ r, HFull m (Ioo c d) u r :=
  (pu.mono (Ioo_subset_Icc_self.trans h)).exists_hFull isOpen_Ioo
    isCompact_Icc Ioo_subset_Icc_self fun _ hy =>
    hu.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds (slab_mono h hy))

lemma regularity [GalerkinAPI] {k : ℕ} (hτ : τ ∈ Ioo a b)
    (pp : PerOn (Ioo a b) p) (pu : PerOn (Ioo a b) u)
    (cu : ContinuousOn u (slab (Ioo a b)))
    (hu : ∀ {c d}, Icc c d ⊆ Ioo a b → ∃ r, HFull 9 (Ioo c d) u r)
    (hpu : ∀ y ∈ slab (Ioo a b), (p y, u y) ∈ S.dom)
    (hp : ContDiffOn ℝ ↑(k + 6) p (slab (Ioo a b)))
    (hd : ContDiff ℝ ↑(k + 6) (slice u τ))
    (hg : ContDiffOn ℝ ↑(k + 6) (S.resid p u) (slab (Ioo a b))) :
    ContDiffOn ℝ k u (slab (Ioo a b)) := by
  have pD : PerOn (Ioo a b) (D u) := PerOn.pi (fun i => pu.pd isOpen_Ioo i.succ)
  have pg : PerOn (Ioo a b) (S.resid p u) := by
    rw [funext (S.resid_eq p u)]
    exact (pu.pd isOpen_Ioo 0).sub (((pp.prodMk pu).prodMk pD).comp S.rhs)
  intro y hy
  rw [mem_slab] at hy
  obtain ⟨c, hac, hc⟩ := exists_between (lt_min hτ.1 hy.1)
  obtain ⟨d, hd', hdb⟩ := exists_between (max_lt hτ.2 hy.2)
  have hτ' : τ ∈ Ioo c d := ⟨(lt_min_iff.mp hc).1, (max_lt_iff.mp hd').1⟩
  have hy' : y ∈ slab (Ioo c d) := ⟨(lt_min_iff.mp hc).2, (max_lt_iff.mp hd').2⟩
  have h : Icc c d ⊆ Ioo a b := Icc_subset_Ioo hac hdb
  let K := (fun z => (p z, u z)) '' slab (Icc c d)
  have hK : IsCompact K :=
    ((pp.prodMk pu).mono h).isCompact_image isCompact_Icc
      ((hp.continuousOn.prodMk cu).mono (slab_mono h))
  have hK' : K ⊆ S.dom := image_subset_iff.mpr (fun z hz => hpu z (slab_mono h hz))
  have all (n : ℕ) (hn : n ≤ k + 6) : ∃ r, HFull n (Ioo c d) u r := by
    induction n with
    | zero =>
      obtain ⟨_, hu'⟩ := hu h
      exact ⟨_, HFull.lower hu' (Nat.zero_le _)⟩
    | succ n ih =>
      rcases lt_or_ge n 9 with hl | hl
      · obtain ⟨_, hu'⟩ := hu h
        exact ⟨_, HFull.lower hu' hl⟩
      obtain ⟨_, ih'⟩ := ih (Nat.le_of_succ_le hn)
      have hn' : (↑(n + 1) : ℕ∞ω) ≤ ↑(k + 6) := by exact_mod_cast hn
      obtain ⟨_, hp'⟩ := bound pp (hp.of_le hn') h
      obtain ⟨_, hg'⟩ := bound pg (hg.of_le hn') h
      obtain ⟨_, hd'⟩ := (pu τ hτ).exists_hBall (hd.of_le hn')
      exact S.gains hl hτ' hK hK'
        (fun z hz => ⟨z, slab_mono Ioo_subset_Icc_self hz, rfl⟩) hp' ih' hd' hg'
  obtain ⟨_, hfull⟩ := all _ le_rfl
  exact ((HFull.contDiffOn hfull isOpen_Ioo le_rfl).contDiffAt
    ((isOpen_slab isOpen_Ioo).mem_nhds hy')).contDiffWithinAt

theorem reg [GalerkinAPI] {k : ℕ} (hτ : τ ∈ Ioo a b)
    (pp : PerOn (Ioo a b) p) (pu : PerOn (Ioo a b) u)
    (hu : ContDiffOn ℝ 10 u (slab (Ioo a b)))
    (hpu : ∀ y ∈ slab (Ioo a b), (p y, u y) ∈ S.dom)
    (hp : ContDiffOn ℝ (↑k + 6) p (slab (Ioo a b)))
    (hd : ContDiff ℝ (↑k + 6) (slice u τ))
    (hg : ContDiffOn ℝ (↑k + 6) (S.resid p u) (slab (Ioo a b))) :
    ContDiffOn ℝ k u (slab (Ioo a b)) := by
  refine S.regularity hτ pp pu hu.continuousOn
    (fun h => bound pu (hu.of_le (by decide)) h) hpu ?_ ?_ ?_ <;>
    simp only [Nat.cast_add, Nat.cast_ofNat] <;> assumption

theorem smooth [GalerkinAPI] (hm : 9 ≤ m) (hτ : τ ∈ Ioo a b)
    (hp : HFull m (Ioo a b) p bp) (hu : HFull m (Ioo a b) u bu)
    (hpu : ∀ y ∈ slab (Ioo a b), (p y, u y) ∈ S.dom)
    (hps : ContDiffOn ℝ ∞ p (slab (Ioo a b)))
    (hd : ContDiff ℝ ∞ (slice u τ))
    (hg : ContDiffOn ℝ ∞ (S.resid p u) (slab (Ioo a b))) :
    ContDiffOn ℝ ∞ u (slab (Ioo a b)) := by
  rw [contDiffOn_infty]
  intro k
  exact S.regularity hτ hp.perOn hu.perOn hu.continuousOn
    (fun h => ⟨_, (HFull.lower hu hm).restrict (Ioo_subset_Icc_self.trans h)⟩) hpu
    (hps.of_le (nat_le_infty _)) (hd.of_le (nat_le_infty _)) (hg.of_le (nat_le_infty _))

end SymSystem
end

theorem makeSymAPI [GalerkinAPI] : SymAPI where
  solve := fun S => fun hm => fun hτ => fun hK hK' hp hv hpv hδ hd hg =>
    S.solve (by omega) hτ hK hK' hp hv hpv hδ hd hg
  smooth := fun S => fun hm => fun hτ => fun hp hu hpu hps hd hg =>
    S.smooth (by omega) hτ hp hu hpu hps hd hg

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.makeSymAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
