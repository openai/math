module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.FillFurnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchFlat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Finder for an unobstructed repair

Balance ADM mass and angular momentum using the annulus where the
leading tail is given; compare ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Furnace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Set Function Filter Ultra Patch Constraint
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "X" => V 3
local notation "M" => Mat 3 3

open SmoothBranching.Extensions

local notation "flat" => Data.euclidean

@[expose] public section

structure Trial (b c : ℝ) (d : Tap → Data) (s : Tap → Source) : Prop where
  runs : Runs d (disk c)
  good (p) : Good (interior (disk c)) (d p)
  eqn (p) : EqOn (Res 0 (d p)) (s p) (interior (disk c))
  support (p) : support (s p) ⊆ disk b
  even (p) : mirrorS (s p) = s p

structure Prospect (b c : ℝ) (σ : Hy ℝ) (f d : Hy (Tap → Data))
    (s : Hy (Tap → Source)) : Prop where
  trial : Ev (Trial b c d s)
  agrees : Ev (∀ p, EqOn (d p) (f p) (ring b c))
  close (p : Hy Tap) (y : Hy X) : Ev (y ∈ disk c) → JetAt .base 2 σ (d p - flat) y

def Finder : Prop :=
  ∀ {a b c σ f d s}, Input a b c σ f → Prospect b c σ f d s →
    ∃ p : Hy Tap, Ev (NoMoments (s p))

theorem res_flat (x : X) : Res 0 flat x = 0 := by
  rw [res_zero_at 0 (Data.validAt_euclidean x)]
  change Coord.ham (fun _ => 1) (fun _ => 0) x = _ ∧ Coord.mom (fun _ => 1) (fun _ => 0) x = 0
  simp [Coord.ham, Coord.scalar_const]
  funext i
  simp [Coord.mom, Coord.nabla, pd]

end

open _root_.Matrix MeasureTheory
variable {a b c : ℝ} {d : Tap → Data} {s : Tap → Source}

/-! ## Finite dimensional obstruction map -/

def Y (p : V 4) (x : X) : X := sp p ⨯₃ x

def moment (x : X) (z : ℝ × X) : V 4 := tx (-z.1) (x ⨯₃ z.2)

def Q (g : Source) := ∫ x, moment x (g x)

def sink (p : V 4) (x : X) (z : ℝ × X) : ℝ := -p 0 * z.1 + Y p x ⬝ᵥ z.2

theorem dot_moment (p : V 4) (x z) : p ⬝ᵥ moment x z = sink p x z := by
  unfold sink Y
  rw [dotProduct_comm _ z.2, triple_product_permutation]
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp [sp, moment]

@[local fun_prop] theorem cross_continuous {P : Type} [TopologicalSpace P]
    {f g : P → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => f p ⨯₃ g p := by
  simp_rw [cross_apply]
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem disk_compact : IsCompact (disk b) := isCompact_rad_le _

theorem disk_in {x : X} (hx : rad x < c) : x ∈ interior (disk c) :=
  mem_interior_iff_mem_nhds.mpr <| (continuous_rad.continuousAt.eventually
    (gt_mem_nhds hx)).mono fun _ h => le_of_lt h

theorem Trial.out (h : Trial b c d s) (p : Tap) (x : X) (hx : x ∉ disk b) :
    s p x = 0 := not_not.mp fun hn => hx (h.support p hn)

namespace Trial

theorem moment_out (h : Trial b c d s) (p : Tap) (x : X) (hx : x ∉ disk b) :
    moment x (s p x) = 0 := by simp [h.out p x hx, moment]

variable [Change.API]

theorem source_cont (h : Trial b c d s) (bc : b < c) :
    Continuous fun z : Tap × X => s z.1 z.2 := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨p, x⟩
  by_cases hx : x ∈ disk b
  · have hi : x ∈ interior (disk c) := disk_in (lt_of_le_of_lt hx bc)
    have t := h.runs.self_of_nhdsSet x (interior_subset hi) p
    have r := res_tendsCAt (l := 𝓝 p) le_rfl isOpen_interior hi (h.good p)
      (Eventually.of_forall h.good) (t.of_le (by decide)) (tendsto_const_nhds (x := 0))
    have cr : ContinuousAt (fun z : Tap × X => Res 0 (d z.1) z.2) (p, x) := by
      rw [ContinuousAt, nhds_prod_eq]
      exact r.tendsto
    refine cr.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_interior.mem_nhds hi)] with z hz
    exact h.eqn z.1 hz
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (disk_compact.isClosed.isOpen_compl.mem_nhds hx)] with z hz
    exact (h.out z.1 z.2 hz).symm

theorem moment_cont (h : Trial b c d s) (bc : b < c) :
    Continuous fun z : Tap × X => moment z.2 (s z.1 z.2) :=
  (h.source_cont bc).fst.neg.tx (cross_continuous continuous_snd (h.source_cont bc).snd)

theorem Q_cont (h : Trial b c d s) (bc : b < c) :
    Continuous fun p => Q (s p) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support disk_compact
    (h.moment_cont bc).continuousOn fun p x _ => h.moment_out p x)

theorem moment_int (h : Trial b c d s) (bc : b < c) (p : Tap) :
    Integrable fun x => moment x (s p x) :=
  ((h.moment_cont bc).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact disk_compact
      fun x hx => by_contra fun hn => hx (h.moment_out p x hn))

theorem dot_Q (h : Trial b c d s) (bc : b < c) (p : Tap) :
    Integrable (fun x => sink p.val x (s p x)) ∧
    p.val ⬝ᵥ Q (s p) = ∫ x, sink p.val x (s p x) := by
  simp_rw [← dot_moment]
  let R := (dotProductBilin ℝ ℝ p.val).toContinuousLinearMap
  exact ⟨R.integrable_comp (h.moment_int bc p),
    (R.integral_comp_comm (h.moment_int bc p)).symm⟩

theorem cleared [Patch.API] (h : Trial b c d s) (bc : b < c) (p : Tap)
    (hz : Q (s p) = 0) : NoMoments (s p) := by
  have e (i : Fin 4) : ∫ x, moment x (s p x) i = 0 :=
    ((ContinuousLinearMap.proj i : V 4 →L[ℝ] ℝ).integral_comp_comm
      (h.moment_int bc p)).trans (congrFun hz i)
  apply Patch.API.parity_cancellation (h.even p)
  · simpa [mass, moment, integral_neg] using e 0
  · have v (i : Fin 3) : ∫ x, (x ⨯₃ (s p x).2) i = 0 := by
      simpa only [moment, tx_succ] using e i.succ
    have ha : rotation (s p) 1 2 = 0 := by simpa [rotation, cross_apply] using v 0
    have hb : rotation (s p) 2 0 = 0 := by simpa [rotation, cross_apply] using v 1
    have hc : rotation (s p) 0 1 = 0 := by simpa [rotation, cross_apply] using v 2
    have diag i : rotation (s p) i i = 0 := by simp [rotation]
    have symm {i j} (hij : rotation (s p) j i = 0) : rotation (s p) i j = 0 := by
      apply neg_eq_zero.mp
      simpa [rotation, ← integral_neg] using hij
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact diag _ | assumption | exact symm (by assumption)

end Trial

theorem zero_of_pos (g : Tap → V 4) (hg : Continuous g)
    (pos : ∀ p : Tap, ‖p.val‖ = 1 → 0 < p.val ⬝ᵥ g p) : ∃ p, g p = 0 := by
  classical
  by_contra! hn
  let R (p : Tap) := -(‖g p‖⁻¹ • g p)
  have cr : Continuous R := ((hg.norm.inv₀ fun p => by simpa using hn p).smul hg).neg
  have rn p : ‖R p‖ = 1 := by simp [R, norm_smul, hn]
  let s := {x : V 4 | ‖x‖ ≤ 1}
  have eq : s = Metric.closedBall 0 1 := by ext; simp [s]
  let f (x : V 4) := if h : x ∈ s then R ⟨x, h⟩ else 0
  have e : s.domRestrict f = R := by funext ⟨x, hx⟩; exact dite_eq_left hx
  have cf : ContinuousOn f s := by rw [continuousOn_iff_continuous_domRestrict, e]; exact cr
  have maps : MapsTo f s s := fun x hx =>
    show ‖f x‖ ≤ 1 from by simp [f, hx, rn]
  obtain ⟨x, hx, he⟩ := schauder ⟨0, by simp [s]⟩
    (by rw [eq]; exact convex_closedBall _ _) (by rw [eq]; exact isCompact_closedBall _ _)
    cf maps
  let p : Tap := ⟨x, hx⟩
  have ep : p.val = R p := he.symm.trans (congrFun e p)
  refine (pos p (by rw [ep, rn])).not_ge ?_
  rw [ep]
  unfold R
  rw [ neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_nonpos]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-! ## Linear flux through a cutoff -/

def Balanced (f : X → ℝ) := Integrable f ∧ ∫ x, f x = 0

namespace Balanced

variable {f g : X → ℝ}

theorem eq (hf : Balanced f) (h : ∀ x, f x = g x) : Balanced g :=
  (funext h : f = g) ▸ hf

theorem add (hf : Balanced f) (hg : Balanced g) : Balanced (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

theorem mul (k : ℝ) (hf : Balanced f) : Balanced (fun x => k * f x) :=
  ⟨hf.1.const_mul k, by rw [integral_const_mul, hf.2, mul_zero]⟩

theorem sub (hf : Balanced f) (hg : Balanced g) : Balanced (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2, sub_self]⟩

theorem sum {f : Fin 3 → X → ℝ} (h : ∀ i, Balanced (f i)) :
    Balanced (fun x => ∑ i, f i x) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1, by
    rw [integral_finsetSum _ fun i _ => (h i).1]
    exact Finset.sum_eq_zero fun i _ => (h i).2⟩

end Balanced

structure Test (c : ℝ) (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  sub : tsupport f ⊆ interior (disk c)

namespace Test

variable {f g : X → ℝ}

theorem partials (hf : Test c f) (i) : Test c (pd i f) :=
  ⟨hf.smooth.pd i le_rfl, (tsupport_fderiv_apply_subset ℝ _).trans hf.sub⟩

theorem mul (hf : Test c f) (hg : ContDiff ℝ ∞ g) : Test c (f * g) :=
  ⟨hf.smooth.mul hg, tsupport_mul_subset_left.trans hf.sub⟩

theorem mem (hf : Test c f) {x} (hx : f x ≠ 0) : x ∈ interior (disk c) :=
  hf.sub (subset_tsupport f hx)

theorem int (hf : Test c f)
    (hg : ∀ x ∈ interior (disk c), ContDiffAt ℝ ∞ g x) :
    Integrable fun x => f x * g x := by
  have hc : HasCompactSupport f :=
    disk_compact.of_isClosed_subset (isClosed_tsupport _) (hf.sub.trans interior_subset)
  refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_right
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport f
  · exact hf.smooth.continuous.continuousAt.mul (hg _ (hf.sub hx)).continuousAt
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [hy, Pi.zero_apply, zero_mul]

variable {A : X → M}

theorem one (hf : Test c f)
    (hA : ∀ x ∈ interior (disk c), ContDiffAt ℝ ∞ A x) (k i j) :
    Balanced fun x => f x * pd k A x i j + pd k f x * A x i j := by
  let r := (entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  let g := r ∘ A
  have hg x hx : ContDiffAt ℝ ∞ g x := r.contDiff.contDiffAt.comp x (hA x hx)
  have h₁ := hf.int (g := pd k g) fun x hx => (hg x hx).pd k le_rfl
  have h₂ := (hf.partials k).int hg
  have e x : f x * pd k A x i j + pd k f x * A x i j =
      f x * pd k g x + pd k f x * g x := by
    by_cases h : f x = 0
    · rw [h, zero_mul, zero_mul]; rfl
    have p : pd k g x = pd k A x i j :=
      pd_clm_comp r ((hA x (hf.mem h)).differentiableAt (by simp))
    rw [p]; rfl
  simp_rw [e]
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, add_eq_zero_iff_eq_neg]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₂ h₁ (hf.int hg)
    (fun x _ => hf.smooth.differentiable (by simp) x)
    (fun x hx => (hg x (hf.sub hx)).differentiableAt (by simp))

theorem two (hf : Test c f)
    (hA : ∀ x ∈ interior (disk c), ContDiffAt ℝ ∞ A x) (i j) :
    Balanced fun x => f x * pd i (pd j A) x i j - pd j (pd i f) x * A x i j :=
  ((hf.one (fun x hx => (hA x hx).pd j le_rfl) i i j).sub
    ((hf.partials i).one hA j i j)).eq fun _ => by ring

end Test

def H (z : M × M) : M := z.1.trace • 1 - z.1

def K (z : M × M) : M := z.2 - z.2.trace • 1

/-- Flux integrand supported where the cutoff varies. -/
def edge (ψ : X → ℝ) (p : V 4) (x : X) (z : M × M) : ℝ :=
  -p 0 * (∑ i, ∑ j, pd j (pd i ψ) x * H z i j) -
  ∑ i, ∑ j, pd j ψ x * Y p x i * K z i j

def Yclm (p : V 4) (i : Fin 3) : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (crossProduct (sp p)).toContinuousLinearMap

theorem killY (p : V 4) {A : M} (ha : A.IsSymm) (x : X) :
    ∑ i, ∑ j, pd j (Yclm p i) x * A i j = 0 := by
  have e i j : pd j (Yclm p i) x = (sp p ⨯₃ Pi.single j (1 : ℝ)) i := by
    rw [pd, ContinuousLinearMap.fderiv]; rfl
  simp [e, Fin.sum_univ_three, cross_apply,
    ha.apply 0 1, ha.apply 0 2, ha.apply 1 2]
  ring

@[local fun_prop] theorem trace_cd : ContDiff ℝ ∞ (trace : M → ℝ) :=
  (traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap.contDiff

theorem H_cd : ContDiff ℝ ∞ H := by unfold H; fun_prop

theorem K_cd : ContDiff ℝ ∞ K := by unfold K; fun_prop

section
variable {ψ : X → ℝ}

theorem flux {v : Data} (hv : Good (interior (disk c)) v)
    (ht : Test c ψ) (p : V 4) :
    Balanced fun x => ψ x * sink p x (flatL (v - flat) x) - edge ψ p x ((v - flat) x) := by
  let w := v - flat
  let A := H ∘ w
  let B := K ∘ w
  have cw x (hx : x ∈ interior (disk c)) : ContDiffAt ℝ ∞ w x :=
    (hv.smooth.contDiffAt (isOpen_interior.mem_nhds hx)).sub contDiffAt_const
  have ca x hx : ContDiffAt ℝ ∞ A x := H_cd.contDiffAt.comp x (cw x hx)
  have cb x hx : ContDiffAt ℝ ∞ B x := K_cd.contDiffAt.comp x (cw x hx)
  have ham := Balanced.sum fun i => Balanced.sum fun j => ht.two ca i j
  have ang := Balanced.sum fun i => Balanced.sum fun j =>
    (ht.mul (Yclm p i).contDiff).one cb j i j
  refine ((ham.mul (-p 0)).add ang).eq fun x => ?_
  have hk : ψ x * (∑ i, ∑ j, pd j (Yclm p i) x * B x i j) = 0 := by
    by_cases h : ψ x = 0
    · exact mul_eq_zero_of_left h _
    have hs : (w x).2.IsSymm := (hv.valid x (ht.mem h)).symm.sub isSymm_zero
    exact mul_eq_zero_of_right _ (killY p (hs.sub (isSymm_one.smul _)) x)
  change _ =
    ψ x * (-p 0 * (∑ i, ∑ j, pd i (pd j A) x i j) +
      ∑ i, Yclm p i x * ∑ j, pd j B x i j) -
    (-p 0 * (∑ i, ∑ j, pd j (pd i ψ) x * A x i j) -
      ∑ i, ∑ j, pd j ψ x * Yclm p i x * B x i j)
  conv => rhs; rw [← add_zero (_ - _), ← hk]
  simp_rw [pd_mul (ht.smooth.differentiable (by simp) x)
    (ContinuousLinearMap.differentiableAt _), Pi.mul_apply]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem edge_smul (ψ : X → ℝ) (p x z) (r : ℝ) :
    edge ψ p x (r • z) = r * edge ψ p x z := by
  have eh : H (r • z) = r • H z := by simp [H, smul_sub, mul_smul]
  have ek : K (r • z) = r • K z := by simp [K, smul_sub, mul_smul]
  simp only [edge, eh, ek, Matrix.smul_apply, smul_eq_mul,
    mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def quad (σ : ℝ) (v : Data) (x : X) : ℝ × X :=
  σ⁻¹ • (Res 0 v x - flatL (v - flat) x)

def fluxDensity (ψ : X → ℝ) (σ : ℝ) (v : Data) (p : V 4) (x : X) : ℝ :=
  ψ x * sink p x (quad σ v x) + edge ψ p x (σ⁻¹ • ((v - flat) x))

theorem Trial.flux [Change.API] (h : Trial b c d s) (bc : b < c)
    (ht : Test c ψ) (ho : ∀ x ∈ disk b, ψ x = 1) (σ : ℝ) (p : Tap) :
    Integrable (fluxDensity ψ σ (d p) p.val) ∧
    σ⁻¹ * (p.val ⬝ᵥ Q (s p)) = ∫ x, fluxDensity ψ σ (d p) p.val x := by
  have main := Furnace.flux (h.good p) ht p.val
  obtain ⟨hi, hq⟩ := h.dot_Q bc p
  have e x : sink p.val x (s p x) = ψ x * sink p.val x (Res 0 (d p) x) := by
    by_cases hx : x ∈ disk b
    · rw [ho x hx, one_mul, h.eqn p (disk_in (lt_of_le_of_lt hx bc))]
    · by_cases ht' : ψ x = 0
      · simp [ht', sink, h.out p x hx]
      · rw [h.eqn p (ht.mem ht')]
        simp [h.out p x hx, sink]
  have q x : sink p.val x (quad σ (d p) x) =
      σ⁻¹ * (sink p.val x (Res 0 (d p) x) - sink p.val x (flatL (d p - flat) x)) := by
    simp [quad, sink, dotProduct_smul, dotProduct_sub]
    ring
  have eq : fluxDensity ψ σ (d p) p.val = fun x =>
      σ⁻¹ * (sink p.val x (s p x) -
        (ψ x * sink p.val x (flatL (d p - flat) x) -
          edge ψ p.val x ((d p - flat) x))) := by
    funext x; rw [e, fluxDensity, q, edge_smul]; ring
  rw [eq, integral_const_mul, integral_sub hi main.1, main.2, sub_zero, hq]
  exact ⟨(hi.sub main.1).const_mul _, rfl⟩

end

/-! ## Cutoff between the inner and outer radii -/

def mask (g : ℝ → ℝ) (x : X) := g (rad x ^ 2)

def slope2 (g : ℝ → ℝ) (t : ℝ) := 2 * deriv g t

structure Cut (b c : ℝ) where
  pos : 0 < b
  bc : b < c
  f : ℝ → ℝ
  cd : ContDiff ℝ ∞ f
  mono : Antitone f
  inner : ∀ x ∈ disk b, mask f =ᶠ[𝓝 x] fun _ => 1
  outer : ∀ x, c ≤ rad x → mask f =ᶠ[𝓝 x] 0
  slope : ∃ r > 0, slope2 f (r ^ 2) < 0

theorem cut_exists (hb : 0 < b) (bc : b < c) : Nonempty (Cut b c) := by
  obtain ⟨v, bv, vc⟩ := exists_between (show b ^ 2 < c ^ 2 by gcongr)
  obtain ⟨u, bu, uv⟩ := exists_between bv
  let f := fun t => Real.smoothTransition ((v - t) / (v - u))
  have cd : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have one t (h : t ≤ u) : f t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < v - u)).mpr (by linarith))
  have zero t (h : v ≤ t) : f t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  refine ⟨hb, bc, f, cd, ?_, ?_, ?_, ?_⟩
  · intro x y h
    apply Real.smoothTransition.monotone
    gcongr
  · intro x hx
    have h : rad x ^ 2 < u := lt_of_le_of_lt (pow_le_pow_left₀ (rad_nonneg x) hx _) bu
    exact (((continuous_rad.pow 2).continuousAt.eventually (gt_mem_nhds h))).mono
      fun _ h => one _ (le_of_lt h)
  · intro x hx
    have h : v < rad x ^ 2 := vc.trans_le (pow_le_pow_left₀ (by linarith) hx _)
    exact ((continuous_rad.pow 2).continuousAt.eventually (lt_mem_nhds h)).mono
      fun _ h => zero _ (le_of_lt h)
  · obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f uv cd.continuous.continuousOn
      (cd.differentiable (by simp)).differentiableOn
    have ht0 : 0 < t := lt_of_le_of_lt (sq_nonneg _) (bu.trans ht.1)
    refine ⟨√t, by positivity, ?_⟩
    rw [Real.sq_sqrt ht0.le, slope2, ht', one u le_rfl, zero v le_rfl]
    exact mul_neg_of_pos_of_neg (by simp) (div_neg_of_neg_of_pos (by simp) (by linarith))

theorem mask_pd {f} (hf : ContDiff ℝ ∞ f) (i) :
    pd i (mask f) = mask (slope2 f) * (fun x => x i) := by
  funext x
  rw [show mask f = f ∘ _ from rfl,
    pd_comp (hf.differentiable (by simp) _)
      ((contDiff_sq_rad (k := ∞)).differentiable (by simp) _), fderiv_eq_smul_deriv]
  simp only [Pi.mul_apply, mask, rad_sq, slope2]
  change pd i (fun y => id y ⬝ᵥ id y) x • _ = _
  rw [pd_dotProduct differentiableAt_id differentiableAt_id, pd_id]
  simp
  ring

namespace Cut

variable (m : Cut b c)

def ψ := mask m.f

def ζ := mask (slope2 m.f)

def ξ := mask (slope2 (slope2 m.f))

theorem test : Test c m.ψ := by
  refine ⟨m.cd.comp contDiff_sq_rad, fun x hx => disk_in (lt_of_not_ge fun h => ?_)⟩
  exact (notMem_tsupport_iff_eventuallyEq.mpr (m.outer x h)) hx

theorem grad (i x) : pd i m.ψ x = m.ζ x * x i :=
  congrFun (mask_pd m.cd i) x

theorem hess (j i x) : pd j (pd i m.ψ) x =
    m.ξ x * x j * x i + m.ζ x * (if i = j then 1 else 0) := by
  have cd : ContDiff ℝ ∞ (slope2 m.f) :=
    contDiff_const.mul (contDiff_infty_iff_deriv.mp m.cd).2
  have cz : ContDiff ℝ ∞ (mask (slope2 m.f)) := cd.comp contDiff_sq_rad
  rw [Cut.ψ, mask_pd m.cd, pd_mul (cz.differentiable (by simp) x)
    (by fun_prop), mask_pd cd, pd_proj]
  rfl

theorem off {x : X} (hx : rad x ≤ b ∨ c ≤ rad x) :
    ∀ᶠ y in 𝓝 x, ∀ p z, edge m.ψ p y z = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, m.ψ =ᶠ[𝓝 x] fun _ => k :=
    hx.elim (fun h => ⟨1, m.inner x h⟩) (fun h => ⟨0, m.outer x h⟩)
  filter_upwards [eventually_eventually_nhds.mpr hk] with y hy
  change m.ψ =ᶠ[𝓝 y] fun _ => k at hy
  have h i : pd i m.ψ y = 0 := by simpa [pd] using (hy.pd i).self_of_nhds
  have h' j i : pd j (pd i m.ψ) y = 0 := by
    rw [((hy.pd i).pd j).self_of_nhds, show pd i (fun _ : X => k) = fun _ => 0 by funext; simp [pd]]
    simp [pd]
  simp [edge, h, h']

/-! ## Evaluation on the annular tails -/

theorem edge_eq (p x z) :
    edge m.ψ p x z =
    -p 0 * (m.ξ x * (x ⬝ᵥ H z *ᵥ x) + m.ζ x * (H z).trace) -
    m.ζ x * (Y p x ⬝ᵥ K z *ᵥ x) := by
  simp only [edge, m.hess, m.grad, mulVec, dotProduct, trace, Matrix.diag_apply]
  simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]

  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Flux limit. -/
def lead (p : V 4) (x : X) : ℝ := edge m.ψ p x (tail p x)

theorem lead_eval (p : V 4) {x : X} (hx : x ≠ 0) :
    m.lead p x =
      -m.ζ x * (2 * (p 0) ^ 2 / rad x + 1.5 * rad (Y p x) ^ 2 / rad x ^ 3) := by
  let y := Y p x
  let n := dir x
  have xy : x ⬝ᵥ y = 0 := by rw [show y = sp p ⨯₃ x from rfl, triple_product_permutation]; simp
  have yx : y ⬝ᵥ x = 0 := by rwa [dotProduct_comm]
  have ny : n ⬝ᵥ y = 0 := by simp [n, dir, smul_dotProduct, xy]
  have yn : y ⬝ᵥ n = 0 := by rwa [dotProduct_comm]
  have nn : n ⬝ᵥ n = 1 := rad_eq_one.mp (rad_dir hx)
  have nx : n ⬝ᵥ x = rad x :=
    calc
      _ = n ⬝ᵥ (rad x • dir x) := by rw [rad_smul_dir]
      _ = _ := by rw [dotProduct_smul, nn, smul_eq_mul, mul_one]
  have xn : x ⬝ᵥ n = rad x := by rwa [dotProduct_comm]
  have vv (u v : X) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
    rw [vecMulVec_mulVec]; ext; simp [mul_comm]
  rw [lead, m.edge_eq]
  simp only [H, K, tail, show sp p ⨯₃ x = y from rfl, show dir x = n from rfl,
    show Y p x = y from rfl, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    vv, dotProduct_add, dotProduct_sub, dotProduct_smul, trace_sub, trace_add,
    trace_smul, trace_vecMulVec, xy, yx, ny, yn, nx, xn, nn, smul_eq_mul, ←rad_sq]
  simp
  have := rad_pos_iff.mpr hx
  field_simp
  ring

theorem lead_nonneg (p : V 4) (x : X) : 0 ≤ m.lead p x := by
  by_cases hx : x = 0
  · exact le_of_eq ((m.off (Or.inl (by rw [hx, rad_zero]; exact m.pos.le))).self_of_nhds p _).symm
  rw [m.lead_eval p hx]
  have hz : 0 ≤ -m.ζ x := neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) m.mono.deriv_nonpos)
  have := rad_nonneg x
  positivity

theorem lead_witness {p : V 4} (hp : p ≠ 0) : ∃ x, 0 < m.lead p x := by
  obtain ⟨i, hi⟩ : ∃ i, p 0 ≠ 0 ∨ Y p (Pi.single i 1) ≠ 0 := by
    by_contra! h
    have h2 := congrFun (h 0).2 2
    have h3 := congrFun (h 0).2 1
    have h1 := congrFun (h 1).2 2
    simp [Y, sp, cross_apply] at h1 h2 h3
    exact hp (funext fun i => by fin_cases i; exact (h 0).1; exact h1; exact h2; exact h3)
  obtain ⟨r, hr, hs⟩ := m.slope
  let x : X := r • Pi.single i 1
  have xr : rad x = r := by simp [x, rad, Real.sqrt_mul_self hr.le]
  have hx : x ≠ 0 := rad_pos_iff.mp (by rwa [xr])
  refine ⟨x, ?_⟩
  rw [m.lead_eval p hx, ζ, mask, xr]
  apply mul_pos (neg_pos.mpr hs)
  rcases hi with h | h
  · positivity
  have yn : 0 < rad (Y p x) := by
    apply rad_pos_iff.mpr
    rw [show Y p x = r • Y p (Pi.single i 1) from map_smul _ _ _]
    exact smul_ne_zero hr.ne' h
  positivity

theorem lead_cont (p : V 4) : Continuous (m.lead p) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · exact (continuousAt_const (y := 0)).congr <|
      (m.off (Or.inl (by rw [hx, rad_zero]; exact m.pos.le))).mono
        fun _ h => (h p _).symm
  have cd : ContDiff ℝ ∞ (slope2 m.f) :=
    contDiff_const.mul (contDiff_infty_iff_deriv.mp m.cd).2
  have cz : Continuous m.ζ := (cd.comp contDiff_sq_rad).continuous
  have cy : Continuous fun x => rad (Y p x) :=
    continuous_rad.comp (cross_continuous continuous_const continuous_id)
  have cr := continuous_rad (n := 3)
  have hr := (rad_pos_iff.mpr hx).ne'
  have hc : ContinuousAt (fun y =>
      -m.ζ y * (2 * (p 0) ^ 2 / rad y + 1.5 * rad (Y p y) ^ 2 / rad y ^ 3)) x := by
    fun_prop (disch := positivity)
  exact hc.congr ((eventually_ne_nhds hx).mono fun _ h => (m.lead_eval p h).symm)

theorem lead_out (p : V 4) {x} (hx : x ∉ disk c) : m.lead p x = 0 :=
  (m.off (Or.inr (le_of_not_ge hx))).self_of_nhds p _

theorem lead_int (p : V 4) : Integrable (m.lead p) :=
  (m.lead_cont p).integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact disk_compact
      (fun _ h => by_contra fun hx => h (m.lead_out p hx))

theorem lead_pos {p : V 4} (hp : p ≠ 0) : 0 < ∫ x, m.lead p x :=
  let ⟨_, h⟩ := m.lead_witness hp
  integral_pos_of_integrable_nonneg_nonzero (m.lead_cont p) (m.lead_int p)
    (m.lead_nonneg p) h.ne'

theorem flux_out (σ : ℝ) (v : Data) (p : V 4) {x} (hx : x ∉ disk c) :
    fluxDensity m.ψ σ v p x = 0 := by
  have e : m.ψ x = 0 := (m.outer x (le_of_not_ge hx)).self_of_nhds
  rw [fluxDensity, e, zero_mul, zero_add]
  exact (m.off (Or.inr (le_of_not_ge hx))).self_of_nhds p _

theorem edge_cont : Continuous fun z : V 4 × X × (M × M) =>
    edge m.ψ z.1 z.2.1 z.2.2 := by
  have h₁ i := (m.test.partials i).smooth.continuous
  have h₂ j i := ((m.test.partials i).partials j).smooth.continuous
  have hH := H_cd.continuous
  have hK := K_cd.continuous
  unfold edge Y sp
  fun_prop

end Cut

theorem sink_cont : Continuous fun z : V 4 × X × (ℝ × X) =>
    sink z.1 z.2.1 z.2.2 := by
  unfold sink Y sp dotProduct
  fun_prop

/-! ## Limiting flux -/

namespace Prospect
open Ultra.Extensions

variable {σ : Hy ℝ} {f v : Hy (Tap → Data)} {g : Hy (Tap → Source)}
  {p : Hy Tap} {x : Hy X} {p₀ : V 4} {x₀ : X}

theorem quad_near [Patch.API] (h : Prospect b c σ f v g)
    (hf : Input a b c σ f) (hx : Ev (x ∈ interior (disk c))) (p : Hy Tap) :
    Near (𝓝 0) (quad σ (v p) x) := by
  obtain ⟨δ, hδ, C, hC, est⟩ := Patch.API.flat_estimate
  let J : Hy ℝ := jnorm 2 (v p - flat) x
  have bnd : J ≲ σ := Budget.bound_base.mp
    (h.close p x (hx.mono fun e => interior_subset e)).bound
  have jδ := (near_zero_iff.mpr (bnd.trans_strict hf.tiny)).ev_lt (Near.const _) hδ
  rw [near_nhds_iff]
  apply Bound.trans_strict _ hf.tiny
  calc
    _ ≲ σ⁻¹ * (C * J * J) := by
      apply Bound.of_le (.of_forall dist_nonneg)
      filter_upwards [h.trial, hx, hf.pos, jδ] with i ht hx hs hj
      rw [dist_zero_right, quad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
      have j0 : 0 ≤ J := jnorm_nonneg ..
      simpa only [res_flat, sub_zero] using est (Λ := 0) isOpen_interior hx (ht.good p)
        (good_euclidean _) hj.le (by rwa [abs_zero]) le_rfl (by rwa [sub_self, jnorm_zero_fun])
    _ ≲ σ⁻¹ * (σ * σ) := Bound.rfl.mul ((bnd.const_mul C).mul bnd)
    _ ≲ σ := .of_ev_eq (hf.pos.mono fun hs => inv_mul_cancel_left₀ hs.ne' _)

theorem flux_near [Patch.API] (h : Prospect b c σ f v g)
    (hf : Input a b c σ f) (m : Cut b c)
    (hp : Near (𝓝 p₀) p.val) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (m.lead p₀ x₀)) (fluxDensity m.ψ σ (v p) p.val x) := by
  have hr := hx.map_nhds continuous_rad.continuousAt
  have err : Near (𝓝 0) (m.ψ x * sink p.val x (quad σ (v p) x)) := by
    rcases lt_or_ge (rad x₀) c with hi | hi
    · have q := h.quad_near hf (hx.open isOpen_interior (disk_in hi)) p
      have n : Near (𝓝 (sink p₀ x₀ 0)) (sink p.val x (quad σ (v p) x)) :=
        (hp.prodMk (hx.prodMk q)).map_nhds sink_cont.continuousAt
      have e := (hx.map_nhds m.test.smooth.continuous.continuousAt).mul n
      rwa [show sink p₀ x₀ 0 = 0 by simp [sink], mul_zero] at e
    · refine (Near.const _).congr ?_
      have he : Ev (m.ψ x = 0) := hx.ev (m.outer x₀ hi)
      exact he.mono fun e => by rw [e, zero_mul]
  have ed : Near (𝓝 (m.lead p₀ x₀)) (edge m.ψ p.val x (σ⁻¹ • ((v p - flat) x))) := by
    by_cases hout : rad x₀ ≤ b ∨ c ≤ rad x₀
    · rw [Cut.lead, (m.off hout).self_of_nhds]
      exact (Near.const _).congr ((hx.ev (m.off hout)).mono fun e => (e _ _).symm)
    push Not at hout
    have xr : Ev (x ∈ ring b c) := hr.mem (Icc_mem_nhds hout.1 hout.2)
    have l : Near (𝓝 (tail p₀ x₀)) (σ⁻¹ • ((v p - flat) x)) := by
      refine (hf.lead (xr.mono fun e => ⟨hf.ab.le.trans e.1, e.2⟩) hp hx).congr ?_
      filter_upwards [h.agrees, xr] with i hi xr
      rw [Pi.sub_apply, hi p xr]
    exact (hp.prodMk (hx.prodMk l)).map_nhds m.edge_cont.continuousAt
  have total := err.add ed
  rw [zero_add] at total
  exact total

theorem positive [Patch.API] [Change.API] (h : Prospect b c σ f v g)
    (hf : Input a b c σ f) (p : Hy Tap) (hp : Ev (‖p.val‖ = 1)) :
    Ev (0 < p.val ⬝ᵥ Q (g p)) := by
  obtain ⟨m⟩ := cut_exists ((by linarith [hf.inner] : 0 < a).trans hf.ab) hf.bc
  obtain ⟨P, hP⟩ := exists_near_of_compactSpace p
  have hn := hP.map_nhds continuous_subtype_val.continuousAt
  have hne : P.val ≠ 0 := by
    rw [← norm_ne_zero_iff, hn.norm.eq_of_const hp]; exact one_ne_zero
  let F : Hy (X → ℝ) := fluxDensity m.ψ σ (v p) p.val
  let G := m.lead P.val
  obtain ⟨ε, hε, small⟩ : ∃ ε > 0, ε * volume.real (disk c) < ∫ x, G x := by
    have h0 := m.lead_pos hne
    have := measureReal_nonneg (μ := volume) (s := disk c)
    let q := (∫ x, m.lead P.val x) / (volume.real (disk c) + 1)
    have hq : 0 < q := by unfold q; positivity
    refine ⟨q, hq, lt_of_lt_of_eq (mul_lt_mul_of_pos_left (lt_add_one _) hq) ?_⟩
    exact div_mul_cancel₀ _ (by linarith)
  have unif : Ev (∀ x ∈ disk c, ‖G x - F x‖ ≤ ε) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨y, _, hy⟩ := disk_compact.exists_near hx
    have t := ((hy.map_nhds (m.lead_cont P.val).continuousAt).sub
      (h.flux_near hf m hn hy)).norm
    exact t.ev (ge_mem_nhds (by simpa))
  filter_upwards [h.trial, hf.pos, unif] with i ht hs unif
  obtain ⟨hi, eq⟩ := ht.flux hf.bc m.test (fun x hx => (m.inner x hx).self_of_nhds) σ p
  refine pos_of_mul_pos_right ?_ (inv_nonneg.mpr hs.le)
  rw [eq]
  change 0 < ∫ x, F x
  have out : ∀ x ∉ disk c, G x - F x = 0 := fun x hx =>
    sub_eq_zero.mpr ((m.lead_out P.val hx).trans (m.flux_out _ _ _ hx).symm)
  have err := (norm_setIntegral_le_of_norm_le_const
    disk_compact.measure_lt_top (μ := volume) unif).trans_lt small
  change Integrable (@F i) at hi
  have hg : Integrable G := m.lead_int _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero out,
    integral_sub hg hi,
    Real.norm_eq_abs] at err
  linarith only [(abs_lt.mp err).2]

end Prospect

public theorem finder [Patch.API] [Change.API] : Finder := by
  intro a b c σ f v g hf h
  apply (ev_exists (P := fun p => NoMoments (g p))).mp
  have pos : Ev (∀ p : Tap, ‖p.val‖ = 1 → 0 < p.val ⬝ᵥ Q (g p)) :=
    ev_forall.mpr fun p => ev_imp.mpr (h.positive hf p)
  filter_upwards [h.trial, pos] with i ht hp
  obtain ⟨p, hp⟩ := zero_of_pos _ (ht.Q_cont hf.bc) hp
  exact ⟨p, ht.cleared hf.bc p hp⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Furnace
