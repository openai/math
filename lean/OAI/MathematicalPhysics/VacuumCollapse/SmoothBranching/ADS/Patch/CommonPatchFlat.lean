module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Adj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Geometry of patching domains and linear obstruction spaces

First parts of `ADS.Patch.API`:
* Basic regions (annuli and excision).
* Cancellation of the linearized Euclidean moments; secant estimate for the nonlinear error.
* Detecting the adjoint kernel at Euclidean data with ten auxiliary columns;
  detection with zero columns when a patch kills the classical kernel.
* Also: ten columns suffice in general (`detect_small`).

Also contains a few tools used in the solver proof and applications:
* `exists_even_cutoff`, `lower_joint`, `Good.res_eq`.
* `res_tendsCAt`, `res_isBigO`; residual as a smooth function `Secant.eval` of jets.
* `Solves.tendsCOn` (continuous dependence).
* `Solves.jet`, `Solves.allJet` bound the correction by the size of the source (assuming
  bounded data jets). `lip_jet` and `bound_jet` are more general, allowing high derivatives
  of size `Q` and even hyper-order estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Constraint PDE _root_.Set Function _root_.Filter MeasureTheory
open scoped _root_.ContDiff Matrix.Norms.Elementwise Topology

/-! ## Regions -/

section

variable {a b : ℝ}

private theorem connected_rad (hb : 0 < b) (hab : a < b) :
    IsConnected ((rad (n := 3)) ⁻¹' Ioo a b) := by
  refine ⟨?_, isPreconnected_Ioo.preimage_rad (by decide)⟩
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hab hb)
  obtain ⟨x, hx⟩ := exists_ne (0 : V 3)
  use r • dir x
  have ⟨h₁, h₂⟩ := max_lt_iff.mp hr
  rw [mem_preimage, rad_smul, abs_of_pos h₂, rad_dir hx, mul_one]
  exact ⟨h₁, hr'⟩

public theorem region_shell (hb : 0 < b) (hab : a < b) : Region (shell a b) := by
  wlog ha : a ≠ 0 generalizing a
  · obtain rfl := not_ne_iff.mp ha
    have hn : (-1 : ℝ) < 0 := neg_neg_of_pos zero_lt_one
    have e : shell 0 b = shell (-1) b := by
      ext x
      exact and_congr (iff_of_true (rad_nonneg x) (hn.le.trans (rad_nonneg x))) Iff.rfl
    rw [e]
    exact this (hn.trans hb) hn.ne
  refine ⟨(isCompact_rad_le b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) (fun _ hx => hx.2), ?_, ?_⟩
  · refine (connected_rad hb hab).subset_closure
      (interior_maximal (preimage_mono Ioo_subset_Icc_self)
        (isOpen_Ioo.preimage continuous_rad)) ?_
    rw [closure_rad_preimage_Ioo ha hb hab]
    exact interior_subset
  · intro x hx
    obtain ⟨v, hv⟩ := radial_cone ha hb hab hx
    exact ⟨v, hv.mono fun _ hz hy t ht => Ioo_subset_Icc_self (hz hy t ht)⟩

private theorem connected_open_right {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsOpen s) (ht : IsOpen t)
    (hu : IsPreconnected (s ∪ t)) (hi : IsConnected (s ∩ t)) : IsConnected t := by
  refine ⟨hi.nonempty.mono inter_subset_right, ?_⟩
  have aux {a b : Set X} (ha : IsOpen a) (hb : IsOpen b) (hc : t ⊆ a ∪ b)
      (na : (t ∩ a).Nonempty) (nb : (t ∩ b).Nonempty) :
      (t ∩ (a ∩ b)).Nonempty ∨ (s ∩ t ∩ b).Nonempty := by
    obtain ⟨x, -, hxa, xt, xb⟩ := hu (s ∪ a) (t ∩ b) (hs.union ha) (ht.inter hb)
      (union_subset (subset_union_left.trans subset_union_left)
        (fun y yt => (hc yt).imp (fun h => Or.inr h) (fun h => ⟨yt, h⟩)))
      (na.mono fun _ h => ⟨Or.inr h.1, Or.inr h.2⟩)
      (nb.mono fun _ h => ⟨Or.inr h.1, h⟩)
    rcases hxa with h | h
    · exact Or.inr ⟨x, ⟨h, xt⟩, xb⟩
    · exact Or.inl ⟨x, xt, h, xb⟩
  intro a b ha hb hc na nb
  rcases aux ha hb hc na nb with h | h
  · exact h
  rcases aux hb ha (union_comm a b ▸ hc) nb na with g | g
  · rwa [inter_comm a b]
  exact (hi.isPreconnected a b ha hb (inter_subset_right.trans hc) g h).mono
    (inter_subset_inter_left _ inter_subset_right)

variable {D : Set (V 3)} {c : V 3} {r : ℝ}

private theorem bigger (sub : {x | rad (x - c) ≤ r} ⊆ interior D) :
    ∃ R > r, {x | rad (x - c) < R} ⊆ interior D := by
  let f (x : V 3) := rad (x - c)
  have ck : IsCompact ({x | f x ≤ r + 1} \ interior D) :=
    ((Homeomorph.subRight c).isCompact_preimage.mpr (isCompact_rad_le _)).diff isOpen_interior
  have cf : Continuous f := continuous_rad.comp (continuous_id.sub continuous_const)
  obtain ⟨R, h, h'⟩ := exists_Ico_subset_of_mem_nhds
    (inter_mem (gt_mem_nhds (lt_add_one r))
      ((ck.image cf).isClosed.isOpen_compl.mem_nhds
        (by rintro ⟨x, hx, he⟩; exact hx.2 (sub he.le)))) (exists_gt _)
  refine ⟨R, h, ?_⟩
  intro x hx
  rcases le_total (f x) r with hy | hy
  · exact sub hy
  have ⟨hm, hn⟩ := h' ⟨hy, hx⟩
  by_contra hh
  exact hn ⟨x, ⟨(show f x < r + 1 from hm).le, hh⟩, rfl⟩

private theorem excise_mem {x : V 3} (hx : x ∈ interior D) (hr : r < rad (x - c)) :
    x ∈ interior (excise D c r) := by
  rw [mem_interior_iff_mem_nhds]
  have cn := (continuous_rad.comp (continuous_id.sub (continuous_const (y := c)))).tendsto x
  filter_upwards [mem_interior_iff_mem_nhds.mp hx, cn.eventually (lt_mem_nhds hr)]
    with y hy h using ⟨hy, h.le⟩

private theorem cone_inter (hd : Region D) {x : V 3} (hx : x ∈ D)
    {S : Set (V 3)} (hs : S ∈ 𝓝 x) :
    ∃ w, ∀ᶠ z : V 3 × V 3 in 𝓝 (x, w),
      z.1 ∈ D ∩ S → ∀ t ∈ Ioc (0 : ℝ) 1, z.1 + t • z.2 ∈ D ∩ S := by
  obtain ⟨v, hv⟩ := hd.cone x hx
  have ct : Continuous (fun p : (V 3 × V 3) × ℝ => p.1.1 + p.2 • p.1.2) := by fun_prop
  have h := ct.tendsto ((x, v), 0)
  simp only [zero_smul, add_zero] at h
  rw [nhds_prod_eq] at h
  obtain ⟨A, ha, B, hb, hh⟩ := Filter.mem_prod_iff.mp (h hs)
  obtain ⟨r', hr', hB⟩ := exists_Ico_subset_of_mem_nhds
    (inter_mem hb (gt_mem_nhds zero_lt_one)) (exists_gt _)
  obtain ⟨r, hr, hr''⟩ := exists_between hr'
  use r • v
  have hm := (continuous_fst.prodMk (continuous_snd.const_smul r⁻¹)).tendsto (x, r • v)
  simp only [Pi.smul_apply, inv_smul_smul₀ hr.ne'] at hm
  filter_upwards [hm.eventually hv, hm ha] with z hz hz' hmem t ht
  have pos := mul_pos ht.1 hr
  have ⟨hbt, hlt⟩ := hB ⟨pos.le, (mul_le_of_le_one_left hr.le ht.2).trans_lt hr''⟩
  rw [← smul_inv_smul₀ hr.ne' z.2, smul_smul]
  exact ⟨hz hmem.1 _ ⟨pos, hlt.le⟩, @hh ((z.1, r⁻¹ • z.2), t * r) ⟨hz', hbt⟩⟩

public theorem region_excise (hd : Region D) (hr : 0 < r)
    (sub : {x | rad (x - c) ≤ r} ⊆ interior D) : Region (excise D c r) := by
  have cn : Continuous (fun x : V 3 => rad (x - c)) :=
    continuous_rad.comp (continuous_id.sub continuous_const)
  obtain ⟨R, hR, h⟩ := bigger sub
  refine ⟨hd.compact.inter_right (isClosed_le continuous_const cn), ?_, ?_⟩
  · let B := {x | rad (x - c) < R}
    refine connected_open_right (s := B) (isOpen_lt cn continuous_const) isOpen_interior ?_ ?_
    · convert hd.interior_connected.isPreconnected using 1
      refine Subset.antisymm (union_subset h (interior_mono fun _ hz => hz.1)) ?_
      intro x hx
      cases lt_or_ge (rad (x - c)) R with
      | inl hx' => exact Or.inl hx'
      | inr hx' => exact Or.inr (excise_mem hx (hR.trans_le hx'))
    · -- Intersection contains the open annulus, and lies in its closure.
      let e := Homeomorph.subRight c
      have hc := e.isConnected_preimage.mpr (connected_rad (hr.trans hR) hR)
      refine hc.subset_closure ?_ ?_
      · exact fun x hx => ⟨hx.2, excise_mem (h hx.2) hx.1⟩
      · rw [← e.preimage_closure, closure_rad_preimage_Ioo hr.ne' (hr.trans hR) hR]
        exact fun x hx => ⟨(interior_subset hx.2).2, (show rad (x - c) < R from hx.1).le⟩
  · intro x hx
    rcases lt_or_ge (rad (x - c)) R with hx' | hx'
    · obtain ⟨v, hv⟩ := radial_cone hr.ne' (hr.trans hR) hR ⟨hx.2, hx'.le⟩
      use v
      have ct : Continuous (fun z : V 3 × V 3 => (z.1 - c, z.2)) := by fun_prop
      filter_upwards [(ct.tendsto (x, v)).eventually hv,
        (continuous_fst.tendsto (x, v)).eventually ((cn.tendsto x).eventually
          (gt_mem_nhds hx'))] with z hz hy hmem t ht
      have hu : rad (z.1 + t • z.2 - c) ∈ Ioo r R := by
        rw [add_sub_right_comm]
        exact hz ⟨hmem.2, hy.le⟩ t ht
      exact ⟨interior_subset (h hu.2), hu.1.le⟩
    · apply cone_inter hd hx.1 (S := {y | r ≤ rad (y - c)})
      exact cn.tendsto x (Ici_mem_nhds (hR.trans_le hx'))

public theorem region_hollow (hd : Region D) (h : Central D)
    (hr : 0 < r) (hc : r < rad c)
    (sub : {x | rad (x - c) ≤ r} ⊆ interior D) : Region (hollow D c r) := by
  have e : hollow D c r = excise (excise D c r) (-c) r := by
    ext
    simp only [hollow, excise, sub_neg_eq_add, mem_ofPred_eq, and_assoc]
  rw [e]
  apply region_excise (region_excise hd hr sub) hr
  intro x hx
  change rad (x - -c) ≤ r at hx
  rw [sub_neg_eq_add] at hx
  apply excise_mem
  · have hx' : -x ∈ interior D := sub (by rw [mem_ofPred_eq, ← neg_add', rad_neg]; exact hx)
    rw [mem_interior_iff_mem_nhds] at hx' ⊢
    filter_upwards [continuous_neg.tendsto x hx'] with y hy
    exact neg_neg y ▸ h (show -y ∈ D from hy)
  · have h' := rad_sub_le (x + c) (x - c)
    rw [show x + c - (x - c) = (2 : ℝ) • c by rw [two_smul]; abel,
      rad_smul, abs_of_pos two_pos] at h'
    linarith only [h', hc, hx]

end

/-! ## Flat moments -/

section

private def HasInt (f : V 3 → ℝ) (a : ℝ) : Prop := Integrable f ∧ ∫ x, f x = a

namespace HasInt

variable {f g : V 3 → ℝ} {a b : ℝ}

theorem add (h : HasInt f a) (k : HasInt g b) : HasInt (fun x => f x + g x) (a + b) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩

theorem sub (h : HasInt f a) (k : HasInt g b) : HasInt (fun x => f x - g x) (a - b) :=
  ⟨h.1.sub k.1, by rw [integral_sub h.1 k.1, h.2, k.2]⟩

theorem mul (c : ℝ) (h : HasInt f a) : HasInt (fun x => c * f x) (c * a) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

theorem sum {f : Fin 3 → V 3 → ℝ} {a : Fin 3 → ℝ} (h : ∀ i, HasInt (f i) (a i)) :
    HasInt (fun x => ∑ i, f i x) (∑ i, a i) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).1),
    by
      rw [integral_finsetSum _ (fun i _ => (h i).1)]
      exact Finset.sum_congr rfl fun i _ => (h i).2⟩

theorem parts (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (i : Fin 3) :
    HasInt (fun x => f x * pd i g x) (- ∫ x, pd i f x * g x) := by
  have h : Integrable (fun x => f x * pd i g x) :=
    (hf.continuous.mul (hg.pd i (m := ∞) le_rfl).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ _).mul_left
  exact ⟨h, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((hf.pd i (m := ∞) le_rfl).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hc.mul_left)
    h ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)⟩

variable {A : V 3 → Mat 3 3}

theorem matrix (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (k i j : Fin 3) :
    HasInt (fun x => f x * pd k A x i j) (- ∫ x, pd k f x * A x i j) := by
  let p := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have h := parts (g := p ∘ A) hf (p.contDiff.comp ha) (hc.comp_left (map_zero p)) k
  have e (x) : pd k (p ∘ A) x = pd k A x i j :=
    pd_clm_comp p (ha.differentiable (by simp) x)
  simp_rw [e] at h
  exact h

theorem d (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (k i j : Fin 3) :
    HasInt (fun x => pd k A x i j) 0 := by
  simpa only [one_mul, pd_const, zero_mul, integral_zero, neg_zero] using
    matrix (f := fun _ => 1) contDiff_const ha hc k i j

theorem xd (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (l k i j : Fin 3) :
    HasInt (fun x => x l * pd k A x i j)
      (if l = k then - ∫ x, A x i j else 0) := by
  have h := matrix (f := fun x => x l) (by fun_prop) ha hc k i j
  simp_rw [pd_proj] at h
  split_ifs at h ⊢
  · simpa only [one_mul] using h
  · simpa only [zero_mul, integral_zero, neg_zero] using h

theorem sum_zero {f : Fin 3 → V 3 → ℝ} (h : ∀ i, HasInt (f i) 0) :
    HasInt (fun x => ∑ i, f i x) 0 := by
  simpa only [Finset.sum_const_zero] using sum h

end HasInt

public theorem moments_L {v : Pair} (hs : IsSymm v) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : NoMoments (L v) := by
  have ha : ContDiff ℝ ∞ (fst v) := hv.fst
  have hb : ContDiff ℝ ∞ (snd v) := hv.snd
  have hca : HasCompactSupport (fst v) := hc.comp_left (g := Prod.fst) rfl
  have hcb : HasCompactSupport (snd v) := hc.comp_left (g := Prod.snd) rfl
  have had (j) : ContDiff ℝ ∞ (pd j (fst v)) := ha.pd j le_rfl
  have hcad (j) : HasCompactSupport (pd j (fst v)) := hca.fderiv_apply ℝ _
  constructor
  · exact (HasInt.sum_zero fun i => HasInt.sum_zero fun j =>
      HasInt.d (had j) (hcad j) i i j).2
  · intro k
    simp only [boost, L, Finset.mul_sum]
    refine (HasInt.sum_zero fun i => HasInt.sum_zero fun j => ?_).2
    have h := HasInt.xd (had j) (hcad j) k i i j
    rwa [(HasInt.d ha hca j i j).2, neg_zero, ite_self] at h
  · intro i
    exact (HasInt.sum_zero fun j => HasInt.d hb hcb j i j).2
  · intro k l
    have h (i j : Fin 3) : HasInt (fun x => x i * (L v x).2 j) (- ∫ x, snd v x j i) := by
      simpa only [L, Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
        HasInt.sum fun m => HasInt.xd hb hcb i m j m
    rw [rotation, ((h k l).sub (h l k)).2, sub_eq_zero, neg_inj]
    exact integral_congr_ae (Eventually.of_forall fun x => (hs x).2.apply k l)

public theorem moments_flatL {v : Data} (hs : IsSymm v) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : NoMoments (flatL v) := by
  let e (z : Mat 3 3 × Mat 3 3) := (z.1.trace • 1 - z.1, z.2 - z.2.trace • 1)
  refine moments_L (v := e ∘ v) (fun x => ?_) ?_ (hc.comp_left (by simp [e]))
  · exact ⟨(Matrix.isSymm_one.smul _).sub (hs x).1, (hs x).2.sub (Matrix.isSymm_one.smul _)⟩
  · refine ContDiff.comp ?_ hv
    have t := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap.contDiff (n := ∞)
    exact (((t.comp contDiff_fst).smul contDiff_const).sub contDiff_fst).prodMk
      (contDiff_snd.sub ((t.comp contDiff_snd).smul contDiff_const))

public theorem moments_even {f : Source} (hp : mirrorS f = f) (hm : mass f = 0)
    (hr : ∀ i j, rotation f i j = 0) : NoMoments f := by
  have odd (g : V 3 → ℝ) (h : ∀ x, g (-x) = -g x) : ∫ x, g x = 0 := by
    have hh := integral_neg_eq_self g volume
    simp_rw [h, integral_neg] at hh
    exact neg_eq_self.mp hh
  have he (x : V 3) : f (-x) = ((f x).1, -(f x).2) := by
    rw [← congrFun hp (-x), mirrorS, neg_neg]; rfl
  refine ⟨hm, fun i => odd _ (fun x => ?_), fun i => odd _ (fun x => ?_), hr⟩
  · rw [he, Pi.neg_apply, neg_mul]
  · rw [he]; rfl

end

/-! ## Flat columns

We use a nonnegative interior bump times the formal adjoint solutions, i.e.
affine functions with skew vector gradient. No Gram matrix inversion is needed.
-/

namespace Flat

open Constraint.Adj

local notation "X" => V 3
local notation "X'" => X →L[ℝ] ℝ

def aff (a : ℝ) (A : X') (b : X) (B : Fin 3 → X') : Source :=
  fun x => (a + A x, fun i => b i + B i x)

/-- Coefficient of the linear part. -/
def c (A : X') (i : Fin 3) : ℝ := A (Pi.single i 1)

def Skew (B : Fin 3 → X') : Prop := ∀ i j, c (B i) j = -c (B j) i

def IsAff (y : Source) : Prop :=
  ∃ a A b B, Skew B ∧ y = aff a A b B

variable {U : Set X} {y z : Source}

theorem affine_of_hessian {f : X → ℝ} (ho : IsOpen U) (hc : IsPreconnected U)
    {p} (hp : p ∈ U) (hf : ContDiffOn ℝ 2 f U)
    (hz : ∀ x ∈ U, ∀ i j, pd i (pd j f) x = 0) :
    ∃ a, EqOn f (fun x => a + fderiv ℝ f p x) U := by
  refine ⟨f p - fderiv ℝ f p p, ho.eqOn_of_fderiv_eq hc
    (hf.differentiableOn (by decide)) (by fun_prop) ?_ hp (by simp)⟩
  intro x hx
  have eq (j) : pd j f x = pd j f p := by
    refine ho.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hc ?_ ?_ hx hp
    · intro v hv
      have h : ContDiffAt ℝ 1 (pd j f) v :=
        (hf.contDiffAt (ho.mem_nhds hv)).pd j (by decide)
      exact (h.differentiableAt one_ne_zero).differentiableWithinAt
    · intro v hv
      ext w
      simp [fderiv_apply_eq_sum_pd, hz _ hv]
  rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  ext w
  simp_rw [fderiv_apply_eq_sum_pd, eq]

theorem classify (ho : IsOpen U) (hc : IsConnected U)
    (h : AdjKernel 0 Data.euclidean y U)
    (hz : ∀ q, coef 0 Data.euclidean q = 0) : ∃ z, IsAff z ∧ EqOn y z U := by
  have he (q) : pair y (coef 0 Data.euclidean q) = 0 := by
    rw [hz]
    ext; simp [pair, sc, vec]
  have hs : ContDiffOn ℝ 2 (sc y) U := h.1.fst
  have hv (i) : ContDiffOn ℝ 2 (vec y i) U := contDiffOn_pi.mp h.1.snd i
  obtain ⟨p, hp⟩ := hc.nonempty
  have hs2 (x) (hx : x ∈ U) (i j) : pd i (pd j (sc y)) x = 0 := by
    have g := (h.2 x hx i j).1
    simp only [cofactor, he, Pi.zero_apply, pd_zero, neg_zero, Finset.sum_const_zero,
      add_zero, pd_comm (hs.contDiffAt (ho.mem_nhds hx)) j i] at g
    exact self_eq_neg.mp (eq_neg_of_add_eq_zero_left g)
  have hv2 (k x) (hx : x ∈ U) (i j) : pd i (pd j (vec y k)) x = 0 := by
    have g := momentum_deriv h ho hx
    simp only [he, pd_zero] at g
    have s := fun l => pd_comm ((hv l).contDiffAt (ho.mem_nhds hx))
    linarith only [g k j i, g i j k, g k i j, s k i j, s i k j, s j i k]
  obtain ⟨a, ha⟩ := affine_of_hessian ho hc.isPreconnected hp hs hs2
  choose b hb using fun k => affine_of_hessian ho hc.isPreconnected hp (hv k) (hv2 k)
  refine ⟨_, ⟨a, fderiv ℝ (sc y) p, b, fun i => fderiv ℝ (vec y i) p, ?_, rfl⟩,
    fun x hx => Prod.ext (ha hx) (funext fun i => hb i hx)⟩
  intro i j
  change pd j (vec y i) p = - pd i (vec y j) p
  have g := (h.2 p hp i j).2
  rw [Adj.momentum, he, Pi.zero_apply] at g
  linarith only [g]

namespace IsAff

theorem smooth (h : IsAff y) : ContDiff ℝ ∞ y := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  unfold aff
  fun_prop

theorem zero : IsAff 0 := by
  refine ⟨0, 0, 0, 0, by simp [Skew, c], ?_⟩
  ext <;> simp [aff]

theorem add (h : IsAff y) (h' : IsAff z) : IsAff (y + z) := by
  obtain ⟨a, A, b, B, k, rfl⟩ := h
  obtain ⟨a', A', b', B', k', rfl⟩ := h'
  refine ⟨a + a', A + A', b + b', B + B', fun i j => ?_, ?_⟩
  · change c (B i) j + c (B' i) j = -(c (B j) i + c (B' j) i)
    rw [k, k']; abel
  · ext
    · exact add_add_add_comm ..
    · exact add_add_add_comm ..

theorem smul (r : ℝ) (h : IsAff y) : IsAff (r • y) := by
  obtain ⟨a, A, b, B, k, rfl⟩ := h
  refine ⟨r * a, r • A, r • b, r • B, fun i j => ?_, ?_⟩
  · change r * c (B i) j = -(r * c (B j) i)
    rw [k, mul_neg]
  · ext
    · exact mul_add ..
    · exact mul_add ..

theorem turn (h : IsAff y) : IsAff (turnS y) := by
  obtain ⟨a, A, b, B, k, rfl⟩ := h
  refine ⟨a, A, -b, -B, fun i j => ?_, ?_⟩
  · exact congrArg Neg.neg (k i j)
  · ext
    · rfl
    · exact neg_add ..

theorem mirror (h : IsAff y) : IsAff (mirrorS y) := by
  obtain ⟨a, A, b, B, k, rfl⟩ := h
  refine ⟨a, -A, -b, B, k, ?_⟩
  ext <;> simp [aff, mirrorS, turnS, add_comm]

end IsAff

theorem expand (A : X') (x : X) : A x = ∑ i, c A i * x i := by
  simpa only [A.fderiv, pd, c, smul_eq_mul, mul_comm] using
    fderiv_apply_eq_sum_pd A 0 x

theorem aff_int {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hz : ∫ x, f x = 0) (a : ℝ) (A : X') :
    HasInt (fun x => (a + A x) * f x) (∑ i, c A i * ∫ x, x i * f x) := by
  simp_rw [expand A, add_mul, Finset.sum_mul, mul_assoc]
  have h0 : HasInt f 0 := ⟨hf.integrable_of_hasCompactSupport hc, hz⟩
  have h (i : Fin 3) : HasInt (fun x => x i * f x) (∫ x, x i * f x) :=
    ⟨((continuous_apply i).mul hf).integrable_of_hasCompactSupport hc.mul_left, rfl⟩
  simpa only [mul_zero, zero_add] using
    (h0.mul a).add (HasInt.sum fun i => (h i).mul (c A i))

theorem skew_sum {B : Fin 3 → X'} (k : Skew B) {m : Fin 3 → Fin 3 → ℝ}
    (s : ∀ i j, m i j = m j i) : ∑ i, ∑ j, c (B i) j * m i j = 0 := by
  apply self_eq_neg.mp
  nth_rw 1 [Finset.sum_comm]
  simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [k, s, neg_mul]

theorem orth (hy : IsAff y) (hz : Continuous z) (hc : HasCompactSupport z)
    (hm : NoMoments z) : ∫ x, pair y z x = 0 := by
  have cv (i) := continuous_pi_iff.mp hz.snd i
  have hv (i) : HasCompactSupport (vec z i) := hc.comp_left (g := fun p : ℝ × X => p.2 i) rfl
  have hi (i j) : Integrable (fun x => x j * (z x).2 i) :=
    ((continuous_apply j).mul (cv i)).integrable_of_hasCompactSupport (hv i).mul_left
  have hs (i j) : ∫ x, x j * (z x).2 i = ∫ x, x i * (z x).2 j := by
    rw [← sub_eq_zero, ← integral_sub (hi i j) (hi j i)]
    exact hm.rotation j i
  obtain ⟨a, A, b, B, k, rfl⟩ := hy
  have h := ((aff_int hz.fst (hc.comp_left (g := Prod.fst) rfl) hm.mass a A).add
    (HasInt.sum fun i => aff_int (cv i) (hv i) (hm.momentum i) (b i) (B i))).2
  have hb (i) : ∫ x, x i * (z x).1 = 0 := hm.boost i
  simp only [hb, mul_zero, Finset.sum_const_zero, zero_add] at h
  exact h.trans (skew_sum k hs)

end Flat

/-! Even cutoff. -/

public theorem exists_even_cutoff {K U : Set (V 3)}
    (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ χ : V 3 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      (Central U → ∀ x, χ (-x) = χ x) := by
  have aux {S} (hc : IsCompact S) (sub : S ⊆ U) :
      ∃ χ : V 3 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ U ∧ (∀ x ∈ S, ∀ᶠ y in 𝓝 x, χ y = 1) := by
    obtain ⟨T, hT, h⟩ := exists_compact_superset hc
    obtain ⟨χ, hχ, hr, h1, h0⟩ := exists_contDiff_cutoff_of_isClosed hc.isClosed
      (hu.inter isOpen_interior).isClosed_compl
      (disjoint_compl_right.mono_left (subset_inter sub h))
    have hS : tsupport χ ⊆ U ∩ interior T := by
      intro x hx
      by_contra hn
      exact notMem_tsupport_iff_eventuallyEq.mpr (h0.filter_mono (nhds_le_nhdsSet hn)) hx
    exact ⟨χ, hχ, hr, hT.of_isClosed_subset (isClosed_tsupport χ)
      (fun _ hx => interior_subset (hS hx).2), hS.trans inter_subset_left,
      fun _ hx => h1.filter_mono (nhds_le_nhdsSet hx)⟩
  by_cases h : Central U
  · obtain ⟨χ, hc, hr, hk, hs, h1⟩ := aux (hk.union (hk.image continuous_neg))
      (union_subset hs (image_subset_iff.mpr fun _ hx => h (hs hx)))
    refine ⟨fun x => χ x * χ (-x), hc.mul (hc.comp contDiff_id.neg),
      fun x => ⟨mul_nonneg (hr _).1 (hr _).1,
        (mul_le_of_le_one_left (hr _).1 (hr _).2).trans (hr _).2⟩, hk.mul_right,
      tsupport_mul_subset_left.trans hs, ?_, fun _ x => by simp only [neg_neg, mul_comm]⟩
    intro x hx
    filter_upwards [h1 x (.inl hx), (continuous_neg.tendsto x).eventually
      (h1 _ (.inr (mem_image_of_mem _ hx)))] with y hy hy'
    rw [hy, hy', one_mul]
  · obtain ⟨χ, hc, hr, hk, hs, h1⟩ := aux hk hs
    exact ⟨χ, hc, hr, hk, hs, h1, fun k => (h k).elim⟩

public theorem Central.interior {U} (h : Central U) : Central (interior U) := by
  intro x hx
  rw [mem_interior_iff_mem_nhds] at hx ⊢
  have g := continuous_neg.tendsto (-x)
  simp only [neg_neg] at g
  filter_upwards [g hx] with y hy
  exact neg_neg y ▸ h (show -y ∈ U from hy)

namespace Flat

open Constraint.Adj

def space (χ : V 3 → ℝ) : Submodule ℝ Source where
  carrier := {g | ∃ y, IsAff y ∧ g = χ • y}
  zero_mem' := ⟨0, IsAff.zero, (smul_zero χ).symm⟩
  add_mem' := by
    rintro _ _ ⟨_, hy, rfl⟩ ⟨_, hz, rfl⟩
    exact ⟨_, hy.add hz, (smul_add χ ..).symm⟩
  smul_mem' := by
    rintro r _ ⟨_, hy, rfl⟩
    exact ⟨_, hy.smul r, smul_comm ..⟩

variable {χ : V 3 → ℝ} {y z : Source}

theorem gram (hc : Continuous χ) (hk : HasCompactSupport χ) (hr : 0 ≤ χ)
    (hy : IsAff y) (ho : ∫ x, pair y (χ • y) x = 0) : χ • y = 0 := by
  let q (x : V 3) := (sc y x)^2 + ∑ i, (vec y i x)^2
  have cq : Continuous q := by
    have hs : Continuous (sc y) := hy.smooth.continuous.fst
    have hv (i) : Continuous (vec y i) := continuous_pi_iff.mp hy.smooth.continuous.snd i
    exact (hs.pow 2).add (continuous_finsetSum _ fun i _ => (hv i).pow 2)
  have hq (x) : 0 ≤ q x :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have eq (x) : pair y (χ • y) x = χ x * q x := by
    simp only [pair, q, sc, vec, Pi.smul_apply', Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, sq, mul_add, Finset.mul_sum]
    simp only [mul_left_comm (χ x)]
  simp_rw [eq] at ho
  funext x
  have hx : χ x * q x = 0 := by
    by_contra ne
    exact (integral_pos_of_integrable_nonneg_nonzero (hc.mul cq)
      ((hc.mul cq).integrable_of_hasCompactSupport hk.mul_right)
      (fun p => mul_nonneg (hr p) (hq p)) ne).ne' ho
  change χ x • y x = 0
  rcases mul_eq_zero.mp hx with h | h
  · rw [h, zero_smul]
  · obtain ⟨hs, hv⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hv
    have hyx : y x = 0 := Prod.ext (sq_eq_zero_iff.mp hs)
      (funext fun i => sq_eq_zero_iff.mp (he i (Finset.mem_univ _)))
    rw [hyx, smul_zero]

theorem columns {D} (hd : Region D) (hz : ∀ q, coef 0 Data.euclidean q = 0) :
    ∃ S, FlatColumns D S := by
  have hc := hd.interior_connected
  obtain ⟨p, hp⟩ := hc.nonempty
  obtain ⟨χ, hχ, hr, hk, hs, h1, he⟩ := exists_even_cutoff isCompact_singleton isOpen_interior
    (singleton_subset_iff.mpr hp)
  have n : 0 ≤ χ := fun x => (hr x).1
  refine ⟨space χ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨hχ.smul hy.smooth, (tsupport_smul_subset_left χ y).trans hs⟩
  · intro z h ho
    obtain ⟨y, hy, heq⟩ := classify isOpen_interior hc h hz
    have hi := ho (χ • y) ⟨y, hy, rfl⟩
    have f : pair z (χ • y) = pair y (χ • y) := by
      funext x
      by_cases hx : χ x = 0
      · simp [pair, sc, vec, Pi.smul_apply', hx]
      simp only [pair, sc, vec, heq (hs (subset_tsupport χ hx))]
    rw [f] at hi
    have zero := gram hχ.continuous hk n hy hi
    refine vanish_local h isOpen_interior (fun _ _ q => ?_)
      hc.isPreconnected Subset.rfl hp ?_
    · rw [hz]
      exact contDiffAt_const
    filter_upwards [h1 p rfl, isOpen_interior.eventually_mem hp] with x hx hxi
    simpa only [Pi.smul_apply', hx, one_smul, heq hxi] using congrFun zero x
  · rintro _ ⟨y, hy, rfl⟩ hm
    exact gram hχ.continuous hk n hy
      (orth hy (hχ.smul hy.smooth).continuous hk.smul_right hm)
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, hy.turn, ?_⟩
    funext x
    exact Prod.ext rfl (smul_neg (χ x) (y x).2).symm
  · rintro h _ ⟨y, hy, rfl⟩
    refine ⟨_, hy.mirror, ?_⟩
    funext x
    rw [mirrorS, turnS, Pi.smul_apply', he h.interior]
    exact Prod.ext rfl (smul_neg (χ x) (y (-x)).2).symm

end Flat

/-! ## Smooth preliminaries and the no-kernel case -/

sb_fix_matrix

section

open Constraint.Change

variable [Change.API] {U : Set (V 3)} {w : Data} {x : V 3}

public theorem Good.encode_cd (hw : Good U w) (hu : IsOpen U) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (encode w) x :=
  (Change.API.enc (hw.valid _ hx).pos.det_pos).comp x (hw.smooth.contDiffAt (hu.mem_nhds hx))

public theorem Good.res_eq (Λ : ℝ) (hw : Good U w) (hu : IsOpen U) (hx : x ∈ U) :
    Res Λ w x = L (encode w) x + N Λ (encode w) x :=
  Change.API.identity_at Λ ((hu.eventually_mem hx).mono fun y hy =>
    ⟨(hw.valid y hy).pos, (hw.valid y hy).symm⟩)
    ((hw.smooth.contDiffAt (hu.mem_nhds hx)).of_le (by decide))

theorem Good.coef (Λ : ℝ) (hw : Good U w) (hu : IsOpen U) (hx : x ∈ U) (q : Jet) :
    ContDiffAt ℝ ∞ (Adj.coef Λ w q) x := by
  have h := hw.encode_cd hu hx
  have hj : ContDiffAt ℝ ∞ (jet (encode w)) x :=
    h.prodMk (contDiffAt_pi.mpr fun i => h.fst.pd i le_rfl)
  have g := Change.API.lower Λ (z := jet (encode w) x)
    (toH_posDef (hw.valid _ hx).pos).det_pos
  exact ((g.fderiv_right le_rfl).comp x hj).clm_apply contDiffAt_const

public theorem detects_bot {Λ : ℝ} {D}
    (hd : Region D) (hw : Good (interior D) w)
    (ho : IsOpen U) (hv : U.Nonempty) (hs : U ⊆ D)
    (h : ∀ y, AdjKernel Λ w y U → EqOn y 0 U) : Detects Λ w D ⊥ := by
  obtain ⟨p, hp⟩ := hv
  have hu := interior_maximal hs ho
  constructor
  · intro g hg
    rw [show g = 0 from hg]
    exact ⟨contDiff_const, by simp⟩
  · intro y hy _
    exact Adj.vanish_local hy isOpen_interior
      (fun _ hz q => (hw.coef Λ isOpen_interior hz q).of_le (by decide))
      hd.interior_connected.isPreconnected Subset.rfl (hu hp)
      ((h y (hy.mono hu)).eventuallyEq_of_mem (ho.mem_nhds hp))

end

open Constraint.Change in
public theorem lower_joint [Change.API] (p : ℝ × Jet) (hd : 0 < p.2.1.1.det) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Jet => lower z.1 z.2) p := by
  have e (z : ℝ × Jet) :
      lower z.1 z.2 = lower 0 z.2 + z.1 • (lower 1 z.2 - lower 0 z.2) := by
    apply Prod.ext
    · simp only [lower, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, extrinsic]
      ring
    · simp only [lower, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, sub_self, smul_zero, add_zero]
  rw [funext e]
  have h (Λ) := (Change.API.lower Λ hd).comp p contDiffAt_snd
  exact (h 0).add (contDiffAt_fst.smul ((h 1).sub (h 0)))

/-! ## Flat secant estimate

Work with the residual as a smooth function of a formal 2-jet. At Euclidean
data the second prolongation of `enc` differentiates to the prolongation
of the linearization. Meanwhile the lower part of the equation differentiates
to zero (homogeneity). Thus we get the claimed linearization on field jets,
and the rest is a mean value bound.
-/

namespace Secant

open Constraint.Change

local notation "X" => V 3

public abbrev P (E : Type) := E × (Fin 3 → E)

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u v : X → E} {x : X} {f : E → F}

@[expose] public def j (u : X → E) (x : X) : P E := (u x, fun i => pd i u x)

def lift (f : E → F) (p : P E) : P F := (f p.1, fun i => fderiv ℝ f p.1 (p.2 i))

theorem j_cd (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (j u) x :=
  h.prodMk (contDiffAt_pi.mpr fun i => h.pd i le_rfl)

theorem lift_cd {p} (hf : ContDiffAt ℝ ∞ f p.1) :
    ContDiffAt ℝ ∞ (lift f) p :=
  (hf.comp p contDiffAt_fst).prodMk (contDiffAt_pi.mpr fun i =>
    ((hf.fderiv_right le_rfl).comp p contDiffAt_fst).clm_apply
      (contDiffAt_pi.mp contDiffAt_snd i))

theorem lift_const (f : E → F) (a) : lift f (a, 0) = (f a, 0) :=
  Prod.ext rfl (funext fun _ => map_zero _)

theorem lift_d {a} (hf : ContDiffAt ℝ ∞ f a) (w : P E) :
    fderiv ℝ (lift f) (a, 0) w = (fderiv ℝ f a w.1, fun i => fderiv ℝ f a (w.2 i)) := by
  let p : P E := (a, 0)
  let b (i) : P E →L[ℝ] E :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ..)
  have h1 := (hf.differentiableAt (by decide)).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ E (Fin 3 → E)).hasFDerivAt
  have hh : DifferentiableAt ℝ (fun z : P E => fderiv ℝ f z.1) p :=
    ((hf.fderiv_right (m := 1) (by decide)).comp p contDiffAt_fst).differentiableAt one_ne_zero
  have h2 (i) : HasFDerivAt (fun z : P E => fderiv ℝ f z.1 (z.2 i))
      ((fderiv ℝ f a).comp (b i)) p := by
    have h := hh.hasFDerivAt.clm_apply (b i).hasFDerivAt
    rw [show b i p = 0 from rfl, map_zero, add_zero] at h
    exact h
  exact DFunLike.congr_fun (h1.prodMk (hasFDerivAt_pi.mpr h2)).fderiv w

theorem j_congr (h : u =ᶠ[𝓝 x] v) : j u x = j v x :=
  Prod.ext h.self_of_nhds (funext fun _ => h.pd_eq)

theorem lift_j (hf : DifferentiableAt ℝ f (u x)) (hu : DifferentiableAt ℝ u x) :
    lift f (j u x) = j (f ∘ u) x :=
  Prod.ext rfl (funext fun _ => (pd_comp hf hu).symm)

theorem near_diff {p} (hf : ContDiffAt ℝ ∞ f p) :
    ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y :=
  ((hf.of_le (m := 1) (by decide)).eventually (by decide)).mono fun _ h =>
    h.differentiableAt one_ne_zero

theorem lift2_j (hf : ContDiffAt ℝ ∞ f (u x)) (hu : ContDiffAt ℝ ∞ u x) :
    lift (lift f) (j (j u) x) = j (j (f ∘ u)) x := by
  have hp : ContDiffAt ℝ ∞ (lift f) (j u x) := lift_cd hf
  rw [lift_j (hp.differentiableAt (by decide)) ((j_cd hu).differentiableAt (by decide))]
  apply j_congr
  filter_upwards [hu.continuousAt.eventually (near_diff hf), near_diff hu] with y h g
  exact lift_j h g

theorem lift_d_j {a} (hf : ContDiffAt ℝ ∞ f a) (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (lift f) (a, 0) (j u x) = j ((fderiv ℝ f a) ∘ u) x := by
  rw [lift_d hf]
  exact Prod.ext rfl (funext fun _ => (pd_clm_comp _ hu).symm)

theorem lift2_d_j {a} (hf : ContDiffAt ℝ ∞ f a) (hu : ContDiffAt ℝ ∞ u x) :
    fderiv ℝ (lift (lift f)) ((a, 0), 0) (j (j u) x) = j (j ((fderiv ℝ f a) ∘ u)) x := by
  rw [lift_d_j (lift_cd hf) ((j_cd hu).differentiableAt (by decide))]
  exact j_congr ((near_diff hu).mono fun _ h => lift_d_j hf h)

theorem j_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    j u x - j v x = j (u - v) x :=
  Prod.ext rfl (funext fun _ => (pd_sub hu hv).symm)

public theorem j2_sub (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    j (j u) x - j (j v) x = j (j (u - v)) x := by
  rw [j_sub ((j_cd hu).differentiableAt (by decide)) ((j_cd hv).differentiableAt (by decide))]
  apply j_congr
  filter_upwards [near_diff hu, near_diff hv] with y h g using j_sub h g

theorem j_const (a : E) : j (fun _ => a) = fun _ => (a, 0) :=
  funext fun _ => Prod.ext rfl (funext fun _ => pd_const a)

theorem pd_j₁ (hu : ContDiffAt ℝ ∞ u x) (i) :
    (pd i (j u) x).1 = pd i u x :=
  (pd_fst ((j_cd hu).differentiableAt (by decide))).symm

theorem pd_j₂ (hu : ContDiffAt ℝ ∞ u x) (i k) :
    (pd i (j u) x).2 k = pd i (pd k u) x := by
  have hd := (j_cd hu).differentiableAt (by decide)
  rw [← pd_snd hd]
  exact (pd_apply hd.snd k).symm

theorem j2_bound (hu : ContDiffAt ℝ ∞ u x) :
    ‖j (j u) x‖ ≤ jnorm 2 u x := by
  have h0 := norm_le_jnorm 2 u x
  have hn := (norm_nonneg _).trans h0
  have h1 (i) : ‖pd i u x‖ ≤ jnorm 2 u x :=
    norm_pds_le_jnorm (l := [i]) (hu.of_le (by decide)) (by simp)
  refine max_le (max_le h0 ((pi_norm_le_iff_of_nonneg hn).mpr h1))
    ((pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_)
  change ‖pd i (j u) x‖ ≤ _
  rw [Prod.norm_def, pd_j₁ hu]
  refine max_le (h1 i) ((pi_norm_le_iff_of_nonneg hn).mpr fun k => ?_)
  rw [pd_j₂ hu]
  exact norm_pds_le_jnorm (l := [i, k]) (hu.of_le (by decide)) (by simp)

end

local notation "M" => Mat 3 3
local notation "F" => M × M
local notation "G" => ℝ × X
local notation "J" => P (P (M × M))

def top : J →L[ℝ] (G) := LinearMap.toContinuousLinearMap {
  toFun := fun p => (∑ i, ∑ k, ((p.2 i).2 k).1 i k,
                     fun i => ∑ k, (p.1.2 k).2 i k)
  map_add' := by
    intro p q
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib]
    rfl
  map_smul' := by
    intro r p
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, ← Finset.smul_sum]
    rfl
}

def low : J →L[ℝ] Jet := LinearMap.toContinuousLinearMap {
  toFun := fun p => (p.1.1, fun i => (p.1.2 i).1)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
}

public def eval (q : ℝ × J) : G :=
  let p := lift (lift enc) q.2
  top p + lower q.1 (low p)

variable {u : Pair} {x : X}

theorem low_j (hu : ContDiffAt ℝ ∞ u x) : low (j (j u) x) = jet u x :=
  Prod.ext rfl (funext fun _ => (pd_fst (hu.differentiableAt (by decide))).symm)

theorem top_j (hu : ContDiffAt ℝ ∞ u x) : top (j (j u) x) = L u x := by
  change ((∑ i, ∑ k, ((pd i (j u) x).2 k).1 i k), (fun i => ∑ k, (pd k u x).2 i k)) = _
  rw [L, Prod.mk.injEq]
  refine And.intro (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_)
    (funext fun i => Finset.sum_congr rfl fun k _ => ?_)
  · have he : pd k (fst u) =ᶠ[𝓝 x] fun y => (pd k u y).1 :=
      (near_diff hu).mono fun _ hy => pd_fst hy
    change ((pd i (j u) x).2 k).1 i k = _
    have hd : DifferentiableAt ℝ (pd k u) x :=
      (hu.pd k (m := 1) (by decide)).differentiableAt one_ne_zero
    rw [pd_j₂ hu, he.pd_eq, pd_fst hd]
  · exact congrArg (fun z => z i k) (pd_snd (hu.differentiableAt (by decide))).symm

public theorem eval_j [Change.API] {U} (Λ) (hu : Good U u) (ho : IsOpen U) (hx : x ∈ U) :
    eval (Λ, j (j u) x) = Res Λ u x := by
  have he : lift (lift enc) (j (j u) x) = j (j (encode u)) x :=
    lift2_j (Change.API.enc (hu.valid _ hx).pos.det_pos) (hu.smooth.contDiffAt (ho.mem_nhds hx))
  have hc := hu.encode_cd ho hx
  simp only [eval, he, top_j hc, low_j hc, hu.res_eq Λ ho hx, N]

def e : F := (1, 0)

def base : J := ((e, 0), 0)

theorem enc_e : enc e = e := by simp [e, enc, toH, toK]

theorem lift_base : lift (lift enc) base = base := by
  rw [base, lift_const, lift_const, enc_e]

theorem det_e : 0 < e.1.det := by simp [e]

theorem d_toH (h : M) : fderiv ℝ toH 1 h = h.trace • 1 - h := by
  have hu : (1 : M).det ≠ 0 := det_e.ne'
  unfold toH
  rw [fderiv_fun_smul (differentiable_det _) (differentiableAt_matrix_inv hu),
      add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, fderiv_matrix_inv hu, fderiv_det_apply_of_ne_zero hu]
  simp [sub_eq_add_neg, add_comm]

variable [Change.API]

theorem cd_enc : ContDiffAt ℝ ∞ enc e := Change.API.enc det_e

theorem d_enc (v : F) : fderiv ℝ enc e v =
    (v.1.trace • 1 - v.1, v.2 - v.2.trace • 1) := by
  have line (w : F) : HasDerivAt (fun t : ℝ => enc (e + t • w)) (fderiv ℝ enc e w) 0 := by
    have h : HasDerivAt (fun t : ℝ => e + t • w) w 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add e
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => e + t • w) 0
      (by simpa using (cd_enc.differentiableAt (by decide)).hasFDerivAt) h
  have hor : fderiv ℝ enc e (v.1, 0) = (v.1.trace • 1 - v.1, 0) := by
    apply (line _).unique
    have eq (t : ℝ) : enc (e + t • (v.1, 0)) = (toH (1 + t • v.1), 0) := by
      simp [enc, e, toK]
    simp_rw [eq, ← d_toH]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const ..)
    have hd : DifferentiableAt ℝ toH 1 := (differentiable_det _).smul
      (differentiableAt_matrix_inv det_e.ne')
    have h : HasDerivAt (fun t : ℝ => 1 + t • v.1) v.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v.1).const_add 1
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => 1 + t • v.1) 0
      (by simpa using hd.hasFDerivAt) h
  have ver : fderiv ℝ enc e (0, v.2) = (0, v.2 - v.2.trace • 1) := by
    apply (line _).unique
    have eq (t : ℝ) : enc (e + t • (0, v.2)) = (toH 1, t • (v.2 - v.2.trace • 1)) := by
      simp [enc, e, toK, smul_sub, mul_smul]
    simp_rw [eq]
    refine HasDerivAt.prodMk (hasDerivAt_const ..) ?_
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (v.2 - v.2.trace • 1)
  conv_lhs => rw [show v = (v.1, 0) + (0, v.2) by simp, map_add, hor, ver]
  simp

theorem cd_lift : ContDiffAt ℝ ∞ (lift (lift enc)) base :=
  lift_cd (lift_cd cd_enc)

omit [Change.API] in
theorem chain {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : E} {g : E → E} (p : E →L[ℝ] Y) (t : E →L[ℝ] Z) {f : ℝ → Y → Z}
    (hg : ContDiffAt ℝ ∞ g a)
    (hf : ContDiffAt ℝ ∞ (fun z : ℝ × Y => f z.1 z.2) (0, p (g a)))
    (hz : HasFDerivAt (𝕜 := ℝ) (f 0) 0 (p (g a))) :
    let r := fun z : ℝ × E => t (g z.2) + f z.1 (p (g z.2))
    ContDiffAt ℝ ∞ r (0, a) ∧ ∀ w, fderiv ℝ r (0, a) (0, w) = t (fderiv ℝ g a w) := by
  intro r
  have hc : ContDiffAt ℝ ∞ r (0, a) := by
    have k := hg.comp ((0 : ℝ), a) contDiffAt_snd
    exact (t.contDiff.contDiffAt.comp _ k).add
      (hf.comp (0, a) (f := fun z : ℝ × E => (z.1, p (g z.2)))
        (contDiffAt_fst.prodMk (p.contDiff.contDiffAt.comp _ k)))
  refine ⟨hc, fun w => ?_⟩
  have hd := (hg.differentiableAt (by decide)).hasFDerivAt
  have h := (t.hasFDerivAt.comp a hd).add (hz.comp a (p.hasFDerivAt.comp a hd))
  let i := ContinuousLinearMap.inr ℝ ℝ E
  have hi : HasFDerivAt r (fderiv ℝ r (0, a)) (i a) :=
    (hc.differentiableAt (by decide)).hasFDerivAt
  have eq := DFunLike.congr_fun ((hi.comp a i.hasFDerivAt).unique h) w
  rw [ContinuousLinearMap.zero_comp, add_zero] at eq
  exact eq

theorem eval_deriv (hz : fderiv ℝ (lower 0) (low base) = 0) :
    ContDiffAt ℝ ∞ eval (0, base) ∧
    ∀ w, fderiv ℝ eval (0, base) (0, w) = top (fderiv ℝ (lift (lift enc)) base w) := by
  have hd : 0 < (low base).1.1.det := det_e
  refine chain low top (f := lower) cd_lift ?_ ?_
  · rw [lift_base]
    exact lower_joint _ hd
  · rw [lift_base, ← hz]
    exact ((Change.API.lower 0 hd).differentiableAt (by decide)).hasFDerivAt

theorem d_eval_j (hz : fderiv ℝ (lower 0) (low base) = 0)
    (hu : ContDiffAt ℝ ∞ u x) :
    fderiv ℝ eval (0, base) (0, j (j u) x) = flatL u x := by
  rw [(eval_deriv hz).2, base, lift2_d_j cd_enc hu, top_j]
  · have he : (fderiv ℝ enc e) ∘ u =
        fun y => ((u y).1.trace • 1 - (u y).1, (u y).2 - (u y).2.trace • 1) :=
      funext fun y => d_enc _
    rw [he]
    rfl
  exact (fderiv ℝ enc e).contDiff.contDiffAt.comp x hu

omit [Change.API] in
theorem secant {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y} {p : E}
    (hf : ContDiffAt ℝ ∞ f p) :
    ∃ δ > 0, ∃ C > 0, ∀ {a} {x y : E}, a ≤ δ → dist x p ≤ a → dist y p ≤ a →
      ‖f x - f y - fderiv ℝ f p (x - y)‖ ≤ C * a * ‖x - y‖ := by
  obtain ⟨k, s, hs, h⟩ := (hf.fderiv_right (m := 1) (by decide)).exists_lipschitzOnWith
  obtain ⟨δ, hd, g⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (near_diff hf))
  refine ⟨δ, hd, (k : ℝ) + 1, by positivity, fun {a x y} ha hx hy => ?_⟩
  have inc := (Metric.closedBall_subset_closedBall ha).trans g
  refine (convex_closedBall p a).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (inc hz).2) (fun z hz => ?_) hy hx
  rw [← dist_eq_norm]
  exact (h.dist_le_mul _ (inc hz).1 _ (mem_of_mem_nhds hs)).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hz dist_nonneg (by positivity))

omit [Change.API] in
theorem dist_base {Λ a : ℝ} (hl : |Λ| ≤ a) (hu : ContDiffAt ℝ ∞ u x)
    (h : jnorm 2 (u - Data.euclidean) x ≤ a) :
    dist (Λ, j (j u) x) (0, base) ≤ a := by
  have he : j (j Data.euclidean) x = base := by
    unfold Data.euclidean
    rw [j_const, j_const]; rfl
  have hc : ContDiffAt ℝ ∞ Data.euclidean x := contDiffAt_const
  rw [Prod.dist_eq, Prod.fst, Prod.snd, Prod.fst, Prod.snd, dist_zero_right, Real.norm_eq_abs,
    ← he, dist_eq_norm, j2_sub hu hc]
  exact max_le hl ((j2_bound (hu.sub hc)).trans h)

theorem estimate (hz : fderiv ℝ (lower 0) (low base) = 0) :
    ∃ δ > 0, ∃ C > 0, ∀ {Λ a : ℝ} {U : Set X} {x : X} {v v' : Data},
      IsOpen U → x ∈ U → Good U v → Good U v' → a ≤ δ → |Λ| ≤ a →
      jnorm 2 (v - Data.euclidean) x ≤ a → jnorm 2 (v' - Data.euclidean) x ≤ a →
      ‖Res Λ v x - Res Λ v' x - flatL (v - v') x‖ ≤ C * a * jnorm 2 (v - v') x := by
  obtain ⟨δ, hd, C, hc, h⟩ := secant (eval_deriv hz).1
  refine ⟨δ, hd, C, hc, ?_⟩
  intro Λ a U x v v' ho hx hv hv' ha hl hn hn'
  have cv := hv.smooth.contDiffAt (ho.mem_nhds hx)
  have cv' := hv'.smooth.contDiffAt (ho.mem_nhds hx)
  specialize h ha (dist_base hl cv hn) (dist_base hl cv' hn')
  have eq : (Λ, j (j v) x) - (Λ, j (j v') x) = (0, j (j (v - v')) x) :=
    Prod.ext (sub_self Λ) (j2_sub cv cv')
  have cd : ContDiffAt ℝ ∞ (v - v') x := cv.sub cv'
  rw [eval_j _ hv ho hx, eval_j _ hv' ho hx, eq, d_eval_j hz cd,
    show ‖((0 : ℝ), j (j (v - v')) x)‖ = ‖j (j (v - v')) x‖ by simp [Prod.norm_def]] at h
  exact h.trans (mul_le_mul_of_nonneg_left (j2_bound cd)
    (mul_nonneg hc.le ((abs_nonneg _).trans hl)))

end Secant

/-! ## Vanishing lower derivative -/

open Constraint.Change

private theorem lower_zero : fderiv ℝ (lower 0) ((1, 0), 0) = 0 := by
  -- Dilation weights in the domain are 0 and 1; the target has weight 2.
  apply ContinuousLinearMap.ext
  intro v
  let f := fderiv ℝ (lower 0) ((1, 0), 0)
  change f v = 0
  have h (a : ℝ) (ha : a ≠ 0) : f (jetScale a v) = a ^ 2 • f v := by
    have e := lower_fderiv_scale 0 ha ((1, 0), 0) v
    rwa [mul_zero, jetScale, smul_zero, smul_zero] at e
  have lin {E : Type} [AddCommGroup E] [Module ℝ E] (a : ℝ) (x : E) :
      (1 + a) • x = x + a • x := by rw [add_smul, one_smul]
  have eq : v + jetScale 3 v = jetScale 2 v + jetScale 2 v := by
    apply Prod.ext
    · refine Prod.ext rfl ?_
      change v.1.2 + (3 : ℝ) • v.1.2 = (2 : ℝ) • v.1.2 + (2 : ℝ) • v.1.2
      rw [← lin, ← add_smul]; norm_num
    · change v.2 + (3 : ℝ) • v.2 = (2 : ℝ) • v.2 + (2 : ℝ) • v.2
      rw [← lin, ← add_smul]; norm_num
  have g := congrArg f eq
  rw [map_add, map_add, h 2 (by norm_num), h 3 (by norm_num),
    ← lin, ← add_smul, ← sub_eq_zero, ← sub_smul] at g
  exact (smul_eq_zero.mp g).resolve_left (by norm_num)

public theorem exists_flat {D} (hd : Region D) : ∃ S, FlatColumns D S := by
  apply Flat.columns hd
  have he : encode Data.euclidean = Data.euclidean := funext fun _ => Secant.enc_e
  intro q
  funext x
  have hj : jet Data.euclidean x = ((1, 0), 0) :=
    Prod.ext rfl (funext fun _ => pd_const (1 : Mat 3 3))
  rw [Adj.coef, he, hj, lower_zero]
  rfl

public theorem flat_estimate [Change.API] :
    ∃ δ > 0, ∃ C > 0, ∀ {Λ a : ℝ} {U : Set (V 3)} {x : V 3} {v v' : Data},
      IsOpen U → x ∈ U → Good U v → Good U v' → a ≤ δ → |Λ| ≤ a →
      jnorm 2 (v - Data.euclidean) x ≤ a → jnorm 2 (v' - Data.euclidean) x ≤ a →
      ‖Res Λ v x - Res Λ v' x - flatL (v - v') x‖ ≤ C * a * jnorm 2 (v - v') x :=
  Secant.estimate lower_zero

/-! ## Tools for solver clients: residual convergence -/

open Secant Asymptotics
variable {ι : Type*} {l : Filter ι}

open scoped FastInstances FastInstances.Normed

public theorem Good.cd {U} {v : Data} (hv : Good U v) (ho : IsOpen U) {x} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ v x :=
  hv.smooth.contDiffAt (ho.mem_nhds hx)

section
variable [Change.API]

public theorem eval_cd (p) (h : 0 < p.2.1.1.1.det) :
    ContDiffAt ℝ ∞ eval p := by
  have hg : ContDiffAt ℝ ∞ (lift (lift enc)) p.2 :=
    lift_cd (lift_cd (Change.API.enc h))
  let q := fun z : ℝ × _ => (z.1, low (lift (lift enc) z.2))
  have k := hg.comp p contDiffAt_snd
  have hd : 0 < (q p).2.1.1.det := by
    change 0 < (toH p.2.1.1.1).det
    rw [det_toH h]
    exact pow_pos h _
  exact (Secant.top.contDiff.contDiffAt.comp _ k).add
    ((lower_joint _ hd).comp p (f := q)
      (contDiffAt_fst.prodMk (low.contDiff.contDiffAt.comp _ k)))

public theorem Good.res_cd {U} {v : Data} (hv : Good U v) (ho : IsOpen U) (Λ : ℝ) :
    ContDiffOn ℝ ∞ (Res Λ v) U := by
  intro x hx
  have h := j_cd (j_cd (hv.cd ho hx))
  have g := eval_cd (Λ, j (j v) x) (hv.valid x hx).pos.det_pos
  refine ((g.comp x (f := fun y => (Λ, j (j v) y))
    (contDiffAt_const.prodMk h)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ho.mem_nhds hx] with y hy using (eval_j Λ hv ho hy).symm

variable {U : Set (V 3)} {x : V 3} {n : ℕ∞ω}
variable {Λ : ι → ℝ} {Λ₀ : ℝ} {v w : ι → Data} {v₀ : Data}

omit [Change.API] in
public theorem j_tends {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → V 3 → E} {f₀ : V 3 → E} (h : TendsCAt (n+1) l f f₀ x) :
    TendsCAt n l (fun i => j (f i)) (j f₀) x :=
  show TendsCAt _ _ (fun i y => (f i y, fun k => pd k (f i) y))
    (fun y => (f₀ y, fun k => pd k f₀ y)) x from
  (h.of_le le_self_add).prodMk (.pi fun k =>
    (h.fderiv_right le_rfl).clm (ContinuousLinearMap.apply ℝ E (Pi.single k 1)))

public theorem res_tendsCAt (hn : n ≤ ∞) (ho : IsOpen U) (hx : x ∈ U)
    (hv₀ : Good U v₀) (hv : ∀ᶠ i in l, Good U (v i))
    (tv : TendsCAt (n+2) l v v₀ x) (tΛ : Tendsto Λ l (𝓝 Λ₀)) :
    TendsCAt n l (fun i => Res (Λ i) (v i)) (Res Λ₀ v₀) x := by
  rw [show n+2=n+1+1 by rw [add_assoc]; rfl] at tv
  have h := (tendsCAt_const tΛ).prodMk (j_tends (j_tends tv))
  have hc := eval_cd (Λ₀, j (j v₀) x) (hv₀.valid _ hx).pos.det_pos
  refine (h.andThen (hc.of_le hn).tendsCAt).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually hv, tendsto_snd.eventually (ho.mem_nhds hx)]
      with z hz hx using eval_j _ hz ho hx
  · filter_upwards [ho.mem_nhds hx] with y hy using eval_j _ hv₀ ho hy

public theorem res_isBigO {y : ι → V 3} (ho : IsOpen U) (hx : x ∈ U)
    (hv₀ : v₀.ValidAt x)
    (hv : ∀ᶠ i in l, Good U (v i)) (hw : ∀ᶠ i in l, Good U (w i))
    (tv : TendsCAt 2 l v v₀ x) (tw : TendsCAt 2 l w v₀ x)
    (tΛ : Tendsto Λ l (𝓝 Λ₀)) (ty : Tendsto y l (𝓝 x)) :
    (fun i => Res (Λ i) (v i) (y i) - Res (Λ i) (w i) (y i)) =O[l]
      (fun i => jnorm 2 (v i - w i) (y i)) := by
  have hc := eval_cd (Λ₀, j (j v₀) x) hv₀.pos.det_pos
  obtain ⟨C, s, hs, h⟩ := (hc.of_le (m := 1) (by decide)).exists_lipschitzOnWith
  have tend {v : ι → Data} (tv : TendsCAt 2 l v v₀ x) :=
    (tΛ.prodMk_nhds ((j_tends (n := 0) (j_tends tv)).tendsto_apply ty)).eventually hs
  refine .of_bound C ?_
  filter_upwards [hv, hw, tend tv, tend tw, ty.eventually (ho.mem_nhds hx)]
    with i hi gi hi' gi' hy
  rw [← eval_j _ hi ho hy, ← eval_j _ gi ho hy, ← dist_eq_norm]
  refine (h.dist_le_mul _ hi' _ gi').trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  have ci := hi.cd ho hy
  have di := gi.cd ho hy
  rw [Prod.dist_eq, Prod.fst, dist_self, max_eq_right dist_nonneg,
    Prod.snd, Prod.snd, dist_eq_norm]
  rw [j2_sub ci di]
  exact (j2_bound (ci.sub di)).trans (le_abs_self _)

end

/-! ## Continuous dependence -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {s : Set E} {f : ι → E → F} {f₀ : E → F} {ε : ℝ}

public theorem cBall_zero (hs : IsCompact s)
    (h : TendsCOn k l f 0 s) (he : 0 < ε) :
    ∀ᶠ i in l, CBall k s (f i) ε := by
  have h' : ∀ᶠ i in l, ∀ x ∈ s, ContDiffAt ℝ k (f i) x ∧
      ∀ j ∈ Iic k, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ ε := by
    refine hs.eventually_all fun x hx => ?_
    refine ((h x hx).eventually_contDiffAt le_rfl (by simp)).and
      ((eventually_all_finite (finite_Iic k)).mpr fun j hj => ?_)
    exact ((h x hx).tendsto_jet j (Nat.cast_le.mpr hj)).norm.eventually
      (ge_mem_nhds (by simpa))
  exact h'.mono fun i hi => ⟨he.le, fun x hx => (hi x hx).1,
    fun x hx => jnorm_le_iff.mpr (hi x hx).2⟩

public theorem cBall_sub (hs : IsCompact s)
    (h : TendsCOn k l f f₀ s) (he : 0 < ε) :
    ∀ᶠ i in l, CBall k s (f i - f₀) ε :=
  cBall_zero hs (fun x hx => by
    rw [← sub_self f₀]
    exact (h x hx).sub (h x hx).contDiffAt.tendsCAt) he

public theorem cBall_univ (h : CBall k s f₀ ε) (hs : IsClosed s) (h0 : support f₀ ⊆ s) :
    CBall k univ f₀ ε := by
  refine .of_singleton h.nonneg fun x _ => ?_
  by_cases hx : x ∈ s
  · exact h.singleton hx
  refine (CBall.zero.mono h.nonneg).congr_nhds ?_
  rintro _ rfl
  filter_upwards [hs.isOpen_compl.mem_nhds hx] with x hx
  exact not_not.mp (mt (@h0 x) hx)

public theorem tend_zero (h : ∀ ε > 0, ∀ᶠ i in l, CBall k s (f i) ε)
    {x : E} (hs : s ∈ 𝓝 x) : TendsCAt k l f 0 x := by
  have g (ε) (he : 0 < ε) : ∀ᶠ z in l ×ˢ 𝓝 x, CBall k s (f z.1) ε ∧ z.2 ∈ s :=
    (tendsto_fst.eventually (h ε he)).and (tendsto_snd.eventually hs)
  refine ⟨contDiffAt_const, fun hk _ => ?_, fun j hj => ?_⟩
  · filter_upwards [g 1 zero_lt_one] with z hz using (hz.1.contDiffAt _ hz.2).of_le hk
  · rw [iteratedFDeriv_zero, Pi.zero_apply]
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [g (ε/2) (half_pos he)] with z hz
    rw [dist_zero_right]
    exact (hz.1.norm_iteratedFDeriv_le (Nat.cast_le.mp hj) hz.2).trans_lt (half_lt_self he)

public theorem tend_sub (h : ∀ ε > 0, ∀ᶠ i in l, CBall k s (f i - f₀) ε)
    {x : E} (hs : s ∈ 𝓝 x) (h₀ : ContDiffAt ℝ k f₀ x) : TendsCAt k l f f₀ x := by
  simpa using (tend_zero h hs).add h₀.tendsCAt

end

variable {D U : Set (V 3)} {S : Submodule ℝ Source}
  {Λ₀ δ : ℝ} {w : Data} {corr : Map}

/-- Continuous dependence of corrections as measured by local convergence. -/
public theorem Solves.tendsCOn (h : Solves Λ₀ w D U S δ corr)
    {n : ℕ∞ω} (hn : n ≤ ∞)
    (hd : IsCompact D) (hu : IsCompact (closure U))
    (hw : ∀ x ∈ closure U, ContDiffAt ℝ ∞ w x)
    {Λ : ι → ℝ} {v : ι → Data} {f : ι → Source}
    {Λ' : ℝ} {v' : Data} {f' : Source}
    (hs : ∀ᶠ i in l, Small Λ₀ w D U δ (Λ i) (v i) (f i))
    (hs' : Small Λ₀ w D U δ Λ' v' f')
    (tl : Tendsto Λ l (𝓝 Λ'))
    (tv : TendsCOn (n+10) l v v' (closure U))
    (tf : TendsCOn (n+10) l f f' D) :
    TendsCOn n l (fun i => corr (Λ i) (v i) (f i)) (corr Λ' v' f') univ := by
  intro x _
  refine .of_forall_nat hn fun m hm =>
    tend_sub (s := univ) ?_ univ_mem ((h.smooth hs').contDiffAt.of_le (hm.trans hn))
  have mk : ((m+10:ℕ) : ℕ∞ω) ≤ n+10 := by push_cast; gcongr
  obtain ⟨C, hc, lip⟩ := h.estimate m
  obtain ⟨V₀, hv⟩ : ∃ r, CBall (m+10) (closure U) (v' - w) r :=
    exists_cBall hu fun x hx =>
      ((tv x hx).contDiffAt.of_le mk).sub ((hw x hx).of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨F₀, hf⟩ := exists_cBall hd fun x hx => (tf x hx).contDiffAt.of_le mk
  replace hv := hv.restrict subset_closure
  replace hf := cBall_univ hf hd.isClosed hs'.supp
  let Q := 1 + (V₀ + F₀)
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (add_nonneg hv.nonneg hf.nonneg)
  have hC : 0 < C * Q := mul_pos hc (zero_lt_one.trans_le hQ)
  intro ε he
  let b := min 1 (ε / (C * Q))
  have hb : 0 < b := lt_min zero_lt_one (div_pos he hC)
  filter_upwards [hs, Metric.tendsto_nhds.mp tl b hb,
    cBall_sub hu (tv.of_le mk) hb, cBall_sub hd (tf.of_le mk) hb] with i hi hl hvi hfi
  replace hvi := hvi.restrict subset_closure
  replace hfi := cBall_univ hfi hd.isClosed
    ((support_sub _ _).trans (union_subset hi.supp hs'.supp))
  have lem : b + V₀ ≤ Q ∧ b + F₀ ≤ Q := by
    unfold Q; constructor <;> linarith [show b ≤ 1 from min_le_left _ _, hv.nonneg, hf.nonneg]
  rw [Real.dist_eq] at hl
  have hq := le_mul_of_one_le_left hb.le hQ
  have low : 10 ≤ m+10 := by omega
  refine (lip hi hs' hQ ?_ ?_ (hv.mono ?_) (hf.mono ?_) hl.le
    (hvi.lower low) (hfi.lower low) (hvi.mono hq) (hfi.mono hq)).mono
      ((le_div_iff₀' hC).mp (min_le_right _ _))
  · simpa using (hvi.add hv).mono lem.1
  · simpa using (hfi.add hf).mono lem.2
  · exact (le_add_of_nonneg_left hb.le).trans lem.1
  · exact (le_add_of_nonneg_left hb.le).trans lem.2

/-! ## Quantitative dependence -/

open Ultra

-- Auxiliary filter for gathering finitely many implied constants.

private def costs (b : Budget) : Filter (Hy ℝ) where
  sets := {s | ∃ C : Hy ℝ, b.ok C ∧ ∀ D : Hy ℝ, Ev (C ≤ D) → @D ∈ s}
  univ_sets := ⟨0, b.const _, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨C, h, g⟩ hst
    exact ⟨C, h, fun D p => hst (g D p)⟩
  inter_sets := by
    rintro s t ⟨C, h, g⟩ ⟨C', h', g'⟩
    refine ⟨max C C', b.max_ok h h', fun D p => ⟨g D ?_, g' D ?_⟩⟩
    · exact p.mono fun hp => (le_max_left _ _).trans hp
    · exact p.mono fun hp => (le_max_right _ _).trans hp

variable {b : Budget}

private theorem use_cost {p : Hy ℝ → Prop} (h : (costs b).Eventually p) :
    ∃ C : Hy ℝ, b.ok C ∧ p C := by
  obtain ⟨C, h, g⟩ := h
  exact ⟨C, h, g C (.of_forall le_rfl)⟩

private theorem cost_bound {a A : Hy ℝ} (h : a ≲[b] A) :
    ∀ᶠ (C : Hy ℝ) in costs b, Ev (|a| ≤ C * |A|) := by
  obtain ⟨C, h, _, g⟩ := h
  refine ⟨C, h, fun D p => ?_⟩
  filter_upwards [g, p] with i hi hp using
    hi.trans (mul_le_mul_of_nonneg_right hp (abs_nonneg _))

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : Hy ℕ} {A : Hy ℝ} {s : Hy (Set E)} {f : Hy (E → F)}

private theorem cost_jet (h : ∀ x : Hy E, Ev (x ∈ s) → JetAt b k A f x) :
    ∀ᶠ (C : Hy ℝ) in costs b, Ev (CBall k s f (C * |A|)) := by
  obtain ⟨C, h, pos, g⟩ := jetAt_uniform b (· ∈ s) (fun _ => k) (fun _ => A)
    (fun _ => f) id h
  refine ⟨C, b.bound_one.mp h, fun D p => ?_⟩
  filter_upwards [pos, g, p] with i hp hg hle
  exact ⟨mul_nonneg (hp.le.trans hle) (abs_nonneg _), fun x hx => (hg x hx).1,
    fun x hx => (hg x hx).2.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))⟩

public theorem cBall_small (h : ∀ x : Hy E, Ev (x ∈ s) → JetAt b k A f x)
    (ha : A ≺[b] 1) {ε : ℝ} (he : 0 < ε) :
    Ev (CBall k s f ε) := by
  obtain ⟨C, hc, h'⟩ := use_cost (cost_jet h)
  by_contra hh
  refine ha (b.of_at (b.mul (b.const ε⁻¹) hc) ?_)
  filter_upwards [h', ev_not.mpr hh] with i hi hh
  rw [abs_one, mul_assoc, le_inv_mul_iff₀ he, mul_one]
  exact le_of_not_ge fun hle => hh (hi.mono hle)

private theorem cost_of {L : Hy ℝ} (hl : b.ok L)
    (h : ∀ᶠ (C : Hy ℝ) in costs b, Ev (CBall k univ f (L * (C * C) * |A|))) (x : Hy E) :
    JetAt b k A f x := by
  obtain ⟨C, hc, g⟩ := use_cost h
  refine ⟨?_, b.of_at (b.mul hl (b.mul hc hc)) ?_⟩
  · filter_upwards [g] with i hi using hi.contDiffAt _ trivial
  · filter_upwards [g] with i hi
    rw [abs_of_nonneg (jnorm_nonneg ..)]
    exact hi.bound _ trivial

end

-- Allow parameters (and even the solver itself) to vary here, provided
-- the Lipschitz constant stays within budget.

section

variable {d u : Hy (Set (V 3))} {r lam Λ Λ' : Hy ℝ} {w₀ v v' : Hy Data}
  {c : Hy Map} {f f' : Hy Source} {L Q a : Hy ℝ}

local notation "X" => V 3

public theorem lip_jet {m : Hy ℕ} (hc : Ev (Lip lam w₀ d u r c m L)) (hl : b.ok L)
    (hs : Ev (Small lam w₀ d u r Λ v f)) (hs' : Ev (Small lam w₀ d u r Λ' v' f'))
    (hq : 1 ≲[b] Q)
    (hv : ∀ x : Hy X, Ev (x ∈ u) → JetAt b (m+10) Q (v-w₀) x)
    (hf : ∀ x : Hy X, JetAt b (m+10) Q f x)
    (hv' : ∀ x : Hy X, Ev (x ∈ u) → JetAt b (m+10) Q (v'-w₀) x)
    (hf' : ∀ x : Hy X, JetAt b (m+10) Q f' x)
    (hΛ : Λ - Λ' ≲[b] a)
    (lv : ∀ x : Hy X, Ev (x ∈ u) → JetAt b 10 a (v-v') x)
    (lf : ∀ x : Hy X, JetAt b 10 a (f-f') x)
    (gv : ∀ x : Hy X, Ev (x ∈ u) → JetAt b (m+10) (Q*a) (v-v') x)
    (gf : ∀ x : Hy X, JetAt b (m+10) (Q*a) (f-f') x)
    (x : Hy X) :
    JetAt b m (Q*a) (c Λ v f - c Λ' v' f') x := by
  refine cost_of hl ?_ x
  have pos : ∀ᶠ (C : Hy ℝ) in costs b, Ev (1 ≤ C) := ⟨1, b.const 1, fun _ => id⟩
  filter_upwards [pos, cost_bound hq, cost_bound hΛ, cost_jet hv,
      cost_jet (s := univ) (fun x _ => hf x), cost_jet hv',
      cost_jet (s := univ) (fun x _ => hf' x), cost_jet lv,
      cost_jet (s := univ) (fun x _ => lf x), cost_jet gv,
      cost_jet (s := univ) (fun x _ => gf x)]
    with C pos hq hΛ hv hf hv' hf' lv lf gv gf
  filter_upwards [pos, hq, hΛ, hv, hf, hv', hf', lv, lf, gv, gf, hc, hs, hs']
    with i pos hq hΛ hv hf hv' hf' lv lf gv gf hc hs hs'
  rw [abs_one] at hq
  have le : C * |Q*a| ≤ (C * |Q|) * (C * |a|) := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) pos)
      (zero_le_one.trans hq)
  rw [abs_mul, show L * (C*C) * (|Q| * |a|) = L * (C * |Q|) * (C * |a|) by ring]
  exact hc hs hs' hq hv hf hv' hf' hΛ lv lf (gv.mono le) (gf.mono le)

public theorem bound_jet {m : Hy ℕ} {s : Hy (Submodule ℝ Source)}
    (h : Ev (Solves lam w₀ d u s r c))
    (hc : Ev (Lip lam w₀ d u r c m L)) (hl : b.ok L)
    (hs : Ev (Small lam w₀ d u r Λ v f)) (hq : 1 ≲[b] Q)
    (hv : ∀ x : Hy X, Ev (x ∈ u) → JetAt b (m+10) Q (v-w₀) x)
    (hf : ∀ x : Hy X, JetAt b (m+10) Q f x)
    (lf : ∀ x : Hy X, JetAt b 10 a f x)
    (gf : ∀ x : Hy X, JetAt b (m+10) (Q*a) f x)
    (x : Hy X) :
    JetAt b m (Q*a) (c Λ v f) x := by
  have hs' : Ev (Small lam w₀ d u r Λ v 0) := hs.mono fun hi => hi.zero
  have ha : Λ - Λ ≲[b] a := b.of_at (b.const 0) (.of_forall (by simp))
  refine (lip_jet hc hl hs hs' hq hv hf hv (fun _ => .zero) ha ?_ ?_ ?_ ?_ x).congr ?_
  · simp only [sub_self]; intros; exact .zero
  · simpa
  · simp only [sub_self]; intros; exact .zero
  · simpa
  · filter_upwards [h, hs'] with i hi gi
    rw [hi.zero gi, sub_zero]

public theorem Solves.jet (h : Solves Λ₀ w D U S δ corr) {m : ℕ}
    (hs : Ev (Small Λ₀ w D U δ Λ v f)) (ha : a ≲[b] 1)
    (hv : ∀ x : Hy X, Ev (x ∈ U) → JetAt b (m+10) 1 (v-w) x)
    (hf : ∀ x : Hy X, JetAt b (m+10) a f x)
    (x : Hy X) :
    JetAt b m a (corr Λ v f) x := by
  obtain ⟨C, _, hc⟩ := h.estimate m
  simpa only [one_mul] using bound_jet (a := a) (.of_forall h) (.of_forall hc)
    (b.const _) hs (.refl _) hv (fun x => (hf x).mono ha)
    (fun x => (hf x).of_le (.of_forall (by omega))) (by simpa) x

public theorem Solves.allJet (h : Solves Λ₀ w D U S δ corr)
    (hs : Ev (Small Λ₀ w D U δ Λ v f)) (ha : a ≲[b] 1)
    (hv : ∀ x : Hy X, Ev (x ∈ U) → AllJetAt b 1 (v-w) x)
    (hf : ∀ x : Hy X, AllJetAt b a f x)
    (x : Hy X) :
    AllJetAt b a (corr Λ v f) x :=
  fun _ => h.jet hs ha (fun x hx => hv x hx _) (fun x => hf x _) x

end

/-! ## Ten columns always suffice

Sampling the adjoint solution by ten components of its jet at one interior
point determines it on the entire interior. All the linear functionals
pairing it against interior tests thus factor through this one map; choose
a basis of their span to get the columns (`Few.select`). These detect due
to separation by all tests.
-/

namespace Few
open Constraint.Adj
local notation "X" => V 3

variable {y z : Source} {Λ : ℝ} {x : X}

theorem vec_d (h : DifferentiableAt ℝ y x) (i) : DifferentiableAt ℝ (vec y i) x :=
  differentiableAt_pi.mp h.snd i

theorem pair_d (h : DifferentiableAt ℝ y x) (g : DifferentiableAt ℝ z x) :
    DifferentiableAt ℝ (pair y z) x :=
  (h.fst.mul g.fst).add (.fun_sum fun i _ => (vec_d h i).mul (vec_d g i))

theorem pair_add (y z g) : pair (y + z) g = pair y g + pair z g := by
  ext; simp only [pair, sc, vec, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul,
    Finset.sum_add_distrib]; ring

theorem pair_smul (c : ℝ) (y g) : pair (c • y) g = c • pair y g := by
  ext; simp [pair, sc, vec, mul_add, Finset.mul_sum, mul_assoc]

theorem add (ho : IsOpen U)
    (hc : ∀ z ∈ U, ∀ q, ContDiffAt ℝ 1 (coef Λ w q) z)
    (hy : AdjKernel Λ w y U) (hz : AdjKernel Λ w z U) :
    AdjKernel Λ w (y + z) U := by
  refine ⟨hy.1.add hz.1, fun x hx i j => ?_⟩
  have cy := hy.1.contDiffAt (ho.mem_nhds hx)
  have cz := hz.1.contDiffAt (ho.mem_nhds hx)
  have dy := cy.differentiableAt (by decide)
  have dz := cz.differentiableAt (by decide)
  have pp (i j) : pd i (pd j (sc (y + z))) x = pd i (pd j (sc y)) x + pd i (pd j (sc z)) x := by
    have h : pd j (sc (y + z)) =ᶠ[𝓝 x] pd j (sc y) + pd j (sc z) := by
      filter_upwards [cy.eventually (by decide), cz.eventually (by decide)] with x cy cz
      exact pd_add (cy.fst.differentiableAt (by decide)) (cz.fst.differentiableAt (by decide))
    rw [h.pd_eq]
    exact pd_add ((cy.fst.pd j (m := 1) le_rfl).differentiableAt one_ne_zero)
      ((cz.fst.pd j (m := 1) le_rfl).differentiableAt one_ne_zero)
  have dp (q) := (hc _ hx q).differentiableAt one_ne_zero
  have vec_add (i) : vec (y+z) i = vec y i + vec z i := rfl
  obtain ⟨ay, by'⟩ := hy.2 _ hx i j
  obtain ⟨az, bz⟩ := hz.2 _ hx i j
  constructor
  · unfold cofactor at *
    simp only [pp, pair_add, Pi.add_apply,
      pd_add (pair_d dy (dp _)) (pair_d dz (dp _)), neg_add, Finset.sum_add_distrib]
    linear_combination ay + az
  · unfold Adj.momentum at *
    simp only [vec_add, pd_add (vec_d dy _) (vec_d dz _), pair_add, Pi.add_apply]
    linear_combination by' + bz

theorem smul (c : ℝ) (hy : AdjKernel Λ w y U) : AdjKernel Λ w (c • y) U := by
  refine ⟨contDiffOn_const.smul hy.1, fun x hx i j => ?_⟩
  have hv (i) : vec (c • y) i = c • vec y i := rfl
  have hp (i) : pd i (sc (c • y)) = c • pd i (sc y) :=
    funext fun _ => pd_const_smul (f := sc y) c
  obtain ⟨ay, by'⟩ := hy.2 _ hx i j
  unfold cofactor Adj.momentum at *
  simp only [hp, hv, pair_smul, pd_const_smul, Pi.smul_apply, ← smul_neg, ← Finset.smul_sum,
    ← smul_add, ay, by', smul_zero, and_self]

theorem zero : AdjKernel Λ w 0 U := by
  refine ⟨contDiffOn_const, fun x hx i j => ?_⟩
  have h (g) : pair 0 g = 0 := by ext; simp [pair, vec, sc]
  have e : sc 0 = 0 := rfl
  have f (i) : vec 0 i = 0 := rfl
  have p (i : Fin 3) : pd i (0 : X → ℝ) = 0 := by ext; simp [pd]
  simp [Adj.momentum, cofactor, h, e, f, p]

-- Finite-dimensional test selection.

theorem select {Y G F : Type}
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup G] [Module ℝ G]
    [AddCommGroup F] [Module ℝ F] [Module.Finite ℝ F]
    (j : Y →ₗ[ℝ] F) (T : Submodule ℝ G) (p : T → Y →ₗ[ℝ] ℝ)
    (h : ∀ y, j y = 0 → ∀ g, p g y = 0) :
    ∃ S ≤ T, Module.Finite ℝ S ∧ Module.finrank ℝ S ≤ Module.finrank ℝ F ∧
      ∀ y : Y, (∀ g : T, (g:G) ∈ S → p g y = 0) → ∀ g, p g y = 0 := by
  obtain ⟨r, hr⟩ := j.rangeRestrict.exists_rightInverse_of_surjective j.range_rangeRestrict
  let f (g) := (p g).comp r
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent ℝ (range f)
  have := hi.finite
  let := Fintype.ofFinite b
  choose v hv using fun a : b => hb a.prop
  let w (a : b) : G := v a
  refine ⟨Submodule.span ℝ (range w), Submodule.span_le.mpr ?_,
    Module.Finite.span_of_finite ℝ (finite_range _), ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩; exact (v a).prop
  · refine (finrank_range_le_card w).trans (hi.fintype_card_le_finrank.trans ?_)
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    exact j.range.finrank_le
  intro y orth g
  have eq (g : T) : f g (j.rangeRestrict y) = p g y := by
    rw [← sub_eq_zero, show f g _ = p g (r (j.rangeRestrict y)) from rfl, ← map_sub]
    apply h
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (j.rangeRestrict y))
  rw [← eq]
  have hm : f g ∈ Submodule.span ℝ b := hs.symm ▸ Submodule.subset_span (mem_range_self _)
  generalize f g = a at hm ⊢
  induction hm using Submodule.span_induction with
  | mem a ha =>
    rw [show a = f (v ⟨a, ha⟩) from (hv ⟨a, ha⟩).symm, eq]
    exact orth _ (Submodule.subset_span (mem_range_self (f := w) _))
  | zero => rfl
  | add => simp [*]
  | smul => simp [*]

def tests (D : Set X) : Submodule ℝ Source where
  carrier := {g | ContDiff ℝ ∞ g ∧ tsupport g ⊆ interior D}
  zero_mem' := ⟨contDiff_const, by simp⟩
  add_mem' := fun h g => ⟨h.1.add g.1, (tsupport_add _ _).trans (union_subset h.2 g.2)⟩
  smul_mem' := fun c _ h => ⟨contDiff_const.smul h.1,
    (tsupport_smul_subset_right (fun _ => c) _).trans h.2⟩

theorem far (y) {g : Source} (h : x ∉ tsupport g) : pair y g x = 0 := by
  simp [pair, sc, vec, image_eq_zero_of_notMem_tsupport h]

theorem d (hy : AdjKernel Λ w y (interior D)) (hx : x ∈ interior D) :
    DifferentiableAt ℝ y x :=
  (hy.1.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by decide)

theorem integ (hd : Region D) (hy : AdjKernel Λ w y (interior D)) (g : tests D) :
    Continuous (pair y g) ∧ Integrable (pair y g) := by
  have supp : support (pair y g) ⊆ tsupport (g : Source) :=
    fun _ hz => by_contra fun hn => hz (far _ hn)
  have hc : Continuous (pair y g) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ∈ tsupport (g : Source)
    · exact (pair_d (d hy (g.prop.2 h)) (g.prop.1.differentiable (by decide) x)).continuousAt
    refine continuousAt_const (y := 0) |>.congr ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with z hz
    exact (far _ hz).symm
  exact ⟨hc, hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact hd.compact
    (supp.trans (g.prop.2.trans interior_subset)))⟩

theorem sep (hd : Region D) (hy : AdjKernel Λ w y (interior D))
    (orth : ∀ g : tests D, ∫ x, pair y g x = 0) : EqOn y 0 (interior D) := by
  intro x hx
  let z : Source := fun _ => y x
  have le : pair y z x ≤ 0 := by
    by_contra! pos
    have ct := (pair_d (d hy hx) (show DifferentiableAt ℝ z x from differentiableAt_const _))
      |>.continuousAt
    obtain ⟨V', sub, ho, hx'⟩ := mem_nhds_iff.mp
      (inter_mem (isOpen_interior.mem_nhds hx) (ct (lt_mem_nhds pos)))
    obtain ⟨χ, hχ, r, _, supp, one, _⟩ := exists_even_cutoff isCompact_singleton ho
      (singleton_subset_iff.mpr hx')
    let g : tests D := ⟨χ • z, hχ.smul contDiff_const,
      (tsupport_smul_subset_left ..).trans (supp.trans (sub.trans inter_subset_left))⟩
    have eq (q) : pair y g q = χ q * pair y z q := by
      simp [pair, g, sc, vec, mul_add, Finset.mul_sum, mul_left_comm]
    refine (orth g).not_gt (integral_pos_of_integrable_nonneg_nonzero (x := x)
      (integ hd hy g).1 (integ hd hy g).2 (fun q => ?_) ?_)
    · rw [eq q]
      by_cases h : q ∈ tsupport χ
      · exact mul_nonneg (r q).1 (le_of_lt (sub (supp h)).2)
      rw [image_eq_zero_of_notMem_tsupport h, zero_mul]; exact le_rfl
    · rw [eq x, (one x rfl).self_of_nhds, one_mul]; exact pos.ne'
  change sc y x * sc y x + ∑ i, vec y i x * vec y i x ≤ 0 at le
  apply Prod.ext
  · have : 0 ≤ ∑ i, vec y i x * vec y i x :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    change sc y x = 0
    nlinarith
  funext i
  have : vec y i x * vec y i x ≤ ∑ k, vec y k x * vec y k x :=
    Finset.single_le_sum (f := fun k => vec y k x * vec y k x)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  change vec y i x = 0
  nlinarith [mul_self_nonneg (sc y x)]

local notation "J" => (ℝ × X) × X × X

def sample (x : X) (y : Source) : J :=
  (y x, fun i => pd i (sc y) x,
    fun i => pd i (vec y (i+1)) x - pd (i+1) (vec y i) x)

theorem sample_add (hy : DifferentiableAt ℝ y x) (hz : DifferentiableAt ℝ z x) :
    sample x (y+z) = sample x y + sample x z := by
  refine Prod.ext rfl (Prod.ext (funext fun i => pd_add hy.fst hz.fst) (funext fun i => ?_))
  have h (i j) : pd i (vec (y+z) j) x = pd i (vec y j) x + pd i (vec z j) x :=
    pd_add (vec_d hy j) (vec_d hz j)
  simp only [sample, h, Prod.snd_add, Pi.add_apply]
  abel

theorem sample_smul (x : X) (c : ℝ) (y : Source) :
    sample x (c • y) = c • sample x y := by
  refine Prod.ext rfl (Prod.ext (funext fun i => pd_const_smul (f := sc y) c)
    (funext fun i => ?_))
  have h (i j) : pd i (vec (c • y) j) x = c • pd i (vec y j) x :=
    pd_const_smul (f := vec y j) c
  simp only [sample, h, Prod.smul_snd, Pi.smul_apply, smul_sub]

theorem null (hd : Region D) (hy : AdjKernel Λ w y (interior D))
    (hc : ∀ z ∈ interior D, ∀ q, ContDiffAt ℝ 1 (coef Λ w q) z)
    (hx : x ∈ interior D) (h : sample x y = 0) (g : tests D) : ∫ p, pair y g p = 0 := by
  have hy0 : EqOn y 0 (interior D) := by
    refine vanish_jet hy isOpen_interior hc hd.interior_connected.isPreconnected
      Subset.rfl hx (congrArg Prod.fst h) (fun i => congrArg (·.2.1 i) h) ?_
    intro i j
    have e (i) : pd i (vec y (i+1)) x = pd (i+1) (vec y i) x :=
      sub_eq_zero.mp (congrArg (·.2.2 i) h)
    have : ∀ i j : Fin 3, i=j ∨ i=j+1 ∨ j=i+1 := by decide
    rcases this i j with rfl|rfl|rfl
    · rfl
    · exact (e j).symm
    · exact e i
  have hz (p) : pair y g p = 0 := by
    by_cases hp : p ∈ tsupport (g : Source)
    · simp [pair, sc, vec, hy0 (g.prop.2 hp)]
    exact far _ hp
  simp [hz]

theorem few [Change.API] (hd : Region D) (hw : Good (interior D) w) (Λ : ℝ) :
    ∃ S : Submodule ℝ Source, Detects Λ w D S ∧ Module.Finite ℝ S ∧ Module.finrank ℝ S ≤ 10 := by
  obtain ⟨x, hx⟩ := hd.interior_connected.nonempty
  have hc (z) (hz : z ∈ interior D) (q) :=
    (hw.coef Λ isOpen_interior hz q).of_le (m := 1) (by decide)
  let Y : Submodule ℝ Source := {
    carrier := {y | AdjKernel Λ w y (interior D)}
    zero_mem' := zero
    add_mem' := add isOpen_interior hc
    smul_mem' := fun c _ => smul c
  }
  let j : Y →ₗ[ℝ] (J) := {
    toFun := fun y => sample x y
    map_add' := fun y z => sample_add (d y.prop hx) (d z.prop hx)
    map_smul' := fun c y => sample_smul x c y
  }
  let p (g : tests D) : Y →ₗ[ℝ] ℝ := {
    toFun := fun y => ∫ x, pair y g x
    map_add' := by
      intro y z
      rw [Submodule.coe_add, pair_add]
      exact integral_add (integ hd y.prop g).2 (integ hd z.prop g).2
    map_smul' := by
      intro c y
      rw [Submodule.coe_smul_of_tower, pair_smul]
      exact integral_smul c _
  }
  obtain ⟨S, hS, hf, hr, e⟩ := select j (tests D) p (fun y => null hd y.prop hc hx)
  refine ⟨S, ⟨fun _ h => hS h, fun y hy orth => sep hd hy
    (e ⟨y, hy⟩ (fun _ hm => orth _ hm))⟩, hf, hr.trans ?_⟩
  simp [Module.finrank_prod, V]

end Few

/-- For any reference data, there is a detecting space with at most ten columns. -/
public theorem detect_small [Change.API] (hd : Region D) (hw : Good (interior D) w) (Λ : ℝ) :
    ∃ S : Submodule ℝ Source, Detects Λ w D S ∧ Module.Finite ℝ S ∧ Module.finrank ℝ S ≤ 10 :=
  Few.few hd hw Λ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch
