module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPEllipticPeriodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPClosedGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocalDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Bundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Closed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntChain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb
import Mathlib.Analysis.Matrix.Order
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import Mathlib.Analysis.Calculus.DerivativeTest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Scalar inverse

Part of the closed background construction ([V] P6.1).
After the minimum-principle preliminaries, we prove invertibility
of m−Δ in scalar Sobolev spaces for any m>0.

First we invert for large m via a parametrix: solve locally in charts
with nearly Euclidean coefficients; after patching via partition of unity,
the residual gains a factor from the shift. Then smaller shifts follow
by compact perturbation.

End result: `Riem.solve` is a right inverse to
`Riem.op` (`Riem.solves`) with two-level gain at every order n ≥ 2.

This file also develops some tools used for the divergence solver:
`Lin` (bounded additive on raw spaces), local estimates on bundles, and
`Chip` (cutoff on a chart) with bounded operators to/from torus sections.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Real Filter
open scoped ContDiff Topology

open scoped PD

/-! ### Laplacian at a minimum -/

section

variable {d : ℕ} {g : X d → Mat d} {x : X d} {f u : X d → ℝ}

private theorem min1 {h : ℝ → ℝ} (hc : ContinuousAt h 0) (hm : IsLocalMin h 0) :
    0 ≤ deriv (deriv h) 0 := by
  by_contra! hn
  have hx := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc
  have he : h =ᶠ[𝓝 0] fun _ => h 0 := by
    filter_upwards [hx, hm] with _ hx hm using le_antisymm hx hm
  rw [he.deriv.deriv_eq] at hn
  simp at hn

private theorem dir (hr : CAt 2 f x) (hm : IsLocalMin f x) (v : X d) :
    0 ≤ ∑ i, ∑ j, pd i (pd j f) x * v i * v j := by
  have he : x + (0 : ℝ) • v = x := by simp
  have h : CAt 2 f (x + (0 : ℝ) • v) := he.symm ▸ hr
  have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
  have q : 0 ≤ pd () (pd () fun t : ℝ => f (x + t • v)) 0 :=
    min1 (ContinuousAt.comp (f := fun t : ℝ => x + t • v) h.continuousAt hc)
      (hc.eventually (show IsLocalMin f (x + (0 : ℝ) • v) by rw [he]; exact hm))
  pdiff at q
  rw [Finset.sum_comm]
  refine q.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  simp only [zero_add, he, show axis ℝ () = 1 from rfl, one_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => show v j * (v i * _) = _ by ring

theorem box_min (hg : (g x).PosDef) (hr : CAt 2 f x) (hm : IsLocalMin f x) :
    0 ≤ box g f x := by
  have he (k) : pd k f x = 0 := by rw [pd, hm.fderiv_eq_zero]; rfl
  have hh (i j) : hess g f x i j = pd i (pd j f) x := by simp [hess, he]
  have hv : (hess g f x).toMatrix.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, ← Mat.symm_iff_hermitian]
    constructor
    · intro i j
      rw [hh, hh, pd_comm i j hr]
    · intro v
      rw [← Mat.mv_eq_mulVec, star_trivial, ← Mat.bil_eq_dot]
      simp only [Mat.bil, hh]
      exact dir hr hm v
  simpa only [box, Mat.trace, Matrix.mulVec, dotProduct, star_one, Pi.one_apply,
      one_mul, mul_one, Matrix.hadamard_apply, Mat.toMatrix_apply] using
    (hg.inv.toMatrix.posSemidef.hadamard hv).dotProduct_mulVec_nonneg 1

variable (g)

theorem box_sub (hf : CAt 2 f x) (hu : CAt 2 u x) :
    box g (fun y => f y - u y) x = box g f x - box g u x := by
  change box g (f - u) x = _
  apply eq_sub_iff_add_eq.mpr
  rw [← box_add (u := f - u) g (hf.sub hu) hu, sub_add_cancel]

end

open Gauge Function

/-! ### Raw linear operators -/

section
variable {E F G : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  {S : RawSpace E} {T : RawSpace F} {U : RawSpace G}
  {f : E → F} {g : F → G}

/-- A bounded additive operator between raw spaces. When the target is
separated this gives ℝ-linearity (`clm`). -/
structure Lin (S : RawSpace E) (T : RawSpace F) (f : E → F) : Prop where
  sub {x y} (hx : S.Has x) (hy : S.Has y) : f (x - y) = f x - f y
  bd {x : ℋ E} {r : ℋ ℝ} : RDom S x r → RDom T (f x) r

namespace Lin
variable (L : Lin S T f)
include L

theorem bound : ∃ C > 0, ∀ x, S.Has x → T.Bd (C * S.size x) (f x) :=
  RDom.uniform_std (fun _ => T) f S.size S.Has (fun _ => S.nonneg) fun _ hx =>
    L.bd (.self hx)

theorem has {x} (hx : S.Has x) : T.Has (f x) :=
  (L.bd (.const hx)).has_std

theorem add {x y} (hx : S.Has x) (hy : S.Has y) : f (x + y) = f x + f y :=
  sub_eq_iff_eq_add.mp ((L.sub (S.add hx hy) hy).symm.trans (by rw [add_sub_cancel_right]))

theorem zero : f 0 = 0 := by simpa using L.sub S.zero S.zero

def clm [T.Sep] (L : Lin S T f) : S.El →L[ℝ] T.El :=
  let e : S.El →+ T.El :=
    { toFun x := ⟨f x.val, L.has x.has⟩
      map_add' x y := T.injective (L.add x.has y.has)
      map_zero' := T.injective L.zero }
  e.toRealLinearMap (by
    obtain ⟨C, _, h⟩ := L.bound
    exact AddMonoidHomClass.continuous_of_bound e C fun x => (h _ x.has).2)

theorem sum {ι : Type} (s : Finset ι) {x : ι → E} (h : ∀ i ∈ s, S.Has (x i)) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.zero
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih h.2]
    exact L.add h.1 (S.submodule.sum_mem h.2)

omit L in
theorem comp (M : Lin T U g) (L : Lin S T f) : Lin S U (g ∘ f) where
  sub hx hy := by simp only [comp_apply, L.sub hx hy, M.sub (L.has hx) (L.has hy)]
  bd h := M.bd (L.bd h)

/-- To show an operator onto, it suffices to halve the residual at each step
(at bounded relative cost). -/
theorem onto [S.Complete] [T.Sep] {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, T.Has y → ∃ x, S.Bd (C * T.size y) x ∧ T.size (y - f x) ≤ T.size y / 2) :
    Surjective L.clm := by
  intro y
  let r (x : S.El) := y - L.clm x
  have hs (x) : ∃ z : S.El, dist x z ≤ C * ‖r x‖ ∧ ‖r z‖ ≤ ‖r x‖ / 2 := by
    obtain ⟨w, hw, he⟩ := h _ (r x).has
    let v : S.El := ⟨w, hw.has⟩
    refine ⟨x + v, ?_, ?_⟩
    · rw [dist_comm, dist_self_add_left]
      exact hw.2
    · simp only [r, map_add, ← sub_sub]
      exact he
  choose w hw he using hs
  let z (i : ℕ) := w^[i] 0
  have step i : z (i+1) = w (z i) := iterate_succ_apply' ..
  have b i : ‖r (z i)‖ ≤ ‖r 0‖ * (1/2)^i := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      rw [step, pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact (he _).trans (by gcongr)
  have hc : CauchySeq z := cauchySeq_of_le_geometric (1/2) (C * ‖r 0‖) (by norm_num) fun i => by
    rw [step, mul_assoc]
    exact (hw _).trans (mul_le_mul_of_nonneg_left (b i) hC)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, (sub_eq_zero.mp (show r x = 0 from ?_)).symm⟩
  rw [← norm_le_zero_iff]
  refine le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.sub (L.clm.continuous.continuousAt.tendsto.comp hx)).norm ?_ b
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).const_mul ‖r 0‖

/-- If injective on a larger set and onto between raw spaces, then the
chosen inverse on the larger set works between the raw spaces. Useful to
get a single bounded operator for an entire scale of spaces. -/
theorem inverse [S.Complete] [S.Sep] [T.Complete] [T.Sep]
    {A : Set E} (h : InjOn f A) (hs : ∀ x, S.Has x → x ∈ A)
    (ho : Injective L.clm → Surjective L.clm) :
    Lin T S (invFunOn f A) ∧ ∀ y, T.Has y → f (invFunOn f A y) = y := by
  obtain ⟨C, _, hc⟩ := L.clm.exists_preimage_norm_le (ho fun x y e => S.injective
    (h (hs _ x.has) (hs _ y.has) (congrArg RawSpace.El.val e)))
  have step {y} (hy : T.Has y) :
      S.Bd (C * T.size y) (invFunOn f A y) ∧ f (invFunOn f A y) = y := by
    obtain ⟨x, e, b⟩ := hc ⟨y, hy⟩
    have : f x.val = y := congrArg RawSpace.El.val e
    subst y
    rw [h.leftInvOn_invFunOn (hs _ x.has)]
    exact ⟨⟨x.has, b⟩, rfl⟩
  refine ⟨⟨fun {y z} hy hz => ?_, fun hy => hy.map_const (Ev.all fun h => (step h).1)⟩,
    fun _ hy => (step hy).2⟩
  obtain ⟨a, e⟩ := step hy
  obtain ⟨b, d⟩ := step hz
  nth_rw 1 [← e, ← d, ← L.sub a.has b.has]
  exact h.leftInvOn_invFunOn (hs _ (S.sub a.has b.has))

end Lin
end

/-! ### The local periodic shift, with perturbations -/

open Torus
local notation "D" => X 3
local notation "I" => Fin 3

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : D → E} {s : ℝ}

theorem pd2_sub (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i j : I) :
    pd i (pd j (u-v)) = pd i (pd j u) - pd i (pd j v) :=
  funext fun _ => pds_sub [i, j] hu.contDiffAt hv.contDiffAt

variable [FiniteDimensional ℝ E]

theorem torC (hs : 2 ≤ s) (h : Has (s+2) u) : ContDiff ℝ 2 u :=
  h.contDiff (k := 2) (by push_cast; linarith only [hs])

theorem torD (hs : 2 ≤ s) {u : ℋ (D → E)} {r : ℋ ℝ} (h : TDom (s+2) u r) (i j : I) :
    TDom s (pd i (pd j u)) r := by
  apply h.tMap (C := 1)
  evt []
  intro hu
  simpa using! hu.bd.pds_of_contDiff [i, j] (torC hs hu)

theorem sh_lin (hs : 2 ≤ s) (m : ℝ) :
    Lin (tRaw (s+2)) (tRaw s) (sh (E := E) m) where
  sub hu hv := by
    funext
    simp only [Pi.sub_apply, sh, lap, pd2_sub (torC hs hu) (torC hs hv),
      Finset.sum_sub_distrib, smul_sub]
    abel
  bd {u r} h := by
    have a := (h.tLower (show s ≤ s+2 by linarith only)).const_smul m
    have b : TDom s (∑ i, pd i (pd i u)) r := RDom.sum _ fun i _ => torD hs h i i
    apply (a.sub b).congr
    evt []
    funext
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, sh, lap]

theorem tComplete (hs : 2 ≤ s) : (tRaw s : RawSpace (D → E)).Complete :=
  ⟨fun hu hc => torus_complete (by push_cast; linarith only [hs]) hu hc⟩

omit [FiniteDimensional ℝ E] in
theorem tSep : (tRaw s : RawSpace (D → E)).Sep :=
  ⟨fun hx he => Bd.eq_zero (s := s) ⟨hx, he.le⟩⟩

end

/-- Infinitesimal residuals are less than half the initial size. -/
theorem half {E : Type} [AddCommGroup E] [Module ℝ E] {S : RawSpace E}
    {x : ℋ E} {t r : ℋ ℝ} (h : RDom S x (t*r))
    (ht : Cv t 0) (hr : Ev (0 ≤ r)) : Ev (S.Bd (r/2) x) := by
  obtain ⟨C, hC, hb⟩ := h.exists_const
  have ha : Cv (C * |t|) 0 := by simpa using ht.abs.const_mul C
  evt [hr, hb, ha.ev (ge_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with hr hb hl
  refine hb.mono ?_
  rw [abs_mul, abs_of_nonneg hr, ← mul_assoc, div_eq_inv_mul, ← one_div]
  exact mul_le_mul_of_nonneg_right hl hr

open Metric

/-- A second-order term on the torus. -/
def sec (a : I → I → D → ℝ) (u : D → ℝ) : D → ℝ :=
  ∑ i, ∑ j, a i j * pd i (pd j u)

/-- Its norm is ≤ 1/2 at level s. -/
def Little (s : ℝ) (a : I → I → D → ℝ) : Prop :=
  ∀ u, Has (s+2) u → (tRaw s).Bd (hnorm (s+2) u / 2) (sec a u)

theorem little_sec {s : ℝ} (hs : 2 ≤ s) {a : ℋ (I → I → D → ℝ)}
    {t : ℋ ℝ} (ht : Cv t 0) (ha : ∀ i j : I, TDom s (a i j) t) :
    Ev (Little s a) := by
  unfold Little
  rw [Ev.forall_iff]
  intro u
  rw [Ev.imp_iff]
  intro hu
  refine half ?_ ht (Ev.all (hnorm_nonneg ..))
  refine RDom.sum _ fun i _ => RDom.sum _ fun j _ => ?_
  exact tBil (ha i j) (torD hs (RDom.tSelf hu) i j) hs
    (abs_le.mpr ⟨by linarith only [hs], le_rfl⟩) (ContinuousLinearMap.mul ℝ ℝ)

/-- The small perturbation can be absorbed, with a bound nearly as good. -/
theorem Little.solve {s : ℝ} {a} (h : Little s a) (hs : 2 ≤ s) {m : ℝ} (hm : 1 ≤ m)
    {f} (hf : Has s f) : ∃ u, sh m u - sec a u = f ∧
      Bd (s+2) u (2 * hnorm s f) ∧ Bd (s+1) u (√(m⁻¹) * (2 * hnorm s f)) := by
  let S : RawSpace (D → ℝ) := tRaw (s+2)
  let T : RawSpace (D → ℝ) := tRaw s
  have : S.Complete := tComplete (by linarith only [hs])
  have : T.Sep := tSep
  have L : Lin S T (sh m) := sh_lin hs m
  have P : Lin S T (fun u => sh m u - sec a u) := {
    sub hu hv := by
      simp only [L.sub hu hv, sec, pd2_sub (torC hs hu) (torC hs hv), mul_sub,
        Finset.sum_sub_distrib]
      abel
    bd hu := (L.bd hu).sub <| hu.map_le <|
      Ev.all fun H => (h _ H).mono (half_le_self (hnorm_nonneg ..))
  }
  have ho : Surjective P.clm := by
    apply P.onto (C := 1) zero_le_one
    intro y hy
    change Has s y at hy
    obtain ⟨u, hu, he⟩ := sh_exists hm (by linarith only [hs]) hy
    have hb : Bd (s+2) u (hnorm s y) := (sh_gain hm hu.per (torC hs hu) (he.symm ▸ hy.bd)).1
    rw [one_mul]
    refine ⟨u, ⟨hu, hb.2⟩, ?_⟩
    rw [he, sub_sub_cancel]
    exact (h _ hu).2.trans (div_le_div_of_nonneg_right hb.2 (by norm_num))
  -- Existence gives bounds, via the original (unperturbed) estimate.
  obtain ⟨⟨u, hu⟩, he⟩ := ho ⟨f, hf⟩
  have e : sh m u - sec a u = f := congrArg RawSpace.El.val he
  have hb : Bd s (sh m u) (hnorm s f + hnorm (s+2) u / 2) := by
    rw [sub_eq_iff_eq_add.mp e]
    exact hf.bd.add ⟨(h _ hu).1, (h _ hu).2⟩
  change Has _ _ at hu
  have hc := torC hs hu
  have d : Bd s (sh m u) (2 * hnorm s f) :=
    hb.mono (by linarith only [(sh_gain hm hu.per hc hb).1.2])
  obtain ⟨hi2, b⟩ := sh_gain hm hu.per hc d
  refine ⟨u, e, hi2, ?_⟩
  have hi := b.interp (θ := 1/2) hi2 (by norm_num) (by norm_num)
  have hp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  rw [show (1-1/2)*s + 1/2*(s+2) = s+1 by ring,
    show (1 : ℝ)-1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (inv_nonneg.mpr hp.le), mul_assoc,
    Real.mul_self_sqrt hi2.nonneg] at hi
  exact hi

/-! ### Rescaling

After rescaling and subtracting the value at the origin, smooth coefficients
can be extended to the torus so as to be a small perturbation as above.
-/

private theorem shrink {a : D → ℝ} (ha : CAt ⊤ a 0) (n : ℕ)
    {t : ℋ ℝ} (ht : Follows t (𝓝[>] 0)) :
    HDom n (fun x => a (t • x) - a 0) (ball 0 1) t := by
  let m := n+6
  have hh : HAt m a 0 := (ha.lower le_top).hAt
  obtain ⟨V, hV, h⟩ := hh
  obtain ⟨R, hR, hv⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨C, _, hc⟩ := hNorm_dilate_sub (E := ℝ) 3 m (by omega) one_pos hR
  apply RDom.hLower (m := n) _ (show n ≤ m by omega)
  apply RDom.of_const (C := C * hNorm m a (ball 0 R))
  evt [ht.ev (Ioc_mem_nhdsGT hR)] with ht
  rw [abs_of_pos ht.1, mul_right_comm]
  have w := hc ht.1.le (by simpa using ht.2) (h.mono hv)
  exact ⟨w.1, w.2⟩

/-- Standard patch size for periodizing. -/
def patch : Set D := ball 0 (1/2)

private theorem little_shrink {n : ℕ} (hn : 2 ≤ n)
    {a : I → I → D → ℝ} (ha : ∀ i j, CAt ⊤ (a i j) 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ b, Little n b ∧
      ∀ i j x, x ∈ patch → b i j x = a i j (t • x) - a i j 0 := by
  have hs : closedBall (0 : D) (1/2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨χ, hχ, he⟩ := WTest.exists_cutoff_open (isCompact_closedBall ..) isOpen_ball hs
  apply eventually_of_follows
  intro t ht
  let b : ℋ (I → I → D → ℝ) := fun i j => roll (χ • (fun x => a i j (t • x) - a i j 0))
  have h : Ev (Little n b) := by
    refine little_sec (by exact_mod_cast hn) (ht.mono_right nhdsWithin_le_nhds) fun i j => ?_
    exact hχ.sendRoll (shrink (ha i j) n ht)
  evt [h]
  refine ⟨b, h, fun i j x hx => ?_⟩
  have hx' := ball_subset_closedBall hx
  exact hχ.readRoll Subset.rfl (he _ hx').self_of_nhds (fun y => a i j (t • y) - a i j 0)

/-! ### Smooth metrics and scalar operators -/

/-- Smooth Riemannian metric on a closed connected atlas. -/
structure Riem (M : Atlas 3) where
  closed : M.ClosedConn
  g : M → Mat 3
  smooth : M.cov2Bundle.IsC ⊤ g
  pos : ∀ p, (g p).PosDef

open Atlas
variable {M : Atlas 3} {c : Chart 3 M} {x : D} {n : ℕ}

abbrev line (M : Atlas 3) := M.trivBundle ℝ

namespace Riem

variable (G : Riem M)

theorem pdm (hc : c ∈ M.charts) (hx : x ∈ c.box) : (c.metric G.g x).PosDef :=
  G.closed.covForm.pos_coord hc hx G.pos

theorem met (hc : c ∈ M.charts) (hx : x ∈ c.box) : MetricAt ⊤ (c.metric G.g) x := by
  apply MetricAt.of_ev (G.smooth c hc x hx)
  filter_upwards [G.closed.box hc hx] with y hy using (G.pdm hc hy).isMetric

/-- Shifted scalar Laplacian. -/
def op (m : ℝ) (u : M → ℝ) (p : M) : ℝ :=
  let b := M.chart p
  m * u p - box (b.metric G.g) (u ∘ b.pt) (b.coord p)

def scalF (p : M) : ℝ :=
  let b := M.chart p
  scal (b.metric G.g) (b.coord p)

private theorem coord (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    G.scalF (c.pt x) = scal (c.metric G.g) x ∧
    ∀ {u}, (line M).IsC 2 u → ∀ m,
      G.op m u (c.pt x) = m * u (c.pt x) - box (c.metric G.g) (u ∘ c.pt) x := by
  have h := G.closed.toClosed
  let b := M.chart (c.pt x)
  have hb : b ∈ M.charts := h.chart _
  let F := b.coord ∘ c.pt
  have hx' : x ∈ c.overlap b := ⟨hx, h.dom _⟩
  have hy : F x ∈ b.box := h.maps hb hx'.2
  have hv := (h.overlap_open hc hb).mem_nhds hx'
  have eg : c.metric G.g =ᶠ[𝓝 x] pullMetric F (b.metric G.g) := by
    filter_upwards [hv] with y hy
    simp only [pullMetric, F, h.trans_jac hc hb hy]
    exact (h.valid hc).metric_trans (h.valid hb) hy _
  have hF := h.trans_cOn hc hb x hx'
  have hd : (jac F x).det ≠ 0 := by
    rw [h.trans_jac hc hb hx']
    exact h.trans_det hc hb hx'
  have hm := G.met hb hy
  constructor
  · exact ((scal_congr eg).trans (scal_pull (hm.lower le_top) (hF.lower le_top) hd)).symm
  · intro u hu m
    have eu : u ∘ c.pt =ᶠ[𝓝 x] (u ∘ b.pt) ∘ F := by
      filter_upwards [hv] with y hy
      simp only [F, comp_apply, h.left hb hy.2]
    rw [box_congr eg eu, box_pull (f := u ∘ b.pt) (hm.lower le_top) (hu b hb _ hy)
      (hF.lower le_top) hd]
    rfl

theorem op_pt {u} (hc : c ∈ M.charts) (hx : x ∈ c.box) (hu : (line M).IsC 2 u) (m) :
    G.op m u (c.pt x) = m * u (c.pt x) - box (c.metric G.g) (u ∘ c.pt) x :=
  (G.coord hc hx).2 hu m

theorem scalF_pt (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    G.scalF (c.pt x) = scal (c.metric G.g) x :=
  (G.coord hc hx).1

theorem scalF_smooth : (line M).IsC ⊤ G.scalF := by
  intro c hc x hx
  have hm := G.met hc hx
  apply (scal_reg (k := ⊤) (hm.reg.lower le_top) hm.det).congr
  filter_upwards [G.closed.box hc hx] with y hy using G.scalF_pt hc hy

theorem christAt (hc : c ∈ M.charts) (hx : x ∈ c.box) :
    CAt ⊤ (christ (c.metric G.g)) x :=
  christ_reg ((G.met hc hx).reg.lower le_top) (G.met hc hx).det

/-! ### Normalized charts -/

theorem affine (h : M.ClosedConn) (hc : c ∈ M.charts) (z : D) {A : Mat 3} (ha : A.det ≠ 0)
    {U : Set D} (ho : IsOpen U) (hs : ∀ x ∈ U, z + A.mv x ∈ c.box) :
    ∃ b ∈ M.charts, b.box = U ∧ (∀ x ∈ U, b.pt x = c.pt (z + A.mv x)) ∧
    ∀ g x, x ∈ U → b.metric g x = (c.metric g (z + A.mv x)).pull A := by
  obtain ⟨b, hb, rfl, hp, hj⟩ := ClosedPrep.affineChart h hc z ha ho hs
  refine ⟨_, hb, rfl, hp, fun g x hx => ?_⟩
  unfold Chart.metric
  rw [hj _ (h.into hb hx), Mat.inv_mm, Mat.inv_inv ha, Mat.pull_mm, hp _ hx]

private theorem zoom (h : M.ClosedConn) (hc : c ∈ M.charts)
    {z} (hz : z ∈ c.box) {U} (hu : U ∈ 𝓝 (c.pt z)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∃ d ∈ M.charts,
      d.box = ball 0 r ∧ c.pt z ∈ d.dom ∧ d.dom ⊆ U ∧
      ∀ g x, x ∈ d.box → d.metric g x = (t*t) • c.metric g (z + t • x) := by
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (h.box hc hz) ((h.nhds_pt hc hz).preimage_mem_nhds hu))
  filter_upwards [Ioc_mem_nhdsGT (div_pos hs hr)] with t ht
  let A := t • Mat.one 3
  have hm (x) (hx : x ∈ ball (0 : D) r) : z + A.mv x ∈ ball z s := by
    simp only [A, Mat.smul_mv, Mat.one_mv, mem_ball, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) ht.1).trans_le
      ((le_div_iff₀ hr).mp ht.2)
  have ha : A.det ≠ 0 := by simpa [A] using ht.1.ne'
  obtain ⟨d, hd, ed, ep, eg⟩ :=
    affine h hc z ha isOpen_ball fun x hx => (hs' (hm x hx)).1
  rw [← ed] at ep eg hm
  refine ⟨ht.1, d, hd, ed, ?_, ?_, ?_⟩
  · have hx : 0 ∈ d.box := ed.symm ▸ mem_ball_self hr
    simpa only [ep _ hx, Mat.mv_zero, add_zero] using h.into hd hx
  · intro p hp
    rw [← h.left hd hp, ep _ (h.maps hd hp)]
    exact (hs' (hm _ (h.maps hd hp))).2
  · intro g x hx
    rw [eg _ _ hx]
    simp [A, Mat.pull, smul_smul]

theorem small (h : M.ClosedConn) {p : M} {U} (hu : U ∈ 𝓝 p) {r : ℝ} (hr : 0 < r) :
    ∃ d ∈ M.charts, d.box = ball 0 r ∧ d.dom ⊆ U ∧ p ∈ d.dom := by
  have hc := h.chart p
  rw [← h.left hc (h.dom p)] at hu ⊢
  obtain ⟨_, _, d, hd, e, hp, hs, -⟩ := (zoom h hc (h.maps hc (h.dom p)) hu hr).exists
  exact ⟨d, hd, e, hs, hp⟩

private theorem normalize (p : M) :
    ∃ c ∈ M.charts, 0 ∈ c.box ∧ c.pt 0 = p ∧ c.metric G.g 0 = Mat.one 3 := by
  have h := G.closed
  let c := M.chart p
  have hc : c ∈ M.charts := h.chart p
  let z := c.coord p
  have hz : z ∈ c.box := h.maps hc (h.dom p)
  have hg := G.pdm hc hz
  let A := (c.metric G.g z).chol.inv
  have ha : A.det ≠ 0 := by
    rw [Mat.det_inv]
    exact inv_ne_zero hg.det_chol_pos.ne'
  have ht : Tendsto (fun x => z + A.clm x) (𝓝 0) (𝓝 z) := by
    simpa only [map_zero, add_zero] using (A.clm.continuous.tendsto 0).const_add z
  obtain ⟨U, hs, ho, h0⟩ := _root_.mem_nhds_iff.mp (ht (h.box hc hz))
  obtain ⟨b, hb, e, hp, hm⟩ := affine h hc z ha ho fun _ hx => hs hx
  refine ⟨b, hb, e.symm ▸ h0, ?_, ?_⟩
  · rw [hp _ h0, Mat.mv_zero, add_zero]
    exact h.left hc (h.dom p)
  · rw [hm _ _ h0, Mat.mv_zero, add_zero]
    exact hg.pull_chol_inv

/-- A chart on which, at some constant length scale, the inverse metric
differs from Euclidean by a small perturbation at level n. -/
def Ready (n : ℕ) (c : Chart 3 M) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∃ b, Little n b ∧
    ∀ x ∈ c.box, ∀ i j, s * (c.metric G.g x).inv i j = Mat.one 3 i j + b i j x

theorem chart (hn : 2 ≤ n) (p : M) :
    ∃ c ∈ M.charts, c.box = patch ∧ G.Ready n c ∧ p ∈ c.dom := by
  obtain ⟨c, hc, h0, hp, e⟩ := G.normalize p
  let a (i j : I) (x) := (c.metric G.g x).inv i j
  have ha (i j) : CAt ⊤ (a i j) 0 :=
    CAt.pi_iff.mp (CAt.pi_iff.mp (G.met hc h0).inv.reg i) j
  obtain ⟨t, ⟨ht, d, hd, ed, hp', -, eg⟩, b, hb, eb⟩ :=
    ((zoom G.closed hc h0 univ_mem (r := 1/2) (by norm_num)).and (little_shrink hn ha)).exists
  refine ⟨d, hd, ed, ⟨t*t, mul_pos ht ht, b, hb, ?_⟩, hp ▸ hp'⟩
  intro x hx i j
  rw [eg _ _ hx, Mat.inv_smul, zero_add, eb _ _ _ (ed.le hx)]
  change t*t * ((t*t)⁻¹ * _) = _
  rw [mul_inv_cancel_left₀ (mul_pos ht ht).ne']
  simp only [a, e, Mat.inv_one]
  abel

end Riem

/-! ### Local bounds for bundle sections -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : M.Bundle E} {r : ℋ ℝ}

abbrev BDom (B : M.Bundle E) (n : ℕ) (u : ℋ (M → E)) (r : ℋ ℝ) :=
  RDom (B.raw n) u r

theorem readB {u : ℋ (M → E)} (h : B.Good) (hc : c ∈ M.charts) (hx : x ∈ c.box)
    (hu : BDom B n u r) : LDom n (B.coord c u) x r := by
  obtain ⟨K, hK, hx', hs⟩ := exists_compact_subset (h.closed.isOpen c hc) hx
  refine ⟨K, mem_interior_iff_mem_nhds.mp hx', ?_⟩
  obtain ⟨C, _, hC⟩ := h.coord_bound n hc hK hs
  apply hu.map_const (C := C)
  evt []
  intro hf
  exact ⟨Bundle.IsH.hOn hf hc hK hs, hC _ hf⟩

/-- Estimate each point in any local trivialization. -/
theorem writeB {u : ℋ (M → E)} (h : B.Good)
    (hu : ∀ p, ∃ c ∈ M.charts, p ∈ c.dom ∧ LDom n (B.coord c u) (c.coord p) r) :
    BDom B n u r := by
  obtain ⟨ts, hc, ht⟩ := h.closed.cover_of_local
    (P := fun t => HDom n (B.coord t.c u) t.K r) (by
      intro p
      obtain ⟨c, hc, hp, U, hU, hw⟩ := hu p
      obtain ⟨K, hK, hx, hs⟩ := exists_compact_subset
        ((h.closed.isOpen c hc).inter isOpen_interior)
        ⟨h.closed.maps hc hp, mem_interior_iff_mem_nhds.mpr hU⟩
      exact ⟨⟨c, K, hc, hK, hs.trans inter_subset_left⟩, ⟨hp, hx⟩,
        hw.hMono (by evt []; exact hs.trans (inter_subset_right.trans interior_subset))⟩)
  have he : Ev (∀ t ∈ ts, HOn n (B.coord t.c u) t.K) :=
    (eventually_all_finset _).mpr fun t h' => (ht t h').has
  obtain ⟨C, _, hC⟩ := h.cover_bound n hc
  refine (RDom.of_bd ?_).trans ((Dom.sum ts fun t h' => (ht t h').hNormDom).const_mul C)
  evt [he]
  have w := h.isH_of_cover hc he
  exact ⟨w, hC _ w⟩

theorem makeB {u : ℋ (M → E)} (h : B.Good)
    (hu : ∀ c ∈ M.charts, ∀ x ∈ c.box, LDom n (B.coord c u) x r) : BDom B n u r :=
  writeB h fun p =>
    let hc := h.closed.chart p
    let hp := h.closed.dom p
    ⟨_, hc, hp, hu _ hc _ (h.closed.maps hc hp)⟩

theorem l_eq {f g : ℋ (D → E)} (hf : LDom n f x r) {V : Set D} (hv : V ∈ 𝓝 x)
    (he : Ev (EqOn f g V)) : LDom n g x r :=
  hf.congr_cv fun _ hy => by
    evt [he, hy.ev hv] with he hy
    exact he hy

theorem supportedB {u : ℋ (M → E)} (h : B.Good) (hc : c ∈ M.charts)
    {K : Set M} (hK : IsClosed K) (hsub : K ⊆ c.dom)
    (hs : Ev (tsupport u ⊆ K))
    (hu : ∀ x ∈ c.box, LDom n (B.coord c u) x r) : BDom B n u r := by
  refine writeB h fun p => ?_
  by_cases hp : p ∈ K
  · exact ⟨_, hc, hsub hp, hu _ (h.closed.maps hc (hsub hp))⟩
  · have hb := h.closed.chart p
    have hm := h.closed.dom p
    refine ⟨_, hb, hm, ?_⟩
    have hw := h.closed.nhds_pt hb (h.closed.maps hb hm)
    apply l_eq LDom.zero (hw.preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds (by rw [h.closed.left hb hm]; exact hp)))
    evt [hs]
    intro y hy
    rw [Bundle.coord, image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), map_zero]
    rfl

theorem l_sum {ι : Type} [Fintype ι] {f : ℋ (ι → D → E)}
    (hf : ∀ i, LDom n (f i) x r) : LDom n (fun y => ∑ i, f i y) x r := by
  classical
  induction (Finset.univ (α := ι)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem l_bil {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (hn : 2 ≤ n) (L : F →L[ℝ] E →L[ℝ] G) {a : D → F} (ha : CAt ⊤ a x)
    {f : ℋ (D → E)} (hf : LDom n f x r) :
    LDom n (fun y => L (a y) (f y)) x r :=
  ((LDom.const ((ha.lower le_top).hAt (n := n))).bil hf (by omega) L).congr_right
    (Ev.all (one_mul _))

theorem l_mul (hn : 2 ≤ n) {a : D → ℝ} (ha : CAt ⊤ a x)
    {f : ℋ (D → E)} (hf : LDom n f x r) :
    LDom n (fun y => a y • f y) x r :=
  l_bil hn (ContinuousLinearMap.lsmul ℝ ℝ) ha hf

theorem l_times (hn : 2 ≤ n) {a : D → ℝ} (ha : CAt ⊤ a x)
    {f : ℋ (D → ℝ)} (hf : LDom n f x r) :
    LDom n (fun y => a y * f y) x r :=
  l_mul hn ha hf

theorem l_pd (hn : 2 ≤ n) {f : ℋ (D → E)} (hf : LDom (n+1) f x r) (i : I) :
    LDom n (pd i f) x r := hf.pder (by omega) i

theorem torRead {f : ℋ (D → E)} (hf : TDom n f r) (x) : LDom n f x r :=
  ⟨_, ball_mem_nhds x one_pos, tRead hf isBounded_ball⟩

omit [FiniteDimensional ℝ E] in
theorem coord_ts (B : M.Bundle E) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B' : M.Bundle F}
    (h : B'.Good) {u : M → E} {v : M → F}
    (hz : ∀ c ∈ M.charts, ∀ x ∈ c.box, B.coord c u =ᶠ[𝓝 x] 0 → B'.coord c v x = 0) :
    tsupport v ⊆ tsupport u := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport _)
  by_contra hn
  have hc := h.closed.chart p
  have hd := h.closed.dom p
  have hx := h.closed.maps hc hd
  have ht := (h.closed.nhds_pt hc hx).tendsto
  rw [h.closed.left hc hd] at ht
  apply hp
  rw [← h.paste_coord hc v hd, B'.paste_of_mem hd, hz _ hc _ hx, map_zero]
  filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)] with y hy
  rw [Bundle.coord, hy, Pi.zero_apply, map_zero]
  rfl

/-! ### Periodic data and partition of unity

Each chip carries a chart and a cutoff supported therein (typically a member
of a partition of unity). It maps periodic fields into bundle sections by
that cutoff. A second cutoff (slightly larger) gives a map the other way,
so that taking periodic data and then returning to the manifold simply
multiplies by the chip cutoff. Both maps are bounded in the relevant
Sobolev norms.
-/

/-- A smooth cutoff on a chart. -/
structure Chip (M : Atlas 3) where
  c : Chart 3 M
  chart : c ∈ M.charts
  ψ : M → ℝ
  smooth : (line M).IsC ⊤ ψ
  footprint : tsupport ψ ⊆ c.dom
  nonneg (p) : 0 ≤ ψ p

theorem Chip.partition {P : Chart 3 M → Prop} (h : M.Closed)
    (ha : ∀ p, ∃ c ∈ M.charts, P c ∧ p ∈ c.dom) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → Chip M),
      (∀ i, P (a i).c) ∧ ∀ p, ∑ i, (a i).ψ p = 1 := by
  choose c hc hp hd using ha
  obtain ⟨s, -, hs⟩ := h.compact.elim_nhds_subcover (fun p => (c p).dom)
    (fun p _ => (h.dom_open (hc p)).mem_nhds (hd p))
  obtain ⟨χ, hχ, h1⟩ := h.partition s (fun i _ => h.dom_open (hc i))
    fun p => let ⟨i, h, e⟩ := mem_iUnion₂.mp (hs (h.mem p)); ⟨i, h, e⟩
  refine ⟨s, inferInstance, fun i =>
    ⟨_, hc i, χ i, (hχ i i.property).1, (hχ i i.property).2.1, (hχ i i.property).2.2⟩,
    fun i => hp i, fun p => ?_⟩
  exact (Finset.sum_attach s (fun i => χ i p)).trans (h1 p)

namespace Chip

variable (a : Chip M)

/-- Paste a section defined on the chip chart. -/
def extd (B : M.Bundle E) (v : D → E) : M → E :=
  a.ψ • B.paste a.c v

section
omit [FiniteDimensional ℝ E]

theorem extd_supp (v : D → E) : tsupport (a.extd B v) ⊆ tsupport a.ψ :=
  tsupport_smul_subset_left _ _

theorem extd_eq (h : B.Good) (v : D → E) :
    EqOn (B.coord a.c (a.extd B v)) (fun x => a.ψ (a.c.pt x) • v x) a.c.box := by
  intro x hx
  rw [extd, show a.ψ • B.paste a.c v = fun p => a.ψ p • B.paste a.c v p from rfl,
    B.coord_mul]; simp only [h.coord_paste a.chart v hx]

theorem extd_sub (B : M.Bundle E) (u v) :
    a.extd B (u - v) = a.extd B u - a.extd B v := by
  rw [extd, B.paste_sub, smul_sub]; rfl

end

theorem extd_dom (h : B.Good) (hn : 2 ≤ n)
    {f : ℋ (D → E)} (hf : ∀ x ∈ a.c.box, LDom n f x r) :
    BDom B n (a.extd B f) r := by
  refine supportedB h a.chart (isClosed_tsupport _) a.footprint ?_ fun x hx => ?_
  · evt []; exact a.extd_supp _
  · apply l_eq (l_mul hn (a.smooth a.c a.chart x hx) (hf x hx)) (h.closed.box a.chart hx)
    evt []
    exact (a.extd_eq h _).symm

theorem extd_smooth (h : B.Good) {v} (hv : COn ⊤ v a.c.box) : B.IsC ⊤ (a.extd B v) := by
  refine Bundle.isC_top_iff.mpr fun n => ?_
  have hu := a.extd_dom h (n := n+2) (by omega) (f := v)
    fun x hx => LDom.const ((hv x hx).lower le_top).hAt
  exact Bundle.IsH.of_le hu.has_std (by omega)

/-- A larger cutoff in the chart. -/
structure Larger (a : Chip M) where
  box : a.c.box = patch
  χ : D → ℝ
  cut : WTest a.c.box χ
  one : ∀ x ∈ a.c.box, a.ψ (a.c.pt x) ≠ 0 → χ x = 1

theorem larger (h : M.Closed) (hb : a.c.box = patch) : Nonempty (Larger a) := by
  have hK : IsCompact (tsupport a.ψ) :=
    h.compact.of_isClosed_subset (isClosed_tsupport _) fun p _ => h.mem p
  have hk := hK.image_of_continuousOn fun p hp =>
    (h.nhds_coord a.chart (a.footprint hp)).continuousWithinAt
  obtain ⟨χ, hχ, he⟩ := WTest.exists_cutoff_open hk (h.isOpen _ a.chart)
    (image_subset_iff.mpr fun _ hp => h.maps a.chart (a.footprint hp))
  exact ⟨⟨hb, χ, hχ, fun x hx hψ =>
    (he x ⟨_, subset_tsupport _ hψ, h.right a.chart hx⟩).self_of_nhds⟩⟩

namespace Larger
variable {a : Chip M} (l : a.Larger)

/-- Use this cutoff to make periodic data from a section. -/
def source (B : M.Bundle E) (u : M → E) : D → E :=
  roll (l.χ • B.coord a.c u)

omit [FiniteDimensional ℝ E] in
theorem source_eq (hx : x ∈ a.c.box) (u) :
    a.ψ (a.c.pt x) • l.source B u x = a.ψ (a.c.pt x) • B.coord a.c u x := by
  by_cases hψ : a.ψ (a.c.pt x) = 0
  · simp only [hψ, zero_smul]
  congr 1
  have hs : a.c.box ⊆ ball 0 1 := by
    rw [l.box]; exact ball_subset_ball (by norm_num)
  exact l.cut.readRoll hs (l.one x hx hψ) (B.coord a.c u)

theorem source_lin (h : B.Good) (n : ℕ) : Lin (B.raw n) (tRaw n) (l.source B) where
  sub {u v} _ _ := funext fun x => by
    have hb : Bornology.IsBounded a.c.box := by rw [l.box]; exact isBounded_ball
    obtain ⟨s, e⟩ := roll_local_finset (E := E) hb (isCompact_singleton (x := x)).isBounded
    have eq u : l.source B u x = _ :=
      e ((subset_tsupport _).trans (l.cut.support_smul (B.coord a.c u))) x rfl
    simp only [Pi.sub_apply, eq, Pi.smul_apply', B.coord_sub, smul_sub, Finset.sum_sub_distrib]
  bd hu := by
    obtain ⟨K, hK, hv, hs⟩ := exists_compact_between l.cut.compact
      (h.closed.isOpen _ a.chart) l.cut.support_sub
    have h' : WTest K l.χ := { l.cut with supp := hv }
    exact h'.sendRoll (LDom.compact hK fun _ hx => readB h a.chart (hs hx) hu)

end Larger
end Chip

/-! ### Large positive shift -/

namespace Riem
variable (G : Riem M)

theorem line_good (G : Riem M) : (line M).Good := G.closed.good_triv ℝ

abbrev C2 (u : M → ℝ) := (line M).IsC 2 u

abbrev LS (M : Atlas 3) (n : ℕ) := (line M).raw n

theorem toC2 (hn : 2 ≤ n) {u} (hu : (LS M (n+2)).Has u) : C2 u :=
  Bundle.IsH.isC (m := 2) hu (by omega)

theorem C2_at (h : M.Closed) {u} (hu : C2 u) (p : M) :
    CAt 2 (u ∘ (M.chart p).pt) ((M.chart p).coord p) :=
  hu _ (h.chart p) _ (h.maps (h.chart p) (h.dom p))

theorem op_sub {u v} (hu : C2 u) (hv : C2 v) (m) :
    G.op m (u - v) = G.op m u - G.op m v := by
  funext p
  have h := G.closed.toClosed
  simp only [Pi.sub_apply, op, comp_def]
  have e := box_sub ((M.chart p).metric G.g) (C2_at h hu p) (C2_at h hv p)
  simp only [comp_def] at e
  rw [e, mul_sub]
  abel

theorem op_ts {u} (hu : C2 u) (m) : tsupport (G.op m u) ⊆ tsupport u := by
  refine coord_ts (line M) G.line_good fun c hc x hx he => ?_
  change u ∘ c.pt =ᶠ[𝓝 x] fun _ => 0 at he
  have : u (c.pt x) = 0 := he.self_of_nhds
  change G.op m u (c.pt x) = 0
  rw [G.op_pt hc hx hu, box_congr .rfl he, box_const, Pi.zero_apply, this, mul_zero, sub_zero]

private theorem invC (hc : c ∈ M.charts) (hx : x ∈ c.box) (i j : I) :
    CAt ⊤ (fun y => (c.metric G.g y).inv i j) x :=
  CAt.pi_iff.mp (CAt.pi_iff.mp (G.met hc hx).inv.reg i) j

private theorem conn (hc : c ∈ M.charts) (hx : x ∈ c.box) (hn : 2 ≤ n)
    {v : ℋ (D → ℝ)} (hv : LDom (n+1) v x r) (i j : I) :
    LDom n (fun y => ∑ k, christ (c.metric G.g) y k i j * pd k v y) x r := by
  refine l_sum fun k => l_times hn ?_ (l_pd hn hv k)
  exact CAt.pi_iff.mp (CAt.pi_iff.mp (CAt.pi_iff.mp (G.christAt hc hx) k) i) j

theorem op_lin (hn : 2 ≤ n) (m : ℝ) : Lin (LS M (n+2)) (LS M n) (G.op m) where
  sub hu hv := G.op_sub (toC2 hn hu) (toC2 hn hv) m
  bd {u r} hu := by
    refine makeB G.line_good fun c hc x hx => ?_
    have a : LDom (n+2) (u ∘ c.pt) x r := readB G.line_good hc hx hu
    have b : LDom n (box (c.metric G.g) (u ∘ c.pt)) x r := by
      unfold box Mat.trace
      apply l_sum; intro i; apply l_sum; intro j
      apply l_times hn (G.invC hc hx i j)
      exact (l_pd hn (l_pd (by omega) a j) i).sub (G.conn hc hx hn (a.lower (by omega)) i j)
    have d := l_times hn (a := fun _ => m) contDiffAt_const (a.lower (by omega))
    apply l_eq (d.sub b) (G.closed.box hc hx)
    evt [hu.has] with hu
    exact fun y hy => (G.op_pt hc hy (toC2 hn hu) m).symm

/-!
For a local parametrix, solve the principal part exactly and collect
lower-order cutoff and connection terms (`err`). The residual (`piece`)
for this chip gains a factor `1/√m`, as then does the overall residual
for the sum over chips (`approx`); iterate to solve globally (`high`).
-/

private def err (g : D → Mat 3) (ψ v : D → ℝ) (x : D) : ℝ :=
  ∑ i, ∑ j, (g x).inv i j *
    (pd i (pd j ψ) x * v x + pd i ψ x * pd j v x + pd j ψ x * pd i v x -
     ∑ k, christ g x k i j * pd k (ψ * v) x)

private theorem err_dom (hc : c ∈ M.charts) (hx : x ∈ c.box) (hn : 2 ≤ n)
    {ψ : D → ℝ} (hψ : CAt ⊤ ψ x) {v : ℋ (D → ℝ)} (hv : LDom (n+1) v x r) :
    LDom n (err (c.metric G.g) ψ v) x r := by
  unfold err
  apply l_sum; intro i; apply l_sum; intro j
  apply l_times hn (G.invC hc hx i j)
  have d k : CAt ⊤ (pd k ψ) x := hψ.pd k le_top
  exact (((l_times hn ((d j).pd i le_top) (hv.lower (by omega))).add
    (l_times hn (d i) (l_pd hn hv j))).add (l_times hn (d j) (l_pd hn hv i))).sub
    (G.conn hc hx hn (l_times (by omega) hψ hv) i j)

private def principal (g : D → Mat 3) (v : D → ℝ) (x : D) :=
  ∑ i, ∑ j, (g x).inv i j * pd i (pd j v) x

private theorem split (g : D → Mat 3) {ψ v : D → ℝ}
    (hψ : CAt 2 ψ x) (hv : CAt 2 v x) :
    box g (ψ * v) x = ψ x * principal g v x + err g ψ v x := by
  simp only [box, Mat.trace, principal, err, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hess]
  generalize ∑ k, christ g x k i j * pd k (ψ * v) x = lower
  have hd : ψ * v = fun y => ψ y * v y := rfl
  rw [hd]
  pdiff
  ring

private theorem principal_eq {g : D → Mat 3} {s m : ℝ} (hs : 0 < s)
    {b : I → I → D → ℝ} (hb : ∀ i j, s * (g x).inv i j = Mat.one 3 i j + b i j x)
    {v f : D → ℝ} (he : sh (m*s) v - sec b v = s • f) :
    m * v x - principal g v x = f x := by
  have p : s * principal g v x = lap v x + sec b v x := by
    simp only [principal, Finset.mul_sum, ← mul_assoc, hb, Mat.one_apply, add_mul,
      Finset.sum_add_distrib, sec, lap, Finset.sum_apply, Pi.mul_apply]
    simp
  have h := congrFun he x
  simp only [Pi.sub_apply, Pi.smul_apply, sh, smul_eq_mul] at h
  apply mul_left_cancel₀ hs.ne'
  rw [mul_sub, p, ← h]
  ring

private theorem residual {a : Chip M} (l : a.Larger)
    {m} {f : M → ℝ} {v} (hv : ContDiff ℝ 2 v) (hu : C2 (a.extd (line M) v))
    (he : ∀ x ∈ a.c.box, m * v x - principal (a.c.metric G.g) v x = l.source (line M) f x) :
    EqOn (err (a.c.metric G.g) (a.ψ ∘ a.c.pt) v)
      ((line M).coord a.c (a.ψ • f - G.op m (a.extd (line M) v))) a.c.box := by
  intro x hx
  let ψ := a.ψ ∘ a.c.pt
  let g := a.c.metric G.g
  let u := a.extd (line M) v
  have hc : u ∘ a.c.pt =ᶠ[𝓝 x] ψ * v :=
    (a.extd_eq G.line_good v).eventuallyEq_of_mem (G.closed.box a.chart hx)
  have hp : ψ x * f (a.c.pt x) = ψ x * (m * v x - principal g v x) := by
    rw [he x hx]
    exact (l.source_eq (B := line M) hx f).symm
  have hd : CAt 2 ψ x := (a.smooth _ a.chart x hx).lower le_top
  have h₀ : u (a.c.pt x) = ψ x * v x := hc.self_of_nhds
  change err g ψ v x = ψ x * f (a.c.pt x) - G.op m u (a.c.pt x)
  rw [hp, G.op_pt (u := u) a.chart hx hu, h₀, box_congr .rfl hc, split g hd hv.contDiffAt]
  ring

private theorem piece {a : Chip M} (l : a.Larger) (hn : 2 ≤ n) (hr : G.Ready n a.c)
    {m : ℋ ℝ} (hm : Follows m atTop)
    {f : ℋ (M → ℝ)} (hf : RDom (LS M n) f r) :
    ∃ u : ℋ (M → ℝ), RDom (LS M (n+2)) u r ∧
      RDom (LS M n) (a.ψ • f - G.op m u) (√(m⁻¹) * r) := by
  obtain ⟨s, hs, b, hb, e⟩ := hr
  -- Local periodic problem for w, the RHS rescaled by s.
  let w : ℋ (D → ℝ) := s • l.source (line M) f
  have hw : TDom n w r := ((l.source_lin G.line_good n).bd hf).const_smul s
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : Ev (∃ v, sh (m*s) v - sec b v = w ∧
      Bd (n+2 : ℝ) v (2 * hnorm n w) ∧
      Bd (n+1 : ℝ) v (√(m⁻¹) * ((√(s⁻¹) * 2) * hnorm n w))) := by
    evt [hw.tHas, hm.ev (eventually_ge_atTop (1/s))] with hw hm
    rw [mul_assoc (√(s⁻¹)), ← mul_assoc (√(m⁻¹)), ← Real.sqrt_mul' _ (by positivity),
      ← mul_inv]
    exact hb.solve hn' ((div_le_iff₀ hs).mp hm) hw
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp hi
  have hv₁ : TDom ↑(n+1) v (√(m⁻¹) * r) := by
    push_cast
    refine (RDom.tOfBd ?_).trans (Dom.mul Dom.refl (hw.tNorm.const_mul (√(s⁻¹)*2)))
    evt [hv]
    exact hv.2.2
  have hv₂ : TDom ↑(n+2) v r := by
    push_cast
    refine (RDom.tOfBd ?_).trans (hw.tNorm.const_mul 2)
    evt [hv]
    exact hv.2.1
  -- Paste that solution on M. On the patch the residual is the
  -- lower-order error, hence enjoys the improved bound from `hv₁`.
  have hu := a.extd_dom G.line_good (n := n+2) (by omega) fun x _ => torRead hv₂ x
  refine ⟨a.extd (line M) v, hu, ?_⟩
  refine supportedB G.line_good a.chart (isClosed_tsupport _) a.footprint ?_ fun x hx => ?_
  · evt [hu.has] with hu
    exact (tsupport_sub _ _).trans (union_subset (tsupport_smul_subset_left a.ψ f)
      ((G.op_ts (toC2 hn hu) _).trans (a.extd_supp (B := line M) v)))
  · apply l_eq (G.err_dom a.chart hx hn (a.smooth _ a.chart x hx) (torRead hv₁ x))
      (G.closed.box a.chart hx)
    evt [hv, hu.has] with hv hu
    exact G.residual l (torC hn' hv.2.1.has) (toC2 hn hu)
      fun y hy => principal_eq hs (e y hy) hv.1

private theorem approx (hn : 2 ≤ n)
    {m : ℋ ℝ} (hm : Follows m atTop)
    {f : ℋ (M → ℝ)} (hf : RDom (LS M n) f r) :
    ∃ u : ℋ (M → ℝ), RDom (LS M (n+2)) u r ∧
      RDom (LS M n) (f - G.op m u) (√(m⁻¹) * r) := by
  have h := G.closed.toClosed
  obtain ⟨ι, hι, a, ha, h1⟩ := Chip.partition h (P := fun c => c.box = patch ∧ G.Ready n c)
    (fun p => let ⟨c, b, e, w, d⟩ := G.chart hn p; ⟨c, b, ⟨e, w⟩, d⟩)
  choose u hu he using fun i =>
    G.piece ((a i).larger h (ha i).1).some hn (ha i).2 hm hf
  refine ⟨∑ i, u i, RDom.sum _ (fun i _ => hu i), ?_⟩
  apply (RDom.sum Finset.univ fun i _ => he i).congr
  have hh : Ev (∀ i, (LS M (n+2)).Has (u i)) := eventually_all.mpr fun i => (hu i).has
  evt [hh]
  rw [(G.op_lin hn m).sum _ (fun i _ => hh i), Finset.sum_sub_distrib]
  congr 1
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply', ← Finset.sum_smul, h1, one_smul]

private theorem high (hn : 2 ≤ n) [(LS M n).Sep] :
    ∀ᶠ m : ℝ in atTop, Surjective (G.op_lin hn m).clm := by
  let S := LS M (n+2)
  let T := LS M n
  have : S.Complete := G.line_good.complete (by omega)
  apply eventually_of_follows
  intro m hm
  have h : Ev (∀ f, T.Has f → ∃ u, S.Bd (m * T.size f) u ∧
      T.size (f - G.op m u) ≤ T.size f / 2) := by
    rw [Ev.forall_iff]
    intro f
    rw [Ev.imp_iff]
    intro hf
    obtain ⟨u, hu, he⟩ := G.approx hn hm (.self hf)
    have ht : Cv (√(m⁻¹)) 0 := by simpa using (tendsto_inv_atTop_zero.comp hm).sqrt
    obtain ⟨C, -, hb⟩ := hu.exists_const
    have hp : Ev (0 ≤ T.size f) := by evt [hf]; exact T.nonneg hf
    evt [hp, hb, hm.ev (eventually_ge_atTop C), half he ht hp] with hp hb hm he
    rw [abs_of_nonneg hp] at hb
    exact ⟨u, hb.mono (mul_le_mul_of_nonneg_right hm hp), he.2⟩
  evt [h, hm.ev (eventually_ge_atTop 0)] with h hm
  exact (G.op_lin hn m).onto hm h

end Riem

theorem continuous_scalar {k : ℕ∞} {u} (h : M.Closed) (hu : (line M).IsC k u) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let c := M.chart p
  have hc : c ∈ M.charts := h.chart p
  have hw : ContinuousAt (u ∘ c.pt) (c.coord p) :=
    (hu _ hc _ (h.maps hc (h.dom p))).continuousAt
  apply (hw.comp (h.nhds_coord hc (h.dom p))).congr
  filter_upwards [(h.dom_open hc).mem_nhds (h.dom p)] with y hy
  exact congrArg u (h.left hc hy)

/-! ### Minimum principle, and all positive shifts -/

namespace Riem
variable (G : Riem M) {m : ℝ}

theorem nonneg (hm : 0 < m) {u} (hu : C2 u) (hf : ∀ p, 0 ≤ G.op m u p) (p) : 0 ≤ u p := by
  have h := G.closed.toClosed
  obtain ⟨q, -, hq⟩ := h.compact.exists_isMinOn ⟨p, h.mem p⟩
    (continuous_scalar h hu).continuousOn
  suffices 0 ≤ u q from this.trans (hq (h.mem p))
  let c := M.chart q
  have hc : c ∈ M.charts := h.chart q
  have hx := h.maps hc (h.dom q)
  have hl : IsLocalMin (u ∘ c.pt) (c.coord q) := by
    filter_upwards with y
    change u (c.pt (c.coord q)) ≤ u (c.pt y)
    rw [h.left hc (h.dom q)]
    exact hq (h.mem _)
  apply nonneg_of_mul_nonneg_right _ hm
  exact (box_min (G.pdm hc hx) (C2_at h hu q) hl).trans (sub_nonneg.mp (hf q))

theorem mono (hm : 0 < m) {u v} (hu : C2 u) (hv : C2 v)
    (hle : G.op m u ≤ G.op m v) : u ≤ v := by
  rw [← sub_nonneg]
  exact G.nonneg hm (Bundle.IsC.sub hv hu) (by rw [G.op_sub hv hu]; exact sub_nonneg.mpr hle)

theorem unique (hm : 0 < m) {u v} (hu : C2 u) (hv : C2 v)
    (he : G.op m u = G.op m v) : u = v :=
  (G.mono hm hu hv he.le).antisymm (G.mono hm hv hu he.ge)

/-- Inverse on classical solutions. -/
def solve (m : ℝ) := invFunOn (G.op m) {u | C2 u}

/-- For each positive shift, `solve` is a bounded right inverse at every level `n ≥ 2`. -/
theorem solves (hm : 0 < m) (hn : 2 ≤ n) :
    Lin (LS M n) (LS M (n+2)) (G.solve m) ∧
      ∀ f, (LS M n).Has f → G.op m (G.solve m f) = f := by
  let S := LS M (n+2)
  let T := LS M n
  have : S.Complete := G.line_good.complete (by omega)
  have : S.Sep := G.line_good.sep _
  have : T.Complete := G.line_good.complete (by omega)
  have : T.Sep := G.line_good.sep _
  let P t := (G.op_lin hn t).clm
  obtain ⟨b, hb, hs⟩ := ((eventually_gt_atTop 0).and (G.high hn)).exists
  have inj : Injective (P b) := fun x y he => S.injective
    (G.unique hb (toC2 hn x.has) (toC2 hn y.has) (congrArg RawSpace.El.val he))
  have hf : Fredholm (P b) 0 := .of_bijective ⟨inj, hs⟩

  -- Compact perturbation of P b, hence still Fredholm of index 0.
  let J : S.El →L[ℝ] T.El := (m - b) • (line M).incl (show n ≤ n+2 by omega)
  have hc : IsCompactOperator J :=
    (G.line_good.compact_incl (by omega) (show n < n+2 by omega)).smul (m-b)
  have diff : P m = P b + J := by
    apply ContinuousLinearMap.ext
    intro x
    apply T.injective
    funext p
    change G.op m x.val p = G.op b x.val p + (m - b) * x.val p
    unfold op
    ring
  have hpm : Fredholm (P m) 0 := diff.symm ▸ hf.add_compact hc
  exact (G.op_lin hn m).inverse (fun _ hu _ => G.unique hm hu)
    (fun _ => toC2 hn) hpm.injective_iff_surjective.mp

end Riem

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic
