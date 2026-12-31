module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SpaceMemo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoundedProp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

/-!
# Translation modulo divergence

A support-preserving identity: translation of compactly supported vector
test densities modulo the image of a divergence operator on symmetric
tensors. Any smooth lower-order coefficient is allowed. This is dual
to propagation using Killing prolongation.

* `propagate`: e.g. linear functional vanishing on divergences and
  on tests in an exterior also vanishes across a connected interior.
* `tiny_transfer`: quantitative translation identity in a wedge for
  tiny inputs near the axis.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Flux

set_option autoImplicit false
open scoped Accelerate

open scoped Price

open Set Filter ER Weak
open scoped ContDiff Topology

@[expose] public section

abbrev I := Fin 4
abbrev V := X 4
abbrev T := Ten ℝ
abbrev G := T →L[ℝ] V

-- Performance cache for these fixed finite dimensional normed spaces.

namespace Quick
open scoped SpaceMemo
memo_space V
memo_space T
memo_space G
memo_space (V × (I → V))
end Quick

open ContinuousLinearMap

def row (i : I) : T →L[ℝ] V :=
  ContinuousLinearMap.pi (fun j => proj s(i, j))

/-- Divergence with abstract lower-order coefficient `g`. -/
def div (g : V → G) (F : V → T) (x : V) : V :=
  (∑ i, row i (pd i F x)) + g x (F x)

end

open scoped Quick

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set V}

public theorem test_ext {a b : V → E} (ha : Test U a) (hb : Test U b)
    (h : EqOn a b U) : a = b :=
  funext fun _ => by_contra fun he => he (h ((ha.sub hb).mem (sub_ne_zero.mpr he)))

theorem test_sum {a : I → V → E} (h : ∀ i, Test U (a i)) :
    Test U (fun x => ∑ i, a i x) := by
  simpa only [← Finset.sum_apply] using Test.sum (s := Finset.univ) (fun i _ => h i)

public theorem test_div {g : V → G} {F : V → T} (hg : COn ⊤ g U) (hf : Test U F) :
    Test U (div g F) :=
  (test_sum fun i => (hf.pd i).clm (row i)).add (hf.apply hg)

end

section Translation
open scoped PD

/-!
## Transfer identity

Reduction `red` from prolonged tests to vectors and choice of transport
coefficient `coeff` for the prolonged bundle; constant-coefficient formula
`tensor` producing a symmetric field. Carry the initial test along straight
segments by ODE; take an average and apply this formula.
-/

open ContinuousLinearMap

abbrev P := V × (I → V)

def base : P →L[ℝ] V := fst ..
def slot (i : I) : P →L[ℝ] V := (proj i).comp (snd ..)

def red (S : V → P) (x : V) : V :=
  base (S x) + ∑ i, pd i (fun y => slot i (S y)) x

/-- Coefficient of the `∂_k` term of `tensor`, built by symmetrizing.
`mkPart_sym` captures its principal role: after taking divergence
and symmetrizing the two derivative indices, this gives the same as
the derivative part of `red` applied to a `z`-derivative. -/
def mkPart (z : V) (k : I) : P →L[ℝ] T :=
  let v (i j : I) := (proj j).comp (slot i)
  let p i j := z k • v i j + z i • (v k j - v j k)
  ContinuousLinearMap.pi (Sym2.lift ⟨fun i j => (1/2 : ℝ) • (p i j + p j i),
    fun _ _ => congrArg _ (add_comm ..)⟩)

theorem mkPart_sym (z : V) (i k : I) (a : P) :
    row i (mkPart z k a) + row k (mkPart z i a) =
    z k • slot i a + z i • slot k a := by
  have hf (i k j : I) : row i (mkPart z k a) j = (1/2 : ℝ) *
      ((z k * a.2 i j + z i * (a.2 k j - a.2 j k)) +
       (z k * a.2 j i + z j * (a.2 k i - a.2 i k))) := rfl
  funext j
  change row i _ _ + row k _ _ = z k * a.2 i j + z i * a.2 k j
  rw [hf, hf]
  ring

abbrev CJ := G × (I → G)
abbrev Op := P →L[ℝ] P

def build (z : V) (p : CJ) : Op :=
  (∑ i, (p.2 i).comp (mkPart z i)).prod
    (ContinuousLinearMap.pi fun i => z i • base - p.1.comp (mkPart z i))

theorem build_smooth (z : V) : ContDiff ℝ ∞ (build z) := by
  unfold build
  rw [contDiff_clm_apply_iff]
  intro a
  simp only [ContinuousLinearMap.prod_apply, sum_apply, comp_apply]
  apply ContDiff.prodMk
  · exact ContDiff.sum fun i _ => ((contDiff_apply ..).comp contDiff_snd).clm_apply contDiff_const
  · exact contDiff_pi.mpr fun i => (contDiff_const (c := z i • base a)).sub
      (contDiff_fst.clm_apply (contDiff_const (c := mkPart z i a)))

def jet (g : V → G) (x : V) : CJ := (g x, fun i => pd i g x)

def coeff (z : V) (g : V → G) (x : V) : Op :=
  build z (jet g x)

theorem coeff_cAt {g : V → G} {x} (z : V) (h : CAt ⊤ g x) :
    CAt ⊤ (coeff z g) x :=
  (build_smooth z).contDiffAt.comp x
    (h.prodMk (CAt.pi_iff.mpr fun i => h.pd i le_top))

theorem base_coeff (z : V) (g : V → G) (x : V) (a : P) :
    base (coeff z g x a) = ∑ i, pd i g x (mkPart z i a) :=
  sum_apply Finset.univ (fun i => (pd i g x).comp (mkPart z i)) a

theorem slot_coeff (z : V) (g : V → G) (x : V) (a : P) (i : I) :
    slot i (coeff z g x a) = z i • base a - g x (mkPart z i a) := rfl

def tensor (z : V) (S : V → P) (x : V) : T := ∑ k, mkPart z k (pd k S x)

def drift (z : V) (S : V → P) (x : V) : P := ∑ k, z k • pd k S x

variable {S : V → P} {x : V}

theorem sum_sym (A B : I → I → V)
    (h : ∀ i k, A i k + A k i = B i k + B k i) :
    ∑ i, ∑ k, A i k = ∑ i, ∑ k, B i k := by
  refine smul_right_injective V (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul]
  nth_rw 2 [Finset.sum_comm (f := A)]
  nth_rw 2 [Finset.sum_comm (f := B)]
  simp only [← Finset.sum_add_distrib, h]

/-- Transport of a prolonged test becomes, after reduction,
a divergence. `build` is chosen to cancel first-order terms
(including the lower-order term in the divergence) and then
the undifferentiated test. -/
theorem main_id {g : V → G} (z : V) (h : CAt ⊤ S x) (hg : CAt ⊤ g x) :
    div g (tensor z S) x = red ((drift z S) - fun y => coeff z g y (S y)) x := by
  have principal :
      ∑ i, ∑ k, row i (mkPart z k (pd i (pd k S) x)) =
      ∑ i, ∑ k, z k • slot i (pd i (pd k S) x) := by
    refine sum_sym _ _ fun i k => ?_
    rw [pd_comm k i (h.lower le_top)]
    exact mkPart_sym ..
  unfold div tensor red drift
  simp only [Pi.sub_apply, map_sub, slot_coeff, base_coeff]
  pdiff
  simp only [map_sum, map_smul, principal, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

/-! ## Carry the prolonged test -/

open MeasureTheory

def slab : Set ℝ := Icc 0 1

def sweep (z : V) (K : Set V) : Set V :=
  (fun p : V × ℝ => p.1 + p.2 • z) '' (K ×ˢ slab)

def tip (z : V) (K : Set V) := (· + z) '' K

def init : V →L[ℝ] P := inl ..

def along (z : V) (g : V → G) (y : V) (t : ℝ) : Op := coeff z g (y + t • z)

def carry (z : V) (g : V → G) (d : V → V) (x : V) (t : ℝ) : P :=
  Ode.prop (along z g (x - t • z)) 0 t (init (d (x - t • z)))

def avg (z : V) (g : V → G) (d : V → V) (x : V) : P :=
  ∫ t in slab, carry z g d x t

def flux (z : V) (g : V → G) (d : V → V) : V → T :=
  tensor z (avg z g d)

def rest (z : V) (g : V → G) (d : V → V) : V → V :=
  red (fun x => carry z g d x 1)

variable {z : V} {g : V → G} {d : V → V} {t : ℝ}

/-- Environment to carry along `z`: smoothness on the sweep is enough. -/
structure Clear (z : V) (g : V → G) (d : V → V) : Prop where
  smooth : ContDiff ℝ ∞ d
  compact : HasCompactSupport d
  region : COn ⊤ g (sweep z (tsupport d))

theorem tip_subset (z : V) (K : Set V) : tip z K ⊆ sweep z K := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨(y, 1), ⟨hy, zero_le_one, le_rfl⟩, congrArg (y + ·) (one_smul ℝ z)⟩

theorem carry_zero_at (hg : d (x - t • z) = 0) : carry z g d x t = 0 := by
  rw [carry, hg, map_zero, map_zero]

theorem carry_zero (z : V) (g : V → G) (d : V → V) (x : V) :
    carry z g d x 0 = init (d x) := by
  rw [carry, Ode.prop_self, zero_smul, sub_zero]
  rfl

theorem carry_off (g : V → G) (h : x - t • z ∉ tsupport d) :
    Function.uncurry (carry z g d) =ᶠ[𝓝 (x, t)] 0 := by
  have hc : ContinuousAt (fun p : V × ℝ => p.1 - p.2 • z) (x, t) :=
    continuousAt_fst.sub (continuousAt_snd.smul continuousAt_const)
  filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.mp h)] with y hy
  exact carry_zero_at hy

namespace Clear

variable (h : Clear z g d)
include h

theorem sweep_compact : IsCompact (sweep z (tsupport d)) :=
  (h.compact.prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul continuous_const))

theorem chart {y} (hy : y ∈ tsupport d) (ht : t ∈ slab)
    (r) (hr : r ∈ uIcc 0 t) :
    CAt ⊤ (Function.uncurry (along z g)) (y, r) := by
  rw [uIcc_of_le ht.1] at hr
  have hp : y + r • z ∈ sweep z (tsupport d) :=
    ⟨(y, r), ⟨hy, hr.1, hr.2.trans ht.2⟩, rfl⟩
  exact CAt.chain (f := fun p : V × ℝ => p.1 + p.2 • z)
    (coeff_cAt z (h.region _ hp))
    (contDiffAt_fst.add (contDiffAt_snd.smul contDiffAt_const))

theorem joint (ht : t ∈ slab) (x) :
    CAt ⊤ (Function.uncurry (carry z g d)) (x, t) := by
  by_cases hy : x - t • z ∈ tsupport d
  · have hc : CAt ⊤ (fun p : V × ℝ => p.1 - p.2 • z) (x, t) :=
      contDiffAt_fst.sub (contDiffAt_snd.smul contDiffAt_const)
    exact ((Ode.contDiffAt_prop_param (h.chart hy ht)).comp (x, t)
      (hc.prodMk ((CAt.const 0).prodMk contDiffAt_snd))).clm_apply
        (CAt.clm (h.smooth.contDiffAt.comp _ hc) init)
  · exact (CAt.const 0).congr (carry_off g hy)

theorem characteristic (y : V) (ht : t ∈ slab) :
    HasDerivAt (fun r => carry z g d (y + r • z) r)
      (coeff z g (y + t • z) (carry z g d (y + t • z) t)) t := by
  simp only [carry, add_sub_cancel_right]
  by_cases hy : y ∈ tsupport d
  · have hc : Ode.Coeff (along z g y) 0 t := fun r hr =>
      CAt.lower (h.chart hy ht r hr).right le_top
    exact hc.hasDerivAt_apply _
  · simp only [image_eq_zero_of_notMem_tsupport hy, map_zero]
    exact hasDerivAt_const ..

theorem pde_along (y : V) (ht : t ∈ slab) :
    fderiv ℝ (Function.uncurry (carry z g d)) (y + t • z, t) (z, 1) =
      coeff z g (y + t • z) (carry z g d (y + t • z) t) := by
  let b (r : ℝ) := (y + r • z, r)
  have hc : HasDerivAt b (z, 1) t := by
    simpa only [one_smul] using
      (((hasDerivAt_id' t).smul_const z).const_add y).prodMk (hasDerivAt_id' t)
  have hd : DifferentiableAt ℝ (Function.uncurry (carry z g d)) (b t) :=
    (h.joint ht _).diff le_top
  exact (hd.hasFDerivAt.comp_hasDerivAt t hc).unique (h.characteristic y ht)

theorem pde (x : V) (ht : t ∈ slab) :
    HasDerivAt (carry z g d x)
      (coeff z g x (carry z g d x t) - drift z (fun p => carry z g d p t) x) t := by
  have hh := h.pde_along (x - t • z) ht
  rw [sub_add_cancel, fderiv_uncurry ((h.joint ht x).diff le_top), fderiv_eq_sum] at hh
  change drift z (fun p => carry z g d p t) x + fderiv ℝ (carry z g d x) t 1 = _ at hh
  rw [← hh, add_sub_cancel_left]
  exact ((h.joint ht x).right.diff le_top).hasFDerivAt.hasDerivAt

theorem avg_int (x) : IntJet ⊤ (volume.restrict slab) (carry z g d) x :=
  intJet_compact isCompact_Icc (fun _ ht => h.joint ht x)

/-- Integrate the PDE in time: transport operator applied to
the average equals the difference of endpoint terms. -/
theorem balance :
    (drift z (avg z g d)) - (fun x => coeff z g x (avg z g d x)) =
      (fun x => init (d x)) - (fun x => carry z g d x 1) := by
  funext x
  let f t := coeff z g x (carry z g d x t) - drift z (fun p => carry z g d p t) x
  have hp (w) : HasIntegral (volume.restrict slab)
      (fun t => pds w (fun p => carry z g d p t) x) (pds w (avg z g d) x) :=
    ⟨(h.avg_int x).int w le_top, ((h.avg_int x).pds w le_top).symm⟩
  have hi : HasIntegral (volume.restrict slab) f
      (coeff z g x (avg z g d x) - drift z (avg z g d) x) := by
    refine ((hp []).clm _).sub ?_
    unfold drift
    exact HasIntegral.sum (f := fun k t => z k • pd k (fun p => carry z g d p t) x)
      fun k _ => (hp [k]).smul (z k)
  rw [Pi.sub_apply, Pi.sub_apply, ← neg_sub, ← hi.eq, slab,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := carry z g d x), carry_zero, neg_sub]
  · rw [uIcc_of_le zero_le_one]
    exact fun _ ht => h.pde x ht
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi.int

theorem avg_pds (x) (w) : pds w (avg z g d) x =
    ∫ t in slab, pds w (fun p => carry z g d p t) x :=
  (h.avg_int x).pds w le_top

theorem avg_test : Test (sweep z (tsupport d)) (avg z g d) := by
  refine Test.of_supp (contDiff_iff_contDiffAt.mpr fun x => (h.avg_int x).reg)
    h.sweep_compact Subset.rfl (fun x => not_imp_comm.mp fun hx => ?_)
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
    carry_zero_at (image_eq_zero_of_notMem_tsupport (fun hs =>
      hx ⟨(_, t), ⟨hs, ht⟩, sub_add_cancel ..⟩))

theorem final_test : Test (tip z (tsupport d)) (fun x => carry z g d x 1) := by
  refine Test.of_supp (contDiff_iff_contDiffAt.mpr fun x =>
    (h.joint ⟨zero_le_one, le_rfl⟩ x).left)
    (h.compact.image (continuous_id.add continuous_const)) Subset.rfl ?_
  exact fun x hx => ⟨_, by_contra fun hn =>
    hx (carry_zero_at (image_eq_zero_of_notMem_tsupport hn)), by simp⟩

theorem flux_test : Test (sweep z (tsupport d)) (flux z g d) :=
  test_sum fun i => (h.avg_test.pd i).clm (mkPart z i)

theorem rest_test : Test (tip z (tsupport d)) (rest z g d) :=
  (h.final_test.clm base).add (test_sum fun i => (h.final_test.clm (slot i)).pd i)

/-- Exact transfer identity. -/
theorem transfer : div g (flux z g d) + rest z g d = d := by
  apply eq_sub_iff_add_eq.mp
  have hd : Test (sweep z (tsupport d)) d := ⟨h.smooth, h.compact,
    fun x hx => ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, by simp⟩⟩
  refine test_ext (test_div h.region h.flux_test)
    (hd.sub (h.rest_test.mono (tip_subset ..))) fun x hx => ?_
  rw [flux, main_id (S := avg z g d) z (h.avg_int x).reg (h.region x hx), h.balance]
  simp only [red, rest, Pi.sub_apply, map_sub, show ∀ i v, slot i (init v) = 0 from fun _ _ => rfl,
    show ∀ v, base (init v) = v from fun _ => rfl, zero_sub, pd_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg, sub_add_eq_sub_sub]

end Clear

end Translation

section Propagation

variable {D : Set V} {g : V → G} {d : V → V}

/-! ## Propagation from an open set -/

def silent (A : (V → V) → Prop) : Set V :=
  {x | ∃ U ∈ 𝓝 x, ∀ d : V → V, Test U d → A d}

variable {A : (V → V) → Prop} {x : V}

theorem silent_open : IsOpen (silent A) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U, hU, h⟩
  filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
  exact ⟨U, hy, h⟩

/-- Propagation by translation inside a ball. -/
theorem silent_closed
    (hD : IsOpen D) (h : COn ⊤ g D) (add : ∀ {u v}, A u → A v → A (u + v))
    (bulk : ∀ F, Test D F → A (div g F))
    (hx : x ∈ D) (hc : x ∈ closure (silent A)) :
    x ∈ silent A := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
  let B := Metric.ball x ε
  obtain ⟨y, hyb, U, hU, hk⟩ :=
    mem_closure_iff_nhds.mp hc B (Metric.ball_mem_nhds x hε)
  let z := y-x
  let N := B ∩ (· + z) ⁻¹' (B ∩ U)
  have hxz : x + z = y := add_sub_cancel ..
  have hn : N ∈ 𝓝 x := inter_mem (Metric.ball_mem_nhds x hε)
    ((continuousAt_id.add continuousAt_const) (by
      change _ ∈ 𝓝 (x + z)
      rw [hxz]
      exact inter_mem (Metric.isOpen_ball.mem_nhds hyb) hU))
  refine ⟨N, hn, fun d hd => ?_⟩
  have ht : tip z (tsupport d) ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hd.supp hw).2.2
  have hs : sweep z (tsupport d) ⊆ D := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    exact hb ((convex_ball ..).add_smul_mem (hd.supp hw).1 (hd.supp hw).2.1 ht)
  have hl : Clear z g d :=
    ⟨hd.smooth, hd.compact, fun _ hw => h _ (hs hw)⟩
  rw [← hl.transfer]
  exact add (bulk _ (hl.flux_test.mono hs)) (hk _ (hl.rest_test.mono ht))

/-- A connected interior with at least one point abutting the exterior. -/
public structure Reach (D O : Set V) : Prop where
  zoneOpen : IsOpen D
  exteriorOpen : IsOpen O
  core : IsPreconnected (D \ O)
  abuts : ((D \ O) ∩ closure O).Nonempty

/-- A property closed under addition and true both on divergences and
on tests supported in the exterior holds on **all** tests in `D`. -/
public theorem propagate {O} (reach : Reach D O)
    (h : COn ⊤ g D) (add : ∀ {u v}, A u → A v → A (u + v))
    (bulk : ∀ F, Test D F → A (div g F))
    (ext : ∀ d, Test (D ∩ O) d → A d)
    (hd : Test D d) :
    A d := by
  let S := silent A
  have hc : ∀ x ∈ D, x ∈ closure S → x ∈ S :=
    fun _ => silent_closed reach.zoneOpen h add bulk
  have ho : D ∩ O ⊆ S := fun _ hy =>
    ⟨_, (reach.zoneOpen.inter reach.exteriorOpen).mem_nhds hy, ext⟩
  obtain ⟨x, hx, hh⟩ := reach.abuts
  have seed : x ∈ S := hc _ hx.1 (closure_mono ho (reach.zoneOpen.inter_closure ⟨hx.1, hh⟩))
  have hi : D \ O ⊆ S := reach.core.subset_of_closure_inter_subset silent_open ⟨x, hx, seed⟩
    (fun _ hy => hc _ hy.2.1 hy.1)
  have hall (y : D) : y.val ∈ S :=
    by_cases (fun h => ho ⟨y.property, h⟩) (fun h => hi ⟨y.property, h⟩)
  choose U hU hk using hall
  obtain ⟨s, p, hp, he⟩ := hd.partition (U := U) (fun y hy => ⟨⟨y, hy⟩, hU ⟨y, hy⟩⟩)
  rw [he]
  exact Finset.sum_induction _ A (fun _ _ => add) (ext _ Test.zero)
    fun i _ => hk i _ ((hp i).mono inter_subset_right)

end Propagation

open PBH Wedge

/-!
# Growth towards the source, by transfer

Apply the translation identity in the negative vertical direction.
A fringe vector density from the axis cutoff becomes

* a divergence on a region bounded away from the axis at each cutoff,
* a residual density supported on a *fixed* compact set away from axis.

Both outputs tiny through all derivatives. Thus one never needs to bound
distribution seminorms up to the source; it suffices to pair with
divergences there.
-/

public abbrev arena (D : Drum) := D.wedge ∩ D.punct

/-! ## A vertical route -/

variable {D : Drum}

theorem rad_bounds (D : Drum) (x) :
    |D.v x| ≤ rad D x ∧ ‖D.θ x‖ ≤ rad D x :=
  max_le_iff.mp (by rw [← D.norm_rel]; exact norm_le_len _)

/-- From close to the axis there is a fixed vertical escape,
with radius staying at least a constant times the initial radius
along the way. Work in the cove where the wedge is locally cut out
just by an upper graph; use that the latter is Lipschitz. -/
theorem route (h : D.Sound) :
    ∃ (z : V) (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      ∀ x ∈ D.wedge, rad D x ≤ δ → ∀ t ∈ slab,
        x + t • z ∈ D.wedge ∧ rad D x ≤ C * rad D (x + t • z) ∧
        (t = 1 → x + t • z ∈ D.punct) := by
  obtain ⟨a, ha, hc⟩ := h.cove_ball (mul_pos (by norm_num : (0 : ℝ) < 20) h.tail_pos)
  obtain ⟨K, S, hS, hK⟩ := (h.hi_reg.contDiffAt (x := 0)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  let z : V := X.cons 0 (X.cons (-(a/2)) 0)
  refine ⟨z, min δ (a/3), 2 * (K+1), lt_min hδ (by positivity), by positivity, ?_⟩
  intro x hx hr t ht
  obtain ⟨ht, ht'⟩ := ht
  let y := x + t • z
  have hv : D.v y = D.v x - t * (a/2) := by
    simp only [Drum.v, Drum.rel, y, z, X.tail_add, X.tail_smul, X.tail_cons, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, X.cons_zero, smul_eq_mul]
    ring
  have hθ : D.θ y = D.θ x := by simp [Drum.θ, Drum.rel, y, z]
  obtain ⟨h1, h2⟩ := le_min_iff.mp hr
  obtain ⟨hvx, hθx⟩ := rad_bounds D x
  obtain ⟨hvy, hθy⟩ := rad_bounds D y
  rw [hθ] at hθy
  have hθS := hb (show D.θ x ∈ Metric.closedBall 0 δ from
    mem_closedBall_zero_iff.mpr (hθx.trans h1))
  have hxc := interior_subset (hc x ((norm_le_len _).trans (h2.trans (by price only [ha]))))
  have hyc := interior_subset (hc y (by
    rw [D.norm_rel, hθ]; price only [hvx, hθx, h2, hv, ht, ht', ha]))
  have hxi := (h.wedge_on_cove hxc).mp hx
  have hyi : D.v y ≤ D.hi (D.θ y) := by
    rw [hθ]; price only [hxi, hv, ht, ha]
  refine ⟨(h.wedge_on_cove hyc).mpr hyi, ?_, fun h1 => (rad_pos_iff D y).mp ?_⟩
  · have hh : |D.hi (D.θ x)| ≤ K * ‖D.θ x‖ := by
      simpa [Real.norm_eq_abs] using hK.dist_le_mul _ hθS 0 (mem_of_mem_nhds hS)
    have hb' : ‖D.rel x‖ ≤ (K + 1) * rad D y := by
      rw [D.norm_rel]
      price only [hh, K.coe_nonneg, hθy, hxi, hvy, hv, ht, ha]
    have hr' := len_le (D.rel x)
    rw [mul_assoc]
    exact hr'.trans (mul_le_mul
      (show Real.sqrt _ ≤ 2 by norm_num [Real.sqrt_le_iff]) hb' (norm_nonneg _) (by norm_num))
  · price only [hvy, hv, h1, ha, hvx, h2]

/-- Data for a transfer. `W` is a fixed compact containing all sweeps. -/
structure Transit (D : Drum) (K : Scale) (d : ℋ (V → V)) (z : V) (W : Set V) : Prop where
  tiny : ZTiny K D d
  compact : IsCompact W
  wedge : W ⊆ D.wedge
  sub : Ev (sweep z (tsupport d) ⊆ W ∩ arena D)
  bound : ∃ C : ℝ, Ev (∀ x ∈ sweep z (tsupport d), (rad D x)⁻¹ ≤ C * K.val)
  tip : ∃ U, IsCompact U ∧ U ⊆ arena D ∧ Ev (tip z (tsupport d) ⊆ U)

variable {K : Scale} {d : ℋ (V → V)} {z : V} {W : Set V}

theorem exists_transit (h : D.Sound) (ht : ZTiny K D d)
    (hc : Ev (∀ x ∈ tsupport d, K.val * rad D x ∈ Icc 1 2)) :
    ∃ z W, Transit D K d z W := by
  obtain ⟨S, hs, hsub⟩ := ht.compact
  obtain ⟨z, δ, C, hδ, hC, hr⟩ := route h
  let F := S ∩ D.wedge ∩ {x | rad D x ≤ δ}
  have hF : IsCompact F := (hs.inter_right h.isClosed_wedge).inter_right
    (isClosed_le (by unfold rad Drum.rel; fun_prop) continuous_const)
  have step {x} (hx : x ∈ F) := hr x hx.1.2 hx.2
  have hf : Ev (tsupport d ⊆ F) := by
    evt [hc, ht.flat, hsub, K.large (2/δ)] with hc hd hsub hk
    intro x hx
    obtain ⟨_, hr⟩ := hc x hx
    exact ⟨⟨hsub hx, hd.supp hx⟩, show rad D x ≤ δ by price only [K.pos, hδ, hk, hr]⟩
  have hall : Ev (∀ y ∈ sweep z (tsupport d), y ∈ sweep z F ∩ arena D ∧
      (rad D y)⁻¹ ≤ C * K.val) := by
    evt [hc, hf]
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    obtain ⟨hm, hb, _⟩ := step (hf hx) t ht
    have hlo := (hc x hx).1
    have hz : 1 ≤ C * K.val * rad D (x + t • z) := by
      rw [mul_comm C, mul_assoc]
      exact hlo.trans (mul_le_mul_of_nonneg_left hb K.pos.le)
    have hp : 0 < rad D (x + t • z) := pos_of_mul_pos_right
      (zero_lt_one.trans_le hz) (mul_pos hC K.pos).le
    exact ⟨⟨⟨(x, t), ⟨hf hx, ht⟩, rfl⟩, hm, (rad_pos_iff D _).mp hp⟩,
      (inv_le_iff_one_le_mul₀ hp).mpr hz⟩
  refine ⟨z, sweep z F, ht, (hF.prod isCompact_Icc).image (by fun_prop), ?_, ?_,
    ⟨C, ?_⟩, tip z F, hF.image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact (step hx t ht).1
  · evt [hall]; exact fun _ hx => (hall _ hx).1
  · evt [hall]; exact fun _ hx => (hall _ hx).2
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hy, _, hp⟩ := step hx 1 ⟨zero_le_one, le_rfl⟩
    simpa using show x + (1 : ℝ) • z ∈ arena D from ⟨hy, hp rfl⟩
  · evt [hf]; exact image_mono hf

/-! ## Propagation of tiny estimates

At a moving point and time, the only case to consider is that its
starting point belongs to the support. Boost to a much larger scale
which still sees the input as tiny. Then the *entire* propagation has
unit scale symbol estimates: the singularity factors from the swept
region are only powers of the original scale. The propagator itself
is even bounded in the ordinary sense, as the transport coefficient
is continuous across the axis.
-/

open MeasureTheory Gauge

/-- Wedge bounds on the connection coefficient: derivatives on arena
with polynomial losses; first derivatives continuous up to axis
(here even with more regularity in ambient space). -/
public structure Solid (D : Drum) (g : V → G) : Prop where
  rock : Rock D g
  reg : COn 1 g D.wedge

theorem sym_of_negl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (V → E)} {x : ℋ V} (hf : Ev (CAt ⊤ f x))
    (h : ∀ w, K.Negl (pds w f x)) (b : ℝ) :
    K.g.Sym ⊤ f x (fun _ => 1) (K.val ^ b) :=
  ⟨.of_ev hf, fun w _ _ => by simpa using (h w b).dom⟩

namespace Transit

variable (h : Transit D K d z W) {g : V → G} (hs : Solid D g)
include h hs

theorem clear : Ev (Clear z g d) := by
  evt [h.tiny.flat, h.sub] with hf hsub
  exact ⟨contDiff_iff_contDiffAt.mpr (fun _ => hf.smooth _ trivial), hf.compact,
    fun _ hx => hs.rock.smooth _ (hsub hx).2⟩

theorem jet_cont : ContinuousOn (jet g) W := by
  intro x hx
  have hh := hs.reg _ (h.wedge hx)
  exact (hh.continuousAt.prodMk (continuousAt_pi.mpr fun i =>
    (hh.pd (l := 0) i le_rfl).continuousAt)).continuousWithinAt

variable {L : Scale}

theorem boost_sym (hl : L.Bd 0 K.val) {x : ℋ V}
    (hx : Ev (x ∈ sweep z (tsupport d))) :
    ordinary.Dom (coeff z g x) 1 ∧
    L.g.Sym ⊤ (coeff z g) x (fun _ => 1) 1 := by
  obtain ⟨C, hC⟩ := h.bound
  have hx' : Ev (x ∈ W ∩ arena D) := by evt [h.sub, hx] with hm hx; exact hm hx
  have ha := hx'.mono (fun hz => hz.2)
  have hw := hx'.mono (fun hz => hz.1)
  have ht : ordinary.Dom (x 0) 1 :=
    (Safe.of_compact h.compact hw).dom_of_continuousOn (continuous_apply _).continuousOn
  have hd : ordinary.Dom (rad D x)⁻¹ K.val := by
    refine ⟨C, ?_⟩
    evt [hx, hC, ha]
    have hpos := inv_pos.mpr ((rad_pos_iff D x).mpr ha.2)
    rw [Real.norm_of_nonneg hpos.le, abs_of_pos K.pos]
    exact hC x hx
  have hb : L.g.Dom (rad D x)⁻¹ 1 := hd.of_ordinary.trans (by simpa using hl.dom)
  have hg : L.g.Sym ⊤ g x (fun _ => 1) 1 := by
    obtain ⟨n, hn⟩ := hs.rock.sym
    exact (hn x ha ht).of_ordinary.cost fun _ => by simpa using hb.pow n
  have hj : L.g.Sym ⊤ (jet g) x (fun _ => 1) 1 :=
    hg.prodMk (Sym.pi fun i => by simpa using hg.pd (l := ⊤) i le_top)
  refine ⟨(Safe.of_compact h.compact hw).dom_of_continuousOn
    ((build_smooth z).continuous.comp_continuousOn (h.jet_cont hs)), ?_⟩
  exact hj.smooth (fun _ _ => (build_smooth z).contDiffAt)
    ((Safe.of_compact h.compact hw).map (h.jet_cont hs) (mapsTo_univ ..))

theorem boost_prop (hl : L.Bd 0 K.val) {y : ℋ V} {t : ℋ ℝ}
    (hy : Ev (y ∈ tsupport d)) (ht : Ev (t ∈ slab)) :
    L.g.Sym ⊤ (fun p => Ode.prop (along z g p) 0 t) y (fun _ => 1) 1 := by
  let f : V × ℝ →L[ℝ] V := (ContinuousLinearMap.fst ..) +
    (ContinuousLinearMap.snd ..).smulRight z
  have step (r : ℋ ℝ) (hr : Ev (r ∈ uIcc 0 t)) :=
    h.boost_sym hs hl (x := f (y, r)) (by
      evt [hy, hr, ht]
      rw [uIcc_of_le ht.1] at hr
      exact ⟨(y, r), ⟨hy, hr.1, hr.2.trans ht.2⟩, rfl⟩)
  have len : ordinary.Dom (t-0) 1 := by
    refine Dom.of_le ?_
    evt [ht]
    simpa [abs_of_nonneg ht.1] using ht.2
  refine (Ode.sym_prop_bounded (A := along z g) (p := y) (c := 1) (k := ⊤) (G := L.g)
    len (fun r hr => ?_) (fun r hr => (step r hr).1)).curryLeft (by simp)
  rw [Sum.elim_one_one]
  exact Sym.comp (f := fun x => f x) (step r hr).2 (Fits.of_linear f (fun _ _ => Dom.const _))

theorem carry_negl {t : ℋ ℝ} (ht : Ev (t ∈ slab))
    (x : ℋ V) (w : List I) :
    K.Negl (pds w (fun p => carry z g d p t) x) := by
  let y : ℋ V := x - t • z
  by_cases hy : Ev (y ∈ tsupport d)
  · obtain ⟨L, hl, hd⟩ := K.exists_bigger_negl (fun w => pds w d y) (fun w => h.tiny.negl w y)
    have hsym := sym_of_negl (h.tiny.flat.mono fun hf => hf.smooth _ trivial) hd (-1)
    have hp := (h.boost_prop hs hl hy ht).eval (hsym.clm init)
    have hc := Sym.comp (m := ⊤) (x := x) (f := fun p => p - t • z) hp (Fits.id.sub (Fits.const _))
    refine Scale.Negl.of_boost hl (Scale.Bd.of_dom ?_) (by norm_num : (-1 : ℝ) < 0)
    simpa [carry, Function.comp_def] using hc.bound w le_top
  · refine Scale.Negl.zero.congr ?_
    evt [Ev.not_iff.mpr hy] with he
    have hc : Tendsto (fun p => (p, t)) (𝓝 x) (𝓝 (x, t)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    have he' : (fun p => carry z g d p t) =ᶠ[𝓝 x] 0 :=
      hc.eventually (carry_off (x := x) (d := d) (z := z) (t := t) g he)
    exact ((pds_congr _ he').trans (pds_zero _)).symm

theorem avg_negl (x : ℋ V) (w : List I) :
    K.Negl (pds w (avg z g d) x) := by
  intro b c hbc
  have hu : Ev (∀ t ∈ slab, ‖pds w (fun p => carry z g d p t) x‖ ≤ K.val ^ c) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht => h.carry_negl hs ht x w b c hbc
  evt [hu, h.clear hs] with hu hc
  rw [hc.avg_pds]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hu).trans ?_
  simp [Measure.real]

end Transit

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flat_arena {f : V → E} (hf : Test (arena D) f) : Flat D f := by
  refine ⟨fun _ _ => hf.smooth.contDiffAt, fun w t => ?_, hf.compact, fun _ h => (hf.supp h).1⟩
  have hh : D.axis t ∉ arena D := fun h => h.2 (X.tail_cons ..)
  exact by_contra fun h => hh ((hf.pds w).mem h)

theorem tiny_of_sym {f : ℋ (V → E)} (hw : IsCompact W) (hf : Ev (Test (W ∩ arena D) f))
    (ha : ∀ (x : ℋ V) (b : ℝ), K.g.Sym ⊤ f x (fun _ => 1) (K.val ^ b)) :
    ZTiny K D f :=
  ⟨hf.mono (fun h => flat_arena (h.mono inter_subset_right)),
    ⟨W, hw, hf.mono fun h _ hy => (h.supp hy).1⟩,
    fun w x b => .of_dom (by simpa using (ha x b).bound w le_top)⟩

end

/-- Quantitative transfer for an annular input: a divergence on
the punctured wedge, plus a remainder in a fixed compact of it. -/
public theorem tiny_transfer (hD : D.Sound) {g : V → G} (hs : Solid D g)
    (hd : ZTiny K D d)
    (hc : Ev (∀ x ∈ tsupport d, K.val * rad D x ∈ Icc 1 2)) :
    ∃ (F : ℋ (V → T)) (e : ℋ (V → V)) (U : Set V),
      IsCompact U ∧ U ⊆ arena D ∧ ZTiny K D F ∧ ZTiny K D e ∧
        Ev (Test (arena D) F) ∧ Ev (Test U e) ∧ Ev (div g F + e = d) := by
  obtain ⟨z, W, h⟩ := exists_transit hD hd hc
  obtain ⟨U, hU, hu, he⟩ := h.tip
  have h0 := h.clear hs
  have h1 : Ev (Test (W ∩ arena D) (flux z g d)) := by
    evt [h0, h.sub] with hm hw
    exact hm.flux_test.mono hw
  have h2 : Ev (Test U (rest z g d)) := by
    evt [h0, he]; exact h0.rest_test.mono he
  refine ⟨flux z g d, rest z g d, U, hU, hu, tiny_of_sym h.compact h1 (fun x b => ?_),
    tiny_of_sym hU (h2.mono fun h' => h'.mono (subset_inter Subset.rfl hu)) (fun x b => ?_),
    h1.mono (fun h' => h'.mono inter_subset_right), h2,
    h0.mono (fun h' => h'.transfer)⟩
  · have ha := sym_of_negl (h0.mono fun h' => h'.avg_test.smooth.contDiffAt)
      (h.avg_negl hs x) b
    exact Sym.sum Finset.univ (f := fun i p => mkPart z i (pd i (avg z g d) p)) fun i _ => by
      simpa using (ha.pd (l := ⊤) i le_top).clm (mkPart z i)
  · have ht : (1 : ℝ) ∈ slab := ⟨zero_le_one, le_rfl⟩
    have hf := sym_of_negl (h0.mono fun h' => h'.final_test.smooth.contDiffAt)
      (h.carry_negl hs (Ev.all ht) x) b
    exact (hf.clm base).add (Sym.sum Finset.univ (f := fun i p => pd i
      (fun y => slot i (carry z g d y 1)) p) fun i _ => by
        simpa using (hf.clm (slot i)).pd (l := ⊤) i le_top)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Flux
